-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.TaskQueueHistory

/-!
# Per-thread queue drain

Observe an enter at its return and an exit at its invocation. A nested
frame can run before the enclosing enter returns. A deferred handoff is
spliced into the active frame when control returns to its loop. This
normalizes the private list writes that no other thread can observe.
Node identities denote one use of a callback, independently of storage.
-/

namespace Gates.QueueDrain

open GateProtocol TaskQueueHistory

variable {Id Gate : Type}

/-- One loop with its remaining enter list and saved exit stack. -/
structure Frame (Gate Id : Type) where
  gate : Gate
  todo : List Id
  exits : List Id

/-- Inner frames are first. Each thread has its own stack. -/
abbrev Stack (Gate Id : Type) := List (Frame Gate Id)

/-- The sequence remaining if no further work is installed. -/
def work : Stack Gate Id → List (Event Id)
  | [] => []
  | f :: stack => f.todo.map Event.returned ++ f.exits.map Event.exit ++ work stack

/-- Which dispatch path complete() takes. The inline case temporarily
masks the active drain for the same queue. -/
inductive Route where
  | inline | defer | nested
  deriving DecidableEq

/-- The caller passes the active enter frame, if any. -/
def route [DecidableEq Gate] (g : Gate) (items : List Id) (active : Option (Frame Gate Id)) :
    Route :=
  match items, active with
  | [], _ => .inline
  | _::_, some f => if f.gate = g ∧ f.todo = [] then .defer else .nested
  | _, none => .nested

/-- Suppress deferral to the same queue during an inline exit callback. -/
def mask [DecidableEq Gate] (g : Gate) (active : Option (Frame Gate Id)) :=
  match active with
  | none => none
  | some f => if f.gate = g then none else some f

/-- Reentrancy from an inline completion always starts a fresh drain for
a nonempty handoff on the same queue. -/
theorem inlineReentry [DecidableEq Gate] (g : Gate) (f : Option (Frame Gate Id))
    (i : Id) (tail : List Id) : route g (i::tail) (mask g f) = .nested := by
  cases f <;> simp [route, mask]
  split <;> simp_all <;> grind

/-- A new frame preserves the enclosing stack. Deferral requires a matching
active frame with no pending siblings. Inline dispatch uses a temporary
exit-only frame. -/
inductive Install (g : Gate) (items : List Id) (done : Id) : Stack Gate Id → Stack Gate Id → Prop where
  | push (stack) : Install g items done stack (⟨g,items,[done]⟩ :: stack)
  | defer (exits stack) (nonempty : items ≠ []) :
      Install g items done (⟨g,[],exits⟩ :: stack) (⟨g,items,done::exits⟩ :: stack)

variable {s t : Stack Gate Id} {g : Gate} {items : List Id} {done : Id}

/-- Dispatch with the restored or masked active frame is represented by a
fresh frame when no same-queue deferral is possible. -/
def install [DecidableEq Gate] (g : Gate) (items : List Id) (done : Id) (s : Stack Gate Id) :=
  match s with
  | [] => [Frame.mk g items [done]]
  | f::rest =>
    if route g items (some f) = Route.defer then Frame.mk g items (done::f.exits) :: rest
    else Frame.mk g items [done] :: s

/-- The concrete branch test transfers ownership to exactly one frame. -/
theorem routed [DecidableEq Gate] (g : Gate) (items : List Id) (done : Id) (s : Stack Gate Id) :
    Install g items done s (install g items done s) := by
  cases s with
  | nil => exact .push _
  | cons f rest =>
    simp only [install]
    split
    · rename_i eq
      cases items <;> simp [route] at eq
      obtain ⟨gate,todo,exits⟩ := f
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact .defer _ _ (by simp)
    · exact .push _

/-- Installing new work preserves the old suffix exactly. In particular
saved exits run in reverse order of deferral after all enter returns. -/
theorem order (ins : Install g items done s t) :
    work t = items.map Event.returned ++ Event.exit done :: work s := by
  cases ins <;> simp [work]

/-- A loop unlinks before dispatch. Retiring an exhausted frame restores
the preceding frame without invoking user code. -/
inductive Take : Stack Gate Id → Option (Event Id) → Stack Gate Id → Prop where
  | enter (g i tail exits rest) :
      Take (⟨g,i::tail,exits⟩::rest) (some (.returned i)) (⟨g,tail,exits⟩::rest)
  | exit (g i exits rest) :
      Take (⟨g,[],i::exits⟩::rest) (some (.exit i)) (⟨g,[],exits⟩::rest)
  | retire (g rest) : Take (⟨g,[],[]⟩::rest) none rest

/-- Synchronous same-queue handoffs while the loop has no remaining
siblings. The recursive call of complete() returns after installing the
successor. Its enter callback is consumed by the existing loop. -/
inductive Chain [DecidableEq Gate] (g : Gate) : Stack Gate Id → Stack Gate Id → Prop where
  | start (s : Stack Gate Id) : Chain g s s
  | next {s t : Stack Gate Id} {rest exits} (prev : Chain g s (⟨g,[],exits⟩::rest))
      (i j : Id) (step : Take (install g [j] i (⟨g,[],exits⟩::rest)) (some (.returned j)) t) :
      Chain g s t

/-- Each eligible handoff reuses the active frame. There is a successor
dispatch with the new exit at the head of the saved completion list. -/
theorem reuse [DecidableEq Gate] (g : Gate) (i j : Id) (exits : List Id) (rest : Stack Gate Id) :
    Take (install g [j] i (⟨g,[],exits⟩::rest)) (some (.returned j))
      (⟨g,[],i::exits⟩::rest) := by
  simp [install, route]
  exact .enter ..

/-- The number of active drain frames is independent of the number of
synchronous handoffs. Nested queues and arbitrary recursion are excluded. -/
theorem depth [DecidableEq Gate] (chain : Chain g s t) : t.length = s.length := by
  induction chain with
  | start => rfl
  | next _ _ _ step ih =>
    simp [install, route] at step
    cases step
    exact ih

/-- Each dispatched node is removed exactly once. No later traversal
needs the detached node, even if its callback destroys it. -/
theorem unlink {e : Option (Event Id)} (act : Take s e t) :
    work s = e.toList ++ work t := by
  cases act <;> simp [work]

/-- A thread with a nonempty stack can dispatch or retire its top frame. -/
theorem enabled (busy : s ≠ []) : ∃ e t, Take s e t := by
  match s with
  | [] => contradiction
  | ⟨_,_::_,_⟩::_ => exact ⟨_,_,.enter ..⟩
  | ⟨_,[],_::_⟩::_ => exact ⟨_,_,.exit ..⟩
  | ⟨_,[],[]⟩::_ => exact ⟨_,_,.retire ..⟩

/-- A finite traversal, including nested work. The caller transfers fresh
nodes only. Used nodes include both running and completed invocations. -/
inductive Prefix (Gate Id : Type) : Stack Gate Id → List (Event Id) → Prop where
  | empty : Prefix Gate Id [] []
  | add {s t used g items done} (prev : Prefix Gate Id s used)
      (ins : Install g items done s t)
      (fresh : (items.map Event.returned ++ [Event.exit done]).Nodup)
      (free : ∀ e ∈ items.map Event.returned ++ [Event.exit done], e ∉ work s ++ used) :
      Prefix Gate Id t used
  | take {s t used e} (prev : Prefix Gate Id s used) (act : Take s e t) :
      Prefix Gate Id t (e.toList ++ used)

/-- Pending and dispatched nodes remain disjoint. No two frames can own
the same callback or deliver it twice. -/
theorem unique {used} (p : Prefix Gate Id s used) : (work s ++ used).Nodup := by
  induction p with
  | empty => simp [work]
  | add _ ins fresh free ih =>
    rw [order ins]
    simp [List.nodup_append, List.nodup_cons] at *
    grind
  | take _ act ih =>
    rw [unlink act] at ih
    cases act <;> simp [List.nodup_append, List.nodup_cons] at * <;> grind

/-- Every saved exit has a release in this prefix, with any outstanding
enter returns represented by the frame's remaining list. -/
def Certified (h : History Id) (n : Nat) (s : Stack Gate Id) :=
  ∀ f ∈ s, Drain h n f.todo f.exits

variable {h : History Id} {n : Nat}

/-- Both branches create precisely the obligations of the release. -/
theorem save {p : Id → Prop} (prev : Certified h n s) (ins : Install g items done s t)
    (rel : Seen h (.release done p) n) (batch : ∀ j, p j ↔ j ∈ items) :
    Certified h n t := by
  intro f mem
  cases ins with
  | push =>
    rcases List.mem_cons.mp mem with rfl | old
    · simpa using Drain.batch items .empty rel batch
    · exact prev f old
  | defer exits rest _ =>
    rcases List.mem_cons.mp mem with rfl | old
    · have prior : Drain h n [] exits := prev _ (List.mem_cons_self ..)
      simpa using Drain.batch items prior rel batch
    · exact prev f (List.mem_cons_of_mem _ old)

/-- Return and pop preserve all remaining obligations. Exit delivery
therefore supplies the return barrier required by the gate history. -/
theorem consume {e} (prev : Certified h n s) (act : Take s e t)
    (ret : ∀ j, e = some (.returned j) → Seen h (.returned j) n) :
    Certified h n t ∧ (∀ i, e = some (.exit i) → ∃ rest, Drain h n [] (i::rest)) := by
  cases act with
  | enter g i tail exits rest =>
    refine ⟨?_, by simp⟩
    intro f mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .returned (prev _ (List.mem_cons_self ..)) (ret i rfl)
    · exact prev f (List.mem_cons_of_mem _ old)
  | exit g i exits rest =>
    have prior : Drain h n [] (i::exits) := prev _ (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · intro f mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact .pop prior
      · exact prev f (List.mem_cons_of_mem _ old)
    · intro j eq; cases eq; exact ⟨_, prior⟩
  | retire => exact ⟨fun f mem => prev f (List.mem_cons_of_mem _ mem), by simp⟩

/-- Once installations cease, fair scheduling and returning callbacks
empty every finite stack, including frames below nested gates. -/
theorem drains (run : Nat → Stack Gate Id) (cut : Nat)
    (fair : ∀ k ≥ cut, run k ≠ [] → ∃ m > k, ∃ e, Take (run k) e (run m)) :
    ∃ m ≥ cut, run m = [] := by
  apply Progress.reachesGoal Nat.lt_wfRel.wf
    (fun k => (work (run k)).length + (run k).length)
  intro k le busy
  obtain ⟨m, lt, e, act⟩ := fair k le busy
  refine ⟨m, lt, ?_⟩
  have decrease {s t : Stack Gate Id} {e} (a : Take s e t) :
      (work t).length + t.length < (work s).length + s.length := by
    cases a <;> simp [work] <;> omega
  exact decrease act


/-- A finite projection of one thread's frame operations up to prefix n.
Release and return evidence refers to events already seen by this bound. -/
inductive Built (h : History Id) (n : Nat) : Stack Gate Id → Prop where
  | start : Built h n []
  | add {s t g items done p} (prev : Built h n s) (ins : Install g items done s t)
      (rel : Seen h (.release done p) n) (batch : ∀ j, p j ↔ j ∈ items) : Built h n t
  | take {s t e} (prev : Built h n s) (act : Take s e t)
      (ret : ∀ j, e = some (.returned j) → Seen h (.returned j) n) : Built h n t

/-- All stack prefixes carry the release and return evidence required at exit. -/
theorem certified (b : Built h n s) : Certified h n s := by
  induction b with
  | start => simp [Certified]
  | add _ ins rel batch ih => exact save ih ins rel batch
  | take _ act ret ih => exact (consume ih act ret).1

open Classical in
/-- The exit invocations of one operation, newest first. Each occurrence
must occupy its own position in the dispatching thread's log. -/
noncomputable def exits (h : History Id) (i : Id) : Nat → List (Event Id)
  | 0 => []
  | k+1 => if h k = .exit i then .exit i :: exits h i k else exits h i k

private theorem recorded {i : Id} (seen : Seen h (.exit i) n) : Event.exit i ∈ exits h i n := by
  induction n with
  | zero => simp [Seen] at seen
  | succ k ih =>
    rw [exits]
    split
    · simp
    · rename_i ne
      obtain ⟨j, lt, event⟩ := seen
      have diff : j ≠ k := fun eq => ne (eq ▸ event)
      exact ih ⟨j, by omega, event⟩

/-- Projection of the scope wrapper. Direct, error and client events use
one-shot operation states. Each exit is taken from its dispatching thread. -/
structure Scope (Gate : Type) (h : History Id) : Prop where
  once : ∀ {n m}, Quiet (h n) → h n ≠ .idle → (∀ i, h n ≠ .exit i) → h n = h m → n = m
  owner : ∀ i n, ∃ s used, Prefix Gate Id s used ∧ (exits h i n).Sublist used
  enter : ∀ {i n}, h n = .enter i → Admitted h i n
  error : ∀ {i n}, h n = .error i → Seen h (.acquire i false) n
  returned : ∀ {i n}, h n = .returned i → Seen h (.enter i) n
  start : ∀ {i n}, h n = .startExit i → Seen h (.enter i) n
  release : ∀ {i p n}, h n = .release i p → Seen h (.startExit i) n
  exit : ∀ {i n}, h n = .exit i → ∃ s t : Stack Gate Id, Built h n s ∧ Take s (some (.exit i)) t
  finish : ∀ {i n}, h n = .exitReturned i → Seen h (.exit i) n

/-- A single owner and fresh callback nodes rule out duplicate exit
invocation, even if a callback releases more work into the same drain. -/
theorem exitOnce (scope : Scope Gate h) {i : Id} (event : h n = .exit i) :
    ¬ Seen h (.exit i) n := by
  obtain ⟨_, _, path, sub⟩ := scope.owner i (n+1)
  have uniqueLog := (List.nodup_append.mp (unique path)).2.1.sublist sub
  simp [exits, event] at uniqueLog
  exact fun seen => uniqueLog.1 (recorded seen)

/-- Dispatch from the stack supplies the abstract exit rule for either queue. -/
theorem dispatch (scope : Scope Gate h) : Dispatch h where
  once := by
    intro n m quiet live same
    by_cases ex : ∃ i, h n = .exit i
    · obtain ⟨i, e⟩ := ex
      have other := same.symm.trans e
      rcases Nat.lt_trichotomy n m with early | eq | late
      · exact (exitOnce scope other ⟨n, early, e⟩).elim
      · exact eq
      · exact (exitOnce scope e ⟨m, late, other⟩).elim
    exact scope.once quiet live (fun i eq => ex ⟨i, eq⟩) same
  enter := scope.enter
  error := scope.error
  returned := scope.returned
  start := scope.start
  release := scope.release
  finish := scope.finish
  exit := by
    intro i n e
    obtain ⟨_, _, built, take⟩ := scope.exit e
    exact (consume (certified built) take (by simp)).2 i rfl

/-- A thread's remaining queue after its last installation. Each nonempty
stack is scheduled again. The callback at its head returns control and is
recorded in the observation stream. Frame retirement emits no event. -/
structure Tail (Gate : Type) (h : History Id) where
  stack : Nat → Stack Gate Id
  fair : ∀ k, stack k ≠ [] → ∃ m > k, ∃ e, Take (stack k) e (stack m) ∧
    ∀ x ∈ e.toList, Seen h x m

/-- In a finite drain, every pending node reaches its own invocation or
return. No fairness between individual nodes is needed. -/
theorem delivered (a : Tail Gate h) {e : Event Id} (mem : e ∈ work (a.stack n)) :
    ∃ m ≥ n, Seen h e m := by
  have aux (fuel k : Nat) (bound : (work (a.stack k)).length + (a.stack k).length ≤ fuel)
      (waiting : e ∈ work (a.stack k)) : ∃ m ≥ k, Seen h e m := by
    induction fuel generalizing k with
    | zero => simp at bound; simp [bound.2, work] at waiting
    | succ fuel ih =>
      have busy : a.stack k ≠ [] := by intro nil; simp [nil, work] at waiting
      obtain ⟨m, later, x, act, record⟩ := a.fair k busy
      rw [unlink act] at waiting
      rcases List.mem_append.mp waiting with head | tail
      · exact ⟨m, by omega, record e head⟩
      have drop {s t : Stack Gate Id} {x} (step : Take s x t) :
          (work t).length + t.length < (work s).length + s.length := by
        cases step <;> simp [work] <;> omega
      have lt := drop act
      obtain ⟨u, le, seen⟩ := ih m (by omega) tail
      exact ⟨u, by omega, seen⟩
  exact aux _ n (Nat.le_refl _) mem

/-- A thread can pause, install a release's work or take the next node.
Only taking a node can remove it from the thread's pending work. -/
inductive Change (h : History Id) (k : Nat) : Stack Gate Id → Stack Gate Id → Prop where
  | idle (s : Stack Gate Id) : Change h k s s
  | add {s t : Stack Gate Id} {g items done} (ins : Install g items done s t) :
      Change h k s t
  | take {s t : Stack Gate Id} {x} (act : Take s x t)
      (record : ∀ e ∈ x.toList, Seen h e (k+1)) : Change h k s t

/-- A projection of one dispatching thread. Nested installations eventually
stop. The thread then runs its remaining loop with returning callbacks. -/
structure Owner (Gate : Type) (h : History Id) where
  stack : Nat → Stack Gate Id
  initial : stack 0 = []
  step : ∀ k, Change h k (stack k) (stack (k+1))
  cut : Nat
  fair : ∀ k ≥ cut, stack k ≠ [] → ∃ m > k, ∃ e, Take (stack k) e (stack m) ∧
    ∀ x ∈ e.toList, Seen h x m

/-- New nested work cannot erase an outstanding node. At each later
prefix the node is still pending or its event has occurred. -/
theorem retained (a : Owner Gate h) {e : Event Id} (waiting : e ∈ work (a.stack n))
    {m : Nat} (later : n ≤ m) : e ∈ work (a.stack m) ∨ Seen h e m := by
  induction later with
  | refl => exact .inl waiting
  | @step k _ ih =>
    rcases ih with mem | seen
    · have act := a.step k
      generalize a.stack k = s, a.stack (k+1) = t at mem act ⊢
      cases act with
      | idle => exact .inl mem
      | add ins => rw [order ins]; simp [mem]
      | take take record =>
        rw [unlink take] at mem
        exact (List.mem_append.mp mem).elim (fun x => .inr (record e x)) Or.inl
    · exact .inr (seenMono seen (by omega))

/-- The wrapper has transferred the node to its dispatching thread. -/
def Assigned (Gate : Type) (h : History Id) (e : Event Id) :=
  ∃ a : Owner Gate h, ∃ k, e ∈ work (a.stack k)

/-- Publication and fair traversal imply individual delivery even with
arbitrary finite intervening installations. -/
theorem completion {e : Event Id} (assigned : Assigned Gate h e) (n : Nat) :
    ∃ m ≥ n, Seen h e m := by
  obtain ⟨a, k, mem⟩ := assigned
  let offset := max a.cut (max k n)
  have old : a.cut ≤ offset := Nat.le_max_left _ _
  have start : k ≤ offset := by unfold offset; omega
  have le : n ≤ offset := by unfold offset; omega
  rcases retained a mem start with pending | seen
  · let tail : Tail Gate h := {
      stack := fun j => a.stack (max offset j)
      fair := by
        intro j busy
        obtain ⟨m, later, x, act, record⟩ := a.fair (max offset j) (by omega) busy
        refine ⟨m, by omega, x, ?_⟩
        rw [Nat.max_eq_right (show offset ≤ m by omega)]
        exact ⟨act, record⟩
    }
    obtain ⟨m, _, event⟩ := delivered tail (n := 0) (e := e) (by simpa [tail] using pending)
    exact ⟨max m n, by omega, seenMono event (by omega)⟩
  · exact ⟨offset, le, seen⟩

end Gates.QueueDrain
