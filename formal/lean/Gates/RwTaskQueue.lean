-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.SharedSerialGate
import Gates.TaskQueueHistory

/-!
# Writer-preference queue

The lists of owners and detached tasks name the reservations counted in C++.
A locked update expands to acquisition or release and zero or more admissions.
No other operation can observe an intermediate admission tick.
-/

namespace Gates.RwTaskQueue

open GateProtocol GateTransitions

variable {Id : Type} {c : Calls Id}

/-- Owners are ghost identities. The remaining detached batch is already
counted as active even before its admissions have been recorded. -/
structure Queue (Id : Type) where
  owners : List Id
  ready : List Id
  readers : List Id
  writers : List Id

/-- State at the beginning of a critical section. -/
def base (owners readers writers : List Id) : Queue Id := ⟨owners, [], readers, writers⟩

/-- Projection at an arbitrary tick inside or outside the critical section. -/
def project (q : Queue Id) : State Id :=
  ⟨(· ∈ q.owners), (· ∈ q.ready ++ q.readers ++ q.writers), (· ∈ q.ready)⟩

/-- At a decision boundary this policy closes reader admission to waiting writers. -/
def join (c : Calls Id) (s : State Id) := ∀ j, s.waiting j → c.reader j

/-- The inferred shared gate policy, including the exclusive-only specialization. -/
def policy (c : Calls Id) (s : State Id) := join c s ∧ ∃ i, c.reader i

/-- The C++ test at a decision boundary. An active writer is a nonreader owner. -/
def canAdmit (c : Calls Id) (os rs ws : List Id) (i : Id) :=
  (∀ j ∈ os, c.reader j) ∧ ws = [] ∧ (c.reader i ∨ (os = [] ∧ rs = []))

/-- Each outstanding task occurs once and waiting lists have the expected modes. -/
def Good (c : Calls Id) (q : Queue Id) :=
  (q.owners ++ q.ready ++ q.readers ++ q.writers).Nodup ∧
  (∀ j ∈ q.readers, c.reader j) ∧ (∀ j ∈ q.writers, ¬ c.reader j)

/-- Both ordinary and speculative admission use the paper's eligibility test. -/
theorem eligible {os rs ws : List Id} {i : Id} (good : Good c (base os rs ws)) :
    canAdmit c os rs ws i ↔ Eligible c (policy c) (project (base os rs ws)) i := by
  obtain ⟨_, readers, writers⟩ := good
  simp only [base] at readers writers
  simp [canAdmit, Eligible, Terminates, Reserved, project, base, policy, join]
  cases os <;> cases rs <;> cases ws <;> simp_all <;> grind

/-- A queue decision or a single admission from its detached list. Waiting
writers are popped from the front. A non-last reader removes only itself. -/
inductive Act (c : Calls Id) : Queue Id → Event Id → Queue Id → Prop where
  | immediate (os rs ws i) (free : i ∉ os ++ rs ++ ws) (ok : canAdmit c os rs ws i) :
      Act c (base os rs ws) (.acquire i true) ⟨os, [i], rs, ws⟩
  | waitReader (os rs ws i) (free : i ∉ os ++ rs ++ ws) (no : ¬ canAdmit c os rs ws i)
      (ordinary : ¬ c.speculative i) (reader : c.reader i) :
      Act c (base os rs ws) (.acquire i true) (base os (i :: rs) ws)
  | waitWriter (os rs ws i) (free : i ∉ os ++ rs ++ ws) (no : ¬ canAdmit c os rs ws i)
      (ordinary : ¬ c.speculative i) (writer : ¬ c.reader i) :
      Act c (base os rs ws) (.acquire i true) (base os rs (i :: ws))
  | busy (os rs ws i) (no : ¬ canAdmit c os rs ws i) (attempt : c.speculative i) :
      Act c (base os rs ws) (.acquire i false) (base os rs ws)
  | admit (os i tail rs ws) :
      Act c ⟨os, i :: tail, rs, ws⟩ (.admit i) ⟨i :: os, tail, rs, ws⟩
  | retain (xs ys rs ws i) (more : xs ++ ys ≠ []) :
      Act c (base (xs ++ i :: ys) rs ws) (.release i (fun _ => False)) (base (xs ++ ys) rs ws)
  | writer (i rs w ws) :
      Act c (base [i] rs (w :: ws)) (.release i (· = w)) ⟨[], [w], rs, ws⟩
  | batch (i rs) :
      Act c (base [i] rs []) (.release i (· ∈ rs)) ⟨[], rs, [], []⟩
  | callback (os rs ws e) (quiet : TaskQueueHistory.Quiet e) :
      Act c (base os rs ws) e (base os rs ws)

variable {q r : Queue Id} {e : Event Id}

/-- No admission duplicates an owner. Detaching a list transfers every node
and leaves both waiting lists correctly classified. -/
theorem preserveLists (good : Good c q) (act : Act c q e r) : Good c r := by
  cases act <;> simp_all [Good, base, List.nodup_append, List.nodup_cons] <;> grind

private theorem ext {s t : State Id} (held : ∀ i, s.held i ↔ t.held i)
    (wait : ∀ i, s.waiting i ↔ t.waiting i) (due : ∀ i, s.owed i ↔ t.owed i) : s = t := by
  cases s; cases t
  congr 1 <;> funext i <;> apply propext
  · exact held i
  · exact wait i
  · exact due i

private theorem retarget {s t u : State Id} (step : Step c (policy c) s e t) (eq : u = t) :
    Step c (policy c) s e u := eq.symm ▸ step

/-- Writer preference and whole-batch transfer satisfy the shared gate
selection, compatibility and mandatory service rules at every tick. -/
theorem refines (good : Good c q) (valid : Valid c (project q)) (act : Act c q e r) :
    Step c (policy c) (project q) e (project r) := by
  cases act with
  | immediate os rs ws i _ ok =>
    have now := (eligible good).mp ok
    have eq : project (Queue.mk os [i] rs ws) = enqueue (project (base os rs ws)) i
        (Eligible c (policy c) (project (base os rs ws)) i) := by
      rw [show Eligible c (policy c) (project (base os rs ws)) i = True from eq_true now]
      apply ext <;> simp [project, base, enqueue] <;> grind
    rw [eq]; exact .acquire _ _ (fun _ => now)
  | waitReader os rs ws i _ no ordinary _ | waitWriter os rs ws i _ no ordinary _ =>
    have later := mt (eligible good).mpr no
    have acq := Step.acquire (c := c) (join := policy c) (project (base os rs ws)) i
      (fun x => (ordinary x).elim)
    apply retarget acq
    rw [eq_false later]
    apply ext <;> simp [project, base, enqueue] <;> grind
  | busy _ _ _ _ no attempt => exact .busy _ _ attempt (mt (eligible good).mpr no)
  | admit os i tail rs ws =>
    have eq : project (Queue.mk (i :: os) tail rs ws) =
        grant (project (Queue.mk os (i :: tail) rs ws)) i := by
      simp [Good, List.nodup_append, List.nodup_cons] at good
      apply ext <;> simp [project, grant] <;> grind
    rw [eq]; exact .admit _ _ (by simp [project])
  | retain xs ys rs ws i more =>
    let s := project (base (xs ++ i :: ys) rs ws)
    have sel : Selection c s i (fun _ => False) := by
      constructor
      · simp
      · intro j k a b
        apply valid.fits j k <;> simp_all [Reserved, leave, s, project, base] <;> grind
      · intro last _
        obtain ⟨j, mem⟩ := List.exists_mem_of_ne_nil _ more
        simp [s, project, base, Good, List.nodup_append, List.nodup_cons] at *
        grind
    have eq : project (base (xs ++ ys) rs ws) = leave s i (fun _ => False) := by
      simp [Good, base, List.nodup_append, List.nodup_cons] at good
      apply ext <;> simp [s, project, base, leave] <;> grind
    rw [eq]; exact .release _ _ _ (by simp [project, base]) sel
  | writer i rs w ws =>
    have sel : Selection c (project (base [i] rs (w :: ws))) i (· = w) := by
      constructor <;> simp [project, base, Compatible, Reserved, leave]
    have eq : project (Queue.mk [] [w] rs ws) =
        leave (project (base [i] rs (w :: ws))) i (· = w) := by
      apply ext <;> simp [project, base, leave] <;> grind
    rw [eq]; exact .release _ _ _ (by simp [project, base]) sel
  | batch i rs =>
    have sel : Selection c (project (base [i] rs [])) i (· ∈ rs) := by
      constructor <;> simp [project, base, Compatible, Reserved, leave] <;>
        grind [Good, base]
    have eq : project (Queue.mk [] rs [] []) =
        leave (project (base [i] rs [])) i (· ∈ rs) := by
      apply ext <;> simp [project, base, leave]
    rw [eq]; exact .release _ _ _ (by simp [project, base]) sel
  | callback _ _ _ e quiet =>
    apply Step.other
    cases e <;> simp_all [TaskQueueHistory.Quiet]

/-- Ghost identities behind the active reader count or writer flag. -/
def active (q : Queue Id) := q.owners ++ q.ready

/-- Recording an admission consumes no additional slot. All detached
readers already count against the next writer. -/
theorem counted {os rs ws tail : List Id} {i : Id} :
    (active (Queue.mk os (i :: tail) rs ws)).Perm
      (active (Queue.mk (i :: os) tail rs ws)) := by
  simp [active]

/-- Absence of active reservations and waiters is equivalent to paper
emptiness. An active writer occupies a single slot in this count. -/
theorem destruction (q : Queue Id) :
    (active q).length = 0 ∧ q.readers.length = 0 ∧ q.writers.length = 0 ↔
      ¬ Terminates (project q) := by
  simp [active, Terminates, project]
  cases q with
  | mk os ready rs ws => cases os <;> cases ready <;> cases rs <;> cases ws <;> simp <;> grind

/-- The observation sequence includes callbacks and the admissions inside
each locked operation. Clients start each request at most once. -/
structure Trace (c : Calls Id) (h : History Id) where
  queue : Nat → Queue Id
  empty : queue 0 = base [] [] []
  act : ∀ n, Act c (queue n) (h n) (queue (n+1))
  fresh : ∀ {i ok n}, h n = .acquire i ok → ∀ b, ¬ Seen h (.acquire i b) n

variable {h : History Id} (t : Trace c h)

/-- Promises at an intermediate tick are precisely the not-yet-recorded
admissions in the detached batch. -/
def promises (n : Nat) (i : Id) := i ∈ (t.queue n).ready

private theorem inv (n : Nat) :
    Good c (t.queue n) ∧ Valid c (project (t.queue n)) ∧ Matches h n (project (t.queue n)) := by
  induction n with
  | zero =>
    rw [t.empty]
    refine ⟨by simp [Good, base], ?_, ?_⟩
    · simpa [initial, project, base] using (validInitial (c := c))
    · constructor <;> simp [project, base, Holding, Waiting, Admitted, Success, Released, Seen]
  | succ k ih =>
    have step := refines ih.1 ih.2.1 (t.act k)
    exact ⟨preserveLists ih.1 (t.act k), preserve ih.2.1 step,
      advance ih.2.2 ih.2.1 (fun _ eq => t.fresh eq true) rfl step⟩

/-- Concrete queue membership agrees with the history at every prefix. -/
theorem projection (n : Nat) :
    project (t.queue n) = snapshot h (promises t) n :=
  ext (inv t n).2.2.held (inv t n).2.2.waiting (fun _ => Iff.rfl)

private theorem step (n : Nat) :
    Step c (policy c) (snapshot h (promises t) n) (h n) (snapshot h (promises t) (n+1)) := by
  rw [← projection t n, ← projection t (n+1)]
  exact refines (inv t n).1 (inv t n).2.1 (t.act n)

private theorem consume {j : Id} (act : Act c q e r) (mem : j ∈ q.ready) :
    ∃ i, e = .admit i ∧ q.ready = i :: r.ready := by
  cases act <;> simp_all [base]

/-- Every promise becomes an admission in a finite number of ticks,
without any scheduling assumption inside the atomic update. -/
theorem grant (i : Id) (n : Nat) (due : promises t n i) : ∃ k ≥ n, h k = .admit i := by
  have aux (fuel k : Nat) (bound : (t.queue k).ready.length ≤ fuel) (mem : promises t k i) :
      ∃ m ≥ k, h m = .admit i := by
    induction fuel generalizing k with
    | zero => simp [promises, List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bound)] at mem
    | succ fuel ih =>
      obtain ⟨j, adm, eq⟩ := consume (t.act k) mem
      unfold promises at mem
      rw [eq] at mem bound
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨k, Nat.le_refl _, adm⟩
      obtain ⟨m, le, e⟩ := ih (k+1) (by simpa using bound) tail
      exact ⟨m, by omega, e⟩
  exact aux _ n (Nat.le_refl _) due

private theorem releaseInfo {n i p} (rel : h n = .release i p) :
    Holding h i n ∧ (∀ j, p j → Waiting h j n) ∧ (∀ j, promises t (n+1) j ↔ p j) := by
  have act := t.act n
  rw [rel] at act
  have before := (inv t n).2.2
  unfold promises
  generalize t.queue n = q, t.queue (n+1) = r at act before ⊢
  cases act with
  | callback _ _ _ _ quiet => contradiction
  | _ =>
    refine ⟨(before.held _).mp ?_, fun j pj => (before.waiting _).mp ?_, ?_⟩ <;>
      simp_all [project, base] <;> grind

include t in
private theorem pending {n i p m j} (rel : h n = .release i p) (later : n < m)
    (chosen : p j) (wait : ¬ Admitted h j m) : ∃ k, h m = .admit k ∧ p k := by
  have chain : promises t m j ∧ ∀ x, promises t m x → p x := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases first : n = m
      · subst m
        have batch := (releaseInfo t rel).2.2
        exact ⟨(batch j).mpr chosen, fun x => (batch x).mp⟩
      obtain ⟨due, sub⟩ := ih (by omega) (fun seen => wait (seenMono seen (by omega)))
      obtain ⟨k, adm, eq⟩ := consume (t.act m) due
      have ne : j ≠ k := fun same => wait ⟨m, by omega, same.symm ▸ adm⟩
      unfold promises at *
      rw [eq] at due sub
      exact ⟨(List.mem_cons.mp due).resolve_left ne, fun x hx => sub x (List.mem_cons_of_mem _ hx)⟩
  obtain ⟨k, adm, eq⟩ := consume (t.act m) chain.1
  exact ⟨k, adm, chain.2 k (by simp [promises, eq])⟩

/-- All released batches are admitted before any selected callback can
start. The same one-shot receiver interface is used for both queues. -/
theorem history (d : TaskQueueHistory.Dispatch h) :
    SharedSerialGate.HistoryOf c (join c) h (promises t) := by
  have once {n : Nat} {e : Event Id} (eq : h n = e) (quiet : TaskQueueHistory.Quiet e)
      (live : e ≠ .idle) : ¬ Seen h e n := by
    rintro ⟨k, lt, prev⟩
    exact (Nat.ne_of_lt lt) (d.once (prev.symm ▸ quiet) (by rwa [prev]) (prev.trans eq.symm))
  refine { empty := ?_, step := step t, fresh := t.fresh, admit := ?_
           enter := fun e => ⟨d.enter e, once e trivial (by simp)⟩
           error := fun e => ⟨d.error e, once e trivial (by simp)⟩
           returned := fun e => ⟨d.returned e, once e trivial (by simp)⟩
           startExit := fun e => ⟨d.start e, once e trivial (by simp)⟩
           exitReturned := fun e => ⟨d.finish e, once e trivial (by simp)⟩
           release := fun e => ⟨(releaseInfo t e).1, d.release e, (releaseInfo t e).2.1⟩
           batchReady := ?_, handoff := ?_, exit := ?_ }
  · intro i n e
    have act := step t n
    rw [e] at act
    generalize snapshot h (promises t) (n+1) = u at act
    have v := (inv t n).2.1
    rw [projection t n] at v
    cases act with
    | admit _ due => exact v.subset i due
    | other => contradiction
  · intro i p n m j rel pj enter k pk
    have later : n < m := by
      apply Nat.lt_of_not_ge
      exact fun le => ((releaseInfo t rel).2.1 j pj).2 (seenMono (d.enter enter) le)
    apply Classical.byContradiction
    intro wait
    obtain ⟨_, adm, _⟩ := pending t rel later pk wait
    simp [enter] at adm
  · intro i p n m j rel later pj wait
    obtain ⟨k, adm, pk⟩ := pending t rel later pj wait
    simp [adm, pk]
  · intro i n e
    obtain ⟨rest, drain⟩ := d.exit e
    obtain ⟨p, rel, all⟩ := TaskQueueHistory.obligations drain i (by simp)
    exact ⟨once e trivial (by simp), p, rel, by simpa using all⟩
  · rw [← projection t 0, t.empty]; simp [project, initial, base]

/-- The four occupancy fields of queue_data. Counts use unbounded naturals. -/
structure Fields where
  nr : Nat
  writer : Prop
  waitingReaders : Nat
  waitingWriters : Nat

private noncomputable def nr (w : Prop) (n : Nat) := by
  classical
  exact if w then 0 else n

private theorem atMostOne (w : Prop) : nr w 1 ≤ 1 := by
  unfold nr
  split <;> simp

/-- An exclusive reservation sets the flag. All other reservations are
readers, including the ones detached but not yet dispatched. -/
noncomputable def fields (c : Calls Id) (q : Queue Id) : Fields := by
  classical
  let w := ∃ i ∈ active q, ¬ c.reader i
  exact ⟨nr w (active q).length, w, q.readers.length, q.writers.length⟩

/-- Physical can_admit, expressed entirely in terms of queue_data. -/
def accepts (d : Fields) (shared : Prop) :=
  ¬ d.writer ∧ d.waitingWriters = 0 ∧ (shared ∨ (d.nr = 0 ∧ d.waitingReaders = 0))

/-- The physical count and flag test decides the same acquisition as the
identity-based queue for either ordinary or speculative access. -/
theorem fieldDecision (c : Calls Id) (os rs ws : List Id) (i : Id) :
    accepts (fields c (base os rs ws)) (c.reader i) ↔ canAdmit c os rs ws i := by
  simp [accepts, fields, active, base, canAdmit]
  intro readers _
  simp [nr]; grind

/-- Removing the last owner gives a slot to one writer, otherwise to the
entire reader list. A non-last reader merely decrements the count. -/
def releaseFields (d : Fields) : Fields :=
  if d.nr > 1 then {d with nr := d.nr - 1}
  else if d.waitingWriters > 0 then ⟨0, True, d.waitingReaders, d.waitingWriters - 1⟩
  else ⟨d.waitingReaders, False, 0, 0⟩

private theorem multiple {xs ys : List Id} {i : Id}
    (valid : Valid c (project (base (xs ++ i :: ys) rs ws)))
    (good : Good c (base (xs ++ i :: ys) rs ws)) (more : xs ++ ys ≠ []) :
    ∀ j ∈ xs ++ i :: ys, c.reader j := by
  obtain ⟨k, mem⟩ := List.exists_mem_of_ne_nil _ more
  have fits := valid.fits
  simp [Compatible, Reserved, project, base] at fits
  simp [Good, base, List.nodup_append, List.nodup_cons] at good
  simp at mem ⊢
  grind

/-- Every release computes the actual next count, writer bit and waiting
counts before handing the detached list to the drain. -/
theorem releaseCounts {i p} (valid : Valid c (project q)) (good : Good c q)
    (act : Act c q (.release i p) r) : fields c r = releaseFields (fields c q) := by
  cases act with
  | callback _ _ _ _ quiet => contradiction
  | retain xs ys rs ws i more =>
    have readers := multiple valid good more
    have remain : ∀ j ∈ xs ++ ys, c.reader j := by
      intro j mem
      apply readers j
      simp at mem ⊢
      grind
    have pos : 1 < (xs ++ i :: ys).length := by
      have : (xs ++ ys).length ≠ 0 := mt List.length_eq_zero_iff.mp more
      simp only [List.length_append, List.length_cons] at this ⊢
      omega
    have none : (∃ j ∈ xs ++ i :: ys, ¬ c.reader j) = False := eq_false (by grind)
    have none' : (∃ j ∈ xs ++ ys, ¬ c.reader j) = False := eq_false (by grind)
    simp only [fields, active, base, List.append_nil, none, none', nr, ite_false, releaseFields, pos]
    simp
  | writer i rs w ws =>
    have writer := good.2.2 w (by simp [base])
    simp [fields, releaseFields, active, base, writer]
    simp [Nat.not_lt_of_le (atMostOne (¬ c.reader i)), show nr True 1 = 0 by simp [nr]]
  | batch i rs =>
    have readers : ∀ j ∈ rs, c.reader j := good.2.1
    have none : ¬ ∃ j ∈ rs, ¬ c.reader j := by grind
    simp [fields, releaseFields, active, base, none, show nr False rs.length = rs.length by simp [nr]]
    intro gt
    exact (Nat.not_lt_of_le (atMostOne _) gt).elim

/-- A direct reservation increments the reader count or sets the writer
bit. Contention increments just the matching list count for ordinary calls. -/
noncomputable def acquireFields (d : Fields) (shared success : Prop) : Fields := by
  classical
  exact if ¬ success then d else if accepts d shared then
    if shared then {d with nr := d.nr+1} else {d with writer := True}
  else if shared then {d with waitingReaders := d.waitingReaders+1}
  else {d with waitingWriters := d.waitingWriters+1}

/-- The admission decision and list insertion update exactly the four
fields of the locked C++ queue. A failed try leaves all four unchanged. -/
theorem acquireCounts {i ok} (act : Act c q (.acquire i ok) r) :
    fields c r = acquireFields (fields c q) (c.reader i) (ok = true) := by
  cases act with
  | callback _ _ _ _ quiet => contradiction
  | immediate os rs ws i _ ok =>
    have accept := (fieldDecision c os rs ws i).mpr ok
    simp only [acquireFields, not_true, ite_false, accept, ite_true]
    obtain ⟨readers, _, choice⟩ := ok
    have none : (∃ j ∈ os, ¬ c.reader j) = False := eq_false (by grind)
    by_cases read : c.reader i
    · have all : (∃ j ∈ os ++ [i], ¬ c.reader j) = False := eq_false (by simp; grind)
      simp only [read, ite_true, fields, active, base, List.append_nil, all, none]
      simp [nr]
    · have empty := (choice.resolve_left read).1
      simp [read, empty, fields, active, base, nr]
  | waitReader os rs ws i _ no _ mode | waitWriter os rs ws i _ no _ mode =>
    have blocked := mt (fieldDecision c os rs ws i).mp no
    simp only [acquireFields, not_true, ite_false, blocked]
    simp [mode, fields, base, active]
  | busy => simp [acquireFields]

/-- Recording a detached admission changes no physical occupancy field. -/
theorem admitCounts {i} (act : Act c q (.admit i) r) : fields c r = fields c q := by
  cases act with
  | callback _ _ _ _ quiet => contradiction
  | admit os i tail rs ws =>
    have same := counted (os := os) (i := i) (tail := tail) (rs := rs) (ws := ws)
    have mem : ∀ j, j ∈ active (Queue.mk (i::os) tail rs ws) ↔
        j ∈ active (Queue.mk os (i::tail) rs ws) := fun _ => same.symm.mem_iff
    simp only [fields, mem, same.symm.length_eq]

/-- At every observation, the C++ destructor's four checks detect exactly
the requests still outstanding in the paper history. -/
theorem fieldDestruction (d : TaskQueueHistory.Dispatch h) (n : Nat) :
    let a := fields c (t.queue n)
    (a.nr ≠ 0 ∨ a.writer ∨ a.waitingReaders ≠ 0 ∨ a.waitingWriters ≠ 0) ↔
      ∃ i, Outstanding h i n := by
  rw [← GateTransitions.destruction (history t d) n, ← projection t n]
  let q := t.queue n
  have empty := destruction q
  change _ ↔ Terminates (project q)
  by_cases writer : ∃ i ∈ active q, ¬ c.reader i
  · have occupied : (active q).length ≠ 0 := by
      obtain ⟨i, mem, _⟩ := writer
      intro eq
      simp [List.length_eq_zero_iff.mp eq] at mem
    change ((fields c q).nr ≠ 0 ∨ (fields c q).writer ∨ q.readers.length ≠ 0 ∨
      q.writers.length ≠ 0) ↔ _
    have flag : (fields c q).writer := writer
    grind
  · have count : (fields c q).nr = (active q).length := by simp only [fields, nr, writer, ite_false]
    have no : ¬ (fields c q).writer := writer
    change ((fields c q).nr ≠ 0 ∨ (fields c q).writer ∨ q.readers.length ≠ 0 ∨
      q.writers.length ≠ 0) ↔ _
    grind

end Gates.RwTaskQueue
