-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Gates.TaskQueue

/-!
# Single-pointer queue decisions

Addresses can be reused across request identities. Only the pending chain
requires distinct live addresses. Producers may copy and compare stale
addresses. This is a platform assumption, not a C++ lifetime theorem.
-/

namespace Gates.AtomicTaskQueue

open TaskQueue GateProtocol

variable {Id Addr : Type} {addr : Id → Addr} {spec : Id → Prop}

/-- Only the head is atomic. The map describes links in published nodes.
Values outside the chain are unconstrained. -/
structure Memory (Addr : Type) where
  top : Head Addr
  link : Addr → Head Addr

/-- A null link encodes the end of the waiter stack. -/
def first (addr : Id → Addr) : List Id → Head Addr
  | [] => .occupied
  | i :: _ => .waiter (addr i)

/-- Each pending node names the next one and has storage distinct from its tail. -/
def Chain (addr : Id → Addr) (link : Addr → Head Addr) : List Id → Prop
  | [] => True
  | i :: ws => addr i ∉ ws.map addr ∧ link (addr i) = first addr ws ∧ Chain addr link ws

/-- The active task's node is outside the chain, even during direct handoff. -/
def Represents (addr : Id → Addr) (s : Memory Addr) : List Id → Prop
  | [] => s.top = .idle
  | _ :: ws => s.top = first addr ws ∧ Chain addr s.link ws

variable {s : Memory Addr} {h i : Id} {ws : List Id}

/-- Rewriting or recycling storage outside a live chain preserves all its links. -/
theorem frame {link other : Addr → Head Addr} (chain : Chain addr link ws)
    (same : ∀ a ∈ ws.map addr, other a = link a) : Chain addr other ws := by
  induction ws with
  | nil => trivial
  | cons i ws ih =>
    obtain ⟨unused, next, rest⟩ := chain
    exact ⟨unused, (same _ (by simp)).trans next,
      ih rest (fun a ha => same a (by simp [ha]))⟩

variable [DecidableEq Addr]

/-- Prepare a private link to the observed address and publish the node on CAS success. -/
def push (s : Memory Addr) (a : Addr) (observed : Head Addr) : Memory Addr :=
  ⟨.waiter a, fun b => if b = a then observed else s.link b⟩

/-- A producer CAS only needs an address match. Even after ABA, a successful
push links to the entire current chain without reading a stale successor. -/
theorem recycledPush (rep : Represents addr s (h :: ws))
    (free : addr i ∉ ws.map addr) {observed : Head Addr} (matchHead : observed = s.top) :
    Represents addr (push s (addr i) observed) (h :: i :: ws) := by
  obtain ⟨top, chain⟩ := rep
  refine ⟨rfl, free, ?_, frame chain ?_⟩
  · simp [push, matchHead, top]
  · intro a ha
    have ne : a ≠ addr i := by rintro rfl; contradiction
    simp [push, ne]

/-- The holder reads the next pointer before attempting its release CAS. -/
def desired (s : Memory Addr) : Head Addr :=
  match s.top with
  | .waiter a => s.link a
  | _ => .idle

/-- While one holder prepares a release, other callers may only push or
leave the shared state unchanged. Their private nodes cannot alias a waiter. -/
inductive Interference (addr : Id → Addr) (s : Memory Addr) (ws : List Id) :
    Memory Addr → List Id → Prop where
  | none : Interference addr s ws s ws
  | publish {t us i} (prior : Interference addr s ws t us) (free : addr i ∉ us.map addr) :
      Interference addr s ws (push t (addr i) t.top) (i :: us)

variable {t : Memory Addr} {us : List Id}

private theorem retained (race : Interference addr s ws t us) :
    ∀ a ∈ ws.map addr, a ∈ us.map addr ∧ t.link a = s.link a := by
  induction race with
  | none => exact fun _ ha => ⟨ha, rfl⟩
  | @publish t vs i _ free ih =>
    intro a ha
    obtain ⟨live, same⟩ := ih a ha
    have ne : a ≠ addr i := by rintro rfl; contradiction
    exact ⟨by simp [live], by simp [push, ne, same]⟩

/-- While the holder prepares a pop, pushes cannot recycle its observed
node or change its link. A matching CAS still uses the correct successor. -/
theorem stablePop (rep : Represents addr s (h :: ws))
    (race : Interference addr s ws t us) (matchHead : s.top = t.top) :
    desired s = desired t := by
  obtain ⟨top, _⟩ := rep
  cases ws with
  | nil => simp [desired, ← matchHead, top, first]
  | cons i ws =>
    have same := (retained race (addr i) (by simp)).2
    simp [desired, ← matchHead, top, first, same]

/-- Successful release CAS followed by clearing the detached link. -/
def pop (s : Memory Addr) (next : Head Addr) : Memory Addr :=
  match s.top with
  | .waiter b => ⟨next, fun a => if b = a then .occupied else s.link a⟩
  | _ => { s with top := next }

/-- Handing off to the first waiter preserves the entire tail and releases
the detached node's storage from the queue's representation. -/
theorem detach (rep : Represents addr t (h :: i :: ws)) :
    Represents addr (pop t (desired t)) (i :: ws) ∧ addr i ∉ ws.map addr := by
  obtain ⟨top, free, next, rest⟩ := rep
  refine ⟨⟨?_, frame rest ?_⟩, free⟩
  · simp [pop, desired, top, first, next]
  · intro a ha
    have ne : addr i ≠ a := by rintro rfl; contradiction
    simp [pop, top, first, ne]

/-- A successful release returns either no node or the first live waiter.
The two paper events are adjacent when a successor is reserved. -/
def releaseEvents (h : Id) : List Id → List (Event Id)
  | [] => [.release h (fun _ => False)]
  | i :: _ => [.release h (· = i), .admit i]

/-- One atomic decision with the holder and pending ids tracked as proof
information. Local loads and failed weak CAS attempts are silent. The
producer's observation is arbitrary, so it may predate any number of reuses.
Only a releasing holder may read a link from an earlier snapshot. -/
inductive Decision (addr : Id → Addr) (spec : Id → Prop) :
    Memory Addr → List Id → List (Event Id) → Memory Addr → List Id → Prop where
  | silent (s q) : Decision addr spec s q [] s q
  | reserve (s : Memory Addr) (q : List Id) (i : Id) (idle : s.top = .idle) :
      Decision addr spec s q [.acquire i true, .admit i] { s with top := .occupied } [i]
  | publish (s : Memory Addr) (q : List Id) (i : Id) (observed : Head Addr) (ordinary : ¬ spec i) (fresh : i ∉ q)
      (free : addr i ∉ q.tail.map addr) (busy : observed ≠ .idle) (cas : observed = s.top) :
      Decision addr spec s q [.acquire i true] (push s (addr i) observed) (q.take 1 ++ i :: q.tail)
  | fail (s : Memory Addr) (q : List Id) (i : Id) (attempt : spec i) (fresh : i ∉ q) (busy : s.top ≠ .idle) :
      Decision addr spec s q [.acquire i false] s q
  | release (s t : Memory Addr) (h : Id) (ws us : List Id) (load : Represents addr s (h :: ws))
      (race : Interference addr s ws t us) (cas : s.top = t.top) :
      Decision addr spec t (h :: us) (releaseEvents h us) (pop t (desired s)) us

variable {q r : List Id} {es : List (Event Id)}

omit [DecidableEq Addr] in
private theorem occupied (rep : Represents addr s (h :: ws)) : s.top ≠ .idle := by
  obtain ⟨eq, _⟩ := rep
  cases ws <;> simp [eq, first]

/-- Every atomic decision preserves the physical chain and implements a
reservation commit or leaves both reservations and paper events unchanged. -/
theorem simulate (rep : Represents addr s q) (act : Decision addr spec s q es t r) :
    Represents addr t r ∧ ((es = [] ∧ r = q) ∨ Commit spec q es r) := by
  cases act with
  | silent => exact ⟨rep, .inl ⟨rfl, rfl⟩⟩
  | reserve s q i idle =>
    cases q with
    | nil => exact ⟨⟨rfl, trivial⟩, .inr (.reserve i)⟩
    | cons => exact (occupied rep idle).elim
  | publish s q i observed ordinary fresh free busy cas =>
    cases q with
    | nil => exact (busy (cas.trans rep)).elim
    | cons h ws =>
      exact ⟨recycledPush rep free cas, .inr (.push h ws i ordinary fresh)⟩
  | fail s q i attempt fresh busy =>
    cases q with
    | nil => exact (busy rep).elim
    | cons h ws => exact ⟨rep, .inr (.busy h ws i attempt fresh)⟩
  | release old now h ws us load race cas =>
    rw [stablePop load race cas]
    cases r with
    | nil =>
      obtain ⟨eq, _⟩ := rep
      exact ⟨by simp [Represents, pop, desired, eq, first], .inr (.clear h)⟩
    | cons i rest => exact ⟨(detach rep).1, .inr (.handoff h i rest)⟩

/-- Executions start with the idle marker. Clients use each acquisition
identifier once, even when reusing the same storage. -/
inductive Execution (addr : Id → Addr) (spec : Id → Prop) :
    Memory Addr → List Id → List (Event Id) → Prop where
  | idle (link) : Execution addr spec ⟨.idle, link⟩ [] []
  | next {s q es batch t r} (prior : Execution addr spec s q es)
      (act : Decision addr spec s q batch t r)
      (fresh : ∀ i ok, Event.acquire i ok ∈ batch → ∀ prev, Event.acquire i prev ∉ es) :
      Execution addr spec t r (es ++ batch)

/-- Any finite interleaving of atomic decisions represents a queue prefix
with the same successful requests, failed tries and handoffs. -/
theorem queuePrefix (run : Execution addr spec s q es) : Represents addr s q ∧ Prefix spec es q := by
  induction run with
  | idle => exact ⟨rfl, .empty⟩
  | next _ act fresh ih =>
    obtain ⟨rep, path⟩ := ih
    obtain ⟨next, same | commit⟩ := simulate rep act
    · obtain ⟨rfl, rfl⟩ := same
      exact ⟨next, by simpa using path⟩
    · exact ⟨next, .next path commit fresh⟩

/-- The single-pointer algorithm refines the serial gate reservation rules
for every finite execution in the address model. -/
theorem refines (run : Execution addr spec s q es) :
    Steps spec GateTransitions.initial es (project q) :=
  TaskQueue.refines (queuePrefix run).2

/-- The actual idle marker is present exactly when no successful request
remains unreleased. In particular a null head during handoff is busy. -/
theorem markerIff (run : Execution addr spec s q es) :
    s.top = .idle ↔
      ∀ j, Event.acquire j true ∈ es → ∃ p, Event.release j p ∈ es := by
  obtain ⟨rep, path⟩ := queuePrefix run
  have membership := outstanding path
  cases q with
  | nil =>
    refine ⟨fun _ j hj => ?_, fun _ => rep⟩
    apply Classical.byContradiction
    intro no
    exact List.not_mem_nil ((membership j).mpr ⟨hj, no⟩)
  | cons h ws =>
    obtain ⟨success, unreleased⟩ := (membership h).mp (by simp)
    exact ⟨fun idle => (occupied rep idle).elim, fun all => (unreleased (all h success)).elim⟩

/-- A speculative decision succeeds exactly when every earlier successful
acquisition has released, regardless of which callbacks have begun. -/
theorem tryDecision (run : Execution addr spec s q es) (attempt : spec i)
    {batch : List (Event Id)} {ok : Bool} (act : Decision addr spec s q batch t r)
    (acquire : Event.acquire i ok ∈ batch) :
    ok = true ↔ ∀ j, Event.acquire j true ∈ es → ∃ p, Event.release j p ∈ es := by
  rw [← markerIff run]
  cases act with
  | silent => simp at acquire
  | reserve _ _ _ idle => simp at acquire; simp [acquire, idle]
  | publish _ _ _ _ ordinary _ _ _ _ => simp at acquire; grind
  | fail _ _ _ _ _ busy => simp at acquire; simp [acquire, busy]
  | release => cases r <;> simp [releaseEvents] at acquire

end Gates.AtomicTaskQueue
