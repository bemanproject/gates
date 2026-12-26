---------------------------- MODULE QueueDrain ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals, DrainFrames

\* Each thread owns a distinct set of live nodes. An enter callback can
\* synchronously release its job, producing a new list and an exit node.
\* The queue decisions are inputs here, independent of list traversal.
CONSTANTS Scenario, Fault, Threads
Root == Frame(1, IF Scenario = "batch" THEN <<1,3>> ELSE <<1>>, <<4>>)
Nodes == IF Scenario = "chain" THEN {1,2,3,4,5,6}
         ELSE IF Scenario = "batch" THEN {1,2,3,4,5}
         ELSE IF Scenario = "inline" THEN {1,2,4,5,6} ELSE {1,2,4,5}

\* Each frame saves the previous drain. The head is active during enter
\* dispatch. Exit-only frames just deliver callbacks and pop without reentry.
VARIABLES frames, live, trace, blocked, stale
vars == <<frames, live, trace, blocked, stale>>
Init ==
    /\ frames = [t \in Threads |-> <<Root>>]
    /\ live = [t \in Threads |-> Nodes]
    /\ trace = [t \in Threads |-> <<>>] /\ blocked = {} /\ stale = {}

\* The first enter releases into another handoff. In the inline case
\* there is no successor, so exit 5 runs immediately. Its receiver starts
\* a fresh handoff on the same gate with the previous drain masked.
AfterEnter(s,i) ==
    CASE i = 1 /\ Scenario = "inline" -> Handoff(<<>>,1,2,6) \o s
      [] i = 1 -> Handoff(s, IF Scenario = "nested" THEN 2 ELSE 1, 2, 5)
      [] i = 2 /\ Scenario = "chain" -> Handoff(s,1,3,6)
      [] OTHER -> s

\* Unlink before invoking. Each invoked callback destroys its own node.
\* A callback that sync_waits for its deferred successor cannot return
\* to the loop. Suspension instead returns control to the drain.
Dispatch(t) ==
    /\ frames[t] # <<>> /\ t \notin blocked
    /\ LET s == frames[t]
           f == Head(s)
           enter == f.todo # <<>> /\ ~(Fault = "premature" /\ f.exits # <<>>)
           i == IF enter THEN Head(f.todo) ELSE Head(f.exits)
           rest == IF enter THEN [s EXCEPT ![1] = TakeEnter(@)]
                   ELSE [s EXCEPT ![1] = TakeExit(@)]
           next == IF enter THEN AfterEnter(rest,i) ELSE rest
           inline == i = 1 /\ Scenario = "inline"
           events == IF inline THEN <<i,5>> ELSE <<i>>
           used == IF inline THEN {i,5} ELSE {i}
           after == live[t] \ used
           readsAfter == IF Fault = "lateRead" THEN {i} ELSE {}
           wait == i = 1 /\ Scenario = "chain" /\ Fault = "wait"
       IN /\ frames' = [frames EXCEPT ![t] = next]
          /\ trace' = [trace EXCEPT ![t] = @ \o events]
          /\ live' = [live EXCEPT ![t] = after]
          /\ stale' = IF used \subseteq live[t] /\ readsAfter \subseteq after
                      THEN stale ELSE stale \cup {t}
          /\ blocked' = IF wait THEN blocked \cup {t} ELSE blocked

\* Retire an exhausted frame. A lost dispatch path strands deferred work.
Run(t) ==
    /\ frames[t] # <<>>
    /\ t \notin blocked
    /\ ~(Fault = "stall" /\ trace[t] = <<1>>)
    /\ IF Empty(Head(frames[t]))
       THEN /\ frames' = [frames EXCEPT ![t] = Tail(@)]
            /\ UNCHANGED <<live, trace, blocked, stale>>
       ELSE Dispatch(t)
Next == \E t \in Threads : Run(t)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* Compare every prefix with the callback order of recursive execution.
Expected ==
    CASE Scenario = "chain" -> <<1,2,3,6,5,4>>
      [] Scenario = "batch" -> <<1,2,5,3,4>>
      [] Scenario = "inline" -> <<1,5,2,6,4>>
      [] OTHER -> <<1,2,5,4>>
Order == \A t \in Threads : trace[t] = SubSeq(Expected,1,Len(trace[t]))
Unique == \A t \in Threads : \A i,j \in DOMAIN trace[t] :
              trace[t][i] = trace[t][j] => i = j
Lifetime == stale = {}
Delivered == <>(\A t \in Threads : live[t] = {} /\ frames[t] = <<>>)

\* Only t can reach its own deferred callback 2. A stalled dispatcher
\* without a blocked thread does not satisfy this self-dependency.
CppDeadlock == \E t \in blocked : 2 \in live[t] /\ Head(frames[t]).todo = <<2>>
ThreadSafety == ~CppDeadlock
=============================================================================
