---------------------------- MODULE SynchronizedValue ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Naturals

\* One apply per caller. Zero denotes a clear flag. Only the holder
\* executes the bounded queue update. Notify and callbacks follow clear.
CONSTANT Threads
VARIABLES owner, pc
vars == <<owner, pc>>
At(p) == {i \in Threads : pc[i] = p}
Init == owner = 0 /\ pc = [i \in Threads |-> "test"]

\* A failed test_and_set need not sleep if the flag changes before wait.
Test(i) ==
    /\ pc[i] = "test"
    /\ IF owner = 0
       THEN /\ owner' = i /\ pc' = [pc EXCEPT ![i] = "apply"]
       ELSE /\ UNCHANGED owner /\ pc' = [pc EXCEPT ![i] = "check"]

\* wait(true) checks again on wakeup, including after a racing acquisition.
Wait(i) ==
    /\ pc[i] = "check" /\ UNCHANGED owner
    /\ pc' = [pc EXCEPT ![i] = IF owner = 0 THEN "test" ELSE "sleep"]

Clear(i) ==
    /\ pc[i] = "apply" /\ owner' = 0
    /\ pc' = [pc EXCEPT ![i] = "notify"]

\* Select one sleeper if present. A newly arrived caller can have
\* taken the flag between the clear and this notification.
Notify(i) ==
    /\ pc[i] = "notify" /\ UNCHANGED owner
    /\ IF At("sleep") = {}
       THEN pc' = [pc EXCEPT ![i] = "callback"]
       ELSE \E j \in At("sleep") :
            pc' = [pc EXCEPT ![i] = "callback", ![j] = "check"]

Callback(i) ==
    /\ pc[i] = "callback" /\ UNCHANGED owner
    /\ pc' = [pc EXCEPT ![i] = "done"]

Next == \E i \in Threads : Test(i) \/ Wait(i) \/ Clear(i) \/ Notify(i) \/ Callback(i)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

\* A contender that just woke can still acquire, clear and notify.
\* Only sleepers need a notification. Every other unfinished lock path
\* can reach notify without depending on a sleeper when the flag is free.
Routes == At("apply") \cup At("notify") \cup At("test") \cup At("check")
CppDeadlock == At("sleep") # {} /\ Routes = {}
ThreadSafety == ~CppDeadlock
OwnerCanRelease == owner # 0 => ENABLED Clear(owner)
Outside == owner \notin At("callback") /\ At("apply") = ({owner} \ {0})
Complete == <>(At("done") = Threads)
NoContention == At("sleep") = {}
=============================================================================
