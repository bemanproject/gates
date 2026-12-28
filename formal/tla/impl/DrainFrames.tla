---------------------------- MODULE DrainFrames ----------------------------
\* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
EXTENDS Sequences

\* One active queue_drain, with an ordered admission list and a stack
\* of pending exits. Save the next link before invoking a callback.
Frame(q, ready, done) == [gate |-> q, todo |-> ready, exits |-> done]
TakeEnter(f) == [f EXCEPT !.todo = Tail(@)]
TakeExit(f) == [f EXCEPT !.exits = Tail(@)]
Empty(f) == f.todo = <<>> /\ f.exits = <<>>

\* Only the top active drain can accept another handoff.
Defer(f,q) == f.gate = q /\ f.todo = <<>>
Handoff(s,q,node,done) ==
    IF s # <<>> /\ Defer(Head(s),q)
    THEN [s EXCEPT ![1].todo = <<node>>, ![1].exits = <<done>> \o @]
    ELSE <<Frame(q, <<node>>, <<done>>)>> \o s
=============================================================================
