---- MODULE atomic ----
EXTENDS Naturals, TLC, Sequences

CONSTANT Processes

(*--algorithm Atomic {
    variable x = 0

    fair process (p \in Processes)
    {
        l1: x := x + 1
    }
} *)

\* BEGIN TRANSLATION
VARIABLES pc, x

vars == << pc, x >>

ProcSet == (Processes)

Init == (* Global variables *)
        /\ x = 0
        /\ pc = [self \in ProcSet |-> "l1"]

l1(self) == /\ pc[self] = "l1"
            /\ x' = x + 1
            /\ pc' = [pc EXCEPT ![self] = "Done"]

p(self) == l1(self)

(* Allow infinite stuttering to prevent deadlock on termination. *)
Terminating == /\ \A self \in ProcSet: pc[self] = "Done"
               /\ UNCHANGED vars

Next == (\E self \in Processes: p(self))
           \/ Terminating

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Processes : WF_vars(p(self))

Termination == <>(\A self \in ProcSet: pc[self] = "Done")

\* END TRANSLATION
Final_x == (\A self \in ProcSet: pc[self] = "Done") => x = 2
====
