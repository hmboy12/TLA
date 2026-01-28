---- MODULE nonatomic ----
EXTENDS Naturals, TLC

CONSTANT Processes

(*--algorithm NonAtomic {

    variable x = 0

    fair process (p \in Processes)
        variable local
    {
        l1:   local := x;      
        l2:   local := local + 1; 
        l3:   x := local       
    }
} *)

\* BEGIN TRANSLATION
CONSTANT defaultInitValue
VARIABLES pc, x, local

vars == << pc, x, local >>

ProcSet == (Processes)

Init == (* Global variables *)
        /\ x = 0
        (* Process p *)
        /\ local = [self \in Processes |-> defaultInitValue]
        /\ pc = [self \in ProcSet |-> "l1"]

l1(self) == /\ pc[self] = "l1"
            /\ local' = [local EXCEPT ![self] = x]
            /\ pc' = [pc EXCEPT ![self] = "l2"]
            /\ x' = x

l2(self) == /\ pc[self] = "l2"
            /\ local' = [local EXCEPT ![self] = local[self] + 1]
            /\ pc' = [pc EXCEPT ![self] = "l3"]
            /\ x' = x

l3(self) == /\ pc[self] = "l3"
            /\ x' = local[self]
            /\ pc' = [pc EXCEPT ![self] = "Done"]
            /\ local' = local

p(self) == l1(self) \/ l2(self) \/ l3(self)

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
