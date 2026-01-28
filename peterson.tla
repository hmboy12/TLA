\* Example 2.25, Principles of Model Checking

---- MODULE peterson ----

EXTENDS Naturals, Sequences, TLC

Processes == {1,2}
Other(p) == 3-p \* a trick: 1->2, 2->1

(*--algorithm MutexSemaphore {

    variables x=1, b = [ p\in Processes |-> FALSE ]

    fair process (mutex \in Processes) {
        noncrit:    while (TRUE) {
                        b[self] := TRUE;
                        x := Other(self);                
        waiting:        await x=self \/ ~b[Other(self)];
        critical:       b[self] := FALSE;                    }
    }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "826480cd" /\ chksum(tla) = "d865feda")
VARIABLES pc, x, b

vars == << pc, x, b >>

ProcSet == (Processes)

Init == (* Global variables *)
        /\ x = 1
        /\ b = [ p\in Processes |-> FALSE ]
        /\ pc = [self \in ProcSet |-> "noncrit"]

noncrit(self) == /\ pc[self] = "noncrit"
                 /\ b' = [b EXCEPT ![self] = TRUE]
                 /\ x' = Other(self)
                 /\ pc' = [pc EXCEPT ![self] = "waiting"]

waiting(self) == /\ pc[self] = "waiting"
                 /\ x=self \/ ~b[Other(self)]
                 /\ pc' = [pc EXCEPT ![self] = "critical"]
                 /\ UNCHANGED << x, b >>

critical(self) == /\ pc[self] = "critical"
                  /\ b' = [b EXCEPT ![self] = FALSE]
                  /\ pc' = [pc EXCEPT ![self] = "noncrit"]
                  /\ x' = x

mutex(self) == noncrit(self) \/ waiting(self) \/ critical(self)

Next == (\E self \in Processes: mutex(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Processes : WF_vars(mutex(self))

\* END TRANSLATION 

\* Some invariants:

MutualExclusion == \A i, j \in Processes : i=j \/ pc[i] /= "critical" \/ pc[j] /= "critical"

Progress == \A i \in Processes : pc[i] = "waiting" ~> pc[i] = "critical"

====
