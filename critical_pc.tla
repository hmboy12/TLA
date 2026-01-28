\* Example 2.24, Principles of Model Checking, now in PlusCal

---- MODULE critical_pc ----

EXTENDS Naturals, Sequences, TLC

CONSTANT Processes

(* --algorithm MutexSemaphore {

    variable y=1

    fair process (p \in Processes) { 
        noncrit:    while (TRUE) {
                        skip;       \* do something outside the critical section
        waiting:        await y>0;
                        y := y-1;
        critical:       y := y+1;
                        skip;       \* do something inside the critical section
                    }
    }
} *)
\* BEGIN TRANSLATION (chksum(pcal) = "50cddce8" /\ chksum(tla) = "9f0a3bb8")
VARIABLES pc, y

vars == << pc, y >>

ProcSet == (Processes)

Init == (* Global variables *)
        /\ y = 1
        /\ pc = [self \in ProcSet |-> "noncrit"]

noncrit(self) == /\ pc[self] = "noncrit"
                 /\ TRUE
                 /\ pc' = [pc EXCEPT ![self] = "waiting"]
                 /\ y' = y

waiting(self) == /\ pc[self] = "waiting"
                 /\ y>0
                 /\ y' = y-1
                 /\ pc' = [pc EXCEPT ![self] = "critical"]

critical(self) == /\ pc[self] = "critical"
                  /\ y' = y+1
                  /\ TRUE
                  /\ pc' = [pc EXCEPT ![self] = "noncrit"]

p(self) == noncrit(self) \/ waiting(self) \/ critical(self)

Next == (\E self \in Processes: p(self))

Spec == /\ Init /\ [][Next]_vars
        /\ \A self \in Processes : WF_vars(p(self))

\* END TRANSLATION 


\* Some invariants:

MutualExclusion == \A i, j \in Processes : i=j \/ pc[i] /= "critical" \/ pc[j] /= "critical"

Semaphore == 0 <= y /\ y <= 1

Progress == \A i \in Processes : pc[i] = "waiting" ~> pc[i] = "critical"

====
