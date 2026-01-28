\* Example 2.24, Principles of Model Checking, directly in TLA

---- MODULE critical ----

EXTENDS Naturals, TLC

CONSTANT Processes

VARIABLES state, y

vars == <<state,y>>

Init == /\ state = [ p \in Processes |-> "noncrit"]
        /\ y = 1

Request(p) == 
    /\ state[p] = "noncrit"
    /\ state' = [state EXCEPT ![p] = "waiting"]
    /\ y' = y

Enter(p) == 
    /\ state[p] = "waiting"
    /\ state' = [state EXCEPT ![p] = "critical"]
    /\ y > 0
    /\ y' = y - 1

Release(p) == 
    /\ state[p] = "critical"
    /\ state' = [state EXCEPT ![p] ="noncrit"]
    /\ y' = y + 1

Mutex(p) == Request(p) \/ Enter(p) \/ Release(p)

Next == \E p \in Processes : Mutex(p)

Spec == Init /\ [][Next]_vars


\* Some invariants:

MutualExclusion == \A p, q \in Processes : p=q \/ state[p] /= "critical" \/ state[q] /= "critical"

Semaphore == 0 <= y /\ y <= 1

====