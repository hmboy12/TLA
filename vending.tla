---- MODULE vending ----

EXTENDS Naturals, TLC

CONSTANT MAX

VARIABLES nsoda, nbeer, state

Init == /\ state = "start"
        /\ nsoda = MAX
        /\ nbeer = MAX

Refill == /\ state = "start"
          /\ state' = "start"
          /\ nsoda' = MAX
          /\ nbeer' = MAX

Coin == /\ state = "start"
        /\ state' = "select"
        /\ UNCHANGED <<nbeer, nsoda>>

returnCoin == /\ state = "select"
              /\ state' = "start" 
              /\ UNCHANGED <<nbeer, nsoda>>       

Soda == /\ state = "select"
        /\ state' = "start"
        /\ nsoda > 0
        /\ nsoda' = nsoda - 1
        /\ UNCHANGED nbeer

Beer == /\ state = "select"
         /\ state' = "start"
         /\ nbeer > 0
         /\ nbeer' = nbeer - 1
         /\ UNCHANGED nsoda        

Next == Refill \/ Coin \/ Soda \/ Beer \/ returnCoin

vars == <<nsoda, nbeer, state>>

Spec == Init /\ [][Next]_vars

Nonempty == ~ (nsoda = 0 /\ nbeer = 0)

====




