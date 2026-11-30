import Erdos725Proof

/-!
# Verification of the main theorem

Run `lake env lean Verify.lean` after `lake --wfail build`. The output must be the type
`Erdos725Target.Statement` and the axioms `propext`, `Classical.choice`, `Quot.sound` only.
-/

#check (Erdos725Proof.erdos725_statement : Erdos725Target.Statement)
#print Erdos725Target.Statement
#print Erdos725Target.answer
#print Erdos725Target.closedForm
#print axioms Erdos725Proof.erdos725_statement
