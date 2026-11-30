import Erdos725Proof.AssemblyMain
import Erdos725Proof.RegSparseInput
import Erdos725Proof.SharpMain

/-!
# Erdős Problem 725 from the two inputs that remain unproved

`Flatness` (Section 5) and `RegCountSparse` are theorems, so the target `Statement` follows from
the dense regular-graph count `RegCountDense` (input `in:lw`) and Theorem `thm:C` alone.
Neither of these two is proved in this project yet, so `Statement` is **not** proved.
-/

namespace Erdos725Proof

/-- The target statement from the two inputs that are still open in this project. -/
theorem statement_of_remaining (hD : RegCountDense) (hC : TheoremC) :
    Erdos725Target.Statement :=
  statement_of_inputs sharp_flatness hD regCountSparse hC

end Erdos725Proof
