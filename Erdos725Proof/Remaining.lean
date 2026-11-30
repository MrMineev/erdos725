import Erdos725Proof.AssemblyMain
import Erdos725Proof.RegSparseInput
import Erdos725Proof.SharpMain
import Erdos725Proof.ThmCMain
import Erdos725Proof.SpectralInv

/-!
# Erdős Problem 725 from the inputs that remain unproved

`Flatness` (Section 5) and `RegCountSparse` are theorems, so the target `Statement` follows from
the dense regular-graph count `RegCountDense` (input `in:lw`) and Theorem `thm:C` alone.
Neither of these two is proved in this project yet, so `Statement` is **not** proved.

Section 9 reduces `TheoremC` further to the two Section 8 statements `ThmC.ThmCApriori`
(`lem:apriori`) and `ThmC.ThmCFour` (`cor:four`).  The first is `Spectral.thmCApriori`; the
second is not proved yet.
-/

namespace Erdos725Proof

/-- The target statement from the two inputs that are still open in this project. -/
theorem statement_of_remaining (hD : RegCountDense) (hC : TheoremC) :
    Erdos725Target.Statement :=
  statement_of_inputs sharp_flatness hD regCountSparse hC

/-- The target statement from the dense regular-graph count and the two Section 8 statements
that Section 9 uses. All three are still open in this project. -/
theorem statement_of_section8 (hD : RegCountDense) (hA : ThmC.ThmCApriori)
    (hF : ThmC.ThmCFour) : Erdos725Target.Statement :=
  statement_of_remaining hD (ThmC.theoremC_of hA hF)

/-- The target statement from the dense regular-graph count and `cor:four`, the two inputs still
open in this project after `Spectral.thmCApriori` (`lem:apriori`). -/
theorem statement_of_dense_of_thmCFour (hD : RegCountDense) (hF : ThmC.ThmCFour) :
    Erdos725Target.Statement :=
  statement_of_section8 hD Spectral.thmCApriori hF

end Erdos725Proof
