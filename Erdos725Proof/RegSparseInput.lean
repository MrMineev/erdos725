import Erdos725Proof.AssemblyInputs
import Erdos725Proof.RegAsymp

/-!
# The input `RegCountSparse` is a theorem

`AssemblyInputs.lean` states the sparse Liebenau–Wormald asymptotics (paper input
`in:lwsparse`) as the hypothesis `RegCountSparse`.  This file discharges it from
`Pairing.regGraphs_card_sparse` (`RegAsymp.lean`), which is the same statement for the
identically defined `Pairing.regForm`.
-/

namespace Erdos725Proof

theorem Pairing.regForm_eq (n d : ℕ) : Pairing.regForm n d = regForm n d := rfl

/-- **Paper input `in:lwsparse`** (Liebenau–Wormald Theorem 1.3, regular case, used in
Lemma `lem:Nj`): for `0 < ε < 1/2` and `j(n) ≥ 1` with `j⁴ = o(n^{1-ε})`, the number of
`j`-regular bipartite graphs on `n + n` vertices is
`C(n,j)^{2n} C(n²,nj)⁻¹ e^{-1/2} (1 + O(j⁴ n^{ε-1} + n^{ε-1/2}))`. -/
theorem regCountSparse : RegCountSparse := by
  intro ε hε hε' j hj ht
  obtain ⟨C, hC⟩ := Pairing.regGraphs_card_sparse ε hε hε' j hj ht
  exact ⟨C, hC.mono fun n hn ↦ hn⟩

end Erdos725Proof
