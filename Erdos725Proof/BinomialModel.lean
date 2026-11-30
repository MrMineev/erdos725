import Erdos725Proof.DegSeq

/-!
# The binomial model for degree sequences

Liebenau–Wormald (arXiv:2006.15797, cited as LW) compare the degree sequence of a uniformly random
bipartite graph with `m` edges with the model $\mathcal B_m$: independent binomial degrees on both
sides, each side conditioned on having sum `m`. The weight of `(s, t)` in $\mathcal B_m$ is
`binW s t / C(n², m)²`, where `binW s t = ∏_a C(n, s_a) · ∏_v C(n, t_v)`.

* `card_colDeg_eq`: the number of graphs with column degrees `s` is `∏_a C(n, s_a)`.
* `sum_prod_choose`: Vandermonde's identity, `∑_{∑ s = m} ∏_a C(n, s_a) = C(n², m)`.
* `sum_binW`: the weights `binW` add up to `C(n², m)²`.
* `card_filter_inter_card`, `card_colDeg_apply_eq`: the degree of one column of a uniformly random
  graph with `m` cells is hypergeometric: `C(n, k) C(n² - n, m - k)` graphs have `colDeg G a = k`.
* `binW_ratio`: LW (2.1), the ratio of the weights of `(s + e_a, t)` and `(s + e_b, t)`.

This is milestone M3 of `docs/regular-count-plan.md`.
-/

open Finset

namespace Erdos725Proof

variable {n : ℕ}

/-- The number of graphs with column degrees `s` is $\prod_a\binom n{s_a}$: choose the
neighbourhood of every column. -/
theorem card_colDeg_eq (s : Fin n → ℕ) :
    (univ.filter fun G : Graph n ↦ colDeg G = s).card = ∏ a, n.choose (s a) := by
  classical
  have h : (Fintype.piFinset fun a ↦ powersetCard (s a) (univ : Finset (Fin n))).card
      = ∏ a, n.choose (s a) := by
    rw [Fintype.card_piFinset]
    simp
  rw [← h]
  refine card_nbij' (fun G a ↦ univ.filter fun v ↦ (a, v) ∈ G)
    (fun f ↦ univ.filter fun p ↦ p.2 ∈ f p.1) ?_ ?_ ?_ ?_
  · intro G hG
    have hG' : colDeg G = s := by simpa using hG
    refine mem_coe.mpr (Fintype.mem_piFinset.mpr fun a ↦ mem_powersetCard.mpr ⟨subset_univ _, ?_⟩)
    rw [← colDeg_eq_card_filter, hG']
  · intro f hf
    have hf' := fun a ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp (mem_coe.mp hf) a)).2
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    funext a
    rw [colDeg_eq_card_filter, ← hf' a]
    congr 1
    ext v
    simp
  · intro G _
    ext ⟨a, v⟩
    simp
  · intro f _
    funext a
    ext v
    simp

/-- **Vandermonde's identity** for `n` factors: if the finite set `D` contains the column degree
sequences of all graphs with `m` cells and only sequences of sum `m`, then
$\sum_{\mathbf s\in D}\prod_a\binom n{s_a}=\binom{n^2}m$. -/
theorem sum_prod_choose (m : ℕ) (D : Finset (Fin n → ℕ))
    (hD : ∀ G : Graph n, G.card = m → colDeg G ∈ D) (hm : ∀ s ∈ D, ∑ a, s a = m) :
    ∑ s ∈ D, ∏ a, n.choose (s a) = (n * n).choose m := by
  classical
  have h1 : (powersetCard m (univ : Graph n)).card = (n * n).choose m := by
    rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← h1, card_eq_sum_card_fiberwise (f := fun G : Graph n ↦ colDeg G) (t := D)
    (fun G hG ↦ hD G (mem_powersetCard.mp hG).2)]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← card_colDeg_eq]
  congr 1
  ext G
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_univ]
  exact ⟨fun h ↦ ⟨by rw [← sum_colDeg, h, hm s hs], h⟩, fun h ↦ h.2⟩

/-- The weight $\prod_a\binom n{s_a}\prod_v\binom n{t_v}$ of the degree sequence `(s, t)` in the
binomial model $\mathcal B_m$ of LW (unnormalised). -/
def binW (s t : Fin n → ℕ) : ℕ := (∏ a, n.choose (s a)) * ∏ v, n.choose (t v)

theorem binW_swap (s t : Fin n → ℕ) : binW s t = binW t s := mul_comm _ _

/-- The weight of the regular sequence is $\binom nd^{2n}$, the numerator of the main term
`regMain n d` of the regular count. -/
theorem binW_const (d : ℕ) : binW (fun _ : Fin n ↦ d) (fun _ ↦ d) = n.choose d ^ (2 * n) := by
  simp [binW, two_mul, pow_add]

/-- The weights of the binomial model add up to $\binom{n^2}m^2$. -/
theorem sum_binW (m : ℕ) (D : Finset (Fin n → ℕ))
    (hD : ∀ G : Graph n, G.card = m → colDeg G ∈ D) (hm : ∀ s ∈ D, ∑ a, s a = m) :
    ∑ p ∈ D ×ˢ D, binW p.1 p.2 = (n * n).choose m ^ 2 := by
  simp only [binW]
  rw [sum_product]
  dsimp only
  rw [← sum_mul_sum, sum_prod_choose m D hD hm, sq]

/-- **LW (2.1).** For `a ≠ b`,
$$\frac{\Pr_{\mathcal B_m}(\mathbf s+\mathbf e_b,\mathbf t)}
{\Pr_{\mathcal B_m}(\mathbf s+\mathbf e_a,\mathbf t)}
=\frac{(s_a+1)(n-s_b)}{(s_b+1)(n-s_a)},$$
stated without division. -/
theorem binW_ratio (s t : Fin n → ℕ) {a b : Fin n} (hab : a ≠ b) :
    binW (s + Pi.single b 1) t * ((s b + 1) * (n - s a))
      = binW (s + Pi.single a 1) t * ((s a + 1) * (n - s b)) := by
  classical
  have key : ∀ c : Fin n, (∏ x, n.choose ((s + Pi.single c 1 : Fin n → ℕ) x)) * (s c + 1)
      = (∏ x ∈ univ.erase c, n.choose (s x)) * (n.choose (s c) * (n - s c)) := by
    intro c
    rw [← mul_prod_erase univ _ (mem_univ c)]
    have h1 : ∏ x ∈ univ.erase c, n.choose ((s + Pi.single c 1 : Fin n → ℕ) x)
        = ∏ x ∈ univ.erase c, n.choose (s x) :=
      prod_congr rfl fun x hx ↦ by
        simp [Pi.single_eq_of_ne (ne_of_mem_erase hx)]
    rw [h1, Pi.add_apply, Pi.single_eq_same, mul_comm (n.choose (s c + 1)), mul_assoc,
      Nat.choose_succ_right_eq]
  have full : ∀ c : Fin n, ∏ x, n.choose (s x)
      = n.choose (s c) * ∏ x ∈ univ.erase c, n.choose (s x) :=
    fun c ↦ (mul_prod_erase univ _ (mem_univ c)).symm
  have hA := key a
  have hB := key b
  have e1 : ∀ c d : Fin n, c ≠ d → (∏ x ∈ univ.erase c, n.choose (s x))
      = n.choose (s d) * ∏ x ∈ (univ.erase c).erase d, n.choose (s x) :=
    fun c d hcd ↦ (mul_prod_erase _ _ (mem_erase.mpr ⟨hcd.symm, mem_univ d⟩)).symm
  have hcomm : (univ.erase a).erase b = ((univ.erase b).erase a : Finset (Fin n)) :=
    erase_right_comm
  simp only [binW]
  calc (∏ x, n.choose ((s + Pi.single b 1 : Fin n → ℕ) x)) * (∏ v, n.choose (t v))
        * ((s b + 1) * (n - s a))
      = ((∏ x, n.choose ((s + Pi.single b 1 : Fin n → ℕ) x)) * (s b + 1)) * (n - s a)
          * ∏ v, n.choose (t v) := by ring
    _ = ((∏ x, n.choose ((s + Pi.single a 1 : Fin n → ℕ) x)) * (s a + 1)) * (n - s b)
          * ∏ v, n.choose (t v) := by
        rw [hA, hB, e1 a b hab, e1 b a hab.symm, hcomm]
        ring
    _ = _ := by ring

/-- The number of `m`-subsets of a finite type meeting a set `S` in exactly `k` elements is
$\binom{|S|}k\binom{|S^c|}{m-k}$ (for `k ≤ m`). -/
theorem card_filter_inter_card {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) {k m : ℕ}
    (hk : k ≤ m) :
    ((powersetCard m (univ : Finset α)).filter fun G ↦ (G ∩ S).card = k).card
      = S.card.choose k * Sᶜ.card.choose (m - k) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_nbij' (fun G ↦ (G ∩ S, G ∩ Sᶜ)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro G hG
    obtain ⟨hG1, hG2⟩ := mem_filter.mp (mem_coe.mp hG)
    have hm := (mem_powersetCard.mp hG1).2
    have hsplit : (G ∩ S).card + (G ∩ Sᶜ).card = G.card := by
      rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_compl, inter_univ]
      exact (disjoint_compl_right (a := S)).mono inter_subset_right inter_subset_right
    refine mem_coe.mpr (mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hG2⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, ?_⟩⟩)
    change (G ∩ Sᶜ).card = m - k
    omega
  · rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := mem_product.mp (mem_coe.mp hp)
    obtain ⟨hAS, hAk⟩ := mem_powersetCard.mp hA
    obtain ⟨hBS, hBk⟩ := mem_powersetCard.mp hB
    have hd : Disjoint A B := (disjoint_compl_right (a := S)).mono hAS hBS
    have hBS' : B ∩ S = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact (disjoint_compl_left (a := S)).mono_left hBS
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩)
    · rw [card_union_of_disjoint hd, hAk, hBk]
      omega
    · change ((A ∪ B) ∩ S).card = k
      rw [union_inter_distrib_right, hBS', union_empty, inter_eq_left.mpr hAS, hAk]
  · intro G _
    change G ∩ S ∪ G ∩ Sᶜ = G
    rw [← inter_union_distrib_left, union_compl, inter_univ]
  · rintro ⟨A, B⟩ hp
    obtain ⟨hA, hB⟩ := mem_product.mp (mem_coe.mp hp)
    have hAS := (mem_powersetCard.mp hA).1
    have hBS := (mem_powersetCard.mp hB).1
    have h1 : B ∩ S = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact (disjoint_compl_left (a := S)).mono_left hBS
    have h2 : A ∩ Sᶜ = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact (disjoint_compl_right (a := S)).mono_left hAS
    change ((A ∪ B) ∩ S, (A ∪ B) ∩ Sᶜ) = (A, B)
    rw [union_inter_distrib_right, union_inter_distrib_right, h1, h2, union_empty, empty_union,
      inter_eq_left.mpr hAS, inter_eq_left.mpr hBS]

/-- **The degree of a column is hypergeometric.** Among the graphs with `m` cells, exactly
$\binom nk\binom{n^2-n}{m-k}$ have degree `k` at the column `a` (for `k ≤ m`). The same holds in
the binomial model by `sum_prod_choose`; this is the common marginal used in LW Lemma 2.11. -/
theorem card_colDeg_apply_eq (a : Fin n) {k m : ℕ} (hk : k ≤ m) :
    ((powersetCard m (univ : Graph n)).filter fun G ↦ colDeg G a = k).card
      = n.choose k * (n * n - n).choose (m - k) := by
  classical
  have hS : (univ.filter fun p : Fin n × Fin n ↦ p.1 = a).card = n := by
    rw [show (univ.filter fun p : Fin n × Fin n ↦ p.1 = a) = colCells univ a from rfl,
      ← colDeg, colDeg_eq_card_filter]
    simp
  have hSc : (univ.filter fun p : Fin n × Fin n ↦ p.1 = a)ᶜ.card = n * n - n := by
    rw [card_compl, hS, Fintype.card_prod, Fintype.card_fin]
  have key := card_filter_inter_card (univ.filter fun p : Fin n × Fin n ↦ p.1 = a) hk
  rw [hS, hSc] at key
  rw [← key]
  congr 1
  refine filter_congr fun G _ ↦ ?_
  have : G.filter (fun p ↦ p.1 = a) = G ∩ univ.filter fun p : Fin n × Fin n ↦ p.1 = a := by
    ext p
    simp
  rw [colDeg, colCells, this]

end Erdos725Proof
