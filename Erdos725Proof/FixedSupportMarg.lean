import Erdos725Proof.FixedSupportCor
import Erdos725Proof.FixedSupportTransfer

/-!
# Uncovered vertices of a random `K`-matching, via `B⁺` (paper, Section 7, proof of `lem:M`)

The combinatorial part of the case `K > n/64` of Lemma `lem:M`. For injective tuples `cc` of
`a` columns and `ss` of `b` symbols, the event that no `cc i` and no `ss i` is covered by the
real part of a perfect matching `π` of `B⁺` is the disjoint union, over the injective
assignments `f`, `g` of dummy partners, of the events that `π` contains the `a + b` dummy edges
`edgeTuple cc ss f g`. Corollary `cor:W` (`entries_weight_bounds`) applied to each of these
events gives `uncovered_bounds_of_eps`:
`|#{K-matchings avoiding cc, ss} - (u)_a (u)_b n^{-(a+b)} m_K|
  ≤ 5 (a + b) (ε + 1/n) (u)_a (u)_b n^{-(a+b)} m_K`,
whenever `ε` bounds the quantities `nsEps` of Lemma `lem:NS` for the sequence `dummyRho`.
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {n u a b : ℕ}

/-- The `a + b` dummy edges: the column `cc i` is matched to the dummy symbol `f i`, and the
dummy column `g i` to the symbol `ss i`. -/
def edgeTuple (cc : Fin a → Fin n) (ss : Fin b → Fin n) (f : Fin a → Fin u) (g : Fin b → Fin u)
    (j : Fin (a + b)) : (Fin n ⊕ Fin u) × (Fin n ⊕ Fin u) :=
  Sum.elim (fun i ↦ (.inl (cc i), .inr (f i))) (fun i ↦ (.inr (g i), .inl (ss i)))
    (finSumFinEquiv.symm j)

theorem edgeTuple_fst_injective {cc : Fin a → Fin n} {ss : Fin b → Fin n} {f : Fin a → Fin u}
    {g : Fin b → Fin u} (hcc : Function.Injective cc) (hg : Function.Injective g) :
    Function.Injective fun j ↦ (edgeTuple cc ss f g j).1 := by
  have h : (fun j ↦ (edgeTuple cc ss f g j).1)
      = Sum.elim (fun i ↦ (.inl (cc i) : Fin n ⊕ Fin u)) (fun i ↦ .inr (g i))
        ∘ finSumFinEquiv.symm := by
    funext j
    simp only [edgeTuple, Function.comp]
    cases finSumFinEquiv.symm j <;> rfl
  rw [h]
  exact (Function.Injective.sumElim (Sum.inl_injective.comp hcc) (Sum.inr_injective.comp hg)
    (fun _ _ ↦ Sum.inl_ne_inr)).comp finSumFinEquiv.symm.injective

theorem edgeTuple_snd_injective {cc : Fin a → Fin n} {ss : Fin b → Fin n} {f : Fin a → Fin u}
    {g : Fin b → Fin u} (hss : Function.Injective ss) (hf : Function.Injective f) :
    Function.Injective fun j ↦ (edgeTuple cc ss f g j).2 := by
  have h : (fun j ↦ (edgeTuple cc ss f g j).2)
      = Sum.elim (fun i ↦ (.inr (f i) : Fin n ⊕ Fin u)) (fun i ↦ .inl (ss i))
        ∘ finSumFinEquiv.symm := by
    funext j
    simp only [edgeTuple, Function.comp]
    cases finSumFinEquiv.symm j <;> rfl
  rw [h]
  exact (Function.Injective.sumElim (Sum.inr_injective.comp hf) (Sum.inl_injective.comp hss)
    (fun _ _ ↦ Sum.inr_ne_inl)).comp finSumFinEquiv.symm.injective

theorem forall_edgeTuple {cc : Fin a → Fin n} {ss : Fin b → Fin n} {f : Fin a → Fin u}
    {g : Fin b → Fin u} {π : Equiv.Perm (Fin n ⊕ Fin u)} :
    (∀ j, π (edgeTuple cc ss f g j).1 = (edgeTuple cc ss f g j).2)
      ↔ (∀ i, π (.inl (cc i)) = .inr (f i)) ∧ ∀ i, π (.inr (g i)) = .inl (ss i) := by
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa [edgeTuple] using h (finSumFinEquiv (.inl i)),
      fun i ↦ by simpa [edgeTuple] using h (finSumFinEquiv (.inr i))⟩
  · rintro ⟨h1, h2⟩ j
    unfold edgeTuple
    rcases finSumFinEquiv.symm j with i | i
    · exact h1 i
    · exact h2 i

theorem dummyS_edgeTuple (G : Graph n) (d : ℕ) (cc : Fin a → Fin n) (ss : Fin b → Fin n)
    (f : Fin a → Fin u) (g : Fin b → Fin u) (j : Fin (a + b)) :
    dummyS G d u (edgeTuple cc ss f g j).1 (edgeTuple cc ss f g j).2 = 1 / (n : ℝ) := by
  unfold edgeTuple
  rcases finSumFinEquiv.symm j with i | i <;> rfl

/-- `π` matches every column `cc i` to a dummy symbol and every symbol `ss i` to a dummy
column. -/
def Unc (cc : Fin a → Fin n) (ss : Fin b → Fin n) (π : Equiv.Perm (Fin n ⊕ Fin u)) : Prop :=
  (∀ i, (π (.inl (cc i))).isRight) ∧ ∀ i, (π.symm (.inl (ss i))).isRight

open scoped Classical in
/-- The disjoint union over the assignments of dummy partners. -/
theorem card_adm_unc {G : Graph n} {cc : Fin a → Fin n} {ss : Fin b → Fin n}
    (hcc : Function.Injective cc) (hss : Function.Injective ss) :
    (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ Unc cc ss π).card
      = ∑ fg : (Fin a ↪ Fin u) × (Fin b ↪ Fin u),
        (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧
          ∀ j, π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2).card := by
  rw [← card_biUnion]
  · congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, forall_edgeTuple]
    constructor
    · rintro ⟨hπ, h1, h2⟩
      refine ⟨(⟨fun i ↦ (π (.inl (cc i))).getRight (h1 i), fun i i' h ↦ ?_⟩,
        ⟨fun i ↦ (π.symm (.inl (ss i))).getRight (h2 i), fun i i' h ↦ ?_⟩), hπ, fun i ↦ ?_,
        fun i ↦ ?_⟩
      · have : π (.inl (cc i)) = π (.inl (cc i')) := by
          rw [← Sum.inr_getRight _ (h1 i), ← Sum.inr_getRight _ (h1 i')]
          exact congrArg Sum.inr h
        exact hcc (Sum.inl_injective (π.injective this))
      · have : π.symm (.inl (ss i)) = π.symm (.inl (ss i')) := by
          rw [← Sum.inr_getRight _ (h2 i), ← Sum.inr_getRight _ (h2 i')]
          exact congrArg Sum.inr h
        exact hss (Sum.inl_injective (π.symm.injective this))
      · exact (Sum.inr_getRight _ (h1 i)).symm
      · change π (Sum.inr ((π.symm (.inl (ss i))).getRight (h2 i))) = _
        rw [Sum.inr_getRight]; simp
    · rintro ⟨fg, hπ, h1, h2⟩
      refine ⟨hπ, fun i ↦ by rw [h1 i]; rfl, fun i ↦ ?_⟩
      rw [← h2 i]; simp
  · rintro ⟨f, g⟩ - ⟨f', g'⟩ - hne
    refine disjoint_left.mpr fun π h1 h2 ↦ hne ?_
    simp only [mem_filter, mem_univ, true_and, forall_edgeTuple] at h1 h2
    have hf : f = f' := by
      ext i
      have := (h1.2.1 i).symm.trans (h2.2.1 i)
      simpa using congrArg Fin.val (Sum.inr_injective this)
    have hg : g = g' := by
      ext i
      have := (h1.2.2 i).trans (h2.2.2 i).symm
      simpa using congrArg Fin.val (Sum.inr_injective (π.injective this))
    rw [hf, hg]

open scoped Classical in
/-- Sums of weights are `α₀ ^ K (1/n) ^ (2u)` times numbers of perfect matchings of `B⁺`. -/
theorem sum_permWeight_dummyS (G : Graph n) (d : ℕ) (hun : u ≤ n)
    (P : Equiv.Perm (Fin n ⊕ Fin u) → Prop) :
    ∑ π ∈ univ.filter P, permWeight (dummyS G d u) π
      = alpha0 n d u ^ (n - u) * (1 / (n : ℝ)) ^ (2 * u)
        * (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ P π).card := by
  rw [sum_congr rfl (fun π _ ↦ show permWeight (dummyS G d u) π
      = if Adm G π then alpha0 n d u ^ (n - u) * (1 / (n : ℝ)) ^ (2 * u) else 0 from by
        split_ifs with h
        · exact permWeight_of_adm d hun h
        · exact permWeight_of_not_adm d h),
    ← sum_filter, sum_const, filter_filter, nsmul_eq_mul, mul_comm]
  simp only [and_comm]

open scoped Classical in
/-- **Lemma `lem:M`, case `K > n/64`, combinatorial part.** Let `G` be `d`-regular on `n + n`
vertices with `‖A - (d/n) J‖ ≤ σ`, `1 ≤ u < n` and `K = n - u`. Assume that `ε` bounds the
error terms `nsEps` of Lemma `lem:NS` for the sequence `dummyRho n d u σ`, for some walk
length `m ≥ 1`, and `ε + 1/n ≤ 1/50`. Then for injective tuples `cc` of `a ≤ 4` columns and `ss`
of `b ≤ 4` symbols, the number of `K`-matchings of `G` which cover no `cc i` and no `ss i`
differs from `(u)_a (u)_b n^{-(a+b)} m_K` by at most the fraction `5 (a + b) (ε + 1/n)` of it. -/
theorem uncovered_bounds_of_eps {G : Graph n} {d : ℕ} (hG : IsRegular d G) (hd : 0 < d)
    (hu : 0 < u) (hun : u < n) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : OpBound ((adj G)ᵀ - constMat (Fin n) (d / n)) σ)
    {cc : Fin a → Fin n} {ss : Fin b → Fin n} (hcc : Function.Injective cc)
    (hss : Function.Injective ss) (ha : a ≤ 4) (hb : b ≤ 4) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (h1 : ∀ z, z < 8 → nsEps ((n : ℝ) + u) (dummyRho n d u σ) z (m + 1) ≤ ε)
    (h2 : ∀ z, z < 8 → nsEps ((n : ℝ) + u) (dummyRho n d u σ) z m ≤ ε)
    (hε : ε + 1 / (n : ℝ) ≤ 1 / 50) :
    |(((kMatchings G (n - u)).filter fun H ↦
          (∀ i, ¬ CoversCol H (cc i)) ∧ ∀ i, ¬ CoversSym H (ss i)).card : ℝ)
        - (u.descFactorial a * u.descFactorial b : ℕ) * (1 / (n : ℝ)) ^ (a + b)
          * (kMatchings G (n - u)).card|
      ≤ 5 * (a + b : ℕ) * (ε + 1 / (n : ℝ))
        * ((u.descFactorial a * u.descFactorial b : ℕ) * (1 / (n : ℝ)) ^ (a + b)
          * (kMatchings G (n - u)).card) := by
  have hn : 0 < n := by omega
  have hα : 0 < alpha0 n d u := by
    unfold alpha0
    have : (u : ℝ) < n := by exact_mod_cast hun
    exact div_pos (by linarith) (by positivity)
  set w₀ : ℝ := alpha0 n d u ^ (n - u) * (1 / (n : ℝ)) ^ (2 * u) with hw₀
  have hw₀p : 0 < w₀ := by positivity
  set F : ℝ := ((u.factorial * u.factorial : ℕ) : ℝ) with hF
  have hFp : 0 < F := by
    rw [hF]; exact_mod_cast Nat.mul_pos u.factorial_pos u.factorial_pos
  set mK : ℝ := ((kMatchings G (n - u)).card : ℝ) with hmK
  set p : ℝ := (1 / (n : ℝ)) ^ (a + b) with hp
  set δ : ℝ := 5 * (a + b : ℕ) * (ε + 1 / (n : ℝ)) with hδ
  have hcard : (Fintype.card (Fin n ⊕ Fin u) : ℝ) = (n : ℝ) + u := by simp
  have hρ0 : ∀ r, 0 ≤ dummyRho n d u σ r := by
    intro r
    have hθ : 0 ≤ alpha0 n d u * σ := mul_nonneg hα.le hσ0
    have hhm : 0 ≤ 1 / dummyNorm n u := div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hg0 : (0 : ℝ) ≤ u / n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    refine le_min (pow_nonneg (le_max_of_le_left hg0) r) ?_
    unfold wSeq
    refine add_nonneg ?_ (mul_nonneg (abs_nonneg _) (sum_nonneg fun i _ ↦
      mul_nonneg (hSeq_nonneg hθ hhm i) (vSeq_nonneg hθ hhm hg0 _)))
    unfold ySeq
    split_ifs
    · exact hα.le
    · exact pow_nonneg hθ r
  -- the total weight
  have hT : ∑ π : Equiv.Perm (Fin n ⊕ Fin u), permWeight (dummyS G d u) π = w₀ * (F * mK) := by
    have h := sum_permWeight_dummyS G d hun.le (fun _ ↦ True)
    have h' := card_adm_filter (G := G) hun.le (fun _ ↦ True)
    simp only [filter_true, and_true] at h h'
    rw [h, h', hF, hmK]; push_cast; ring
  -- each assignment of dummy partners
  have hfg : ∀ fg : (Fin a ↪ Fin u) × (Fin b ↪ Fin u),
      |w₀ * ((univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧
          ∀ j, π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2).card : ℝ)
        - p * (w₀ * (F * mK))| ≤ δ * p * (w₀ * (F * mK)) := by
    intro fg
    have h := entries_weight_bounds (dummyS_nonneg G hun.le) (edgeTuple cc ss fg.1 fg.2)
      (edgeTuple_fst_injective hcc fg.2.injective) (edgeTuple_snd_injective hss fg.1.injective)
      (by omega : a + b ≤ 8) hm hρ0
      (fun π hπ r hr x y ↦ dummy_pow_bound hG hn hd hu hun.le hσ0 hσ hπ hr x y)
      (ε := ε) (M := 1 / (n : ℝ))
      (fun z hz ↦ by rw [hcard]; exact h1 z (by omega))
      (fun z hz ↦ by rw [hcard]; exact h2 z (by omega))
      (fun j ↦ (dummyS_edgeTuple G d cc ss fg.1 fg.2 j).le) hε
    have e := sum_permWeight_dummyS G d hun.le (fun π ↦
      ∀ j, π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2)
    have e' : ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦
        ∀ j, π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2),
          permWeight (dummyS G d u) π = w₀ * ((univ.filter
            fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ ∀ j,
              π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2).card : ℝ) := by
      convert e
    rw [e', hT] at h
    simpa only [dummyS_edgeTuple, prod_const, card_univ, Fintype.card_fin] using h
  -- summation
  have hsum : (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦
      Adm G π ∧ Unc cc ss π).card = u.factorial * u.factorial *
        ((kMatchings G (n - u)).filter fun H ↦
          (∀ i, ¬ CoversCol H (cc i)) ∧ ∀ i, ¬ CoversSym H (ss i)).card := by
    rw [← card_adm_filter hun.le]
    refine congrArg card (Finset.ext fun π ↦ ?_)
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, Unc, coversCol_proj, coversSym_proj, not_not]
  have hD : (Fintype.card ((Fin a ↪ Fin u) × (Fin b ↪ Fin u)) : ℝ)
      = (u.descFactorial a * u.descFactorial b : ℕ) := by
    simp [Fintype.card_embedding_eq]
  set X : ℝ := (((kMatchings G (n - u)).filter fun H ↦
          (∀ i, ¬ CoversCol H (cc i)) ∧ ∀ i, ¬ CoversSym H (ss i)).card : ℝ) with hX
  set D : ℝ := ((u.descFactorial a * u.descFactorial b : ℕ) : ℝ) with hDdef
  have hmain : |w₀ * (F * X) - D * (p * (w₀ * (F * mK)))| ≤ D * (δ * p * (w₀ * (F * mK))) := by
    have e1 : w₀ * (F * X) = ∑ fg : (Fin a ↪ Fin u) × (Fin b ↪ Fin u),
        w₀ * ((univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧
          ∀ j, π (edgeTuple cc ss fg.1 fg.2 j).1 = (edgeTuple cc ss fg.1 fg.2 j).2).card : ℝ) := by
      rw [← mul_sum, ← Nat.cast_sum, ← card_adm_unc hcc hss, hsum, hF, hX]
      push_cast; ring
    have e2 : D * (p * (w₀ * (F * mK)))
        = ∑ _fg : (Fin a ↪ Fin u) × (Fin b ↪ Fin u), p * (w₀ * (F * mK)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hD]
    have e3 : D * (δ * p * (w₀ * (F * mK)))
        = ∑ _fg : (Fin a ↪ Fin u) × (Fin b ↪ Fin u), δ * p * (w₀ * (F * mK)) := by
      rw [sum_const, card_univ, nsmul_eq_mul, hD]
    rw [e1, e2, e3, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun fg _ ↦ hfg fg)
  have hwF : 0 < w₀ * F := mul_pos hw₀p hFp
  have e4 : w₀ * (F * X) - D * (p * (w₀ * (F * mK))) = (w₀ * F) * (X - D * p * mK) := by ring
  have e5 : D * (δ * p * (w₀ * (F * mK))) = (w₀ * F) * (δ * (D * p * mK)) := by ring
  rw [e4, e5, abs_mul, abs_of_pos hwF] at hmain
  exact le_of_mul_le_mul_left hmain hwF

end Erdos725Proof.FixedSupport
