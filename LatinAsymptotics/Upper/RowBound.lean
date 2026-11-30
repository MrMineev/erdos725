import LatinAsymptotics.Upper.RowGuess

/-!
# The row bound for a fixed column and a fixed `s` (Proposition "row", Steps 2–5)
-/

open Finset

namespace LatinAsymptotics

/-! The constants of Section 4, for degree `d` and probability `s`. -/

namespace RowConst

/-- `β(s) = E ln(1 + B_{d-1})`. -/
noncomputable def beta (s : ℝ) (d : ℕ) : ℝ := binE s (d - 1) fun j ↦ Real.log (1 + (j : ℝ))

/-- `e_1 = E 1/(1 + B_{d-1})`. -/
noncomputable def e1 (s : ℝ) (d : ℕ) : ℝ := binE s (d - 1) fun j ↦ 1 / (1 + (j : ℝ))

/-- `e_2 = E 1/(2 + B_{d-2})`. -/
noncomputable def e2 (s : ℝ) (d : ℕ) : ℝ := binE s (d - 2) fun j ↦ 1 / (2 + (j : ℝ))

/-- `𝓔(s) = e_1^2 + (d-1) s e_2^2`. -/
noncomputable def cE (s : ℝ) (d : ℕ) : ℝ := e1 s d ^ 2 + ((d : ℝ) - 1) * s * e2 s d ^ 2

/-- `κ_0 = E (Δf)(B_{d-2})^2` for `f(j) = 1/(1+j)`. -/
noncomputable def kappa0 (s : ℝ) (d : ℕ) : ℝ :=
  binE s (d - 1 - 1) fun j ↦ (1 / (1 + ((j + 1 : ℕ) : ℝ)) - 1 / (1 + (j : ℝ))) ^ 2

/-- `κ = E (Δf)(B_{d-3})^2` for `f(j) = 1/(2+j)`. -/
noncomputable def kappa (s : ℝ) (d : ℕ) : ℝ :=
  binE s (d - 2 - 1) fun j ↦ (1 / (2 + ((j + 1 : ℕ) : ℝ)) - 1 / (2 + (j : ℝ))) ^ 2

end RowConst

open RowConst

theorem binE_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ∀ k (g : ℕ → ℝ), (∀ j, 0 < g j) →
    0 < binE s k g
  | 0, g, hg => hg 0
  | k + 1, g, hg => by
    have h1 := binE_pos hs0 hs1 k (fun j ↦ g (j + 1)) (fun j ↦ hg _)
    have h2 := binE_pos hs0 hs1 k g hg
    simp only [binE]
    rcases hs0.eq_or_lt with h | h
    · subst h; simpa using h2
    · have : 0 ≤ (1 - s) * binE s k g := mul_nonneg (by linarith) h2.le
      have := mul_pos h h1
      linarith

theorem RowConst.cE_pos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    0 < RowConst.cE s d := by
  have h1 : 0 < RowConst.e1 s d := binE_pos hs0 hs1 _ _ fun j ↦ by positivity
  have hd' : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  unfold RowConst.cE
  positivity

variable {ι : Type*} [DecidableEq ι]

/-- Covariance bound for `1 / ((1 + S₁)(1 + S₂))`. -/
theorem Eb_inv_one_add_mul_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) (hc₁ : I₁.card = d - 1) (hc₂ : I₂.card = d - 1) :
    Eb s V (fun U ↦ 1 / (1 + ((U ∩ I₁).card : ℝ)) * (1 / (1 + ((U ∩ I₂).card : ℝ))))
      ≤ e1 s d ^ 2 + (I₁ ∩ I₂).card * (s * (1 - s)) * kappa0 s d := by
  have h := cov_lemma hs0 hs1 V I₁ I₂ (fun j ↦ 1 / (1 + (j : ℝ))) (fun j ↦ 1 / (1 + (j : ℝ))) h₁ h₂
  rw [hc₁, hc₂] at h
  have hk : 0 ≤ kappa0 s d := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
  have e : √(kappa0 s d * kappa0 s d) = kappa0 s d := Real.sqrt_mul_self hk
  have h' := (abs_le.1 h).2
  unfold kappa0 at e hk ⊢
  rw [e] at h'
  unfold e1
  linarith

/-- Covariance bound for `1 / ((2 + S₁)(2 + S₂))`. -/
theorem Eb_inv_two_add_mul_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {d : ℕ} {V I₁ I₂ : Finset ι}
    (h₁ : I₁ ⊆ V) (h₂ : I₂ ⊆ V) (hc₁ : I₁.card = d - 2) (hc₂ : I₂.card = d - 2) :
    Eb s V (fun U ↦ 1 / (2 + ((U ∩ I₁).card : ℝ)) * (1 / (2 + ((U ∩ I₂).card : ℝ))))
      ≤ e2 s d ^ 2 + (I₁ ∩ I₂).card * (s * (1 - s)) * kappa s d := by
  have h := cov_lemma hs0 hs1 V I₁ I₂ (fun j ↦ 1 / (2 + (j : ℝ))) (fun j ↦ 1 / (2 + (j : ℝ))) h₁ h₂
  rw [hc₁, hc₂] at h
  have hk : 0 ≤ kappa s d := binE_nonneg hs0 hs1 _ _ fun j ↦ sq_nonneg _
  have e : √(kappa s d * kappa s d) = kappa s d := Real.sqrt_mul_self hk
  have h' := (abs_le.1 h).2
  unfold kappa at e hk ⊢
  rw [e] at h'
  unfold e2
  linarith

section Structure

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S]
  (G : BGraph C S) (σ : C ≃ S) (u : C)

omit [Fintype S] [DecidableEq S] in
/-- Unrevealed neighbours of a neighbour `w` of `u`, in terms of the set `U` of the other
unrevealed columns. -/
theorem BGraph.unrev_sdiff {U : Finset C} (hU : U ⊆ univ.erase u) {w : S} (hw : G.Adj u w) :
    G.unrev (univ.erase u \ U) w = 1 + (U ∩ (G.nbrS w).erase u).card := by
  have e : (G.nbrS w).filter (· ∉ univ.erase u \ U) = insert u (U ∩ (G.nbrS w).erase u) := by
    ext c
    simp only [BGraph.nbrS, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase, ne_eq, and_true,
      not_and, not_not, mem_insert, mem_inter]
    constructor
    · rintro ⟨hc, h⟩
      by_cases hcu : c = u
      · exact Or.inl hcu
      · exact Or.inr ⟨h hcu, hcu, hc⟩
    · rintro (rfl | ⟨hcU, -, hc⟩)
      · exact ⟨hw, fun h ↦ absurd rfl h⟩
      · exact ⟨hc, fun _ ↦ hcU⟩
  unfold BGraph.unrev
  rw [e, card_insert_of_notMem (by simp), add_comm]

/-- The available symbols in terms of `U`. -/
theorem BGraph.avail_sdiff (hadj : ∀ c, G.Adj c (σ c)) (U : Finset C) :
    G.avail u (univ.erase u \ U) σ
      = insert (σ u) (((G.nbrC u).erase (σ u)).filter fun w ↦ σ.symm w ∈ U) := by
  ext w
  simp only [BGraph.avail, BGraph.nbrC, mem_filter, mem_univ, true_and, mem_sdiff, mem_erase,
    ne_eq, and_true, mem_insert, and_imp]
  constructor
  · rintro ⟨hw, h⟩
    by_cases hwu : w = σ u
    · exact Or.inl hwu
    · refine Or.inr ⟨⟨hwu, hw⟩, ?_⟩
      by_contra hn
      have hne : σ.symm w ≠ u := fun h' ↦ hwu (by rw [← h', Equiv.apply_symm_apply])
      exact h (σ.symm w) hne hn (Equiv.apply_symm_apply σ w)
  · rintro (rfl | ⟨⟨hwu, hw⟩, hU'⟩)
    · exact ⟨hadj u, fun c hc _ h ↦ hc (σ.injective h)⟩
    · refine ⟨hw, fun c _ hcU h ↦ hcU ?_⟩
      rw [← h, Equiv.symm_apply_apply] at hU'
      exact hU'

/-- `N = |A|` in terms of `U`. -/
theorem BGraph.card_avail_sdiff (hadj : ∀ c, G.Adj c (σ c)) (U : Finset C) :
    (G.avail u (univ.erase u \ U) σ).card
      = 1 + (U ∩ ((G.nbrC u).erase (σ u)).image σ.symm).card := by
  rw [G.avail_sdiff σ u hadj U, card_insert_of_notMem (by simp), add_comm]
  congr 1
  rw [← card_image_of_injective _ σ.symm.injective]
  congr 1
  ext c
  simp only [mem_image, mem_filter, mem_inter]
  constructor
  · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
    exact ⟨hwU, w, hw, rfl⟩
  · rintro ⟨hcU, w, hw, rfl⟩
    exact ⟨w, ⟨hw, hcU⟩, rfl⟩

/-- `Z` in terms of `U`. -/
theorem BGraph.Z_sdiff (hadj : ∀ c, G.Adj c (σ c)) (U : Finset C) :
    G.Z u (univ.erase u \ U) σ
      = (G.unrev (univ.erase u \ U) (σ u) : ℝ)⁻¹
        + ∑ w ∈ (G.nbrC u).erase (σ u),
            if σ.symm w ∈ U then (G.unrev (univ.erase u \ U) w : ℝ)⁻¹ else 0 := by
  unfold BGraph.Z
  rw [G.avail_sdiff σ u hadj U, sum_insert (by simp), sum_filter]

/-- The number of `w' ∈ W` with `π(w') ∼ σ(u)`. -/
def BGraph.c0 : ℕ :=
  ((((G.nbrC u).erase (σ u)).image σ.symm) ∩ (G.nbrS (σ u)).erase u).card

/-- The number of `w' ∈ W \ {w}` with `π(w') ∼ w`. -/
def BGraph.cw (w : S) : ℕ :=
  (((((G.nbrC u).erase (σ u)).image σ.symm).erase (σ.symm w))
    ∩ ((G.nbrS w).erase u).erase (σ.symm w)).card

end Structure

end LatinAsymptotics
