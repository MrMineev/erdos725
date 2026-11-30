import Erdos725Proof.TwoRowLam

/-!
# The second exchange `swap₁` (Section 4, Lemma 4.1)

Notation as in `TwoRowMasses.lean`: the degree is `h = k + 2`, `(a, x)`, `(b, y)` is a switchable
pair of `G`, and `(σ, τ) = (M₁, M₂)` is a configuration in the event `ℬ = EvB a b x y`
(`σ a = x`, `τ b = y`). The paper puts `z = M₁(b) = σ b`, `c_x = M₂⁻¹(x) = τ.symm x` and
`q = M₂⁻¹(z) = τ.symm (σ b)`.

* `EvB.cols`: `c_x ∉ {a, b}`, `q ≠ b`, `q ≠ c_x`.
* `swap1 b x`: the map `swap₁`, which exchanges the entries of `M₂` in the columns `c_x` and `q`.
* `EvX1 G b x`: the blocking event `𝒳₁ = {(c_x, z) ∉ G}`; `EvX23 G a b x`: the blocking event
  `𝒳₂₃ = {(q, x) ∉ G or q = a}`; `EvU G a b x y = ℬ ∖ (𝒳₁ ∪ 𝒳₂₃)`.
* `swap1_spec`, `mass_evU_typeI_le`, `mass_evU_le`: **Lemma 4.1**.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- The blocking event `𝒳₁`: the cell `(c_x, z)` is not in `G`, where `c_x = M₂⁻¹(x)` and
`z = M₁(b)`. -/
def EvX1 (G : Graph n) (b x : Fin n) (σ τ : Perm (Fin n)) : Prop := (τ.symm x, σ b) ∉ G

/-- The blocking event `𝒳₂₃`: the cell `(q, x)` is not in `G`, or `q = a`, where
`q = M₂⁻¹(M₁(b))`. -/
def EvX23 (G : Graph n) (a b x : Fin n) (σ τ : Perm (Fin n)) : Prop :=
  (τ.symm (σ b), x) ∉ G ∨ τ.symm (σ b) = a

/-- The event `𝒰 = ℬ ∖ (𝒳₁ ∪ 𝒳₂₃)`. -/
def EvU (G : Graph n) (a b x y : Fin n) (σ τ : Perm (Fin n)) : Prop :=
  EvB a b x y σ τ ∧ ¬ EvX1 G b x σ τ ∧ ¬ EvX23 G a b x σ τ

/-- The map `swap₁`: exchange the entries of `M₂ = τ` in the columns `c_x = τ⁻¹(x)` and
`q = τ⁻¹(σ b)`. -/
def swap1 (b x : Fin n) (ω : Perm (Fin n) × Perm (Fin n)) : Perm (Fin n) × Perm (Fin n) :=
  (ω.1, ω.2 * swap (ω.2.symm x) (ω.2.symm (ω.1 b)))

/-- The column of the symbol `s` after the entries of the columns `c`, `d` are exchanged. -/
theorem symm_mul_swap_apply (τ : Perm (Fin n)) (c d s : Fin n) :
    (τ * swap c d).symm s = swap c d (τ.symm s) := by
  rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self, Equiv.apply_symm_apply]

theorem mul_swap_apply_of_ne (τ : Perm (Fin n)) {c d e : Fin n} (h1 : e ≠ c) (h2 : e ≠ d) :
    (τ * swap c d) e = τ e := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]

/-- On `ℬ`: `c_x ∉ {a, b}`, `q ≠ b` and `q ≠ c_x` (while `q = a` is possible). -/
theorem EvB.cols {G : Graph n} {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hB : EvB a b x y σ τ) :
    τ.symm x ≠ a ∧ τ.symm x ≠ b ∧ τ.symm (σ b) ≠ b ∧ τ.symm (σ b) ≠ τ.symm x := by
  obtain ⟨h1, h2⟩ := hB
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun e ↦ ?_⟩
  · have := congrArg τ e
    rw [Equiv.apply_symm_apply] at this
    exact hcf.ne a (h1.trans this)
  · have := congrArg τ e
    rw [Equiv.apply_symm_apply] at this
    exact hxy (this.trans h2)
  · have := congrArg τ e
    rw [Equiv.apply_symm_apply] at this
    exact hcf.ne b this
  · have := τ.symm.injective e
    exact hab (σ.injective (h1.trans this.symm))

/-- `ζ(a) = c_x`, `ζ(b) = q`, and `swap₁` replaces `ζ` by `(c_x q) ζ = ζ (a b)`. -/
theorem zeta_swap1 {a b x : Fin n} {σ τ : Perm (Fin n)} (ha : σ a = x) :
    zeta σ (τ * swap (τ.symm x) (τ.symm (σ b))) = zeta σ τ * swap a b := by
  have h := Equiv.mul_swap_eq_swap_mul (zeta σ τ) a b
  have e1 : zeta σ τ a = τ.symm x := by rw [← ha]; rfl
  have e2 : zeta σ τ b = τ.symm (σ b) := rfl
  rw [h, e1, e2, zeta, zeta, mul_inv_rev, swap_inv, mul_assoc]

/-- **Lemma 4.1**, pointwise form. On `𝒰` the map `swap₁` (exchange the entries of `M₂` in the
columns `c_x` and `q`) satisfies the hypotheses of Fact 3.1: its image is a configuration, lies in
`𝒰`, has the other type, is mapped back by `swap₁`, and for every `Λ'` with `SwitchBound n k Λ'`
(i.e. `Λ' ≥ Λ_{h-2}`) the two weights are within a factor `Λ'`. -/
theorem swap1_spec {G : Graph n} {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hU : EvU G a b x y σ τ) :
    IsConfig G (swap1 b x (σ, τ)).1 (swap1 b x (σ, τ)).2 ∧
      EvU G a b x y (swap1 b x (σ, τ)).1 (swap1 b x (σ, τ)).2 ∧
      (TypeII a b (swap1 b x (σ, τ)).1 (swap1 b x (σ, τ)).2 ↔ ¬ TypeII a b σ τ) ∧
      swap1 b x (swap1 b x (σ, τ)) = (σ, τ) ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G (swap1 b x (σ, τ)).1 (swap1 b x (σ, τ)).2 ∧
        (wt k G (swap1 b x (σ, τ)).1 (swap1 b x (σ, τ)).2 : ℝ) ≤ Λ' * wt k G σ τ := by
  obtain ⟨hB, hX1, hX23⟩ := hU
  obtain ⟨c1, c2, c3, c4⟩ := hB.cols hab hxy hcf
  have hX1' : (τ.symm x, σ b) ∈ G := not_not.mp hX1
  have hX23' : (τ.symm (σ b), x) ∈ G ∧ τ.symm (σ b) ≠ a := by
    unfold EvX23 at hX23
    push Not at hX23
    exact hX23
  have hf := fact_one_snd (k := k) hcf (c := τ.symm x) (c' := τ.symm (σ b)) c4.symm
    (by rwa [Equiv.apply_symm_apply]) (by rw [Equiv.apply_symm_apply]; exact hX23'.1)
    (by rw [Equiv.apply_symm_apply]; exact fun e ↦ c2 (σ.injective e))
    (by rw [Equiv.apply_symm_apply, ← hB.1]; exact fun e ↦ hX23'.2 (σ.injective e))
  obtain ⟨f1, -, -, f4⟩ := hf
  have hb' : (τ * swap (τ.symm x) (τ.symm (σ b))) b = τ b :=
    mul_swap_apply_of_ne τ c2.symm c3.symm
  have hx' : (τ * swap (τ.symm x) (τ.symm (σ b))).symm x = τ.symm (σ b) := by
    rw [symm_mul_swap_apply, swap_apply_left]
  have hq' : (τ * swap (τ.symm x) (τ.symm (σ b))).symm (σ b) = τ.symm x := by
    rw [symm_mul_swap_apply, swap_apply_right]
  refine ⟨f1, ⟨⟨hB.1, hb'.trans hB.2⟩, ?_, ?_⟩, ?_, ?_, f4⟩
  · show ¬ ((τ * swap (τ.symm x) (τ.symm (σ b))).symm x, σ b) ∉ G
    rw [hx', not_not]
    have := hcf.snd (τ.symm (σ b))
    rwa [Equiv.apply_symm_apply] at this
  · show ¬ (((τ * swap (τ.symm x) (τ.symm (σ b))).symm (σ b), x) ∉ G ∨
      (τ * swap (τ.symm x) (τ.symm (σ b))).symm (σ b) = a)
    rw [hq']
    have := hcf.snd (τ.symm x)
    rw [Equiv.apply_symm_apply] at this
    exact fun h ↦ h.elim (fun h ↦ h this) c1
  · show (zeta σ (τ * swap (τ.symm x) (τ.symm (σ b)))).SameCycle a b ↔ ¬ TypeII a b σ τ
    rw [zeta_swap1 hB.1, sameCycle_mul_swap_iff hab]
    rfl
  · show (σ, τ * swap (τ.symm x) (τ.symm (σ b)) *
      swap ((τ * swap (τ.symm x) (τ.symm (σ b))).symm x)
        ((τ * swap (τ.symm x) (τ.symm (σ b))).symm (σ b))) = (σ, τ)
    rw [hx', hq', swap_comm, mul_assoc, swap_mul_self, mul_one]

/-- **Lemma 4.1**: `wt(𝒰 ∩ I) ≤ Λ' wt(𝒰 ∩ II)`. -/
theorem mass_evU_typeI_le {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') :
    (mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ ¬ TypeII a b σ τ) : ℝ)
      ≤ Λ' * mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ TypeII a b σ τ) := by
  refine mass_le_mul_mass hΛ.nonneg (swap1 b x) (swap1 b x) ?_ ?_
  · intro σ τ hP hcf
    exact (swap1_spec (k := k) hs.1 hs.2.1 hcf hP.1).2.2.2.1
  · intro σ τ hP hcf
    obtain ⟨-, h2, h3, -, h5⟩ := swap1_spec (k := k) hs.1 hs.2.1 hcf hP.1
    exact ⟨⟨h2, h3.mpr hP.2⟩, (h5 Λ' hΛ).1⟩

/-- `wt(𝒰 ∩ II) ≤ wt(ℬ ∩ II) = w`. -/
theorem mass_evU_typeII_le (k : ℕ) (G : Graph n) (a b x y : Fin n) :
    mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ TypeII a b σ τ) ≤ wMass k G a b x y :=
  mass_mono fun _ _ _ h ↦ ⟨h.1.1, h.2⟩

/-- **Lemma 4.1**: `wt(𝒰) ≤ (1 + Λ') w`. -/
theorem mass_evU_le {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') :
    (mass k G (EvU G a b x y) : ℝ) ≤ (1 + Λ') * wMass k G a b x y := by
  have h1 := mass_evU_typeI_le hs hΛ
  have h2 : (mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ TypeII a b σ τ) : ℝ) ≤ wMass k G a b x y :=
    by exact_mod_cast mass_evU_typeII_le k G a b x y
  have h3 := mass_add_mass_not k G (EvU G a b x y) (TypeII a b)
  have h4 : (mass k G (EvU G a b x y) : ℝ) = mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ TypeII a b σ τ)
      + mass k G (fun σ τ ↦ EvU G a b x y σ τ ∧ ¬ TypeII a b σ τ) := by exact_mod_cast h3.symm
  have := hΛ.nonneg
  nlinarith

end Erdos725Proof
