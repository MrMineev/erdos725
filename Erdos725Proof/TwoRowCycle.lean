import Erdos725Proof.TwoRowConfig

/-!
# Cycles of `M₂⁻¹ M₁`: transpositions and interchanging two matchings along a cycle

Permutation lemmas behind Lemma 3.2 and Lemma 3.5 of the paper.

* `sameCycle_swap_mul_iff`, `sameCycle_mul_swap_iff`: for `a ≠ b`, multiplying a permutation by the
  transposition `(a b)` changes whether `a` and `b` lie in one cycle.
* `cflip p σ τ`: the pair obtained from `(σ, τ)` by interchanging `σ` and `τ` on the cycle of
  `ζ = τ⁻¹ σ` through `p` (`cflip_fst_apply`, `cflip_snd_apply`). It is an involution
  (`cflip_cflip`) and it does not change the cycle of `p` as a set (`sameCycle_cflip`).
-/

open Finset

namespace Erdos725Proof

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- If `a`, `b` are in different cycles of `f`, they are in one cycle of `(a b) f`. -/
theorem sameCycle_swap_mul_of_not {f : Perm α} {a b : α} (h : ¬ f.SameCycle a b) :
    (swap a b * f).SameCycle a b := by
  classical
  by_contra hg
  set g := swap a b * f with hgdef
  let U : Finset α := univ.filter fun c ↦ g.SameCycle a c ∧ f.SameCycle a c
  have hmap : ∀ c ∈ U, g c ∈ U.erase a := by
    intro c hc
    obtain ⟨h1, h2⟩ := (mem_filter.mp hc).2
    have h3 : f.SameCycle a (f c) := sameCycle_apply_right.mpr h2
    have h4 : g.SameCycle a (g c) := sameCycle_apply_right.mpr h1
    have hfb : f c ≠ b := fun e ↦ h (e ▸ h3)
    have hgc : g c = swap a b (f c) := rfl
    have hga : g c ≠ a := by
      intro e
      apply hfb
      rw [hgc, swap_apply_eq_iff, swap_apply_left] at e
      exact e
    have hgb : g c ≠ b := fun e ↦ hg (e ▸ h4)
    have hfa : f c ≠ a := by
      intro e
      apply hgb
      rw [hgc, e, swap_apply_left]
    have hgf : g c = f c := swap_apply_of_ne_of_ne hfa hfb
    exact mem_erase.mpr ⟨hga, mem_filter.mpr ⟨mem_univ _, h4, hgf ▸ h3⟩⟩
  have hcard : U.card ≤ (U.erase a).card :=
    card_le_card_of_injOn g hmap g.injective.injOn
  have haU : a ∈ U := mem_filter.mpr ⟨mem_univ _, SameCycle.rfl, SameCycle.rfl⟩
  rw [card_erase_of_mem haU] at hcard
  have := card_pos.mpr ⟨a, haU⟩
  omega

/-- If `a ≠ b` are in one cycle of `f`, they are in different cycles of `(a b) f`. -/
theorem not_sameCycle_swap_mul {f : Perm α} {a b : α} (hab : a ≠ b) (h : f.SameCycle a b) :
    ¬ (swap a b * f).SameCycle a b := by
  classical
  intro hg
  set g := swap a b * f with hgdef
  have hex : ∃ j, 0 < j ∧ (f ^ j) a = b := by
    obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
    refine ⟨j, Nat.pos_of_ne_zero ?_, hj⟩
    rintro rfl
    exact hab (by simpa using hj)
  obtain ⟨j, ⟨hj0, hjb⟩, hmin'⟩ : ∃ j, (0 < j ∧ (f ^ j) a = b) ∧
      ∀ i < j, ¬ (0 < i ∧ (f ^ i) a = b) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ Nat.find_min hex hi⟩
  have hmin : ∀ i, 0 < i → i < j → (f ^ i) a ≠ b := fun i hi hij e ↦ hmin' i hij ⟨hi, e⟩
  have hna : ∀ i, 0 < i → i < j → (f ^ i) a ≠ a := by
    intro i hi hij e
    refine hmin (j - i) (by omega) (by omega) ?_
    have : (f ^ j) a = (f ^ (j - i)) ((f ^ i) a) := by
      rw [← Perm.mul_apply, ← pow_add]
      congr 2
      omega
    rw [← hjb, this, e]
  have hstep : ∀ i, (g ^ i) a = (f ^ i) a → (g ^ (i + 1)) a = swap a b ((f ^ (i + 1)) a) := by
    intro i hi
    rw [pow_succ', Perm.mul_apply, hi, hgdef, Perm.mul_apply, ← Perm.mul_apply f, ← pow_succ']
  have hpow : ∀ i, i < j → (g ^ i) a = (f ^ i) a := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [hstep i (ih (by omega))]
      exact swap_apply_of_ne_of_ne (hna _ (by omega) hi) (hmin _ (by omega) hi)
  have hgj : (g ^ j) a = a := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hstep i (hpow i (by omega)), hjb, swap_apply_right]
  obtain ⟨i, hi⟩ := hg.exists_nat_pow_eq
  have hmod : (g ^ i) a = (g ^ (i % j)) a := by
    conv_lhs => rw [← Nat.mod_add_div i j]
    rw [pow_add, Perm.mul_apply, pow_mul, pow_apply_eq_self_of_apply_eq_self hgj]
  rw [hmod, hpow _ (Nat.mod_lt _ hj0)] at hi
  by_cases h0 : i % j = 0
  · rw [h0] at hi
    exact hab (by simpa using hi)
  · exact hmin _ (Nat.pos_of_ne_zero h0) (Nat.mod_lt _ hj0) hi

/-- For `a ≠ b`, the columns `a`, `b` lie in one cycle of `(a b) f` if and only if they lie in
different cycles of `f`. -/
theorem sameCycle_swap_mul_iff {f : Perm α} {a b : α} (hab : a ≠ b) :
    (swap a b * f).SameCycle a b ↔ ¬ f.SameCycle a b :=
  ⟨fun h h' ↦ not_sameCycle_swap_mul hab h' h, sameCycle_swap_mul_of_not⟩

/-- For `a ≠ b`, the columns `a`, `b` lie in one cycle of `f (a b)` if and only if they lie in
different cycles of `f`. -/
theorem sameCycle_mul_swap_iff {f : Perm α} {a b : α} (hab : a ≠ b) :
    (f * swap a b).SameCycle a b ↔ ¬ f.SameCycle a b := by
  have e : f * swap a b = swap a b * (swap a b * f) * (swap a b)⁻¹ := by
    rw [swap_inv, ← mul_assoc, swap_mul_self, one_mul]
  rw [e, sameCycle_conj, swap_inv, swap_apply_left, swap_apply_right, sameCycle_comm,
    sameCycle_swap_mul_iff hab]

open scoped Classical in
/-- Interchange `σ` and `τ` on the cycle of `τ⁻¹ σ` through `p`. -/
noncomputable def cflip (p : α) (σ τ : Perm α) : Perm α × Perm α :=
  (σ * ((τ⁻¹ * σ).cycleOf p)⁻¹, τ * (τ⁻¹ * σ).cycleOf p)

open scoped Classical in
theorem cflip_fst_apply (p : α) (σ τ : Perm α) (c : α) :
    (cflip p σ τ).1 c = if (τ⁻¹ * σ).SameCycle p c then τ c else σ c := by
  simp only [cflip, Perm.mul_apply]
  rw [cycleOf_inv, cycleOf_apply]
  simp only [sameCycle_inv]
  split_ifs
  · simp
  · rfl

open scoped Classical in
theorem cflip_snd_apply (p : α) (σ τ : Perm α) (c : α) :
    (cflip p σ τ).2 c = if (τ⁻¹ * σ).SameCycle p c then σ c else τ c := by
  simp only [cflip, Perm.mul_apply]
  rw [cycleOf_apply]
  split_ifs
  · simp
  · rfl

open scoped Classical in
theorem cycleOf_inv_mul_mul_inv (f : Perm α) (p : α) :
    ((f.cycleOf p)⁻¹ * f * (f.cycleOf p)⁻¹).cycleOf p = (f.cycleOf p)⁻¹ := by
  set κ := f.cycleOf p with hκ
  have hcomm : Commute κ f := by
    ext y
    simp only [Perm.mul_apply, hκ, cycleOf_apply, sameCycle_apply_right]
    split_ifs <;> rfl
  have hμc : Commute κ⁻¹ (f * κ⁻¹) := hcomm.inv_left.mul_right (Commute.refl _)
  have hκp : κ⁻¹ p = f⁻¹ p := by
    rw [hκ, cycleOf_inv, cycleOf_apply_self]
  have hμp : (f * κ⁻¹) p = p := by
    rw [Perm.mul_apply, hκp]
    simp
  have hκκ : κ.cycleOf p = κ := by
    by_cases hp : f p = p
    · have : κ = 1 := (cycleOf_eq_one_iff f).mpr hp
      rw [this]
      exact cycleOf_one p
    · exact (isCycle_cycleOf f hp).cycleOf_eq (by rwa [cycleOf_apply_self])
  rw [mul_assoc, cycleOf_mul_of_apply_right_eq_self hμc p hμp, ← cycleOf_inv, hκκ]

theorem cflip_zeta (p : α) (σ τ : Perm α) :
    (cflip p σ τ).2⁻¹ * (cflip p σ τ).1
      = ((τ⁻¹ * σ).cycleOf p)⁻¹ * (τ⁻¹ * σ) * ((τ⁻¹ * σ).cycleOf p)⁻¹ := by
  simp only [cflip, mul_inv_rev, mul_assoc]

/-- Interchanging two matchings along a cycle twice gives the original pair. -/
theorem cflip_cflip (p : α) (σ τ : Perm α) :
    cflip p (cflip p σ τ).1 (cflip p σ τ).2 = (σ, τ) := by
  have h := cycleOf_inv_mul_mul_inv (τ⁻¹ * σ) p
  rw [← cflip_zeta] at h
  rw [cflip, h]
  simp [cflip]

/-- The cycle through `p` is the same set of columns before and after `cflip`. -/
theorem sameCycle_cflip (p : α) (σ τ : Perm α) (c : α) :
    ((cflip p σ τ).2⁻¹ * (cflip p σ τ).1).SameCycle p c ↔ (τ⁻¹ * σ).SameCycle p c := by
  classical
  have h := cycleOf_inv_mul_mul_inv (τ⁻¹ * σ) p
  rw [← cflip_zeta] at h
  by_cases hp : (τ⁻¹ * σ) p = p
  · have h1 : (τ⁻¹ * σ).cycleOf p = 1 := (cycleOf_eq_one_iff _).mpr hp
    rw [cflip_zeta, h1]
    simp
  · have hp' : ((cflip p σ τ).2⁻¹ * (cflip p σ τ).1) p ≠ p := by
      rw [← cycleOf_apply_self, h, cycleOf_inv, cycleOf_apply_self]
      intro e
      apply hp
      have := congrArg (τ⁻¹ * σ) e
      simpa using this.symm
    rw [← mem_support_cycleOf_iff' hp', h, support_inv, mem_support_cycleOf_iff' hp]

end Erdos725Proof
