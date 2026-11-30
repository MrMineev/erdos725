import LatinAsymptotics.Upper.Bernoulli

/-!
# More on independent Bernoulli variables
-/

open Finset

namespace LatinAsymptotics

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem Eb_add (s : ℝ) (V : Finset ι) (f g : Finset ι → ℝ) :
    Eb s V (fun U ↦ f U + g U) = Eb s V f + Eb s V g := by
  simp only [Eb, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
theorem Eb_const_mul (s : ℝ) (V : Finset ι) (c : ℝ) (f : Finset ι → ℝ) :
    Eb s V (fun U ↦ c * f U) = c * Eb s V f := by
  simp only [Eb, mul_sum]
  refine sum_congr rfl fun U _ ↦ by ring

omit [DecidableEq ι] in
theorem Eb_sum {κ : Type*} (s : ℝ) (V : Finset ι) (T : Finset κ) (f : κ → Finset ι → ℝ) :
    Eb s V (fun U ↦ ∑ k ∈ T, f k U) = ∑ k ∈ T, Eb s V (f k) := by
  simp only [Eb, mul_sum]
  rw [sum_comm]

omit [DecidableEq ι] in
theorem Eb_mono {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (V : Finset ι) {f g : Finset ι → ℝ}
    (h : ∀ U ⊆ V, f U ≤ g U) : Eb s V f ≤ Eb s V g := by
  have : 0 ≤ 1 - s := by linarith
  exact sum_le_sum fun U hU ↦ mul_le_mul_of_nonneg_left (h U (mem_powerset.1 hU)) (by positivity)

theorem Eb_const (s : ℝ) (V : Finset ι) (c : ℝ) : Eb s V (fun _ ↦ c) = c := by
  induction V using Finset.induction_on with
  | empty => simp [Eb_empty]
  | insert a V ha ih => rw [Eb_insert s ha, ih]; ring

/-- Conditioning on one variable. -/
theorem Eb_erase (s : ℝ) {V : Finset ι} {x : ι} (hx : x ∈ V) (f : Finset ι → ℝ) :
    Eb s V f = s * Eb s (V.erase x) (fun U ↦ f (insert x U)) + (1 - s) * Eb s (V.erase x) f := by
  conv_lhs => rw [← insert_erase hx]
  exact Eb_insert s (notMem_erase x V) f

/-- The complement of a Bernoulli(`s`) set is a Bernoulli(`1 - s`) set. -/
theorem Eb_compl (s : ℝ) (V : Finset ι) (f : Finset ι → ℝ) :
    Eb s V f = Eb (1 - s) V (fun U ↦ f (V \ U)) := by
  unfold Eb
  refine sum_nbij' (fun U ↦ V \ U) (fun U ↦ V \ U) ?_ ?_ ?_ ?_ ?_
  · intro U _; exact mem_powerset.2 sdiff_subset
  · intro U _; exact mem_powerset.2 sdiff_subset
  · intro U hU; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU)
  · intro U hU; exact Finset.sdiff_sdiff_eq_self (mem_powerset.1 hU)
  · intro U hU
    have hU' := mem_powerset.1 hU
    have hc := card_le_card hU'
    show _ = (1 - s) ^ (V \ U).card * (1 - (1 - s)) ^ (V.card - (V \ U).card) * f (V \ (V \ U))
    rw [Finset.sdiff_sdiff_eq_self hU', card_sdiff_of_subset hU', Nat.sub_sub_self hc]
    ring

theorem binE_one (s : ℝ) : ∀ k, binE s k (fun _ ↦ 1) = 1
  | 0 => rfl
  | k + 1 => by simp only [binE, binE_one s k]; ring

/-- The number of present elements of a set `I` is binomial. -/
theorem Eb_card {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {V I : Finset ι} (hI : I ⊆ V) (g : ℕ → ℝ) :
    Eb s V (fun U ↦ g (U ∩ I).card) = binE s I.card g := by
  have h := cov_lemma hs0 hs1 V I ∅ g (fun _ ↦ 1) hI (empty_subset V)
  simp only [inter_empty, card_empty, Nat.cast_zero, zero_mul, mul_one] at h
  have h2 : binE s 0 (fun _ ↦ (1 : ℝ)) = 1 := rfl
  rw [h2, mul_one] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

/-- `E[B g(B)] = k s E[g(1 + B')]`. -/
theorem binE_mul_self (s : ℝ) : ∀ (k : ℕ) (g : ℕ → ℝ),
    binE s (k + 1) (fun j ↦ j * g j) = (k + 1) * s * binE s k (fun j ↦ g (j + 1))
  | 0, g => by simp [binE]
  | k + 1, g => by
    have h1 := binE_mul_self s k (fun j ↦ g (j + 1))
    have h2 := binE_mul_self s k g
    have e : binE s (k + 1) (fun j ↦ ((j + 1 : ℕ) : ℝ) * g (j + 1))
        = binE s (k + 1) (fun j ↦ (j : ℝ) * g (j + 1)) + binE s (k + 1) (fun j ↦ g (j + 1)) := by
      rw [← binE_add]
      congr 1
      funext j
      push_cast
      ring
    rw [binE, e, h1, h2]
    simp only [binE]
    push_cast
    ring

end LatinAsymptotics
