import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import LatinAsymptotics.Upper.RandomOrder

/-!
# Guessing a function one value at a time

A `Guess` assigns to a point `u`, a set `R` of already revealed points and the revealed values a
sub-probability distribution on the value at `u`. Revealing the points in a fixed order and
multiplying the guessed probabilities gives a sub-probability distribution on all functions.
-/

open Finset

namespace LatinAsymptotics

variable {C S : Type*} [Fintype C] [DecidableEq C] [Fintype S]

/-- A rule guessing `σ u` from the values of `σ` on a set `R`. -/
structure Guess (C S : Type*) [Fintype S] where
  /-- `ρ u R σ w`: the probability of `σ u = w` given `σ` on `R`. -/
  ρ : C → Finset C → (C → S) → S → ℝ
  nonneg : ∀ u R σ w, 0 ≤ ρ u R σ w
  sum_le : ∀ u R σ, ∑ w, ρ u R σ w ≤ 1
  congr : ∀ u R σ σ', (∀ c ∈ R, σ c = σ' c) → ρ u R σ = ρ u R σ'

/-- The probability that the guess assigns to `σ` when the points of `l` are revealed in order,
after the points of `R`. -/
def Guess.seqProb (g : Guess C S) : Finset C → List C → (C → S) → ℝ
  | _, [], _ => 1
  | R, a :: l, σ => g.ρ a R σ (σ a) * g.seqProb (insert a R) l σ

omit [Fintype C] in
theorem Guess.seqProb_nonneg (g : Guess C S) : ∀ (R : Finset C) (l : List C) (σ : C → S),
    0 ≤ g.seqProb R l σ
  | _, [], _ => zero_le_one
  | _, _ :: l, σ => mul_nonneg (g.nonneg _ _ _ _) (g.seqProb_nonneg _ l σ)

/-- Averaging over the value at one point. -/
theorem card_mul_sum_eq_sum_update (a : C) (L : (C → S) → ℝ) :
    (Fintype.card S : ℝ) * ∑ τ, L τ = ∑ σ : C → S, ∑ w, L (Function.update σ a w) := by
  let e : (C → S) × S ≃ (C → S) × S :=
    { toFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      invFun := fun p ↦ (Function.update p.1 a p.2, p.1 a)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  rw [← Fintype.sum_prod_type (f := fun p : (C → S) × S ↦ L (Function.update p.1 a p.2))]
  have h := Equiv.sum_comp e (fun p : (C → S) × S ↦ L p.1)
  simp only [e, Equiv.coe_fn_mk] at h
  rw [h, Fintype.sum_prod_type]
  simp [mul_sum]

theorem Guess.sum_seqProb_le (g : Guess C S) : ∀ (l : List C) (R : Finset C),
    (∀ a ∈ l, a ∉ R) → l.Nodup → ∀ G : (C → S) → ℝ, (∀ σ, 0 ≤ G σ) →
      (∀ σ σ', (∀ c ∈ R, σ c = σ' c) → G σ = G σ') →
      (Fintype.card S : ℝ) ^ l.length * ∑ σ, G σ * g.seqProb R l σ ≤ ∑ σ, G σ
  | [], R, _, _, G, _, _ => by simp [Guess.seqProb]
  | a :: l, R, hR, hnd, G, hG, hGc => by
    have haR : a ∉ R := hR a (List.mem_cons_self)
    have hnd' := List.nodup_cons.1 hnd
    -- sum out the later points first
    have ih := g.sum_seqProb_le l (insert a R)
      (fun b hb hbR ↦ by
        rcases mem_insert.1 hbR with rfl | h
        · exact hnd'.1 hb
        · exact hR b (List.mem_cons_of_mem _ hb) h)
      hnd'.2 (fun σ ↦ G σ * g.ρ a R σ (σ a)) (fun σ ↦ mul_nonneg (hG σ) (g.nonneg _ _ _ _))
      (fun σ σ' h ↦ by
        have hR' : ∀ c ∈ R, σ c = σ' c := fun c hc ↦ h c (mem_insert_of_mem hc)
        rw [hGc σ σ' hR', g.congr a R σ σ' hR', h a (mem_insert_self a R)])
    have hstep : (Fintype.card S : ℝ) * ∑ σ, G σ * g.ρ a R σ (σ a) ≤ ∑ σ, G σ := by
      rw [card_mul_sum_eq_sum_update a]
      refine sum_le_sum fun σ _ ↦ ?_
      have hupd : ∀ w, ∀ c ∈ R, Function.update σ a w c = σ c := fun w c hc ↦
        Function.update_of_ne (fun h : c = a ↦ haR (by rw [← h]; exact hc)) _ _
      calc ∑ w, G (Function.update σ a w)
              * g.ρ a R (Function.update σ a w) (Function.update σ a w a)
          = ∑ w, G σ * g.ρ a R σ w := by
            refine sum_congr rfl fun w _ ↦ ?_
            rw [hGc _ σ (hupd w), g.congr a R _ σ (hupd w), Function.update_self]
        _ = G σ * ∑ w, g.ρ a R σ w := by rw [mul_sum]
        _ ≤ G σ := mul_le_of_le_one_right (hG σ) (g.sum_le a R σ)
    have hc : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
    calc (Fintype.card S : ℝ) ^ (a :: l).length * ∑ σ, G σ * g.seqProb R (a :: l) σ
        = (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) ^ l.length
            * ∑ σ, G σ * g.ρ a R σ (σ a) * g.seqProb (insert a R) l σ) := by
          rw [List.length_cons, pow_succ]
          simp only [Guess.seqProb, mul_assoc]
          ring
      _ ≤ (Fintype.card S : ℝ) * ∑ σ, G σ * g.ρ a R σ (σ a) := mul_le_mul_of_nonneg_left ih hc
      _ ≤ _ := hstep

/-- Revealing all points in some order gives a sub-probability distribution. -/
theorem Guess.sum_seqProb_le_one (g : Guess C S) (l : List C) (hnd : l.Nodup)
    (hl : l.length = Fintype.card C) : ∑ σ, g.seqProb ∅ l σ ≤ 1 := by
  have h := g.sum_seqProb_le l ∅ (fun a _ ↦ notMem_empty a) hnd (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
  simp only [one_mul, sum_const, card_univ, Fintype.card_pi, prod_const, nsmul_eq_mul,
    mul_one, Nat.cast_pow] at h
  rw [hl] at h
  rcases Nat.eq_zero_or_pos (Fintype.card S) with h0 | hpos
  · rcases Nat.eq_zero_or_pos (Fintype.card C) with hC | hC
    · have : l = [] := List.length_eq_zero_iff.1 (hl.trans hC)
      subst this
      have : IsEmpty C := Fintype.card_eq_zero_iff.1 hC
      simp [Guess.seqProb]
    · have : IsEmpty S := Fintype.card_eq_zero_iff.1 h0
      have : Nonempty C := Fintype.card_pos_iff.1 hC
      have : IsEmpty (C → S) := ⟨fun σ ↦ isEmptyElim (σ (Classical.arbitrary C))⟩
      simp
  · have hp : (0 : ℝ) < (Fintype.card S : ℝ) ^ Fintype.card C := by positivity
    exact le_of_mul_le_mul_left (by linarith) hp

omit [Fintype C] in
theorem Guess.seqProb_pos (g : Guess C S) (σ : C → S)
    (hpos : ∀ u R, u ∉ R → 0 < g.ρ u R σ (σ u)) : ∀ (l : List C) (R : Finset C),
    (∀ a ∈ l, a ∉ R) → l.Nodup → 0 < g.seqProb R l σ
  | [], _, _, _ => one_pos
  | a :: l, R, hR, hnd => by
    have hnd' := List.nodup_cons.1 hnd
    refine mul_pos (hpos a R (hR a List.mem_cons_self)) (g.seqProb_pos σ hpos l _ ?_ hnd'.2)
    intro b hb hbR
    rcases mem_insert.1 hbR with rfl | h
    · exact hnd'.1 hb
    · exact hR b (List.mem_cons_of_mem _ hb) h

omit [Fintype C] in
/-- The logarithm of the sequential probability, point by point. -/
theorem Guess.log_seqProb (g : Guess C S) (σ : C → S)
    (hpos : ∀ u R, u ∉ R → 0 < g.ρ u R σ (σ u)) : ∀ (l : List C) (R : Finset C),
    (∀ a ∈ l, a ∉ R) → l.Nodup →
      Real.log (g.seqProb R l σ)
        = ∑ u ∈ l.toFinset, Real.log (g.ρ u (R ∪ before u l) σ (σ u))
  | [], _, _, _ => by simp [Guess.seqProb]
  | a :: l, R, hR, hnd => by
    have hnd' := List.nodup_cons.1 hnd
    have haR : a ∉ R := hR a List.mem_cons_self
    have hR' : ∀ b ∈ l, b ∉ insert a R := by
      intro b hb hbR
      rcases mem_insert.1 hbR with rfl | h
      · exact hnd'.1 hb
      · exact hR b (List.mem_cons_of_mem _ hb) h
    rw [Guess.seqProb, Real.log_mul (hpos a R haR).ne' (g.seqProb_pos σ hpos l _ hR' hnd'.2).ne',
      g.log_seqProb σ hpos l _ hR' hnd'.2, List.toFinset_cons,
      sum_insert (fun h ↦ hnd'.1 (List.mem_toFinset.1 h))]
    congr 1
    · simp [before]
    · refine sum_congr rfl fun u hu ↦ ?_
      have hua : a ≠ u := fun h ↦ hnd'.1 (h ▸ List.mem_toFinset.1 hu)
      have : R ∪ before u (a :: l) = insert a R ∪ before u l := by
        simp only [before, if_neg hua]
        ext x
        simp only [mem_union, mem_insert]
        tauto
      rw [this]

end LatinAsymptotics
