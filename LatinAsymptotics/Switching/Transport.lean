import LatinAsymptotics.Switching.Orbit

/-!
# Transport of events under symmetries

Permutations that move given free indices to given free indices, and the behaviour of chains
and links under a symmetry.
-/

open Finset

namespace LatinAsymptotics.Switching

variable {m n : ℕ}

/-- Permutations that fix the first `J` indices are compatible. -/
theorem compat_of_fix {J : ℕ} {π π' : Equiv.Perm (Fin n)} (h : ∀ i : Fin n, i.val < J → π i = i)
    (h' : ∀ i : Fin n, i.val < J → π' i = i) : Compat J π π' := fun i hi ↦
  ⟨by rw [h i hi]; exact hi, by rw [h i hi, h' i hi]⟩

/-- A permutation fixing the first `J` indices that moves `a i` to `b i` for `i < k`. -/
theorem exists_perm_fix (J : ℕ) (a b : ℕ → Fin n) (k : ℕ)
    (ha : ∀ i < k, J ≤ (a i).val) (hb : ∀ i < k, J ≤ (b i).val)
    (ia : ∀ i < k, ∀ j < k, a i = a j → i = j) (ib : ∀ i < k, ∀ j < k, b i = b j → i = j) :
    ∃ π : Equiv.Perm (Fin n), (∀ x : Fin n, x.val < J → π x = x) ∧ ∀ i < k, π (a i) = b i := by
  induction k with
  | zero => exact ⟨1, fun _ _ ↦ rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨π, h1, h2⟩ := ih (fun i hi ↦ ha i (by omega)) (fun i hi ↦ hb i (by omega))
      (fun i hi j hj ↦ ia i (by omega) j (by omega))
      (fun i hi j hj ↦ ib i (by omega) j (by omega))
    have hπ : J ≤ (π (a k)).val := by
      by_contra hlt
      have h3 := h1 (π (a k)) (by omega)
      have h4 : π (a k) = a k := π.injective h3
      rw [h4] at hlt
      exact hlt (ha k (by omega))
    refine ⟨Equiv.swap (π (a k)) (b k) * π, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Equiv.Perm.mul_apply, h1 x hx]
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; omega)
        (by rintro rfl; have := hb k (by omega); omega)
    · rw [Equiv.Perm.mul_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [h2 i h]
        apply Equiv.swap_apply_of_ne_of_ne
        · rw [← h2 i h]
          intro e
          have := ia i (by omega) k (by omega) (π.injective e)
          omega
        · intro e
          have := ib i (by omega) k (by omega) e
          omega
      · exact Equiv.swap_apply_left _ _

theorem isLatin_act (π π' : Equiv.Perm (Fin n)) {R : PRect m n} (hR : IsLatin R) :
    IsLatin (act π π' R) := fun c a b hab ↦ hR (π⁻¹ c) (by simpa [act] using hab)

theorem act_apply (π π' : Equiv.Perm (Fin n)) (R : PRect m n) (r : Fin m) (c : Fin n) :
    act π π' R r (π c) = π' (R r c) := by
  simp [act]

variable {π π' : Equiv.Perm (Fin n)} {R : PRect m n} {c c' : Fin n}

theorem isEnd_act {r : Fin m} : IsEnd (act π π' R) (π c) (π c') r ↔ IsEnd R c c' r := by
  simp only [IsEnd, act_apply, π'.injective.eq_iff]

theorem isStart_act {r : Fin m} : IsStart (act π π' R) (π c) (π c') r ↔ IsStart R c c' r := by
  simp only [IsStart, act_apply, π'.injective.eq_iff]

theorem nxt_act (hR : IsLatin R) (r : Fin m) :
    nxt (act π π' R) (π c) (π c') r = nxt R c c' r := by
  by_cases he : IsEnd R c c' r
  · rw [nxt_of_isEnd he, nxt_of_isEnd (isEnd_act.mpr he)]
  · apply nxt_eq_of_eq (isLatin_act π π' hR)
    rw [act_apply, act_apply, nxt_spec he]

theorem endRow_act (hR : IsLatin R) (r : Fin m) :
    endRow (act π π' R) (π c) (π c') r = endRow R c c' r := by
  have : nxt (act π π' R) (π c) (π c') = nxt R c c' := funext (nxt_act hR)
  rw [endRow, endRow, this]

theorem link_act (hR : IsLatin R) {s g : Fin n} :
    Link (act π π' R) (π c) (π c') (π' s) (π' g) ↔ Link R c c' s g := by
  simp only [Link, act_apply, endRow_act hR, π'.injective.eq_iff, isStart_act]

end LatinAsymptotics.Switching
