import LatinAsymptotics.Upper.RectStep
import LatinAsymptotics.GodsilMcKay

/-!
# Latin rectangles: the Godsil–McKay formula up to `exp (O(n ln (n / (n - k))))`

For `k + 3 ≤ n`,
`|ln L(k, n) - ln GM(k, n)| ≤ 137 n ln (n / (n - k))`,
where `GM` is the Godsil–McKay formula. In particular the error is at most `274 k` for
`k ≤ n / 2`, and `O(n)` for `k ≤ (1 - η) n`.

Each new row multiplies the number of rectangles by a factor that is bounded from below by the
Gurvits bound `rowBound` and from above by the dense row bound `log_L_succ_le_denseRow`; the two
differ from the ratio of consecutive Godsil–McKay values by `exp (O(n / d))`, `d = n - k`.
-/

open Finset

namespace LatinAsymptotics

/-- The Godsil–McKay formula for one more row. -/
theorem log_godsilMcKay_succ (k n : ℕ) (hk : k + 1 < n) :
    Real.log (godsilMcKay (k + 1) n) - Real.log (godsilMcKay k n)
      = Real.log n.factorial + n * (Real.log ((n - k : ℕ) : ℝ) - Real.log n)
        + (n : ℝ) / 2 * (Real.log ((n - k : ℕ) : ℝ) - Real.log ((n - (k + 1) : ℕ) : ℝ))
        - 1 / 2 := by
  rw [log_godsilMcKay (k + 1) n hk, log_godsilMcKay k n (by omega)]
  have hf : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * (n - (k + 1)).factorial := by
    have : n - k = (n - (k + 1)) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast
    ring_nf
  have h1 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have h2 : (0 : ℝ) < (n - (k + 1)).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [hf, Real.log_mul h1.ne' h2.ne']
  push_cast
  ring

/-- One more row, compared with the Godsil–McKay formula. -/
theorem abs_log_L_sub_succ (k n : ℕ) (hk : k + 4 ≤ n) (E : ℝ)
    (h : |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)| ≤ 137 * E) :
    |Real.log (Erdos725.L (k + 1) n : ℝ) - Real.log (godsilMcKay (k + 1) n)|
      ≤ 137 * (E + (n : ℝ) / ((n - k : ℕ) : ℝ)) := by
  have hΔ := log_godsilMcKay_succ k n (by omega)
  have hup := log_L_succ_le_denseRow (k := k) (n := n) (by omega)
  have hlo : Real.log (Erdos725.L k n : ℝ) + Real.log (rowBound n (n - k))
      ≤ Real.log (Erdos725.L (k + 1) n : ℝ) := by
    have hL : (0 : ℝ) < Erdos725.L k n := L_pos_of_le (by omega)
    have hR := rowBound_pos n (n - k) (by omega)
    rw [← Real.log_mul hL.ne' hR.ne']
    exact Real.log_le_log (mul_pos hL hR) (L_succ_ge n k (by omega))
  have hrb := log_rowBound_ge n (n - k) (by omega) (Nat.sub_le _ _)
  have hs1 := log_factorial_ge n (by omega)
  have hs2 := log_factorial_le n (by omega)
  unfold denseRow at hup
  have hcast : ((n - (k + 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
    rw [show n - (k + 1) = n - k - 1 by omega, Nat.cast_sub (by omega)]; simp
  rw [hcast] at hΔ
  have hD4 : (4 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n - k)
  have hDn : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  set D : ℝ := ((n - k : ℕ) : ℝ) with hDdef
  have hn : (0 : ℝ) < n := by linarith
  have hD : (0 : ℝ) < D := by linarith
  set x := Real.log D with hx
  set y := Real.log (D - 1) with hy
  set ℓ := Real.log (n : ℝ) with hℓ
  set t : ℝ := (n : ℝ) / D with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hD]; linarith
  have hxy1 : 1 / D ≤ x - y := by
    have := Real.log_le_sub_one_of_pos (show 0 < (D - 1) / D by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) hD.ne'] at this
    have e : (D - 1) / D - 1 = -(1 / D) := by field_simp; ring
    linarith
  have hxy2 : x - y ≤ 2 / D := by
    have := Real.log_le_sub_one_of_pos (show 0 < D / (D - 1) by apply div_pos <;> linarith)
    rw [Real.log_div hD.ne' (by linarith)] at this
    have e : D / (D - 1) - 1 = 1 / (D - 1) := by
      have : D - 1 ≠ 0 := by linarith
      field_simp; ring
    have e2 : 1 / (D - 1) ≤ 2 / D := by
      rw [div_le_div_iff₀ (by linarith) hD]; linarith
    linarith
  have hn1 : t ≤ n * (x - y) := by
    have := mul_le_mul_of_nonneg_left hxy1 hn.le
    rw [ht]; calc (n : ℝ) / D = n * (1 / D) := by ring
      _ ≤ _ := this
  have hn2 : n * (x - y) ≤ 2 * t := by
    have := mul_le_mul_of_nonneg_left hxy2 hn.le
    rw [ht]; calc (n : ℝ) * (x - y) ≤ n * (2 / D) := this
      _ = 2 * (n / D) := by ring
  have hℓx : ℓ - x ≤ t - 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / D by positivity)
    rwa [Real.log_div hn.ne' hD.ne'] at this
  have hxℓ : x ≤ ℓ := Real.log_le_log hD hDn
  have hnD : (n : ℝ) / (2 * D) = t / 2 := by rw [ht]; ring
  rw [hnD] at hrb
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- The harmonic sum is at most a logarithm. -/
theorem sum_div_le_log (n : ℕ) : ∀ k, k + 1 ≤ n →
    ∑ j ∈ range k, (n : ℝ) / ((n - j : ℕ) : ℝ)
      ≤ n * (Real.log n - Real.log ((n - k : ℕ) : ℝ))
  | 0, _ => by simp
  | k + 1, hk => by
    rw [sum_range_succ]
    have ih := sum_div_le_log n k (by omega)
    have hcast : ((n - (k + 1) : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
      rw [show n - (k + 1) = n - k - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have hD2 : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - k)
    set D : ℝ := ((n - k : ℕ) : ℝ)
    have hD : (0 : ℝ) < D := by linarith
    have hxy1 : 1 / D ≤ Real.log D - Real.log (D - 1) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (D - 1) / D by apply div_pos <;> linarith)
      rw [Real.log_div (by linarith) hD.ne'] at this
      have e : (D - 1) / D - 1 = -(1 / D) := by field_simp; ring
      linarith
    have := mul_le_mul_of_nonneg_left hxy1 (Nat.cast_nonneg n)
    have e : (n : ℝ) / D = n * (1 / D) := by ring
    rw [e]
    linarith

theorem abs_log_L_sub_le_sum (n : ℕ) : ∀ k, k + 3 ≤ n →
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)|
      ≤ 137 * ∑ j ∈ range k, (n : ℝ) / ((n - j : ℕ) : ℝ)
  | 0, _ => by
    have h1 : Erdos725.L 0 n = 1 := by
      unfold Erdos725.L
      have : Subsingleton (Rect 0 n) := ⟨fun a b ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
      have : Nonempty (Rect 0 n) := ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩⟩
      exact Nat.card_unique
    simp [h1, godsilMcKay]
  | k + 1, hk => by
    rw [sum_range_succ]
    exact abs_log_L_sub_succ k n (by omega) _ (abs_log_L_sub_le_sum n k (by omega))

/-- **The Godsil–McKay formula up to `exp (137 n ln (n / (n - k)))`**, for `k ≤ n - 3`. -/
theorem log_L_sub_log_godsilMcKay_le_log (k n : ℕ) (hk : k + 3 ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)|
      ≤ 137 * n * Real.log ((n : ℝ) / ((n : ℝ) - k)) := by
  have h1 := abs_log_L_sub_le_sum n k hk
  have h2 := sum_div_le_log n k (by omega)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hD : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) + 3 ≤ n := by exact_mod_cast hk
    linarith
  rw [Real.log_div hn.ne' hD.ne', ← Nat.cast_sub (by omega)]
  linarith

/-- For at most `n / 2` rows the error is linear in the number of rows. -/
theorem log_L_sub_log_godsilMcKay_le_linear (k n : ℕ) (hk : k + 3 ≤ n) (hk2 : 2 * k ≤ n) :
    |Real.log (Erdos725.L k n : ℝ) - Real.log (godsilMcKay k n)| ≤ 274 * k := by
  refine (log_L_sub_log_godsilMcKay_le_log k n hk).trans ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk2' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk2
  have hD : (0 : ℝ) < (n : ℝ) - k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := Real.log_le_sub_one_of_pos (div_pos hn hD)
  have e : (n : ℝ) / ((n : ℝ) - k) - 1 = k / ((n : ℝ) - k) := by field_simp; ring
  have h3 : (n : ℝ) * (k / ((n : ℝ) - k)) ≤ 2 * k := by
    rw [← mul_div_assoc, div_le_iff₀ hD]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have := mul_le_mul_of_nonneg_left (h.trans_eq e) hn.le
  linarith

end LatinAsymptotics
