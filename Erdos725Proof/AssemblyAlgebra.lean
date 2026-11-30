import Erdos725Proof.AssemblyInputs

/-!
# The algebraic identity of the final deduction

`closedForm_mul_closedForm`: identity `eq:alg` of the paper,
$\Phi(d,n)\,\Phi(n-d,n)=e^{5/6-n/2}\frac{(n!)^{3n}}{(n^2)!}\cdot
\binom nd^{2n}\binom{n^2}{nd}^{-1}e^{-1/2}$ for `d ≤ n`, `n ≥ 1`.
-/

namespace Erdos725Proof

open Erdos725Target

theorem squareForm_pos (n : ℕ) : 0 < squareForm n := by
  unfold squareForm
  positivity

theorem regForm_pos {n d : ℕ} (hd : d ≤ n) : 0 < regForm n d := by
  have h1 : 0 < n.choose d := Nat.choose_pos hd
  have h2 : 0 < (n * n).choose (n * d) := Nat.choose_pos (Nat.mul_le_mul_left n hd)
  unfold regForm regMain
  positivity

/-- **Identity `eq:alg`.** `Φ(d,n) Φ(n-d,n) = X(n) · C(n,d)^{2n} C(n²,nd)^{-1} e^{-1/2}`. -/
theorem closedForm_mul_closedForm {n d : ℕ} (hd : d ≤ n) (hn : 0 < n) :
    closedForm d n * closedForm (n - d) n = squareForm n * regForm n d := by
  have hsub : n - (n - d) = d := Nat.sub_sub_self hd
  have hmul : n * n - n * d = (n - d) * n := by
    rw [← Nat.mul_sub, Nat.mul_comm]
  have hle : n * d ≤ n * n := Nat.mul_le_mul_left n hd
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : Real.exp (-(d : ℝ) / 2 + d / (3 * (n : ℝ)))
      * Real.exp (-((n - d : ℕ) : ℝ) / 2 + ((n - d : ℕ) : ℝ) / (3 * (n : ℝ)))
      = Real.exp (5 / 6 - (n : ℝ) / 2) * Real.exp (-1 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub hd]
    congr 1
    field_simp
    ring
  have hpow : (n.factorial : ℝ) ^ d * (n.factorial : ℝ) ^ (n - d) * (n.factorial : ℝ) ^ (2 * n)
      = (n.factorial : ℝ) ^ (3 * n) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold closedForm squareForm regForm regMain
  rw [hsub, Nat.cast_choose ℝ hd, Nat.cast_choose ℝ hle, hmul, ← hpow, div_pow, div_pow, div_pow,
    mul_pow]
  have ha : (0 : ℝ) < n.factorial := by positivity
  have hb : (0 : ℝ) < d.factorial := by positivity
  have hc : (0 : ℝ) < (n - d).factorial := by positivity
  have hP : (0 : ℝ) < (n * d).factorial := by positivity
  have hQ : (0 : ℝ) < ((n - d) * n).factorial := by positivity
  have hT : (0 : ℝ) < (n * n).factorial := by positivity
  rw [mul_comm d n]
  generalize (n.factorial : ℝ) ^ (2 * n) = u
  generalize (n.factorial : ℝ) ^ d = z₁
  generalize (n.factorial : ℝ) ^ (n - d) = z₂
  have hv : (0 : ℝ) < (d.factorial : ℝ) ^ (2 * n) := by positivity
  have hw : (0 : ℝ) < ((n - d).factorial : ℝ) ^ (2 * n) := by positivity
  generalize hE₁ : Real.exp (-(d : ℝ) / 2 + d / (3 * (n : ℝ))) = E₁ at hexp
  generalize hE₂ : Real.exp (-((n - d : ℕ) : ℝ) / 2 + ((n - d : ℕ) : ℝ) / (3 * (n : ℝ))) = E₂
    at hexp
  generalize Real.exp (5 / 6 - (n : ℝ) / 2) = E at hexp
  generalize Real.exp (-1 / 2) = E' at hexp
  generalize (d.factorial : ℝ) ^ (2 * n) = v at hv
  generalize ((n - d).factorial : ℝ) ^ (2 * n) = w at hw
  generalize ((n * d).factorial : ℝ) = P at hP
  generalize (((n - d) * n).factorial : ℝ) = Q at hQ
  generalize ((n * n).factorial : ℝ) = T at hT
  have key : z₁ * (u / w) * Q / T * E₁ * (z₂ * (u / v) * P / T * E₂)
      = z₁ * z₂ * u * u * P * Q / (v * w * T * T) * (E₁ * E₂) := by
    field_simp
  rw [key, hexp]
  field_simp

end Erdos725Proof
