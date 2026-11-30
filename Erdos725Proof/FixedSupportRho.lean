import Erdos725Proof.FixedSupportDummy
import Erdos725Proof.FixedSupportNS

/-!
# The sequence `ρ_r` of Lemma `lem:M` (paper, Section 7)

Quantitative bounds for `dummyRho n d u σ`, for `θ = σ/d ≤ 1/4` and `κ = (n - u)/n = K/n`:

* `dummyRho_le_exp`: `ρ_r ≤ exp(-κ r)` (bound (a) of the paper);
* `sum_dummyRho_le`: `∑_{1 ≤ r < L} ρ_r ≤ 1/d + 8 θ² + 3/K` (bound (b) of the paper, which has
  `(K/n)(1/d + 8 θ²) + 3/K`);
* `nsEps_le_of_exp`: the resulting bound for the error term `nsEps` of Lemma `lem:NS`.
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {n u d : ℕ} {σ : ℝ}

theorem alpha0_mul_sigma (hn : 0 < n) (hd : 0 < d) :
    alpha0 n d u * σ = (((n : ℝ) - u) / n) * (σ / d) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  unfold alpha0
  field_simp

theorem exp_neg_one_ge : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [mul_pos (sub_pos.mpr h2) (Real.exp_pos (-1))]

/-- Bound (a): `ρ_r ≤ exp(-(K/n) r)`. -/
theorem dummyRho_le_exp (hn : 0 < n) (hd : 0 < d) (hun : u ≤ n) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ d / 4) (r : ℕ) :
    dummyRho n d u σ r ≤ Real.exp (-(((n : ℝ) - u) / n) * r) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hu' : (u : ℝ) ≤ n := by exact_mod_cast hun
  set κ : ℝ := ((n : ℝ) - u) / n with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hn'.le
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hn']; linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have hθ0 : 0 ≤ σ / d := div_nonneg hσ0 hd'.le
  have hθ : σ / d ≤ 1 / 4 := by rw [div_le_iff₀ hd']; linarith
  have hq : max ((u : ℝ) / n) (alpha0 n d u * σ) ≤ Real.exp (-κ) := by
    refine max_le ?_ ?_
    · have : (u : ℝ) / n = -κ + 1 := by rw [hκ]; field_simp; ring
      rw [this]
      exact Real.add_one_le_exp _
    · rw [alpha0_mul_sigma hn hd, ← hκ]
      calc κ * (σ / d) ≤ 1 * (1 / 4) := mul_le_mul hκ1 hθ hθ0 zero_le_one
        _ ≤ Real.exp (-1) := by rw [one_mul]; exact exp_neg_one_ge
        _ ≤ Real.exp (-κ) := Real.exp_le_exp.mpr (by linarith)
  refine (min_le_left _ _).trans ?_
  rw [show -κ * (r : ℝ) = r * (-κ) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (le_max_of_le_left (by positivity)) hq r

theorem rho_sum_arith {κ θ D hm N K : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1 / 4) (hD : 0 < D) (hhm : (1 - κ) * hm ^ 2 ≤ 1 / N) (hN : 0 < N)
    (hK : 0 < K) (hKN : K ≤ κ * N) :
    (1 - κ) * ((1 - κ) + κ * θ / (1 - κ * θ)) < 1 ∧
    κ / D + (κ * θ) ^ 2 / (1 - κ * θ)
      + (1 - κ) * (hm + κ * θ / (1 - κ * θ)) ^ 2
        / (1 - (1 - κ) * ((1 - κ) + κ * θ / (1 - κ * θ)))
      ≤ 1 / D + 8 * θ ^ 2 + 3 / K := by
  set θ' := κ * θ with hθ'
  have h0 : 0 ≤ θ' := mul_nonneg hκ0.le hθ0
  have h1 : θ' ≤ κ / 4 := by rw [hθ']; nlinarith
  have h1' : θ' ≤ θ := by rw [hθ']; nlinarith
  have h2 : (3 / 4 : ℝ) ≤ 1 - θ' := by linarith
  have h2p : (0 : ℝ) < 1 - θ' := by linarith
  set t := θ' / (1 - θ') with ht
  have ht0 : 0 ≤ t := div_nonneg h0 h2p.le
  have ht1 : t ≤ 4 / 3 * θ' := by
    rw [ht, div_le_iff₀ h2p]; nlinarith
  have ht2 : t ≤ κ / 3 := by linarith
  have hk : 0 ≤ 1 - κ := by linarith
  have hden : 2 * κ / 3 ≤ 1 - (1 - κ) * ((1 - κ) + t) := by
    nlinarith [mul_nonneg hκ0.le (add_nonneg hk ht0)]
  have hdenp : 0 < 1 - (1 - κ) * ((1 - κ) + t) := by linarith
  refine ⟨by linarith, ?_⟩
  have ht3 : t ^ 2 ≤ 16 / 9 * (κ * θ ^ 2) := by
    have : t ^ 2 ≤ (4 / 3 * θ') ^ 2 := pow_le_pow_left₀ ht0 ht1 2
    have h5 : θ' ^ 2 ≤ κ * θ ^ 2 := by
      rw [hθ']; nlinarith [mul_nonneg hκ0.le (sq_nonneg θ), mul_nonneg hk (mul_nonneg hκ0.le (sq_nonneg θ))]
    nlinarith
  have hnum : (1 - κ) * (hm + t) ^ 2 ≤ 2 / N + 2 * t ^ 2 := by
    have a1 : (hm + t) ^ 2 ≤ 2 * hm ^ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (hm - t)]
    have a2 : (1 - κ) * (hm + t) ^ 2 ≤ (1 - κ) * (2 * hm ^ 2 + 2 * t ^ 2) :=
      mul_le_mul_of_nonneg_left a1 hk
    have a3 : (1 - κ) * t ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have a4 : 2 / N = 2 * (1 / N) := by ring
    nlinarith
  have hfrac : (1 - κ) * (hm + t) ^ 2 / (1 - (1 - κ) * ((1 - κ) + t))
      ≤ 3 / K + 16 / 3 * θ ^ 2 := by
    rw [div_le_iff₀ hdenp]
    have b1 : 3 / K * (2 * κ / 3) ≥ 2 / N := by
      rw [ge_iff_le, div_le_iff₀ hN, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hK]
      nlinarith
    have b2 : 16 / 3 * θ ^ 2 * (2 * κ / 3) ≥ 2 * t ^ 2 := by nlinarith
    have b3 : 0 ≤ 3 / K + 16 / 3 * θ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hden b3]
  have hsq : θ' ^ 2 / (1 - θ') ≤ 4 / 3 * θ ^ 2 := by
    rw [div_le_iff₀ h2p]
    have : θ' ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ h0 h1' 2
    nlinarith [sq_nonneg θ]
  have hα : κ / D ≤ 1 / D := div_le_div_of_nonneg_right hκ1 hD.le
  linarith [sq_nonneg θ]

/-- Bound (b): `∑_{1 ≤ r < L} ρ_r ≤ 1/d + 8 θ² + 3/K`, `θ = σ/d ≤ 1/4`, `K = n - u`. -/
theorem sum_dummyRho_le (hd : 0 < d) (hu : 0 < u) (hun : u < n) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ d / 4) (L : ℕ) :
    ∑ r ∈ Ico 1 L, dummyRho n d u σ r
      ≤ 1 / (d : ℝ) + 8 * (σ / d) ^ 2 + 3 / ((n : ℝ) - u) := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  have hu0 : (0 : ℝ) < u := by positivity
  have hu' : (u : ℝ) < n := by exact_mod_cast hun
  set κ : ℝ := ((n : ℝ) - u) / n with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hn'
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one hn']; linarith
  have hθ0 : 0 ≤ σ / d := div_nonneg hσ0 hd'.le
  have hθ : σ / d ≤ 1 / 4 := by rw [div_le_iff₀ hd']; linarith
  have hun' : (u : ℝ) / n = 1 - κ := by rw [hκ]; field_simp; ring
  have hα : alpha0 n d u = κ / d := by rw [hκ]; unfold alpha0; field_simp
  have hnorm := dummyNorm_sq (u := u) hn
  have hnp := dummyNorm_pos hn hu
  have hhm : (1 - κ) * (1 / dummyNorm n u) ^ 2 ≤ 1 / ((n : ℝ) + u) := by
    rw [← hun', div_pow, one_pow, sq, hnorm]
    apply le_of_eq
    field_simp
  obtain ⟨hlt, hle⟩ := rho_sum_arith (D := d) (hm := 1 / dummyNorm n u) (N := (n : ℝ) + u)
    (K := (n : ℝ) - u) hκ0 hκ1 hθ0 hθ hd' hhm (by positivity) (by linarith)
    (by rw [hκ, div_mul_eq_mul_div, le_div_iff₀ hn']; nlinarith)
  have hθ'0 : 0 ≤ alpha0 n d u * σ := by
    rw [alpha0_mul_sigma hn hd]; exact mul_nonneg hκ0.le hθ0
  have hθ'1 : alpha0 n d u * σ < 1 := by
    rw [alpha0_mul_sigma hn hd, ← hκ]; nlinarith
  have habs : |(-((u : ℝ) / n))| = 1 - κ := by
    rw [abs_neg, abs_of_nonneg (by positivity), hun']
  have h := sum_wSeq_le (lam := -((u : ℝ) / n)) (g0 := (u : ℝ) / n) (hm := 1 / dummyNorm n u)
    (α := alpha0 n d u) hθ'0 hθ'1 (by positivity) (by positivity) (by rw [hα]; positivity)
    (by rw [habs, hun', alpha0_mul_sigma hn hd, ← hκ]; exact hlt) L
  refine (sum_le_sum fun r _ ↦ min_le_right _ _).trans (h.trans ?_)
  rw [habs, hun', alpha0_mul_sigma hn hd, ← hκ, hα]
  exact hle

/-- The error term of Lemma `lem:NS` for a sequence with `ρ_r ≤ exp(-κ r)` and
`∑_{1 ≤ r < L} ρ_r ≤ Sg`. -/
theorem nsEps_le_of_exp {N κ Sg : ℝ} {ρ : ℕ → ℝ} (hN : 0 ≤ N) (hρ0 : ∀ r, 0 ≤ ρ r)
    (hρ : ∀ r, ρ r ≤ Real.exp (-κ * r)) (hS : ∀ L, ∑ k ∈ Ico 1 L, ρ k ≤ Sg) (z L : ℕ) :
    nsEps N ρ z L ≤ N * Real.exp (-κ * L)
      + (L + z) * (L / N + 2 * Sg + N * (L * Real.exp (-κ * L))) := by
  have h1 : ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) ≤ L * Real.exp (-κ * L) := by
    calc ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) ≤ ∑ _k ∈ Ico 1 L, Real.exp (-κ * L) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hk' := mem_Ico.mp hk
          have e : Real.exp (-κ * L) = Real.exp (-κ * k) * Real.exp (-κ * (L - k : ℕ)) := by
            rw [← Real.exp_add, Nat.cast_sub hk'.2.le]; ring_nf
          rw [e]
          exact mul_le_mul (hρ k) (hρ _) (hρ0 _) (Real.exp_pos _).le
      _ = ((L - 1 : ℕ) : ℝ) * Real.exp (-κ * L) := by simp
      _ ≤ L * Real.exp (-κ * L) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le L 1) (Real.exp_pos _).le
  unfold nsEps
  have h2 := hS L
  have h3 := hρ L
  have hLz : (0 : ℝ) ≤ (L : ℝ) + z := by positivity
  have h4 : N * ρ L ≤ N * Real.exp (-κ * L) := mul_le_mul_of_nonneg_left h3 hN
  have h5 : N * ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) ≤ N * (L * Real.exp (-κ * L)) :=
    mul_le_mul_of_nonneg_left h1 hN
  have h6 := mul_le_mul_of_nonneg_left
    (show (L : ℝ) / N + 2 * ∑ k ∈ Ico 1 L, ρ k + N * ∑ k ∈ Ico 1 L, ρ k * ρ (L - k)
      ≤ L / N + 2 * Sg + N * (L * Real.exp (-κ * L)) by linarith) hLz
  linarith

end Erdos725Proof.FixedSupport
