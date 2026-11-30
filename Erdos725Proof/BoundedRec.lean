import Erdos725Proof.BoundedOdds

/-!
# The recursion for `Λ_h` (Section 4, Theorem 4.4)

With `h̄ = n - h`, `ψ = 2h̄/(h - 1)` (`psi`), `κ` and `K_h` as in `BoundedOdds.lean`, and
`Λ' ≥ Λ_{h-2}`:

* `rec_core`: if `v ≤ u`, then `(1 - 2ψ + (Λ' - 1)/K_h)(u + w) ≤ Λ'(v + w)`.
* `recBound n h Λ' = (h + 1)/(h - 1) · Λ'/(1 - 2ψ + (Λ' - 1)/K_h)`.
* `switchBound_rec`, `Lam_le_rec`: **Theorem 4.4**, `Λ_h ≤ recBound n h Λ'`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- `ψ = 2 h̄ / (h - 1)`, `h̄ = n - h`. -/
noncomputable def psi (n h : ℕ) : ℝ := 2 * ((n : ℝ) - h) / ((h : ℝ) - 1)

/-- The bound of Theorem 4.4: `(h + 1)/(h - 1) · Λ' / (1 - 2ψ + (Λ' - 1)/K_h)`. -/
noncomputable def recBound (n h : ℕ) (Λ' : ℝ) : ℝ :=
  ((h : ℝ) + 1) / ((h : ℝ) - 1) * (Λ' / (1 - 2 * psi n h + (Λ' - 1) / Kh n h Λ'))

theorem one_le_Kh {h : ℕ} (hn : h ≤ n) {Λ' : ℝ} (hΛ : 0 ≤ Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - h) - 5) : 1 ≤ Kh n h Λ' := by
  have hκ := kappa_nonneg hn hΛ hpos
  unfold Kh
  nlinarith [mul_nonneg hΛ (sq_nonneg (1 + kappa n h Λ')), mul_nonneg hκ hκ]

/-- The key inequality in the proof of Theorem 4.4: if `v ≤ u`, then
`(1 - 2ψ + (Λ' - 1)/K_h)(u + w) ≤ Λ'(v + w)`. -/
theorem rec_core {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5)
    (hvu : vMass k G a b x y ≤ uMass k G a b x y) :
    (1 - 2 * psi n (k + 2) + (Λ' - 1) / Kh n (k + 2) Λ') *
        ((uMass k G a b x y : ℝ) + wMass k G a b x y)
      ≤ Λ' * ((vMass k G a b x y : ℝ) + wMass k G a b x y) := by
  have hkn : k + 2 ≤ n := (hs.lt_of_isRegular hG).le
  have hK := one_le_Kh hkn hΛ.nonneg hpos
  have hz := cor_z hG hs hΛ hpos
  have hα := (cor_alpha_mul hs hΛ).2
  have h1 := hΛ.one_le
  set u : ℝ := (uMass k G a b x y : ℝ)
  set v : ℝ := (vMass k G a b x y : ℝ)
  set w : ℝ := (wMass k G a b x y : ℝ)
  set K := Kh n (k + 2) Λ'
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hw : 0 ≤ w := Nat.cast_nonneg _
  have hvu' : v ≤ u := Nat.cast_le.mpr hvu
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hhb : (0 : ℝ) ≤ (n : ℝ) - ((k : ℝ) + 2) := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    push_cast at this
    linarith
  have hψ : psi n (k + 2) * ((k : ℝ) + 1) = 2 * ((n : ℝ) - ((k : ℝ) + 2)) := by
    unfold psi
    push_cast
    rw [show (k : ℝ) + 2 - 1 = (k : ℝ) + 1 by ring, div_mul_cancel₀ _ hk1.ne']
  have hψ0 : 0 ≤ psi n (k + 2) := by
    have : 0 ≤ psi n (k + 2) * ((k : ℝ) + 1) := by rw [hψ]; linarith
    exact nonneg_of_mul_nonneg_left this hk1
  set ψ := psi n (k + 2)
  have key1 : u ≤ Λ' * v + 2 * (ψ * u) := by
    have h2 : ((k : ℝ) + 1) * u ≤ ((k : ℝ) + 1) * (Λ' * v + 2 * (ψ * u)) := by
      calc ((k : ℝ) + 1) * u
          ≤ ((k : ℝ) + 1) * Λ' * v + 2 * ((n : ℝ) - ((k : ℝ) + 2)) * (u + v) := hα
        _ ≤ ((k : ℝ) + 1) * Λ' * v + 2 * ((n : ℝ) - ((k : ℝ) + 2)) * (u + u) := by
            have := mul_le_mul_of_nonneg_left (show u + v ≤ u + u by linarith)
              (show (0 : ℝ) ≤ 2 * ((n : ℝ) - ((k : ℝ) + 2)) by linarith)
            linarith
        _ = ((k : ℝ) + 1) * (Λ' * v + 2 * (ψ * u)) := by rw [← hψ]; ring
    exact le_of_mul_le_mul_left h2 hk1
  have key2 : (Λ' - 1) / K * (u + w) ≤ (Λ' - 1) * w := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hz (show (0 : ℝ) ≤ Λ' - 1 by linarith)
    linarith
  have key3 : 0 ≤ ψ * w := mul_nonneg hψ0 hw
  have e : (1 - 2 * ψ + (Λ' - 1) / K) * (u + w)
      = u + w - 2 * (ψ * u) - 2 * (ψ * w) + (Λ' - 1) / K * (u + w) := by ring
  rw [e]
  linarith

/-- **Theorem 4.4** (recursion). Let `h = k + 2 ≤ n`, `h̄ = n - h`, `ψ = 2h̄/(h - 1)`,
`n - 3h̄ - 5 > 0`, `Λ' ≥ Λ_{h-2}` (in the form `SwitchBound n k Λ'`), and `κ`, `K_h` as in
Lemma 4.2. If `1 - 2ψ + (Λ' - 1)/K_h > 0`, then
`Λ_h ≤ (h + 1)/(h - 1) · Λ'/(1 - 2ψ + (Λ' - 1)/K_h)`. -/
theorem switchBound_rec (hkn : k + 2 ≤ n) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5)
    (hden : 0 < 1 - 2 * psi n (k + 2) + (Λ' - 1) / Kh n (k + 2) Λ') :
    SwitchBound n (k + 2) (recBound n (k + 2) Λ') := by
  have h1 := hΛ.one_le
  have hK := one_le_Kh hkn hΛ.nonneg hpos
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hψ0 : 0 ≤ psi n (k + 2) := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    unfold psi
    push_cast at this ⊢
    exact div_nonneg (by linarith) (by linarith)
  have hrec : recBound n (k + 2) Λ' = ((k : ℝ) + 3) / ((k : ℝ) + 1) *
      (Λ' / (1 - 2 * psi n (k + 2) + (Λ' - 1) / Kh n (k + 2) Λ')) := by
    unfold recBound
    push_cast
    congr 2 <;> ring
  set den := 1 - 2 * psi n (k + 2) + (Λ' - 1) / Kh n (k + 2) Λ' with hden'
  have hone : 1 ≤ recBound n (k + 2) Λ' := by
    rw [hrec]
    have hd : den ≤ Λ' := by
      have : (Λ' - 1) / Kh n (k + 2) Λ' ≤ Λ' - 1 := div_le_self (by linarith) hK
      linarith
    have a1 : 1 ≤ ((k : ℝ) + 3) / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ hk1]; linarith
    have a2 : 1 ≤ Λ' / den := by
      rw [le_div_iff₀ hden]; linarith
    exact one_le_mul_of_one_le_of_one_le a1 a2
  refine ⟨hone, fun G hG a b x y hs ↦ ?_⟩
  by_cases hvu : vMass k G a b x y ≤ uMass k G a b x y
  · have h := (cor_three_iii hs hvu).1
    have h' : (decompCount (k + 2) (switch G a b x y) : ℝ) ≤ decompCount (k + 2) G := by
      exact_mod_cast h
    have h0 : (0 : ℝ) ≤ decompCount (k + 2) G := Nat.cast_nonneg _
    nlinarith
  · have hvu' : uMass k G a b x y < vMass k G a b x y := not_le.mp hvu
    have hs' := hs.reverse
    have hG' := hs.isRegular hG
    have hcore := rec_core hG' hs' hΛ hpos (by rw [uMass_switch hs, vMass_switch hs]; exact hvu'.le)
    have h3 := (cor_three_iii (k := k) hs' (by
      rw [uMass_switch hs, vMass_switch hs]; exact hvu'.le)).2
    rw [uMass_switch hs, vMass_switch hs, wMass_switch hs] at hcore h3
    rw [hs.switch_switch] at h3
    rw [← hden'] at hcore
    set u : ℝ := (uMass k G a b x y : ℝ) with hu
    set v : ℝ := (vMass k G a b x y : ℝ) with hv
    set w : ℝ := (wMass k G a b x y : ℝ) with hw
    set F : ℝ := (decompCount (k + 2) G : ℝ) with hF
    set F' : ℝ := (decompCount (k + 2) (switch G a b x y) : ℝ) with hF'
    have h3' : ((k : ℝ) + 1) * (u + w) * F' ≤ ((k : ℝ) + 3) * (v + w) * F := by
      rw [hu, hv, hw, hF, hF']
      exact_mod_cast h3
    have hu0 : 0 ≤ u := Nat.cast_nonneg _
    have hw0 : 0 ≤ w := Nat.cast_nonneg _
    have hF'0 : 0 ≤ F' := Nat.cast_nonneg _
    have hvpos : 0 < v + w := by
      have : u < v := Nat.cast_lt.mpr hvu'
      linarith
    have hfin : F' * (((k : ℝ) + 1) * den) ≤ ((k : ℝ) + 3) * Λ' * F := by
      have : F' * (((k : ℝ) + 1) * den) * (v + w) ≤ ((k : ℝ) + 3) * Λ' * F * (v + w) := by
        calc F' * (((k : ℝ) + 1) * den) * (v + w)
            = ((k : ℝ) + 1) * F' * (den * (v + w)) := by ring
          _ ≤ ((k : ℝ) + 1) * F' * (Λ' * (u + w)) :=
            mul_le_mul_of_nonneg_left hcore (by positivity)
          _ = Λ' * (((k : ℝ) + 1) * (u + w) * F') := by ring
          _ ≤ Λ' * (((k : ℝ) + 3) * (v + w) * F) := mul_le_mul_of_nonneg_left h3' hΛ.nonneg
          _ = ((k : ℝ) + 3) * Λ' * F * (v + w) := by ring
      exact le_of_mul_le_mul_right this hvpos
    rw [hrec, show ((k : ℝ) + 3) / ((k : ℝ) + 1) * (Λ' / den) * F
      = ((k : ℝ) + 3) * Λ' * F / (((k : ℝ) + 1) * den) by field_simp,
      le_div_iff₀ (by positivity)]
    exact hfin

/-- **Theorem 4.4** (recursion), for `Λ_h = Lam n h`: if `Λ' ≥ Λ_{h-2}`, `n - 3h̄ - 5 > 0` and
`1 - 2ψ + (Λ' - 1)/K_h > 0`, then `Λ_h ≤ (h + 1)/(h - 1) · Λ'/(1 - 2ψ + (Λ' - 1)/K_h)`
(`h = k + 2 ≤ n`). -/
theorem Lam_le_rec (hkn : k + 2 ≤ n) {Λ' : ℝ} (hΛ : Lam n k ≤ Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5)
    (hden : 0 < 1 - 2 * psi n (k + 2) + (Λ' - 1) / Kh n (k + 2) Λ') :
    Lam n (k + 2) ≤ recBound n (k + 2) Λ' :=
  Lam_le_iff.mpr (switchBound_rec hkn (Lam_le_iff.mp hΛ) hpos hden)

end Erdos725Proof
