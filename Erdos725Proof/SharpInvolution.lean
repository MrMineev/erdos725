import Erdos725Proof.BoundedRec
import Erdos725Proof.SharpPattern

/-!
# The involution `swap_k` and the pairing step (Section 5)

Let `(σ, τ) = (M₁, M₂)` be a configuration of `G`, `ζ = τ⁻¹ σ`, and let `a ≠ b` be two columns.
Put `p_j = ζ^j a`, `q_j = ζ^j b`, so that `M₂(p_{j+1}) = M₁(p_j)`.

* `ShD ζ a b j`: the columns `p_0, …, p_j, q_0, …, q_j` are distinct. It is stated in the
  equivalent form `ζ^m a ≠ a`, `ζ^m b ≠ b` (`1 ≤ m ≤ j`), `ζ^m a ≠ b`, `ζ^m b ≠ a` (`m ≤ j`);
  the distinctness is `ShD.ne_ab`, `ShD.ne_aa`, `ShD.ne_bb`.
* `ShGood G a b σ τ j`: the index `j` is *good*: `ShD` holds for `j` and the cells
  `(p_j, M₂(q_j))`, `(q_j, M₂(p_j))` lie in `G`.
* `ShRest G a b σ τ`: none of the indices `0, 1, 2, 3` is good (the rest set `𝓡`).
* `shSwap G a b`: the map `swap_k`, exchanging the second-row symbols of `p_k`, `q_k` for the least
  good index `k < 4`.
* `shSwap_spec`: **Lemma `lem:inv`**: outside the rest set, `swap_k` is an involution on the
  configurations, it keeps `M₁`, changes the type, and changes the weight by a factor in
  `[1/Λ', Λ']`.
* `sharp_pairing`: **Proposition `prop:pair`**:
  `|f(G') - f(G)| ≤ (Λ' - 1)(1 - 1/K_h) f(G) + h(h-1) wt(𝒜 ∩ 𝓡)`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

theorem zeta_apply_eq_iff (σ τ : Perm (Fin n)) (c e : Fin n) :
    zeta σ τ c = e ↔ σ c = τ e := by
  rw [zeta, Perm.mul_apply, Perm.inv_eq_iff_eq]

theorem zeta_mul_swap (σ τ : Perm (Fin n)) (c d : Fin n) :
    zeta σ (τ * swap c d) = swap c d * zeta σ τ := by
  simp [zeta, mul_assoc]

theorem shPow_apply_eq_iff {α : Type*} (ζ : Perm α) {i i' : ℕ} (h : i ≤ i') (c e : α) :
    (ζ ^ i) c = (ζ ^ i') e ↔ c = (ζ ^ (i' - i)) e := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, Perm.mul_apply, EmbeddingLike.apply_eq_iff_eq]

/-- The columns `ζ^i a`, `ζ^i b`, `i ≤ j`, are `2j + 2` distinct columns. -/
def ShD {α : Type*} (ζ : Perm α) (a b : α) (j : ℕ) : Prop :=
  ∀ m ≤ j, (m ≠ 0 → (ζ ^ m) a ≠ a ∧ (ζ ^ m) b ≠ b) ∧ (ζ ^ m) a ≠ b ∧ (ζ ^ m) b ≠ a

section ShD

variable {α : Type*} {ζ : Perm α} {a b : α} {j : ℕ}

theorem ShD.mono (hD : ShD ζ a b j) {j' : ℕ} (h : j' ≤ j) : ShD ζ a b j' :=
  fun m hm ↦ hD m (hm.trans h)

theorem ShD.ne_ab (hD : ShD ζ a b j) {i i' : ℕ} (hi : i ≤ j) (hi' : i' ≤ j) :
    (ζ ^ i) a ≠ (ζ ^ i') b := by
  intro e
  rcases le_total i i' with h | h
  · rw [shPow_apply_eq_iff ζ h] at e
    exact (hD (i' - i) (by omega)).2.2 e.symm
  · have e' := e.symm
    rw [shPow_apply_eq_iff ζ h] at e'
    exact (hD (i - i') (by omega)).2.1 e'.symm

theorem ShD.ne_of_lt (hD : ShD ζ a b j) {i i' : ℕ} (h : i < i') (hi' : i' ≤ j) :
    (ζ ^ i) a ≠ (ζ ^ i') a ∧ (ζ ^ i) b ≠ (ζ ^ i') b := by
  have h0 := (hD (i' - i) (by omega)).1 (by omega)
  constructor
  · intro e
    rw [shPow_apply_eq_iff ζ h.le] at e
    exact h0.1 e.symm
  · intro e
    rw [shPow_apply_eq_iff ζ h.le] at e
    exact h0.2 e.symm

theorem ShD.ne_aa (hD : ShD ζ a b j) {i i' : ℕ} (hi : i ≤ j) (hi' : i' ≤ j) (h : i ≠ i') :
    (ζ ^ i) a ≠ (ζ ^ i') a := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (hD.ne_of_lt h hi').1
  · exact (hD.ne_of_lt h hi).1.symm

theorem ShD.ne_bb (hD : ShD ζ a b j) {i i' : ℕ} (hi : i ≤ j) (hi' : i' ≤ j) (h : i ≠ i') :
    (ζ ^ i) b ≠ (ζ ^ i') b := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (hD.ne_of_lt h hi').2
  · exact (hD.ne_of_lt h hi).2.symm

/-- Extending `ShD` by one step: it suffices that the two new columns are not `a`, `b`. -/
theorem ShD.succ (hD : ShD ζ a b j) (h1 : (ζ ^ (j + 1)) a ≠ a) (h2 : (ζ ^ (j + 1)) a ≠ b)
    (h3 : (ζ ^ (j + 1)) b ≠ a) (h4 : (ζ ^ (j + 1)) b ≠ b) : ShD ζ a b (j + 1) := by
  intro m hm
  rcases Nat.lt_or_ge m (j + 1) with h | h
  · exact hD m (by omega)
  · obtain rfl : m = j + 1 := by omega
    exact ⟨fun _ ↦ ⟨h1, h4⟩, h2, h3⟩

variable [DecidableEq α]

/-- The orbits of `a`, `b` under `ζ' = (p_j q_j) ζ`: they agree with those under `ζ` before the
index `j`, and at the index `j ≥ 1` the two columns `p_j`, `q_j` are interchanged. -/
theorem shD_swap_pow (hD : ShD ζ a b j) :
    (∀ i < j, ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ i) a = (ζ ^ i) a ∧
      ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ i) b = (ζ ^ i) b) ∧
    ((((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ j) a = (ζ ^ j) a ∧
        ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ j) b = (ζ ^ j) b) ∨
      (j ≠ 0 ∧ ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ j) a = (ζ ^ j) b ∧
        ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ j) b = (ζ ^ j) a)) := by
  have step : ∀ i (c : α), ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ i) c = (ζ ^ i) c →
      ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ (i + 1)) c
        = swap ((ζ ^ j) a) ((ζ ^ j) b) ((ζ ^ (i + 1)) c) := by
    intro i c h
    rw [pow_succ', Perm.mul_apply, h, Perm.mul_apply, pow_succ' ζ, Perm.mul_apply]
  have hlt : ∀ i < j, ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ i) a = (ζ ^ i) a ∧
      ((swap ((ζ ^ j) a) ((ζ ^ j) b) * ζ) ^ i) b = (ζ ^ i) b := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      obtain ⟨e1, e2⟩ := ih (by omega)
      constructor
      · rw [step i a e1]
        exact swap_apply_of_ne_of_ne (hD.ne_of_lt hi le_rfl).1 (hD.ne_ab hi.le le_rfl)
      · rw [step i b e2]
        exact swap_apply_of_ne_of_ne (hD.ne_ab le_rfl hi.le).symm (hD.ne_of_lt hi le_rfl).2
  refine ⟨hlt, ?_⟩
  cases j with
  | zero => left; simp
  | succ j =>
    right
    obtain ⟨e1, e2⟩ := hlt j (by omega)
    refine ⟨by omega, ?_, ?_⟩
    · rw [step j a e1, swap_apply_left]
    · rw [step j b e2, swap_apply_right]

end ShD

/-- The index `j` is *good* for the configuration `(σ, τ)`: the columns `p_i`, `q_i`, `i ≤ j`, are
distinct and the cells `(p_j, M₂(q_j))`, `(q_j, M₂(p_j))` lie in `G`. -/
def ShGood (G : Graph n) (a b : Fin n) (σ τ : Perm (Fin n)) (j : ℕ) : Prop :=
  ShD (zeta σ τ) a b j ∧ ((zeta σ τ ^ j) a, τ ((zeta σ τ ^ j) b)) ∈ G ∧
    ((zeta σ τ ^ j) b, τ ((zeta σ τ ^ j) a)) ∈ G

/-- The rest set `𝓡`: no index `j < 4` is good. -/
def ShRest (G : Graph n) (a b : Fin n) (σ τ : Perm (Fin n)) : Prop :=
  ∀ j < 4, ¬ ShGood G a b σ τ j

open scoped Classical in
/-- The map `swap_k`: for the least good index `k < 4`, exchange the symbols of the second row in
the columns `p_k`, `q_k`. (The identity on the rest set.) -/
noncomputable def shSwap (G : Graph n) (a b : Fin n) (ω : Perm (Fin n) × Perm (Fin n)) :
    Perm (Fin n) × Perm (Fin n) :=
  if h : ∃ j, j < 4 ∧ ShGood G a b ω.1 ω.2 j then
    (ω.1, ω.2 * swap ((zeta ω.1 ω.2 ^ Nat.find h) a) ((zeta ω.1 ω.2 ^ Nat.find h) b))
  else ω

/-- The exchange at a good index `j`: the new pair is a configuration, `j` is good for it, good
indices below `j` were good before, the type changes, exchanging again at `j` gives back `τ`, and
the weight changes by a factor in `[1/Λ', Λ']`. -/
theorem shGood_swap {G : Graph n} {a b : Fin n} {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ)
    (h1 : σ a ≠ τ b) (h2 : σ b ≠ τ a) {j : ℕ} (hg : ShGood G a b σ τ j) (τ' : Perm (Fin n))
    (hτ' : τ' = τ * swap ((zeta σ τ ^ j) a) ((zeta σ τ ^ j) b)) :
    IsConfig G σ τ' ∧ ShGood G a b σ τ' j ∧
      (∀ i < j, ShGood G a b σ τ' i → ShGood G a b σ τ i) ∧
      (TypeII a b σ τ' ↔ ¬ TypeII a b σ τ) ∧
      τ' * swap ((zeta σ τ' ^ j) a) ((zeta σ τ' ^ j) b) = τ ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G σ τ' ∧ (wt k G σ τ' : ℝ) ≤ Λ' * wt k G σ τ := by
  obtain ⟨hD, hg1, hg2⟩ := hg
  have hζ' : zeta σ τ' = swap ((zeta σ τ ^ j) a) ((zeta σ τ ^ j) b) * zeta σ τ := by
    rw [hτ', zeta_mul_swap]
  obtain ⟨hlt, hj⟩ := shD_swap_pow hD
  rw [← hζ'] at hlt hj
  generalize hζ : zeta σ τ = ζ at *
  generalize hp : (ζ ^ j) a = p at *
  generalize hq : (ζ ^ j) b = q at *
  have hpq : p ≠ q := by
    rw [← hp, ← hq]; exact hD.ne_ab le_rfl le_rfl
  have key : ∀ c e : Fin n, σ c ≠ τ e → σ ((ζ ^ j) c) ≠ τ ((ζ ^ j) e) := by
    intro c e hce h
    have e1 : j + 1 - j = 1 := by omega
    rw [← hζ, ← zeta_apply_eq_iff, hζ, ← Perm.mul_apply, ← pow_succ', eq_comm,
      shPow_apply_eq_iff ζ (Nat.le_succ j), e1, pow_one, eq_comm, ← hζ,
      zeta_apply_eq_iff] at h
    exact hce h
  have h3 : σ p ≠ τ q := by rw [← hp, ← hq]; exact key a b h1
  have h4 : σ q ≠ τ p := by rw [← hp, ← hq]; exact key b a h2
  obtain ⟨f1, -, -, f4⟩ := fact_one_snd (k := k) hcf hpq hg1 hg2 h3 h4
  rw [← hτ'] at f1 f4
  have hτp : τ' p = τ q := by rw [hτ']; simp
  have hτq : τ' q = τ p := by rw [hτ']; simp
  have hD' : ShD (zeta σ τ') a b j := by
    intro m hm
    rcases hm.lt_or_eq with h | rfl
    · rw [(hlt m h).1, (hlt m h).2]; exact hD m hm
    · rcases hj with ⟨e1, e2⟩ | ⟨hj0, e1, e2⟩
      · rw [e1, e2, ← hp, ← hq]; exact hD m le_rfl
      · rw [e1, e2, ← hp, ← hq]
        have := hD m le_rfl
        exact ⟨fun _ ↦ ⟨this.2.2, this.2.1⟩, (this.1 hj0).2, (this.1 hj0).1⟩
  refine ⟨f1, ⟨hD', ?_, ?_⟩, ?_, ?_, ?_, f4⟩
  · rcases hj with ⟨e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2, hτq]; exact hcf.snd p
    · rw [e1, e2, hτp]; exact hcf.snd q
  · rcases hj with ⟨e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2, hτp]; exact hcf.snd q
    · rw [e1, e2, hτq]; exact hcf.snd p
  · intro i hi hgi
    obtain ⟨d1, d2, d3⟩ := hgi
    rw [(hlt i hi).1, (hlt i hi).2] at d2 d3
    have n1 : (ζ ^ i) b ≠ p := by rw [← hp]; exact (hD.ne_ab le_rfl hi.le).symm
    have n2 : (ζ ^ i) b ≠ q := by rw [← hq]; exact (hD.ne_of_lt hi le_rfl).2
    have n3 : (ζ ^ i) a ≠ p := by rw [← hp]; exact (hD.ne_of_lt hi le_rfl).1
    have n4 : (ζ ^ i) a ≠ q := by rw [← hq]; exact hD.ne_ab hi.le le_rfl
    rw [hτ', mul_swap_apply_of_ne τ n1 n2] at d2
    rw [hτ', mul_swap_apply_of_ne τ n3 n4] at d3
    rw [ShGood, hζ]
    refine ⟨fun m hm ↦ ?_, d2, d3⟩
    have := d1 m hm
    rwa [(hlt m (by omega)).1, (hlt m (by omega)).2] at this
  · have e0 : TypeII a b σ τ ↔ ζ.SameCycle p q := by
      rw [TypeII, hζ, ← hp, ← hq, Perm.sameCycle_pow_left, Perm.sameCycle_pow_right]
    have e1 : TypeII a b σ τ' ↔
        (zeta σ τ').SameCycle ((zeta σ τ' ^ j) a) ((zeta σ τ' ^ j) b) := by
      rw [TypeII, Perm.sameCycle_pow_left, Perm.sameCycle_pow_right]
    rw [e0, e1]
    rcases hj with ⟨e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2, hζ']; exact sameCycle_swap_mul_iff hpq
    · rw [e1, e2, hζ', Perm.sameCycle_comm]; exact sameCycle_swap_mul_iff hpq
  · rcases hj with ⟨e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2, hτ', mul_assoc, swap_mul_self, mul_one]
    · rw [e1, e2, hτ', swap_comm, mul_assoc, swap_mul_self, mul_one]

/-- **Lemma `lem:inv`** (involution). Let `(σ, τ)` be a configuration of `G` outside the rest set,
with `M₁(a) ≠ M₂(b)`, `M₁(b) ≠ M₂(a)` (this holds on `𝒜` for a switch `(a, b, x, y)`). Then
`swap_k (σ, τ)` is a configuration with the same first row, outside the rest set, of the other
type, `swap_k (swap_k (σ, τ)) = (σ, τ)`, and the weights differ by a factor in `[1/Λ', Λ']`. -/
theorem shSwap_spec {G : Graph n} {a b : Fin n} {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ)
    (h1 : σ a ≠ τ b) (h2 : σ b ≠ τ a) (hR : ¬ ShRest G a b σ τ) :
    (shSwap G a b (σ, τ)).1 = σ ∧
      IsConfig G (shSwap G a b (σ, τ)).1 (shSwap G a b (σ, τ)).2 ∧
      ¬ ShRest G a b (shSwap G a b (σ, τ)).1 (shSwap G a b (σ, τ)).2 ∧
      (TypeII a b (shSwap G a b (σ, τ)).1 (shSwap G a b (σ, τ)).2 ↔ ¬ TypeII a b σ τ) ∧
      shSwap G a b (shSwap G a b (σ, τ)) = (σ, τ) ∧
      ∀ Λ' : ℝ, SwitchBound n k Λ' →
        (wt k G σ τ : ℝ) ≤ Λ' * wt k G (shSwap G a b (σ, τ)).1 (shSwap G a b (σ, τ)).2 ∧
        (wt k G (shSwap G a b (σ, τ)).1 (shSwap G a b (σ, τ)).2 : ℝ) ≤ Λ' * wt k G σ τ := by
  classical
  have h : ∃ j, j < 4 ∧ ShGood G a b σ τ j := by
    by_contra hne
    exact hR fun j hj hg ↦ hne ⟨j, hj, hg⟩
  obtain ⟨hj4, hg⟩ := Nat.find_spec h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := shGood_swap (k := k) hcf h1 h2 hg _ rfl
  have e : shSwap G a b (σ, τ)
      = (σ, τ * swap ((zeta σ τ ^ Nat.find h) a) ((zeta σ τ ^ Nat.find h) b)) := by
    simp only [shSwap, dif_pos h]
  rw [e]
  set τ' := τ * swap ((zeta σ τ ^ Nat.find h) a) ((zeta σ τ ^ Nat.find h) b) with hτ'
  have h' : ∃ j, j < 4 ∧ ShGood G a b σ τ' j := ⟨_, hj4, g2⟩
  have hfind : Nat.find h' = Nat.find h :=
    (Nat.find_eq_iff h').mpr ⟨⟨hj4, g2⟩, fun i hi hgi ↦
      Nat.find_min h hi ⟨hgi.1, g3 i hi hgi.2⟩⟩
  refine ⟨rfl, g1, fun hR' ↦ hR' _ hj4 g2, g4, ?_, g6⟩
  have e' : shSwap G a b (σ, τ')
      = (σ, τ' * swap ((zeta σ τ' ^ Nat.find h') a) ((zeta σ τ' ^ Nat.find h') b)) := by
    simp only [shSwap, dif_pos h']
  rw [e', hfind, g5]

/-- On `𝒜`, for a switch `(a, b, x, y)`: `M₁(a) ≠ M₂(b)` and `M₁(b) ≠ M₂(a)`. -/
theorem evA_ne_of_switchable {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hA : EvA a b x y σ τ) :
    σ a ≠ τ b ∧ σ b ≠ τ a := by
  obtain ⟨-, -, -, -, s5, s6⟩ := hs
  constructor
  · intro e; apply s6; rw [← hA.1, e]; exact hcf.snd b
  · intro e; apply s5; rw [← hA.2, e]; exact hcf.snd a

/-- The pairing: `wt(𝒜 ∩ 𝓡ᶜ ∩ I) ≤ Λ' wt(𝒜 ∩ 𝓡ᶜ ∩ II)`. -/
theorem sharp_mass_good_typeI_le {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {Λ' : ℝ} (hΛ : SwitchBound n k Λ') :
    (mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ) : ℝ)
      ≤ Λ' * mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ TypeII a b σ τ) := by
  refine mass_le_mul_mass hΛ.nonneg (shSwap G a b) (shSwap G a b) ?_ ?_
  · intro σ τ hP hcf
    obtain ⟨n1, n2⟩ := evA_ne_of_switchable hs hcf hP.1.1
    exact (shSwap_spec (k := k) hcf n1 n2 hP.1.2).2.2.2.2.1
  · intro σ τ hP hcf
    obtain ⟨n1, n2⟩ := evA_ne_of_switchable hs hcf hP.1.1
    obtain ⟨g1, -, g3, g4, -, g6⟩ := shSwap_spec (k := k) hcf n1 n2 hP.1.2
    refine ⟨⟨⟨?_, g3⟩, g4.mpr hP.2⟩, (g6 Λ' hΛ).1⟩
    rw [EvA, g1]; exact hP.1.1

/-- The pairing: `wt(𝒜 ∩ 𝓡ᶜ ∩ II) ≤ Λ' wt(𝒜 ∩ 𝓡ᶜ ∩ I)`. -/
theorem sharp_mass_good_typeII_le {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {Λ' : ℝ} (hΛ : SwitchBound n k Λ') :
    (mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ TypeII a b σ τ) : ℝ)
      ≤ Λ' * mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ) := by
  refine mass_le_mul_mass hΛ.nonneg (shSwap G a b) (shSwap G a b) ?_ ?_
  · intro σ τ hP hcf
    obtain ⟨n1, n2⟩ := evA_ne_of_switchable hs hcf hP.1.1
    exact (shSwap_spec (k := k) hcf n1 n2 hP.1.2).2.2.2.2.1
  · intro σ τ hP hcf
    obtain ⟨n1, n2⟩ := evA_ne_of_switchable hs hcf hP.1.1
    obtain ⟨g1, -, g3, g4, -, g6⟩ := shSwap_spec (k := k) hcf n1 n2 hP.1.2
    refine ⟨⟨⟨?_, g3⟩, fun ht ↦ (g4.mp ht) hP.2⟩, (g6 Λ' hΛ).1⟩
    rw [EvA, g1]; exact hP.1.1

/-- **Proposition `prop:pair`**, division-free. For a switch `G → G'` of a regular graph of degree
`h = k + 2`, with `Λ' ≥ Λ_{h-2}`,
`|f(G') - f(G)| ≤ (Λ' - 1)(1 - 1/K_h) f(G) + h(h-1) wt(𝒜 ∩ 𝓡)`,
i.e. `|r - 1| ≤ (Λ' - 1)γ + ξ` with `γ ≤ 1 - 1/K_h` and `ξ = h(h-1) ℙ(𝓡)`. -/
theorem sharp_pairing {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (hpos : 0 < (n : ℝ) - 3 * ((n : ℝ) - (k + 2 : ℕ)) - 5) :
    |(decompCount (k + 2) (switch G a b x y) : ℝ) - decompCount (k + 2) G|
      ≤ (Λ' - 1) * (1 - 1 / Kh n (k + 2) Λ') * decompCount (k + 2) G
        + (k + 2) * (k + 1) * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ) := by
  have hkn : k + 2 ≤ n := (hs.lt_of_isRegular hG).le
  have hK := one_le_Kh hkn hΛ.nonneg hpos
  have hz := cor_z hG hs hΛ hpos
  have h3 : ((k : ℝ) + 2) * (k + 1) * ((uMass k G a b x y : ℝ) + wMass k G a b x y)
      ≤ decompCount (k + 2) G := by exact_mod_cast (cor_three_ii (k := k) hs).2
  rw [(cor_three_i (k := k) hs).1]
  have hI := sharp_mass_good_typeI_le hs hΛ
  have hII := sharp_mass_good_typeII_le hs hΛ
  -- splitting `u`, `v` and `wt(𝒜 ∩ 𝓡)`
  have su := mass_add_mass_not k G (fun σ τ ↦ EvA a b x y σ τ ∧ ¬ TypeII a b σ τ)
    (fun σ τ ↦ ShRest G a b σ τ)
  have sv := mass_add_mass_not k G (fun σ τ ↦ EvA a b x y σ τ ∧ TypeII a b σ τ)
    (fun σ τ ↦ ShRest G a b σ τ)
  have sr := mass_add_mass_not k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ)
    (TypeII a b)
  have c1 : mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ TypeII a b σ τ) ∧ ShRest G a b σ τ)
      = mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ) :=
    mass_congr fun σ τ _ ↦ by tauto
  have c2 : mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ TypeII a b σ τ) ∧ ¬ ShRest G a b σ τ)
      = mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ) :=
    mass_congr fun σ τ _ ↦ by tauto
  have c3 : mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ TypeII a b σ τ) ∧ ShRest G a b σ τ)
      = mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ShRest G a b σ τ) ∧ TypeII a b σ τ) :=
    mass_congr fun σ τ _ ↦ by tauto
  have c4 : mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ TypeII a b σ τ) ∧ ¬ ShRest G a b σ τ)
      = mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ TypeII a b σ τ) :=
    mass_congr fun σ τ _ ↦ by tauto
  rw [c1, c2] at su
  rw [c3, c4] at sv
  rw [uMass, vMass, wMass] at *
  generalize mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ)
    = ur at *
  generalize mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ShRest G a b σ τ) ∧ TypeII a b σ τ)
    = vr at *
  generalize mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ ¬ TypeII a b σ τ)
    = ug at *
  generalize mass k G (fun σ τ ↦ (EvA a b x y σ τ ∧ ¬ ShRest G a b σ τ) ∧ TypeII a b σ τ)
    = vg at *
  generalize mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ) = r at *
  generalize mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ¬ TypeII a b σ τ) = u at *
  generalize mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ TypeII a b σ τ) = v at *
  generalize mass k G (fun σ τ ↦ EvB a b x y σ τ ∧ TypeII a b σ τ) = w at *
  generalize decompCount (k + 2) G = f at *
  have eu : (u : ℝ) = ur + ug := by exact_mod_cast su.symm
  have ev : (v : ℝ) = vr + vg := by exact_mod_cast sv.symm
  have er : (r : ℝ) = vr + ur := by exact_mod_cast sr.symm
  have hH : (0 : ℝ) ≤ ((k : ℝ) + 2) * (k + 1) := by positivity
  have hΛ1 : (0 : ℝ) ≤ Λ' - 1 := by linarith [hΛ.one_le]
  have hur : (0 : ℝ) ≤ ur := Nat.cast_nonneg _
  have hvr : (0 : ℝ) ≤ vr := Nat.cast_nonneg _
  have hug : (0 : ℝ) ≤ ug := Nat.cast_nonneg _
  have hvg : (0 : ℝ) ≤ vg := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg _
  -- `|v_g - u_g| ≤ (Λ' - 1) u_g ≤ (Λ' - 1) u`
  have hg : |(vg : ℝ) - ug| ≤ (Λ' - 1) * u := by
    have hu1 : (ug : ℝ) ≤ u := by linarith
    have h1 : (Λ' - 1) * ug ≤ (Λ' - 1) * u := mul_le_mul_of_nonneg_left hu1 hΛ1
    rw [abs_le]
    constructor
    · rcases le_total (ug : ℝ) vg with h | h
      · nlinarith
      · have h2 : (Λ' - 1) * vg ≤ (Λ' - 1) * ug := mul_le_mul_of_nonneg_left h hΛ1
        linarith
    · linarith
  -- `h(h-1) u ≤ (1 - 1/K) f`
  have hK0 : (0 : ℝ) < Kh n (k + 2) Λ' := by linarith
  have hu : ((k : ℝ) + 2) * (k + 1) * u ≤ (1 - 1 / Kh n (k + 2) Λ') * f := by
    have hw' : ((u : ℝ) + w) / Kh n (k + 2) Λ' ≤ w := by
      rw [div_le_iff₀ hK0]; linarith
    have e : (1 - 1 / Kh n (k + 2) Λ') * (((k : ℝ) + 2) * (k + 1) * ((u : ℝ) + w))
        = ((k : ℝ) + 2) * (k + 1) * (((u : ℝ) + w) - ((u : ℝ) + w) / Kh n (k + 2) Λ') := by
      field_simp
    have hK1 : (0 : ℝ) ≤ 1 - 1 / Kh n (k + 2) Λ' := by
      rw [sub_nonneg, div_le_one hK0]; exact hK
    calc ((k : ℝ) + 2) * (k + 1) * u
        ≤ ((k : ℝ) + 2) * (k + 1) * (((u : ℝ) + w) - ((u : ℝ) + w) / Kh n (k + 2) Λ') :=
          mul_le_mul_of_nonneg_left (by linarith) hH
      _ = (1 - 1 / Kh n (k + 2) Λ') * (((k : ℝ) + 2) * (k + 1) * ((u : ℝ) + w)) := e.symm
      _ ≤ (1 - 1 / Kh n (k + 2) Λ') * f := mul_le_mul_of_nonneg_left h3 hK1
  have hr : |(vr : ℝ) - ur| ≤ r := by
    rw [abs_le]; constructor <;> linarith
  have e : ((k : ℝ) + 2) * (k + 1) * ((v : ℝ) - u)
      = ((k : ℝ) + 2) * (k + 1) * ((vg : ℝ) - ug) + ((k : ℝ) + 2) * (k + 1) * ((vr : ℝ) - ur) := by
    rw [eu, ev]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hH]
    calc ((k : ℝ) + 2) * (k + 1) * |(vg : ℝ) - ug|
        ≤ ((k : ℝ) + 2) * (k + 1) * ((Λ' - 1) * u) := mul_le_mul_of_nonneg_left hg hH
      _ = (Λ' - 1) * (((k : ℝ) + 2) * (k + 1) * u) := by ring
      _ ≤ (Λ' - 1) * ((1 - 1 / Kh n (k + 2) Λ') * f) := mul_le_mul_of_nonneg_left hu hΛ1
      _ = _ := by ring
  · rw [abs_mul, abs_of_nonneg hH]
    exact mul_le_mul_of_nonneg_left hr hH

end Erdos725Proof
