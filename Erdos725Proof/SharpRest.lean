import Erdos725Proof.SharpInvolution

/-!
# The rest term (Section 5, Lemmas `lem:struct` and `lem:rest`)

Notation as in `SharpInvolution.lean`: `ζ = τ⁻¹ σ`, `p_j = ζ^j a`, `q_j = ζ^j b`, and
`s_j = M₁(p_j)`, `t_j = M₁(q_j)`, so that `M₂(p_{j+1}) = s_j`, `M₂(q_{j+1}) = t_j`.

* `ShF G a b σ τ j`: the event `𝓕_j`: one of the cells `(p_j, M₂(q_j))`, `(q_j, M₂(p_j))` is not
  in `G`.
* `ShC a b σ τ j`: the event `𝓒_j`: `p_j ∈ {a, b}` or `q_j ∈ {a, b}`.
* `shRest_struct`: **Lemma `lem:struct`**: on `𝒜 ∩ 𝓡` the events `𝓓_1`, `𝓕_0`, `𝓕_1` hold, and
  `𝓒_2` holds (case `𝓡_c`), or `𝓓_2`, `𝓕_2` hold and `𝓒_3` holds (case `𝓡_b`), or `𝓓_3`, `𝓕_3`
  hold (case `𝓡_a`).
* `ShNest T S U`: a union of patterns, indexed by a finite set `T`; `sharp_union_pattern` bounds
  its weight by `|T| (2Λ'/n)^m f(G)`, by Lemma `lem:pattern`.
* `sharp_rest`: **Lemma `lem:rest`**:
  `h(h-1) wt(𝒜 ∩ 𝓡) ≤ 2^17 Λ'^13 (h̄⁴/n⁴ + h̄²/n³) f(G)` if `8h̄ ≤ n` and `n ≥ 184`.

The union bound differs from the paper's in two inessential points. In the case `𝓡_b` the event
`𝓕_0` is not used (the paper uses it and gets `h̄³/n⁴` instead of `h̄²/n³`; both are admissible).
In the case `𝓡_c` both cells `(p_1, x)`, `(q_1, y)` of `M₂` are always prescribed, which merges
the four sub-cases of the paper into two (`shTC1`: 6 cells and `8h̄²n` patterns; `shTC2`: 7 cells
and `16h̄²n²` patterns).
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

theorem tau_zeta_pow_succ (σ τ : Perm (Fin n)) (i : ℕ) (c : Fin n) :
    τ ((zeta σ τ ^ (i + 1)) c) = σ ((zeta σ τ ^ i) c) := by
  rw [pow_succ', Perm.mul_apply]
  exact ((zeta_apply_eq_iff σ τ _ _).mp rfl).symm

/-- Distinctness of the columns `ζ^i a`, `ζ^i b` in list form. -/
theorem ShD.nodup_map {α : Type*} {ζ : Perm α} {a b : α} {j : ℕ} (hD : ShD ζ a b j)
    (l : List (ℕ × Bool)) (hl : l.Nodup) (hj : ∀ i ∈ l, i.1 ≤ j) :
    (l.map fun i ↦ (ζ ^ i.1) (cond i.2 a b)).Nodup := by
  refine List.Nodup.map_on ?_ hl
  rintro ⟨i, β⟩ hi ⟨i', β'⟩ hi' e
  have h1 : i ≤ j := hj _ hi
  have h2 : i' ≤ j := hj _ hi'
  cases β <;> cases β' <;> simp only [cond_true, cond_false] at e
  · by_contra hne
    exact hD.ne_bb h1 h2 (fun h ↦ hne (by rw [h])) e
  · exact absurd e.symm (hD.ne_ab h2 h1)
  · exact absurd e (hD.ne_ab h1 h2)
  · by_contra hne
    exact hD.ne_aa h1 h2 (fun h ↦ hne (by rw [h])) e

/-- The event `𝓕_j`: one of the cells `(p_j, M₂(q_j))`, `(q_j, M₂(p_j))` is not in `G`. -/
def ShF (G : Graph n) (a b : Fin n) (σ τ : Perm (Fin n)) (j : ℕ) : Prop :=
  ((zeta σ τ ^ j) a, τ ((zeta σ τ ^ j) b)) ∉ G ∨ ((zeta σ τ ^ j) b, τ ((zeta σ τ ^ j) a)) ∉ G

/-- The event `𝓒_j`: `p_j ∈ {a, b}` or `q_j ∈ {a, b}`. -/
def ShC (a b : Fin n) (σ τ : Perm (Fin n)) (j : ℕ) : Prop :=
  (zeta σ τ ^ j) a = a ∨ (zeta σ τ ^ j) a = b ∨ (zeta σ τ ^ j) b = a ∨ (zeta σ τ ^ j) b = b

theorem shF_of_not_good {G : Graph n} {a b : Fin n} {σ τ : Perm (Fin n)} {j : ℕ}
    (hD : ShD (zeta σ τ) a b j) (hg : ¬ ShGood G a b σ τ j) : ShF G a b σ τ j := by
  by_contra h
  rw [ShF, not_or, not_not, not_not] at h
  exact hg ⟨hD, h.1, h.2⟩

/-- **Lemma `lem:struct`** (structure of the rest). Let `(σ, τ)` be a configuration in `𝒜 ∩ 𝓡`,
for a switch `(a, b, x, y)`. Then `𝓓_1`, `𝓕_0`, `𝓕_1` hold, and: `𝓒_2` holds (case `𝓡_c`); or
`𝓓_2`, `𝓕_2`, `𝓒_3` hold (case `𝓡_b`); or `𝓓_3`, `𝓕_2`, `𝓕_3` hold (case `𝓡_a`). -/
theorem shRest_struct {G : Graph n} {a b x y : Fin n} (hs : Switchable G a b x y)
    {σ τ : Perm (Fin n)} (hcf : IsConfig G σ τ) (hA : EvA a b x y σ τ)
    (hR : ShRest G a b σ τ) :
    ShD (zeta σ τ) a b 1 ∧ ShF G a b σ τ 0 ∧ ShF G a b σ τ 1 ∧
      (ShC a b σ τ 2 ∨ (ShD (zeta σ τ) a b 2 ∧ ShF G a b σ τ 2 ∧
        (ShC a b σ τ 3 ∨ (ShD (zeta σ τ) a b 3 ∧ ShF G a b σ τ 3)))) := by
  obtain ⟨n1, n2⟩ := evA_ne_of_switchable hs hcf hA
  have hD0 : ShD (zeta σ τ) a b 0 := by
    intro m hm
    obtain rfl : m = 0 := by omega
    exact ⟨fun h ↦ (h rfl).elim, by simpa using hs.1, by simpa using hs.1.symm⟩
  have hD1 : ShD (zeta σ τ) a b 1 := by
    refine hD0.succ ?_ ?_ ?_ ?_
    · rw [zero_add, pow_one]; intro e; rw [zeta_apply_eq_iff] at e; exact hcf.ne a e
    · rw [zero_add, pow_one]; intro e; rw [zeta_apply_eq_iff] at e; exact n1 e
    · rw [zero_add, pow_one]; intro e; rw [zeta_apply_eq_iff] at e; exact n2 e
    · rw [zero_add, pow_one]; intro e; rw [zeta_apply_eq_iff] at e; exact hcf.ne b e
  refine ⟨hD1, shF_of_not_good hD0 (hR 0 (by norm_num)), shF_of_not_good hD1 (hR 1 (by norm_num)),
    ?_⟩
  by_cases hC2 : ShC a b σ τ 2
  · exact Or.inl hC2
  right
  rw [ShC] at hC2
  simp only [not_or] at hC2
  have hD2 : ShD (zeta σ τ) a b 2 := hD1.succ hC2.1 hC2.2.1 hC2.2.2.1 hC2.2.2.2
  refine ⟨hD2, shF_of_not_good hD2 (hR 2 (by norm_num)), ?_⟩
  by_cases hC3 : ShC a b σ τ 3
  · exact Or.inl hC3
  right
  rw [ShC] at hC3
  simp only [not_or] at hC3
  have hD3 : ShD (zeta σ τ) a b 3 := hD2.succ hC3.1 hC3.2.1 hC3.2.2.1 hC3.2.2.2
  exact ⟨hD3, shF_of_not_good hD3 (hR 3 (by norm_num))⟩

/- ### The index sets of the union bounds -/

/-- The choices of the cell `(e_0, z_0)` of `𝓕_0`: `e_0 = b` and `(a, z_0) ∉ G`, or `e_0 = a` and
`(b, z_0) ∉ G`. -/
def shT0 (G : Graph n) (a b : Fin n) : Finset (Fin n × Fin n) :=
  (({b} : Finset (Fin n)) ×ˢ univ.filter fun s ↦ (a, s) ∉ G) ∪
    (({a} : Finset (Fin n)) ×ˢ univ.filter fun s ↦ (b, s) ∉ G)

/-- The pairs `(p, q)` with `(p, u) ∉ G` or `(q, v) ∉ G`. -/
def shT2 (G : Graph n) (u v : Fin n) : Finset (Fin n × Fin n) :=
  ((univ.filter fun c ↦ (c, u) ∉ G) ×ˢ univ) ∪ (univ ×ˢ univ.filter fun c ↦ (c, v) ∉ G)

/-- The pairs of cells `((p, u), (q, v))` with `(p, u) ∉ G` or `(q, v) ∉ G`. -/
def shT4 (G : Graph n) : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (Gᶜ ×ˢ univ) ∪ (univ ×ˢ Gᶜ)

theorem mem_shT0 {G : Graph n} {a b e z : Fin n} :
    (e, z) ∈ shT0 G a b ↔ (e = b ∧ (a, z) ∉ G) ∨ (e = a ∧ (b, z) ∉ G) := by
  simp only [shT0, mem_union, mem_product, mem_singleton, mem_filter, mem_univ, true_and]

theorem mem_shT2 {G : Graph n} {u v p q : Fin n} :
    (p, q) ∈ shT2 G u v ↔ (p, u) ∉ G ∨ (q, v) ∉ G := by
  simp [shT2]

theorem mem_shT4 {G : Graph n} {c d : Fin n × Fin n} :
    (c, d) ∈ shT4 G ↔ c ∉ G ∨ d ∉ G := by
  simp [shT4]

theorem card_shT0_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (a b : Fin n) :
    (shT0 G a b).card ≤ 2 * (n - h) := by
  classical
  have h1 : (univ.filter fun s : Fin n ↦ (a, s) ∉ G).card = n - h := by
    convert card_nonNbr_col hG a
  have h2 : (univ.filter fun s : Fin n ↦ (b, s) ∉ G).card = n - h := by
    convert card_nonNbr_col hG b
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_singleton, card_singleton, h1, h2]
  omega

theorem card_shT2_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (u v : Fin n) :
    (shT2 G u v).card ≤ 2 * (n - h) * n := by
  classical
  have h1 : (univ.filter fun c : Fin n ↦ (c, u) ∉ G).card = n - h := by
    convert card_nonNbr_sym hG u
  have h2 : (univ.filter fun c : Fin n ↦ (c, v) ∉ G).card = n - h := by
    convert card_nonNbr_sym hG v
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_fin, h1, h2]
  exact le_of_eq (by ring)

theorem card_shT4_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) :
    (shT4 G).card ≤ 2 * (n - h) * n ^ 3 := by
  have h1 : (Gᶜ : Finset (Fin n × Fin n)).card = n * (n - h) := by
    rw [card_compl, hG.card_eq, Fintype.card_prod, Fintype.card_fin, Nat.mul_sub]
  refine (card_union_le _ _).trans ?_
  rw [card_product, card_product, card_univ, Fintype.card_prod, Fintype.card_fin, h1]
  exact le_of_eq (by ring)

/- ### Unions of patterns -/

/-- A union of patterns: for some index `z ∈ T`, the cells of `S z` lie in `M₁` and the cells of
`U z` lie in `M₂`, the columns of the cells of `S z` being distinct, and those of `U z`. -/
def ShNest {ι : Type*} (T : Finset ι) (S U : ι → List (Fin n × Fin n))
    (σ τ : Perm (Fin n)) : Prop :=
  ∃ z ∈ T, (((S z).map Prod.fst).Nodup ∧ ((U z).map Prod.fst).Nodup) ∧ ShPat (S z) (U z) σ τ

/-- Lemma `lem:pattern` with `n₁ ≥ n/2`, for a pattern whose columns need not be distinct (the
distinctness is part of the event). -/
theorem shPat_bound_nodup {G : Graph n} (hkn : k + 2 ≤ n) (hG : IsRegular (k + 2) G) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') (hn1 : (n : ℝ) / 2 ≤ shN1 n (k + 2))
    (S U : List (Fin n × Fin n)) (hSl : S.length ≤ 20) (hUl : U.length ≤ 20) :
    (mass k G (fun σ τ ↦ ((S.map Prod.fst).Nodup ∧ (U.map Prod.fst).Nodup) ∧ ShPat S U σ τ) : ℝ)
      ≤ (2 * Λ' / n) ^ (S.length + U.length) * decompCount (k + 2) G := by
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hn1' : 0 < shN1 n (k + 2) := by linarith
  have hΛ0 := hΛ.nonneg
  have hρ : Λ' / shN1 n (k + 2) ≤ 2 * Λ' / n := by
    rw [div_le_div_iff₀ hn1' hn0]
    nlinarith
  have hB : (0 : ℝ) ≤ (2 * Λ' / n) ^ (S.length + U.length) * decompCount (k + 2) G :=
    mul_nonneg (pow_nonneg (div_nonneg (by linarith) hn0.le) _) (Nat.cast_nonneg _)
  by_cases hnd : (S.map Prod.fst).Nodup ∧ (U.map Prod.fst).Nodup
  · have h1 : mass k G (fun σ τ ↦ ((S.map Prod.fst).Nodup ∧ (U.map Prod.fst).Nodup) ∧
        ShPat S U σ τ) ≤ mass k G (ShPat S U) := mass_mono fun _ _ _ h ↦ h.2
    calc (mass k G (fun σ τ ↦ ((S.map Prod.fst).Nodup ∧ (U.map Prod.fst).Nodup) ∧
          ShPat S U σ τ) : ℝ) ≤ mass k G (ShPat S U) := by exact_mod_cast h1
      _ ≤ (Λ' / shN1 n (k + 2)) ^ (S.length + U.length) * decompCount (k + 2) G :=
          shPat_bound hkn hG hΛ hn1' S U hnd.1 hnd.2 hSl hUl
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hΛ0 hn1'.le) hρ _) (Nat.cast_nonneg _)
  · exact mass_le_of_forall_config hB fun σ τ _ hE ↦ absurd hE.1 hnd

/-- The union bound over patterns: a union of at most `c` patterns of `m` cells has weight at most
`c (2Λ'/n)^m f(G)`. -/
theorem sharp_union_pattern {G : Graph n} (hkn : k + 2 ≤ n) (hG : IsRegular (k + 2) G) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') (hn1 : (n : ℝ) / 2 ≤ shN1 n (k + 2)) {ι : Type*} (T : Finset ι)
    (S U : ι → List (Fin n × Fin n)) (m : ℕ) (hm : ∀ z, (S z).length + (U z).length = m)
    (hl : ∀ z, (S z).length ≤ 20 ∧ (U z).length ≤ 20) {c : ℝ} (hc : (T.card : ℝ) ≤ c) :
    (mass k G (ShNest T S U) : ℝ) ≤ c * ((2 * Λ' / n) ^ m * decompCount (k + 2) G) := by
  refine mass_le_card_mul_of_exists T
    (fun z σ τ ↦ (((S z).map Prod.fst).Nodup ∧ ((U z).map Prod.fst).Nodup) ∧
      ShPat (S z) (U z) σ τ) (fun σ τ _ h ↦ h) (fun z _ ↦ ?_) hc
    (mul_nonneg (pow_nonneg (div_nonneg (by linarith [hΛ.nonneg]) (Nat.cast_nonneg n)) _)
      (Nat.cast_nonneg _))
  have := shPat_bound_nodup hkn hG hΛ hn1 (S z) (U z) (hl z).1 (hl z).2
  rwa [hm z] at this

/- ### The case `𝓡_a` -/

/-- The index type of the patterns of `𝓡_a`: `((e_0, z_0), (p_1, q_1), ((p_2, t_1), (q_2, s_1)),
((p_3, t_2), (q_3, s_2)))`. -/
abbrev ShIdxA (n : ℕ) : Type :=
  (Fin n × Fin n) × (Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n)) ×
    ((Fin n × Fin n) × (Fin n × Fin n))

/-- The cells of `M₁` in the patterns of `𝓡_a`. -/
def shSA (a b x y : Fin n) : ShIdxA n → List (Fin n × Fin n) :=
  fun ⟨_, ⟨p1, q1⟩, ⟨⟨p2, t1⟩, ⟨q2, s1⟩⟩, ⟨⟨_, t2⟩, ⟨_, s2⟩⟩⟩ ↦
    [(a, x), (b, y), (p1, s1), (q1, t1), (p2, s2), (q2, t2)]

/-- The cells of `M₂` in the patterns of `𝓡_a`. -/
def shUA (x y : Fin n) : ShIdxA n → List (Fin n × Fin n) :=
  fun ⟨c0, ⟨p1, q1⟩, ⟨⟨p2, t1⟩, ⟨q2, s1⟩⟩, ⟨⟨p3, t2⟩, ⟨q3, s2⟩⟩⟩ ↦
    [c0, (p1, x), (q1, y), (p2, s1), (q2, t1), (p3, s2), (q3, t2)]

/-- The patterns of `𝓡_a`. -/
def shTA (G : Graph n) (a b x y : Fin n) : Finset (ShIdxA n) :=
  shT0 G a b ×ˢ shT2 G y x ×ˢ shT4 G ×ˢ shT4 G

theorem card_shTA_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (a b x y : Fin n) :
    (shTA G a b x y).card ≤ 16 * (n - h) ^ 4 * n ^ 7 := by
  rw [shTA, card_product, card_product, card_product]
  refine (Nat.mul_le_mul (card_shT0_le hG a b) (Nat.mul_le_mul (card_shT2_le hG y x)
    (Nat.mul_le_mul (card_shT4_le hG) (card_shT4_le hG)))).trans (le_of_eq (by ring))

/-- The facts `M₂(p_{j+1}) = M₁(p_j)` in the form used below. -/
theorem shOrbit_facts {a b x y : Fin n} {σ τ : Perm (Fin n)} (hA : EvA a b x y σ τ) :
    (τ (zeta σ τ a) = x ∧ τ (zeta σ τ b) = y) ∧
    (τ ((zeta σ τ ^ 2) a) = σ (zeta σ τ a) ∧ τ ((zeta σ τ ^ 2) b) = σ (zeta σ τ b)) ∧
    (τ ((zeta σ τ ^ 3) a) = σ ((zeta σ τ ^ 2) a) ∧
      τ ((zeta σ τ ^ 3) b) = σ ((zeta σ τ ^ 2) b)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [hA.1] using tau_zeta_pow_succ σ τ 0 a
  · simpa [hA.2] using tau_zeta_pow_succ σ τ 0 b
  · simpa using tau_zeta_pow_succ σ τ 1 a
  · simpa using tau_zeta_pow_succ σ τ 1 b
  · simpa using tau_zeta_pow_succ σ τ 2 a
  · simpa using tau_zeta_pow_succ σ τ 2 b

/-- The events `𝓕_0, …, 𝓕_3` in the form used below. -/
theorem shF_facts {G : Graph n} {a b x y : Fin n} {σ τ : Perm (Fin n)} (hA : EvA a b x y σ τ) :
    (ShF G a b σ τ 0 → (a, τ b) ∉ G ∨ (b, τ a) ∉ G) ∧
    (ShF G a b σ τ 1 → (zeta σ τ a, y) ∉ G ∨ (zeta σ τ b, x) ∉ G) ∧
    (ShF G a b σ τ 2 → ((zeta σ τ ^ 2) a, σ (zeta σ τ b)) ∉ G ∨
      ((zeta σ τ ^ 2) b, σ (zeta σ τ a)) ∉ G) ∧
    (ShF G a b σ τ 3 → ((zeta σ τ ^ 3) a, σ ((zeta σ τ ^ 2) b)) ∉ G ∨
      ((zeta σ τ ^ 3) b, σ ((zeta σ τ ^ 2) a)) ∉ G) := by
  obtain ⟨⟨e1a, e1b⟩, ⟨e2a, e2b⟩, e3a, e3b⟩ := shOrbit_facts hA
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [ShF] using h
  · simpa [ShF, e1a, e1b] using h
  · simpa [ShF, e2a, e2b] using h
  · simpa [ShF, e3a, e3b] using h

theorem exists_shNestA {G : Graph n} {a b x y : Fin n} {σ τ : Perm (Fin n)}
    (hA : EvA a b x y σ τ) (hD : ShD (zeta σ τ) a b 3) (h0 : ShF G a b σ τ 0)
    (h1 : ShF G a b σ τ 1) (h2 : ShF G a b σ τ 2) (h3 : ShF G a b σ τ 3) :
    ShNest (shTA G a b x y) (shSA a b x y) (shUA x y) σ τ := by
  obtain ⟨⟨e1a, e1b⟩, ⟨e2a, e2b⟩, e3a, e3b⟩ := shOrbit_facts hA
  obtain ⟨f0, f1, f2, f3⟩ := shF_facts (G := G) hA
  have main : ∀ e0 : Fin n, (e0, τ e0) ∈ shT0 G a b → (e0 = a ∨ e0 = b) →
      ShNest (shTA G a b x y) (shSA a b x y) (shUA x y) σ τ := by
    intro e0 hc0 he
    refine ⟨((e0, τ e0), (zeta σ τ a, zeta σ τ b),
      (((zeta σ τ ^ 2) a, σ (zeta σ τ b)), ((zeta σ τ ^ 2) b, σ (zeta σ τ a))),
      (((zeta σ τ ^ 3) a, σ ((zeta σ τ ^ 2) b)), ((zeta σ τ ^ 3) b, σ ((zeta σ τ ^ 2) a)))),
      ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [shTA, mem_product]
      exact ⟨hc0, mem_shT2.mpr (f1 h1), mem_shT4.mpr (f2 h2), mem_shT4.mpr (f3 h3)⟩
    · simpa [shSA] using hD.nodup_map
        [(0, true), (0, false), (1, true), (1, false), (2, true), (2, false)]
        (by decide) (by decide)
    · rcases he with rfl | rfl
      · simpa [shUA] using hD.nodup_map
          [(0, true), (1, true), (1, false), (2, true), (2, false), (3, true), (3, false)]
          (by decide) (by decide)
      · simpa [shUA] using hD.nodup_map
          [(0, false), (1, true), (1, false), (2, true), (2, false), (3, true), (3, false)]
          (by decide) (by decide)
    · simp [ShPat, shSA, shUA, hA.1, hA.2, e1a, e1b, e2a, e2b, e3a, e3b]
  rcases f0 h0 with h | h
  · exact main b (mem_shT0.mpr (Or.inl ⟨rfl, h⟩)) (Or.inr rfl)
  · exact main a (mem_shT0.mpr (Or.inr ⟨rfl, h⟩)) (Or.inl rfl)

/- ### The case `𝓡_b` -/

/-- The index type of the patterns of `𝓡_b`:
`((p_1, q_1), ((p_2, t_1), (q_2, s_1)), e, β, σ')`, where `ϖ = p_2` if `β` and `ϖ = q_2`
otherwise. -/
abbrev ShIdxB (n : ℕ) : Type :=
  (Fin n × Fin n) × ((Fin n × Fin n) × (Fin n × Fin n)) × Fin n × Bool × Fin n

/-- The cells of `M₁` in the patterns of `𝓡_b`. -/
def shSB (a b x y : Fin n) : ShIdxB n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, ⟨⟨p2, t1⟩, ⟨q2, s1⟩⟩, _, β, s'⟩ ↦
    [(a, x), (b, y), (p1, s1), (q1, t1), (cond β p2 q2, s')]

/-- The cells of `M₂` in the patterns of `𝓡_b`. -/
def shUB (x y : Fin n) : ShIdxB n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, ⟨⟨p2, t1⟩, ⟨q2, s1⟩⟩, e, _, s'⟩ ↦
    [(e, s'), (p1, x), (q1, y), (p2, s1), (q2, t1)]

/-- The patterns of `𝓡_b`. -/
def shTB (G : Graph n) (a b x y : Fin n) : Finset (ShIdxB n) :=
  shT2 G y x ×ˢ shT4 G ×ˢ ({a, b} : Finset (Fin n)) ×ˢ univ ×ˢ univ

theorem card_shTB_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (a b x y : Fin n) :
    (shTB G a b x y).card ≤ 16 * (n - h) ^ 2 * n ^ 5 := by
  rw [shTB, card_product, card_product, card_product, card_product, card_univ, card_univ,
    Fintype.card_bool, Fintype.card_fin]
  refine (Nat.mul_le_mul (card_shT2_le hG y x) (Nat.mul_le_mul (card_shT4_le hG)
    (Nat.mul_le_mul card_le_two le_rfl))).trans (le_of_eq (by ring))

theorem exists_shNestB {G : Graph n} {a b x y : Fin n} {σ τ : Perm (Fin n)}
    (hA : EvA a b x y σ τ) (hD : ShD (zeta σ τ) a b 2)
    (h1 : ShF G a b σ τ 1) (h2 : ShF G a b σ τ 2) (hC : ShC a b σ τ 3) :
    ShNest (shTB G a b x y) (shSB a b x y) (shUB x y) σ τ := by
  obtain ⟨⟨e1a, e1b⟩, ⟨e2a, e2b⟩, e3a, e3b⟩ := shOrbit_facts hA
  obtain ⟨-, f1, f2, -⟩ := shF_facts (G := G) hA
  have main : ∀ (e : Fin n) (β : Bool), (e = a ∨ e = b) →
      τ e = σ (cond β ((zeta σ τ ^ 2) a) ((zeta σ τ ^ 2) b)) →
      ShNest (shTB G a b x y) (shSB a b x y) (shUB x y) σ τ := by
    intro e β he hτ
    refine ⟨((zeta σ τ a, zeta σ τ b),
      (((zeta σ τ ^ 2) a, σ (zeta σ τ b)), ((zeta σ τ ^ 2) b, σ (zeta σ τ a))), e, β, τ e),
      ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [shTB, mem_product, mem_univ, and_true]
      exact ⟨mem_shT2.mpr (f1 h1), mem_shT4.mpr (f2 h2), by rcases he with rfl | rfl <;> simp⟩
    · cases β
      · simpa [shSB] using hD.nodup_map
          [(0, true), (0, false), (1, true), (1, false), (2, false)] (by decide) (by decide)
      · simpa [shSB] using hD.nodup_map
          [(0, true), (0, false), (1, true), (1, false), (2, true)] (by decide) (by decide)
    · rcases he with rfl | rfl
      · simpa [shUB] using hD.nodup_map
          [(0, true), (1, true), (1, false), (2, true), (2, false)] (by decide) (by decide)
      · simpa [shUB] using hD.nodup_map
          [(0, false), (1, true), (1, false), (2, true), (2, false)] (by decide) (by decide)
    · cases β <;> simp [ShPat, shSB, shUB, hA.1, hA.2, e1a, e1b, e2a, e2b, hτ]
  rcases hC with h | h | h | h
  · exact main a true (Or.inl rfl) ((congrArg τ h).symm.trans e3a)
  · exact main b true (Or.inr rfl) ((congrArg τ h).symm.trans e3a)
  · exact main a false (Or.inl rfl) ((congrArg τ h).symm.trans e3b)
  · exact main b false (Or.inr rfl) ((congrArg τ h).symm.trans e3b)

/- ### The case `𝓡_c` -/

/-- The index type of the patterns of `𝓡_c`, first kind: `((p_1, q_1), (e, σ'), β)`, where
`ϖ = p_1` if `β` and `ϖ = q_1` otherwise. -/
abbrev ShIdxC1 (n : ℕ) : Type := (Fin n × Fin n) × (Fin n × Fin n) × Bool

/-- The cells of `M₁` in the patterns of `𝓡_c`, first kind. -/
def shSC1 (a b x y : Fin n) : ShIdxC1 n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, ⟨_, s'⟩, β⟩ ↦ [(a, x), (b, y), (cond β p1 q1, s')]

/-- The cells of `M₂` in the patterns of `𝓡_c`, first kind. -/
def shUC1 (x y : Fin n) : ShIdxC1 n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, c, _⟩ ↦ [c, (p1, x), (q1, y)]

/-- The patterns of `𝓡_c`, first kind: `(e', M₂(e)) ∉ G`. -/
def shTC1 (G : Graph n) (a b x y : Fin n) : Finset (ShIdxC1 n) :=
  shT2 G y x ×ˢ shT0 G a b ×ˢ univ

/-- The index type of the patterns of `𝓡_c`, second kind:
`((p_1, q_1), (e', z_0), e, β, σ')`. -/
abbrev ShIdxC2 (n : ℕ) : Type := (Fin n × Fin n) × (Fin n × Fin n) × Fin n × Bool × Fin n

/-- The cells of `M₁` in the patterns of `𝓡_c`, second kind. -/
def shSC2 (a b x y : Fin n) : ShIdxC2 n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, _, _, β, s'⟩ ↦ [(a, x), (b, y), (cond β p1 q1, s')]

/-- The cells of `M₂` in the patterns of `𝓡_c`, second kind. -/
def shUC2 (x y : Fin n) : ShIdxC2 n → List (Fin n × Fin n) :=
  fun ⟨⟨p1, q1⟩, c, e, _, s'⟩ ↦ [c, (e, s'), (p1, x), (q1, y)]

/-- The patterns of `𝓡_c`, second kind: `(e, M₂(e')) ∉ G`. -/
def shTC2 (G : Graph n) (a b x y : Fin n) : Finset (ShIdxC2 n) :=
  shT2 G y x ×ˢ shT0 G a b ×ˢ ({a, b} : Finset (Fin n)) ×ˢ univ ×ˢ univ

theorem card_shTC1_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (a b x y : Fin n) :
    (shTC1 G a b x y).card ≤ 8 * (n - h) ^ 2 * n := by
  rw [shTC1, card_product, card_product, card_univ, Fintype.card_bool]
  refine (Nat.mul_le_mul (card_shT2_le hG y x) (Nat.mul_le_mul (card_shT0_le hG a b)
    le_rfl)).trans (le_of_eq (by ring))

theorem card_shTC2_le {G : Graph n} {h : ℕ} (hG : IsRegular h G) (a b x y : Fin n) :
    (shTC2 G a b x y).card ≤ 16 * (n - h) ^ 2 * n ^ 2 := by
  rw [shTC2, card_product, card_product, card_product, card_product, card_univ, card_univ,
    Fintype.card_bool, Fintype.card_fin]
  refine (Nat.mul_le_mul (card_shT2_le hG y x) (Nat.mul_le_mul (card_shT0_le hG a b)
    (Nat.mul_le_mul card_le_two le_rfl))).trans (le_of_eq (by ring))

theorem exists_shNestC {G : Graph n} {a b x y : Fin n} {σ τ : Perm (Fin n)}
    (hA : EvA a b x y σ τ) (hD : ShD (zeta σ τ) a b 1)
    (h0 : ShF G a b σ τ 0) (h1 : ShF G a b σ τ 1) (hC : ShC a b σ τ 2) :
    ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
      ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ := by
  obtain ⟨⟨e1a, e1b⟩, ⟨e2a, e2b⟩, -⟩ := shOrbit_facts hA
  obtain ⟨f0, f1, -, -⟩ := shF_facts (G := G) hA
  have main1 : ∀ (e : Fin n) (β : Bool), (e, τ e) ∈ shT0 G a b → (e = a ∨ e = b) →
      τ e = σ (cond β (zeta σ τ a) (zeta σ τ b)) →
      ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ := by
    intro e β hc he hτ
    refine ⟨((zeta σ τ a, zeta σ τ b), (e, τ e), β), ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [shTC1, mem_product, mem_univ, and_true]
      exact ⟨mem_shT2.mpr (f1 h1), hc⟩
    · cases β
      · simpa [shSC1] using hD.nodup_map
          [(0, true), (0, false), (1, false)] (by decide) (by decide)
      · simpa [shSC1] using hD.nodup_map
          [(0, true), (0, false), (1, true)] (by decide) (by decide)
    · rcases he with rfl | rfl
      · simpa [shUC1] using hD.nodup_map
          [(0, true), (1, true), (1, false)] (by decide) (by decide)
      · simpa [shUC1] using hD.nodup_map
          [(0, false), (1, true), (1, false)] (by decide) (by decide)
    · cases β <;> simp [ShPat, shSC1, shUC1, hA.1, hA.2, e1a, e1b, hτ]
  have main2 : ∀ (e e' : Fin n) (β : Bool), (e', τ e') ∈ shT0 G a b →
      (e = a ∧ e' = b ∨ e = b ∧ e' = a) →
      τ e = σ (cond β (zeta σ τ a) (zeta σ τ b)) →
      ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ := by
    intro e e' β hc he hτ
    refine ⟨((zeta σ τ a, zeta σ τ b), (e', τ e'), e, β, τ e), ?_, ⟨?_, ?_⟩, ?_⟩
    · simp only [shTC2, mem_product, mem_univ, and_true]
      exact ⟨mem_shT2.mpr (f1 h1), hc, by rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp⟩
    · cases β
      · simpa [shSC2] using hD.nodup_map
          [(0, true), (0, false), (1, false)] (by decide) (by decide)
      · simpa [shSC2] using hD.nodup_map
          [(0, true), (0, false), (1, true)] (by decide) (by decide)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [shUC2] using hD.nodup_map
          [(0, false), (0, true), (1, true), (1, false)] (by decide) (by decide)
      · simpa [shUC2] using hD.nodup_map
          [(0, true), (0, false), (1, true), (1, false)] (by decide) (by decide)
    · cases β <;> simp [ShPat, shSC2, shUC2, hA.1, hA.2, e1a, e1b, hτ]
  have ha : ∀ β : Bool, τ a = σ (cond β (zeta σ τ a) (zeta σ τ b)) →
      ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
        ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ := by
    intro β hτ
    rcases f0 h0 with h | h
    · exact Or.inr (main2 a b β (mem_shT0.mpr (Or.inl ⟨rfl, h⟩)) (Or.inl ⟨rfl, rfl⟩) hτ)
    · exact Or.inl (main1 a β (mem_shT0.mpr (Or.inr ⟨rfl, h⟩)) (Or.inl rfl) hτ)
  have hb : ∀ β : Bool, τ b = σ (cond β (zeta σ τ a) (zeta σ τ b)) →
      ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
        ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ := by
    intro β hτ
    rcases f0 h0 with h | h
    · exact Or.inl (main1 b β (mem_shT0.mpr (Or.inl ⟨rfl, h⟩)) (Or.inr rfl) hτ)
    · exact Or.inr (main2 b a β (mem_shT0.mpr (Or.inr ⟨rfl, h⟩)) (Or.inr ⟨rfl, rfl⟩) hτ)
  rcases hC with h | h | h | h
  · exact ha true ((congrArg τ h).symm.trans e2a)
  · exact hb true ((congrArg τ h).symm.trans e2a)
  · exact ha false ((congrArg τ h).symm.trans e2b)
  · exact hb false ((congrArg τ h).symm.trans e2b)

/- ### The rest term -/

/-- **Lemma `lem:rest`** (rest term), division-free. Let `G` be regular of degree `h = k + 2` with
`8h̄ ≤ n`, `n ≥ 184`, and `Λ' ≥ Λ_{h-2}`. Then for every switch `(a, b, x, y)` of `G`
`h(h-1) wt(𝒜 ∩ 𝓡) ≤ 2^17 Λ'^13 (h̄⁴/n⁴ + h̄²/n³) f(G)`,
i.e. `ξ = h(h-1) ℙ(𝓡) ≤ C₀' Λ'^13 (h̄⁴/n⁴ + h̄²/n³)` with `C₀' = 2^17`. -/
theorem sharp_rest {G : Graph n} (hG : IsRegular (k + 2) G) {a b x y : Fin n}
    (hs : Switchable G a b x y) {Λ' : ℝ} (hΛ : SwitchBound n k Λ')
    (h8 : 8 * (n - (k + 2)) ≤ n) (h184 : 184 ≤ n) :
    ((k : ℝ) + 2) * (k + 1) * mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ)
      ≤ 2 ^ 17 * Λ' ^ 13 * (((n : ℝ) - (k + 2 : ℕ)) ^ 4 / (n : ℝ) ^ 4
          + ((n : ℝ) - (k + 2 : ℕ)) ^ 2 / (n : ℝ) ^ 3) * decompCount (k + 2) G := by
  have hkn : k + 2 ≤ n := (hs.lt_of_isRegular hG).le
  have hm : ((n - (k + 2) : ℕ) : ℝ) = (n : ℝ) - (k + 2 : ℕ) := Nat.cast_sub hkn
  have h8' : (8 : ℝ) * ((n : ℝ) - (k + 2 : ℕ)) ≤ n := by
    rw [← hm]; exact_mod_cast h8
  have h184' : (184 : ℝ) ≤ n := by exact_mod_cast h184
  have hn1 : (n : ℝ) / 2 ≤ shN1 n (k + 2) := by
    rw [shN1]; linarith
  have hsub : mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ)
      ≤ mass k G (ShNest (shTA G a b x y) (shSA a b x y) (shUA x y))
        + (mass k G (ShNest (shTB G a b x y) (shSB a b x y) (shUB x y))
        + (mass k G (ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y))
        + mass k G (ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y)))) := by
    have h1 : mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ)
        ≤ mass k G (fun σ τ ↦ ShNest (shTA G a b x y) (shSA a b x y) (shUA x y) σ τ ∨
          (ShNest (shTB G a b x y) (shSB a b x y) (shUB x y) σ τ ∨
          (ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
            ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ))) := by
      refine mass_mono fun σ τ hcf hE ↦ ?_
      obtain ⟨hD1, h0, h1, hrest⟩ := shRest_struct hs hcf hE.1 hE.2
      rcases hrest with hC2 | ⟨hD2, h2, hC3 | ⟨hD3, h3⟩⟩
      · exact Or.inr (Or.inr (exists_shNestC hE.1 hD1 h0 h1 hC2))
      · exact Or.inr (Or.inl (exists_shNestB hE.1 hD2 h1 h2 hC3))
      · exact Or.inl (exists_shNestA hE.1 hD3 h0 h1 h2 h3)
    have h2 := mass_or_le k G (ShNest (shTA G a b x y) (shSA a b x y) (shUA x y))
      (fun σ τ ↦ ShNest (shTB G a b x y) (shSB a b x y) (shUB x y) σ τ ∨
          (ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
            ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ))
    have h3 := mass_or_le k G (ShNest (shTB G a b x y) (shSB a b x y) (shUB x y))
      (fun σ τ ↦ ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) σ τ ∨
            ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) σ τ)
    have h4 := mass_or_le k G (ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y))
      (ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y))
    omega
  have bA := sharp_union_pattern hkn hG hΛ hn1 (shTA G a b x y) (shSA a b x y) (shUA x y) 13
    (fun _ ↦ rfl) (fun z ↦ ⟨by rw [show (shSA a b x y z).length = 6 from rfl]; norm_num,
      by rw [show (shUA x y z).length = 7 from rfl]; norm_num⟩)
    (c := ((16 * (n - (k + 2)) ^ 4 * n ^ 7 : ℕ) : ℝ))
    (by exact_mod_cast card_shTA_le hG a b x y)
  have bB := sharp_union_pattern hkn hG hΛ hn1 (shTB G a b x y) (shSB a b x y) (shUB x y) 10
    (fun _ ↦ rfl) (fun z ↦ ⟨by rw [show (shSB a b x y z).length = 5 from rfl]; norm_num,
      by rw [show (shUB x y z).length = 5 from rfl]; norm_num⟩)
    (c := ((16 * (n - (k + 2)) ^ 2 * n ^ 5 : ℕ) : ℝ))
    (by exact_mod_cast card_shTB_le hG a b x y)
  have bC1 := sharp_union_pattern hkn hG hΛ hn1 (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y) 6
    (fun _ ↦ rfl) (fun z ↦ ⟨by rw [show (shSC1 a b x y z).length = 3 from rfl]; norm_num,
      by rw [show (shUC1 x y z).length = 3 from rfl]; norm_num⟩)
    (c := ((8 * (n - (k + 2)) ^ 2 * n : ℕ) : ℝ))
    (by exact_mod_cast card_shTC1_le hG a b x y)
  have bC2 := sharp_union_pattern hkn hG hΛ hn1 (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y) 7
    (fun _ ↦ rfl) (fun z ↦ ⟨by rw [show (shSC2 a b x y z).length = 3 from rfl]; norm_num,
      by rw [show (shUC2 x y z).length = 4 from rfl]; norm_num⟩)
    (c := ((16 * (n - (k + 2)) ^ 2 * n ^ 2 : ℕ) : ℝ))
    (by exact_mod_cast card_shTC2_le hG a b x y)
  push_cast [hm] at bA bB bC1 bC2
  have hsub' : (mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ) : ℝ)
      ≤ mass k G (ShNest (shTA G a b x y) (shSA a b x y) (shUA x y))
        + (mass k G (ShNest (shTB G a b x y) (shSB a b x y) (shUB x y))
        + (mass k G (ShNest (shTC1 G a b x y) (shSC1 a b x y) (shUC1 x y))
        + mass k G (ShNest (shTC2 G a b x y) (shSC2 a b x y) (shUC2 x y)))) := by
    exact_mod_cast hsub
  have hk2 : (k : ℝ) + 2 ≤ n := by exact_mod_cast hkn
  have hmk : (n : ℝ) - (k + 2 : ℕ) = (n : ℝ) - ((k : ℝ) + 2) := by push_cast; ring
  rw [hmk] at h8' hm ⊢
  have hM : (0 : ℝ) ≤ (n : ℝ) - ((k : ℝ) + 2) := by linarith
  have hf : (0 : ℝ) ≤ (decompCount (k + 2) G : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ) : ℝ) :=
    Nat.cast_nonneg _
  generalize (n : ℝ) - ((k : ℝ) + 2) = M at *
  generalize (n : ℝ) = N at *
  generalize (decompCount (k + 2) G : ℝ) = f at *
  generalize (mass k G (fun σ τ ↦ EvA a b x y σ τ ∧ ShRest G a b σ τ) : ℝ) = r at *
  have hN : (0 : ℝ) < N := by linarith
  have hL1 := hΛ.one_le
  have hL0 : (0 : ℝ) ≤ Λ' := hΛ.nonneg
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hH : ((k : ℝ) + 2) * (k + 1) ≤ N ^ 2 := by nlinarith
  have eA : N ^ 2 * (16 * M ^ 4 * N ^ 7 * (2 * Λ' / N) ^ 13) = 2 ^ 17 * Λ' ^ 13 * (M ^ 4 / N ^ 4) := by
    field_simp; ring
  have eB : N ^ 2 * (16 * M ^ 2 * N ^ 5 * (2 * Λ' / N) ^ 10) = 2 ^ 14 * Λ' ^ 10 * (M ^ 2 / N ^ 3) := by
    field_simp; ring
  have eC1 : N ^ 2 * (8 * M ^ 2 * N * (2 * Λ' / N) ^ 6) = 2 ^ 9 * Λ' ^ 6 * (M ^ 2 / N ^ 3) := by
    field_simp; ring
  have eC2 : N ^ 2 * (16 * M ^ 2 * N ^ 2 * (2 * Λ' / N) ^ 7) = 2 ^ 11 * Λ' ^ 7 * (M ^ 2 / N ^ 3) := by
    field_simp; ring
  have p10 : Λ' ^ 10 ≤ Λ' ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
  have p6 : Λ' ^ 6 ≤ Λ' ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
  have p7 : Λ' ^ 7 ≤ Λ' ^ 13 := pow_le_pow_right₀ hL1 (by norm_num)
  have p13 : (0 : ℝ) ≤ Λ' ^ 13 := pow_nonneg hL0 _
  have hBq : (0 : ℝ) ≤ M ^ 2 / N ^ 3 := by positivity
  have hcoef : (2 ^ 14 * Λ' ^ 10 + 2 ^ 9 * Λ' ^ 6 + 2 ^ 11 * Λ' ^ 7) * (M ^ 2 / N ^ 3)
      ≤ 2 ^ 17 * Λ' ^ 13 * (M ^ 2 / N ^ 3) :=
    mul_le_mul_of_nonneg_right (by norm_num; linarith) hBq
  calc ((k : ℝ) + 2) * (k + 1) * r ≤ N ^ 2 * r := mul_le_mul_of_nonneg_right hH hr
    _ ≤ N ^ 2 * (16 * M ^ 4 * N ^ 7 * ((2 * Λ' / N) ^ 13 * f)
          + (16 * M ^ 2 * N ^ 5 * ((2 * Λ' / N) ^ 10 * f)
          + (8 * M ^ 2 * N * ((2 * Λ' / N) ^ 6 * f)
          + 16 * M ^ 2 * N ^ 2 * ((2 * Λ' / N) ^ 7 * f)))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (N ^ 2 * (16 * M ^ 4 * N ^ 7 * (2 * Λ' / N) ^ 13)
          + N ^ 2 * (16 * M ^ 2 * N ^ 5 * (2 * Λ' / N) ^ 10)
          + N ^ 2 * (8 * M ^ 2 * N * (2 * Λ' / N) ^ 6)
          + N ^ 2 * (16 * M ^ 2 * N ^ 2 * (2 * Λ' / N) ^ 7)) * f := by ring
    _ = (2 ^ 17 * Λ' ^ 13 * (M ^ 4 / N ^ 4)
          + (2 ^ 14 * Λ' ^ 10 + 2 ^ 9 * Λ' ^ 6 + 2 ^ 11 * Λ' ^ 7) * (M ^ 2 / N ^ 3)) * f := by
        rw [eA, eB, eC1, eC2]; ring
    _ ≤ (2 ^ 17 * Λ' ^ 13 * (M ^ 4 / N ^ 4) + 2 ^ 17 * Λ' ^ 13 * (M ^ 2 / N ^ 3)) * f :=
        mul_le_mul_of_nonneg_right (by linarith) hf
    _ = _ := by ring

end Erdos725Proof
