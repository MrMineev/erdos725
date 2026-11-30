import Erdos725Proof.Identities

/-!
# Perfect matchings of regular bipartite graphs: the permanent inputs of the paper

`matchings G` is the set of perfect matchings of a bipartite graph `G` on `n + n` vertices, as
permutations `σ` of `Fin n` with `(c, σ c) ∈ G` for all `c`.

* `vanDerWaerden`: `per A ≥ n!/n^n` for a doubly stochastic matrix `A` (Egorychev, Falikman).
* `card_matchings_ge`: a `j`-regular graph has at least `n! (j/n)^n` perfect matchings
  (Input "vdw" of the paper).
* `card_matchings_ge_rowBound`: the stronger bound of Schrijver and Gurvits.
* `card_matchings_le_exp`: Brègman's bound `∏_c (r_c!)^{1/r_c}` in terms of the column degrees.
* `card_matchings_le`: a `j`-regular graph has at most `(j!)^{n/j}` perfect matchings
  (Input "bregman" of the paper).
* `decompCount_succ`: `f(G) = ∑_σ f(G ∖ σ)` over the perfect matchings `σ` of `G`.
* `decompCount_ge`, `decompCount_le`: for an `h`-regular graph `G`,
  `∏_{j ≤ h} n! (j/n)^n ≤ f(G) ≤ ∏_{j ≤ h} (j!)^{n/j}` (the form in which the paper uses the two
  inputs, in step (1) of the proof of the spectral gap lemma).
* `L_le_card_regGraphs_mul`: `L(d, n) ≤ N_d ∏_{j ≤ d} (j!)^{n/j}`, a lower bound for the number
  `N_d` of `d`-regular graphs. This is weaker than Input "or" of the paper (Ordentlich–Roth),
  which is not proved here.

The lower bounds are consequences of `LatinAsymptotics.gurvits_permanent`. The upper bound is
Radhakrishnan's entropy proof, with `LatinAsymptotics.exists_order_rule`.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching

variable {n : ℕ}

open scoped Classical in
/-- The perfect matchings of `G`: the permutations `σ` with `(c, σ c) ∈ G` for every column `c`. -/
noncomputable def matchings (G : Graph n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ ↦ ∀ c, (c, σ c) ∈ G

theorem mem_matchings {G : Graph n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ matchings G ↔ ∀ c, (c, σ c) ∈ G := by
  classical simp [matchings]

/-- The biadjacency matrix of `G`: entry `(s, c)` is `1` if `(c, s)` is a cell of `G`. -/
def adj (G : Graph n) : Matrix (Fin n) (Fin n) ℝ := fun s c ↦ if (c, s) ∈ G then 1 else 0

/-- The permanent of the biadjacency matrix is the number of perfect matchings. -/
theorem permanent_adj (G : Graph n) : (adj G).permanent = (matchings G).card := by
  classical
  rw [Matrix.permanent]
  have : ∀ σ : Equiv.Perm (Fin n),
      ∏ c, adj G (σ c) c = if ∀ c, (c, σ c) ∈ G then (1 : ℝ) else 0 := by
    intro σ
    unfold adj
    rw [Finset.prod_ite_zero]
    simp
  simp_rw [this]
  rw [Finset.sum_boole, matchings]

theorem adj_col_sum (G : Graph n) (c : Fin n) : ∑ s, adj G s c = (colCells G c).card := by
  classical
  unfold adj
  rw [Finset.sum_boole]
  congr 1
  refine card_bij (fun s _ ↦ (c, s)) ?_ ?_ ?_
  · intro s hs; simpa [colCells] using hs
  · intro s _ t _ h; exact (Prod.mk.inj h).2
  · rintro ⟨a, s⟩ hp
    obtain ⟨hq, rfl⟩ : (a, s) ∈ G ∧ a = c := by simpa [colCells] using hp
    exact ⟨s, by simpa using hq, rfl⟩

theorem adj_row_sum (G : Graph n) (s : Fin n) : ∑ c, adj G s c = (symCells G s).card := by
  classical
  unfold adj
  rw [Finset.sum_boole]
  congr 1
  refine card_bij (fun c _ ↦ (c, s)) ?_ ?_ ?_
  · intro c hc; simpa [symCells] using hc
  · intro c _ t _ h; exact (Prod.mk.inj h).1
  · rintro ⟨c, a⟩ hp
    obtain ⟨hq, rfl⟩ : (c, a) ∈ G ∧ a = s := by simpa [symCells] using hp
    exact ⟨c, by simpa using hq, rfl⟩

theorem adj_col_support (G : Graph n) (c : Fin n) :
    (univ.filter fun s ↦ adj G s c ≠ 0).card = (colCells G c).card := by
  classical
  have h := adj_col_sum G c
  unfold adj at h ⊢
  rw [Finset.sum_boole] at h
  have e : (univ.filter fun s ↦ (if (c, s) ∈ G then (1 : ℝ) else 0) ≠ 0)
      = univ.filter fun s ↦ (c, s) ∈ G := by
    ext s; simp
  rw [e]
  exact_mod_cast h

/-- **The van der Waerden bound** (Egorychev, Falikman): `per A ≥ n!/n^n` for every `n × n`
doubly stochastic matrix `A`. First part of Input "vdw" of the paper. -/
theorem vanDerWaerden (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n ≤ A.permanent := by
  classical
  have h := gurvits_permanent A hA n fun j ↦ by
    simpa using card_le_univ (univ.filter fun i ↦ A i j ≠ 0)
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ gurvitsG (min (i + 1) n)) n,
    prod_gurvitsG_min n n le_rfl, prod_gurvitsG_range, Nat.sub_self, pow_zero, mul_one] at h
  exact h

theorem adj_smul_mem_doublyStochastic {j : ℕ} {G : Graph n} (hG : IsRegular j G) (hj : 0 < j) :
    (j : ℝ)⁻¹ • adj G ∈ doublyStochastic ℝ (Fin n) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun s c ↦ ?_, fun s ↦ ?_, fun c ↦ ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul]
    apply mul_nonneg (inv_nonneg.2 hj'.le)
    unfold adj; split_ifs <;> norm_num
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    rw [adj_row_sum, hG.2 s]
    exact inv_mul_cancel₀ hj'.ne'
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sum]
    rw [adj_col_sum, hG.1 c]
    exact inv_mul_cancel₀ hj'.ne'

/-- The matchings of a `0`-regular graph on `n + n` vertices, `n > 0`: there are none. -/
theorem IsRegular.pos_of_matching {j : ℕ} {G : Graph n} (hG : IsRegular j G) (hn : 0 < n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matchings G) : 0 < j := by
  rw [← hG.1 ⟨0, hn⟩, card_pos]
  exact ⟨(⟨0, hn⟩, σ ⟨0, hn⟩), by simpa [colCells] using mem_matchings.mp hσ _⟩

/-- **Input "vdw" of the paper.** A `j`-regular bipartite graph on `n + n` vertices has at least
`n! (j/n)^n` perfect matchings. -/
theorem card_matchings_ge {j : ℕ} {G : Graph n} (hG : IsRegular j G) :
    (n.factorial : ℝ) * ((j : ℝ) / n) ^ n ≤ (matchings G).card := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (matchings (n := 0) G).card = 1 := by
        rw [card_eq_one]
        exact ⟨1, by ext σ; simp [mem_matchings, Subsingleton.elim σ 1]⟩
      simp [this]
    · simp [hn.ne']
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h := vanDerWaerden _ (adj_smul_mem_doublyStochastic hG hj)
  rw [Matrix.permanent_smul, Fintype.card_fin, permanent_adj] at h
  calc (n.factorial : ℝ) * ((j : ℝ) / n) ^ n
      = (j : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) := by rw [div_pow]; ring
    _ ≤ (j : ℝ) ^ n * ((j : ℝ)⁻¹ ^ n * (matchings G).card) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hj'.le n)
    _ = (matchings G).card := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hj'.ne', one_pow, one_mul]

/-- **The bound of Schrijver and Gurvits.** A `j`-regular bipartite graph on `n + n` vertices has
at least `rowBound n j = j^n ∏_{i < n} g(min(i + 1, j))` perfect matchings, where
`g(k) = ((k-1)/k)^(k-1)`; for `j ≤ n` this is `j^n (j!/j^j) ((j-1)/j)^((j-1)(n-j))`
(`LatinAsymptotics.rowBound_eq`). -/
theorem card_matchings_ge_rowBound {j : ℕ} {G : Graph n} (hG : IsRegular j G) (hj : 0 < j) :
    rowBound n j ≤ (matchings G).card := by
  classical
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hcol : ∀ c, (univ.filter fun s ↦ ((j : ℝ)⁻¹ • adj G) s c ≠ 0).card ≤ j := by
    intro c
    rw [← hG.1 c, ← adj_col_support G c]
    apply card_le_card
    intro s
    simp only [mem_filter, mem_univ, true_and, Matrix.smul_apply, smul_eq_mul]
    intro h h0
    exact h (by rw [h0, mul_zero])
  have h := gurvits_permanent _ (adj_smul_mem_doublyStochastic hG hj) j hcol
  rw [Matrix.permanent_smul, Fintype.card_fin, permanent_adj] at h
  unfold rowBound
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  calc (j : ℝ) ^ n * ∏ i : Fin n, gurvitsG (min (i.val + 1) j)
      ≤ (j : ℝ) ^ n * ((j : ℝ)⁻¹ ^ n * (matchings G).card) :=
        mul_le_mul_of_nonneg_left h (pow_nonneg hj'.le n)
    _ = (matchings G).card := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hj'.ne', one_pow, one_mul]

/-- The symbols available at the column `u` when the columns of `R` have been revealed. -/
def gAvail (G : Graph n) (u : Fin n) (R : Finset (Fin n)) (σ : Fin n → Fin n) :
    Finset (Fin n) :=
  univ.filter fun w ↦ (u, w) ∈ G ∧ ∀ c ∈ R, σ c ≠ w

/-- Guess uniformly among the available symbols. -/
noncomputable def gGuess (G : Graph n) : Guess (Fin n) (Fin n) where
  ρ u R σ w := if w ∈ gAvail G u R σ then ((gAvail G u R σ).card : ℝ)⁻¹ else 0
  nonneg u R σ w := by split_ifs <;> positivity
  sum_le u R σ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : univ.filter (fun w ↦ w ∈ gAvail G u R σ) = gAvail G u R σ := by ext; simp
    rw [this]
    exact mul_inv_le_one
  congr u R σ σ' h := by
    have : gAvail G u R σ = gAvail G u R σ' := by
      unfold gAvail
      refine filter_congr fun w _ ↦ ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c hc ↦ by rw [← h c hc]; exact h2 c hc⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun c hc ↦ by rw [h c hc]; exact h2 c hc⟩
    funext w
    simp only [this]

/-- The columns other than `u` whose symbol in `σ` is adjacent to `u`. -/
def gAlt (G : Graph n) (σ : Fin n → Fin n) (u : Fin n) : Finset (Fin n) :=
  (univ.erase u).filter fun c ↦ (u, σ c) ∈ G

theorem card_gAlt (G : Graph n) {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    (hG : ∀ c, (c, σ c) ∈ G) (u : Fin n) :
    (gAlt G σ u).card = (colCells G u).card - 1 := by
  have hJ : (univ.filter fun c ↦ (u, σ c) ∈ G).card = (colCells G u).card := by
    refine card_bij (fun c _ ↦ (u, σ c)) ?_ ?_ ?_
    · intro c hc; simpa [colCells] using hc
    · intro c _ c' _ h; exact hσ (Prod.mk.inj h).2
    · rintro ⟨a, s⟩ hp
      obtain ⟨hq, rfl⟩ : (a, s) ∈ G ∧ a = u := by simpa [colCells] using hp
      obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) s
      exact ⟨c, by simpa using hq, rfl⟩
  have e : gAlt G σ u = (univ.filter fun c ↦ (u, σ c) ∈ G).erase u := by
    ext c; simp [gAlt, and_comm]
  rw [e, card_erase_of_mem, hJ]
  simpa using hG u

theorem card_gAvail (G : Graph n) {σ : Fin n → Fin n} (hσ : Function.Injective σ)
    (hG : ∀ c, (c, σ c) ∈ G) (u : Fin n) {R : Finset (Fin n)} (hR : R ⊆ univ.erase u) :
    (gAvail G u R σ).card = 1 + (((univ.erase u) \ R) ∩ gAlt G σ u).card := by
  have huR : u ∉ R := fun h ↦ by simpa using hR h
  have e : gAvail G u R σ = (insert u (((univ.erase u) \ R) ∩ gAlt G σ u)).image σ := by
    ext w
    obtain ⟨c, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) w
    simp only [gAvail, gAlt, mem_filter, mem_univ, true_and, mem_image, mem_insert, mem_inter,
      mem_sdiff, mem_erase, ne_eq, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c, ?_, rfl⟩
      by_cases hc : c = u
      · exact Or.inl hc
      · exact Or.inr ⟨⟨hc, fun hcR ↦ h2 c hcR rfl⟩, hc, h1⟩
    · rintro ⟨c', hc', hcc⟩
      obtain rfl := hσ hcc
      rcases hc' with rfl | ⟨⟨hc, hcR⟩, _, h1⟩
      · exact ⟨hG c', fun c hc h ↦ huR (hσ h ▸ hc)⟩
      · exact ⟨h1, fun c hc h ↦ hcR (hσ h ▸ hc)⟩
  rw [e, card_image_of_injective _ hσ, card_insert_of_notMem (by simp), add_comm]

/-- **Brègman's bound** for a bipartite graph on `n + n` vertices with column degrees `r_c`:
the number of perfect matchings is at most `∏_c (r_c!)^{1/r_c}`, written as
`exp (∑_c ln(r_c!)/r_c)`. First part of Input "bregman" of the paper. -/
theorem card_matchings_le_exp (G : Graph n) :
    ((matchings G).card : ℝ) ≤ Real.exp (∑ c, Real.log ((colCells G c).card.factorial)
      / ((colCells G c).card : ℝ)) := by
  classical
  set T : Finset (Fin n → Fin n) :=
    univ.filter fun σ ↦ Function.Injective σ ∧ ∀ c, (c, σ c) ∈ G with hT
  have hcard : (matchings G).card = T.card := by
    refine card_bij (fun σ _ ↦ ⇑σ) ?_ ?_ ?_
    · intro σ hσ
      exact mem_filter.2 ⟨mem_univ _, σ.injective, mem_matchings.mp hσ⟩
    · intro σ _ τ _ h; exact DFunLike.coe_injective h
    · intro f hf
      obtain ⟨h1, h2⟩ := (mem_filter.1 hf).2
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp h1),
        mem_matchings.mpr h2, rfl⟩
  set g : ℕ → ℝ := fun j ↦ Real.log ((1 + j : ℕ) : ℝ) with hg
  have hmemA : ∀ σ ∈ T, ∀ u R, u ∉ R → σ u ∈ gAvail G u R σ := by
    intro σ hσ u R hu
    obtain ⟨h1, h2⟩ := (mem_filter.1 hσ).2
    simp only [gAvail, mem_filter, mem_univ, true_and]
    exact ⟨h2 u, fun c hc h ↦ hu (h1 h ▸ hc)⟩
  have hpos : ∀ σ ∈ T, ∀ u R, u ∉ R → 0 < (gGuess G).ρ u R σ (σ u) := by
    intro σ hσ u R hu
    have hm := hmemA σ hσ u R hu
    simp only [gGuess, if_pos hm]
    have : 0 < (gAvail G u R σ).card := card_pos.2 ⟨_, hm⟩
    positivity
  obtain ⟨Q, hQ0, hQ1, hQ⟩ := exists_order_rule (gGuess G) T hpos
  set c0 : ℝ := ∑ c, Real.log ((colCells G c).card.factorial) / ((colCells G c).card : ℝ)
    with hc0
  have hval : ∀ σ ∈ T, Q σ = Real.exp (-c0) := by
    intro σ hσ
    obtain ⟨hQpos, hlog⟩ := hQ σ hσ
    obtain ⟨h1, h2⟩ := (mem_filter.1 hσ).2
    have key : ∀ u : Fin n, ∫ s in (0 : ℝ)..1, ∑ R ∈ (univ.erase u).powerset,
        (1 - s) ^ R.card * s ^ (Fintype.card (Fin n) - 1 - R.card)
          * -Real.log ((gGuess G).ρ u R σ (σ u))
        = Real.log ((colCells G u).card.factorial) / ((colCells G u).card : ℝ) := by
      intro u
      set d := (colCells G u).card with hd
      have hd1 : 1 ≤ d := card_pos.2 ⟨(u, σ u), by simpa [colCells] using h2 u⟩
      set V : Finset (Fin n) := univ.erase u with hV
      set I := gAlt G σ u with hI
      have hIV : I ⊆ V := filter_subset _ _
      have hVc : V.card = Fintype.card (Fin n) - 1 := card_erase_of_mem (mem_univ u)
      have hIc : I.card = d - 1 := card_gAlt G h1 h2 u
      have e : ∀ s ∈ Set.uIcc (0 : ℝ) 1, ∑ R ∈ V.powerset,
          (1 - s) ^ R.card * s ^ (Fintype.card (Fin n) - 1 - R.card)
            * -Real.log ((gGuess G).ρ u R σ (σ u)) = binE s (d - 1) g := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [← hIc, ← Eb_card hs.1 hs.2 hIV g, Eb_compl]
        unfold Eb
        refine sum_congr rfl fun R hR ↦ ?_
        have hRV := mem_powerset.1 hR
        have huR : u ∉ R := fun h ↦ by simpa [hV] using hRV h
        have hm := hmemA σ hσ u R huR
        simp only [gGuess, if_pos hm, Real.log_inv, neg_neg]
        rw [card_gAvail G h1 h2 u hRV, hVc, sub_sub_cancel]
      have hd' : d - 1 + 1 = d := by omega
      rw [intervalIntegral.integral_congr e, integral_binE, hd', sum_log_succ']
      congr 1
      rw [← hd']; push_cast; ring
    have : -Real.log (Q σ) = c0 := by
      rw [hlog, sum_congr rfl fun u _ ↦ key u]
    rw [← this, neg_neg, Real.exp_log hQpos]
  have hsum : (T.card : ℝ) * Real.exp (-c0) ≤ 1 := by
    have : ∑ σ ∈ T, Q σ ≤ ∑ σ, Q σ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun σ _ _ ↦ hQ0 σ
    rw [sum_congr rfl hval, sum_const, nsmul_eq_mul] at this
    exact this.trans hQ1
  rw [hcard]
  have h := Real.exp_pos (-c0)
  rw [Real.exp_neg] at hsum
  have h2 := Real.exp_pos c0
  rwa [← div_eq_mul_inv, div_le_one h2] at hsum

/-- **Input "bregman" of the paper.** A `j`-regular bipartite graph on `n + n` vertices has at
most `(j!)^{n/j}` perfect matchings (the exponent `n/j` is a real number). -/
theorem card_matchings_le {j : ℕ} {G : Graph n} (hG : IsRegular j G) :
    ((matchings G).card : ℝ) ≤ (j.factorial : ℝ) ^ ((n : ℝ) / j) := by
  refine (card_matchings_le_exp G).trans (le_of_eq ?_)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  simp only [hG.1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.rpow_def_of_pos hf]
  congr 1
  ring

/-- The matchingCells of a permutation. -/
def matchingCells (σ : Equiv.Perm (Fin n)) : Graph n := univ.image fun c ↦ (c, σ c)

theorem mem_matchingCells {σ : Equiv.Perm (Fin n)} {p : Fin n × Fin n} : p ∈ matchingCells σ ↔ σ p.1 = p.2 := by
  obtain ⟨a, s⟩ := p
  simp only [matchingCells, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨c, rfl, h⟩; exact h
  · intro h; exact ⟨a, rfl, h⟩

theorem cells_subset {G : Graph n} {σ : Equiv.Perm (Fin n)} :
    matchingCells σ ⊆ G ↔ σ ∈ matchings G := by
  rw [mem_matchings]
  constructor
  · intro h c; exact h (mem_matchingCells.mpr rfl)
  · rintro h ⟨a, s⟩ hp
    obtain rfl : σ a = s := mem_matchingCells.mp hp
    exact h a

/-- Removing a perfect matching from an `(h + 1)`-regular graph leaves an `h`-regular graph. -/
theorem IsRegular.sdiff_matchingCells {h : ℕ} {G : Graph n} (hG : IsRegular (h + 1) G)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ matchings G) : IsRegular h (G \ matchingCells σ) := by
  classical
  have hm := mem_matchings.mp hσ
  constructor
  · intro c
    have e : colCells (G \ matchingCells σ) c = (colCells G c).erase (c, σ c) := by
      ext ⟨a, s⟩
      simp only [colCells, mem_filter, mem_sdiff, mem_matchingCells, mem_erase, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨fun h ↦ h2 h.2.symm, h1, rfl⟩
      · rintro ⟨h1, h2, rfl⟩; exact ⟨⟨h2, fun h ↦ h1 ⟨rfl, h.symm⟩⟩, rfl⟩
    rw [e, card_erase_of_mem (by simpa [colCells] using hm c), hG.1]
    rfl
  · intro s
    have e : symCells (G \ matchingCells σ) s = (symCells G s).erase (σ.symm s, s) := by
      ext ⟨a, t⟩
      simp only [symCells, mem_filter, mem_sdiff, mem_matchingCells, mem_erase, ne_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩
        exact ⟨fun h ↦ h2 (by rw [h.1, Equiv.apply_symm_apply]), h1, rfl⟩
      · rintro ⟨h1, h2, rfl⟩
        exact ⟨⟨h2, fun h ↦ h1 ⟨by rw [← h, Equiv.symm_apply_apply], rfl⟩⟩, rfl⟩
    have hmem : (σ.symm s, s) ∈ symCells G s := by
      have := hm (σ.symm s)
      rw [Equiv.apply_symm_apply] at this
      simpa [symCells] using this
    rw [e, card_erase_of_mem hmem, hG.2]
    rfl

theorem supp_cons_row {h : ℕ} (σ : Equiv.Perm (Fin n)) (R : PRect h n) :
    supp (Fin.cons σ R : PRect (h + 1) n) = matchingCells σ ∪ supp R := by
  ext p
  simp only [mem_supp, mem_union, mem_matchingCells, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem isLatin_cons_row {h : ℕ} (σ : Equiv.Perm (Fin n)) (R : PRect h n) :
    IsLatin (Fin.cons σ R : PRect (h + 1) n) ↔ IsLatin R ∧ Disjoint (matchingCells σ) (supp R) := by
  rw [Finset.disjoint_left]
  constructor
  · intro hL
    refine ⟨fun c r r' hr ↦ ?_, ?_⟩
    · have := @hL c r.succ r'.succ (by simpa using hr)
      exact Fin.succ_injective _ this
    · rintro p hp hp'
      obtain ⟨r, hr⟩ := mem_supp.mp hp'
      have := @hL p.1 0 r.succ (by simp [mem_matchingCells.mp hp, hr])
      exact Fin.succ_ne_zero r this.symm
  · rintro ⟨hR, hd⟩ c i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact hd ((mem_matchingCells (p := (c, σ c))).mpr rfl) (mem_supp.mpr ⟨j, hij.symm⟩)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact hd ((mem_matchingCells (p := (c, σ c))).mpr rfl) (mem_supp.mpr ⟨i, hij⟩)
      | succ j => exact congrArg _ (hR c (by simpa using hij))

/-- **Peeling off a perfect matching.** The decompositions of `G` into `h + 1` perfect matchings
are the pairs of a perfect matching `σ` of `G` and a decomposition of `G ∖ σ` into `h` perfect
matchings: `f(G) = ∑_σ f(G ∖ σ)`. -/
theorem decompCount_succ (h : ℕ) (G : Graph n) :
    decompCount (h + 1) G = ∑ σ ∈ matchings G, decompCount h (G \ matchingCells σ) := by
  classical
  unfold decompCount
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ ↦ (Fin.cons x.1 x.2 : PRect (h + 1) n)) ?_ ?_ ?_
  · rintro ⟨σ, R⟩ hx
    obtain ⟨hσ, hR⟩ := mem_sigma.mp hx
    obtain ⟨hL, hs⟩ := mem_decomps.mp hR
    refine mem_decomps.mpr ⟨(isLatin_cons_row σ R).mpr ⟨hL, ?_⟩, ?_⟩
    · rw [hs]; exact disjoint_sdiff
    · rw [supp_cons_row, hs]
      exact union_sdiff_of_subset (cells_subset.mpr hσ)
  · rintro ⟨σ, R⟩ _ ⟨τ, S⟩ _ hxy
    have h2 := Fin.cons_injective2 hxy
    simp only at h2
    obtain ⟨rfl, rfl⟩ := h2
    rfl
  · intro R hR
    obtain ⟨hL, hs⟩ := mem_decomps.mp hR
    have e : (Fin.cons (R 0) (Fin.tail R) : PRect (h + 1) n) = R := Fin.cons_self_tail R
    rw [← e] at hL hs
    obtain ⟨hL', hd⟩ := (isLatin_cons_row _ _).mp hL
    rw [supp_cons_row] at hs
    refine ⟨⟨R 0, Fin.tail R⟩, mem_sigma.mpr ⟨cells_subset.mp ?_, mem_decomps.mpr ⟨hL', ?_⟩⟩, e⟩
    · rw [← hs]; exact subset_union_left
    · rw [← hs, union_sdiff_cancel_left hd]

theorem decompCount_zero {G : Graph n} (hG : IsRegular 0 G) : decompCount 0 G = 1 := by
  classical
  have hG0 : G = ∅ := card_eq_zero.mp (by rw [hG.card_eq, mul_zero])
  subst hG0
  unfold decompCount
  rw [card_eq_one]
  refine ⟨fun r ↦ r.elim0, ?_⟩
  ext R
  rw [mem_decomps, mem_singleton]
  constructor
  · intro _; funext r; exact r.elim0
  · rintro rfl
    refine ⟨fun c r ↦ r.elim0, ?_⟩
    ext p
    simp only [mem_supp, notMem_empty, iff_false]
    rintro ⟨r, _⟩
    exact r.elim0

/-- **Lower bound for the number of decompositions** (paper, proof of the spectral gap lemma,
step (1)). For an `h`-regular bipartite graph `G` on `n + n` vertices,
`f(G) ≥ ∏_{j = 1}^{h} n! (j/n)^n`. -/
theorem decompCount_ge : ∀ {h : ℕ} {G : Graph n}, IsRegular h G →
    ∏ i ∈ range h, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n) ≤ decompCount h G := by
  intro h
  induction h with
  | zero => intro G hG; simp [decompCount_zero hG]
  | succ h ih =>
    intro G hG
    rw [prod_range_succ, decompCount_succ, Nat.cast_sum]
    have hP : (0 : ℝ) ≤ ∏ i ∈ range h, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n) :=
      prod_nonneg fun i _ ↦ by positivity
    calc _ ≤ (∏ i ∈ range h, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n))
          * (matchings G).card := mul_le_mul_of_nonneg_left (card_matchings_ge hG) hP
      _ = ∑ σ ∈ matchings G,
          ∏ i ∈ range h, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n) := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun σ hσ ↦ ih (hG.sdiff_matchingCells hσ)

/-- **Upper bound for the number of decompositions** (paper, proof of the spectral gap lemma,
step (1)). For an `h`-regular bipartite graph `G` on `n + n` vertices,
`f(G) ≤ ∏_{j = 1}^{h} (j!)^{n/j}`. -/
theorem decompCount_le : ∀ {h : ℕ} {G : Graph n}, IsRegular h G →
    (decompCount h G : ℝ)
      ≤ ∏ i ∈ range h, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
  intro h
  induction h with
  | zero => intro G hG; simp [decompCount_zero hG]
  | succ h ih =>
    intro G hG
    rw [prod_range_succ, decompCount_succ, Nat.cast_sum]
    have hP : (0 : ℝ)
        ≤ ∏ i ∈ range h, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) :=
      prod_nonneg fun i _ ↦ by positivity
    calc _ ≤ ∑ σ ∈ matchings G,
          ∏ i ∈ range h, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) :=
        sum_le_sum fun σ hσ ↦ ih (hG.sdiff_matchingCells hσ)
      _ = (∏ i ∈ range h, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)))
          * (matchings G).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (card_matchings_le hG) hP

/-- Every `h`-regular bipartite graph on `n + n` vertices, `h ≤ n`, has a decomposition into
perfect matchings (König). -/
theorem decompCount_pos_of_isRegular {h : ℕ} {G : Graph n} (hG : IsRegular h G) : 0 < decompCount h G := by
  have h1 := decompCount_ge hG
  have h2 : (0 : ℝ) < ∏ i ∈ range h, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      exact prod_pos fun i _ ↦ by positivity
  exact_mod_cast h2.trans_le h1

/-- **A lower bound for the number `N_d` of `d`-regular bipartite graphs on `n + n` vertices**:
`L(d, n) ≤ N_d ∏_{j = 1}^{d} (j!)^{n/j}`. -/
theorem L_le_card_regGraphs_mul (d n : ℕ) :
    (Erdos725.L d n : ℝ) ≤ (regGraphs n d).card
      * ∏ i ∈ range d, ((i + 1).factorial : ℝ) ^ ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) := by
  rw [L_eq_sum_decompCount, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun B hB ↦ decompCount_le (mem_regGraphs.mp hB)

/-- `N_d ∏_{j = 1}^{d} n! (j/n)^n ≤ L(d, n)`. -/
theorem card_regGraphs_mul_le_L (d n : ℕ) :
    ((regGraphs n d).card : ℝ) * ∏ i ∈ range d, ((n.factorial : ℝ) * (((i + 1 : ℕ) : ℝ) / n) ^ n)
      ≤ Erdos725.L d n := by
  rw [L_eq_sum_decompCount, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun B hB ↦ decompCount_ge (mem_regGraphs.mp hB)

end Erdos725Proof
