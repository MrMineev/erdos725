import Erdos725Proof.FixedSupportW

/-!
# Non-simple walks (paper, Section 7, Lemma `lem:NS`)

For a matrix `Q` with nonnegative entries, the total weight of the walks with `L` arcs from `x`
to `y` is `Q ^ L [x, y]`. If every entry of `Q ^ r` (`r ≥ 1`) is at most `c r`, then the walks
which repeat a vertex (other than the two ends) or meet a set `Z` weigh at most
`(L + |Z|) ∑_{k=1}^{L-1} c k * c (L - k)` (`sub_le_sum_goodWalks`).

The main results are `closedWalkSum_bounds` and `openWalkSum_bounds` (Lemma `lem:NS`): if
`|Q_π ^ r [u, v] - 1/N| ≤ ρ r` for all `r ≥ 1`, `u`, `v`, then

* `1 - nsEps N ρ |Z| ℓ ≤ N W(π) ≤ 1 + N ρ ℓ`, and
* `1 - nsEps N ρ |Z| (ℓ - 1) ≤ N W'(π) ≤ 1 + N ρ (ℓ - 1)`,

where `nsEps N ρ z L = N ρ_L + (L + z) [L / N + 2 ∑_{k=1}^{L-1} ρ_k + N ∑_{k=1}^{L-1} ρ_k ρ_{L-k}]`.
The paper's `ε` (which has `|Z| ≤ 8`, the infinite sum `∑_{r ≥ 1} ρ_r`, and `ℓ + 8` in both
cases) is at least `nsEps N ρ |Z| ℓ` and `nsEps N ρ |Z| (ℓ - 1)`, so these statements imply the
paper's. Double stochasticity of `S` is not needed, only `S ≥ 0`.
-/

open Finset

namespace Erdos725Proof.FixedSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The walks `q 0, …, q L` from `x` to `y`. -/
def walks (L : ℕ) (x y : ι) : Finset (Fin (L + 1) → ι) :=
  univ.filter fun q ↦ q 0 = x ∧ q (Fin.last L) = y

theorem mem_walks {L : ℕ} {x y : ι} {q : Fin (L + 1) → ι} :
    q ∈ walks L x y ↔ q 0 = x ∧ q (Fin.last L) = y := by
  simp [walks]

/-- `D_0 Q D_1 Q ⋯ Q D_L`, where `D_i` is the diagonal matrix of `h i`. -/
def pinMat (Q : Matrix ι ι ℝ) (h : ℕ → ι → ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => Matrix.diagonal (h 0)
  | L + 1 => pinMat Q h L * Q * Matrix.diagonal (h (L + 1))

omit [Fintype ι] [DecidableEq ι] in
theorem walkWeight_snoc (Q : Matrix ι ι ℝ) {L : ℕ} (q : Fin (L + 1) → ι) (u : ι) :
    walkWeight Q (Fin.snoc q u : Fin (L + 1 + 1) → ι)
      = walkWeight Q q * Q (q (Fin.last L)) u := by
  unfold walkWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]

/-- The total weight of the walks from `x` to `y`, with the vertex weights `h`, is an entry of
`pinMat`. -/
theorem sum_walks_pin (Q : Matrix ι ι ℝ) (h : ℕ → ι → ℝ) (L : ℕ) (x y : ι) :
    ∑ q ∈ walks L x y, walkWeight Q q * ∏ i : Fin (L + 1), h i (q i) = pinMat Q h L x y := by
  induction L generalizing y with
  | zero =>
    rw [walks, sum_filter, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, uniqueElim_const, walkWeight, univ_eq_empty,
      prod_empty, one_mul, pinMat, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, if_false]
      refine sum_eq_zero fun u _ ↦ ?_
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact hxy rfl
  | succ L ih =>
    have e1 : pinMat Q h (L + 1) x y
        = (∑ v, (∑ q ∈ walks L x v, walkWeight Q q * ∏ i : Fin (L + 1), h i (q i)) * Q v y)
            * h (L + 1) y := by
      show (pinMat Q h L * Q * Matrix.diagonal (h (L + 1))) x y = _
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      exact congrArg (· * h (L + 1) y) (sum_congr rfl fun v _ ↦ by rw [ih])
    have hs : ∀ p : ι × (Fin (L + 1) → ι),
        (Fin.snocEquiv fun _ : Fin (L + 1 + 1) ↦ ι) p = Fin.snoc p.2 p.1 := fun _ ↦ rfl
    rw [e1, walks, sum_filter, ← (Fin.snocEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type]
    simp only [hs, walkWeight_snoc, Fin.snoc_last, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last]
    have h0 : ∀ (u : ι) (q : Fin (L + 1) → ι),
        (Fin.snoc q u : Fin (L + 1 + 1) → ι) 0 = q 0 := fun u q ↦ by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    simp only [h0]
    rw [sum_eq_single y]
    · simp only [and_true, sum_mul]
      rw [← sum_filter, ← sum_fiberwise (univ.filter fun q : Fin (L + 1) → ι ↦ q 0 = x)
        (fun q ↦ q (Fin.last L))]
      refine sum_congr rfl fun v _ ↦ ?_
      rw [walks, filter_filter]
      refine sum_congr rfl fun q hq ↦ ?_
      rw [(mem_filter.mp hq).2.2]
      ring
    · intro u _ hu
      exact sum_eq_zero fun q _ ↦ if_neg fun hh ↦ hu hh.2
    · intro hh; exact absurd (mem_univ y) hh

theorem pinMat_congr (Q : Matrix ι ι ℝ) {h h' : ℕ → ι → ℝ} {L : ℕ}
    (hh : ∀ i, i ≤ L → h i = h' i) : pinMat Q h L = pinMat Q h' L := by
  induction L with
  | zero => simp [pinMat, hh 0 le_rfl]
  | succ L ih =>
    simp only [pinMat]
    rw [ih fun i hi ↦ hh i (by omega), hh (L + 1) le_rfl]

theorem pinMat_one (Q : Matrix ι ι ℝ) (L : ℕ) : pinMat Q (fun _ _ ↦ 1) L = Q ^ L := by
  induction L with
  | zero => simp [pinMat, ← Matrix.diagonal_one]
  | succ L ih =>
    have : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    simp only [pinMat, ih, this, mul_one, pow_succ]

theorem pinMat_add (Q : Matrix ι ι ℝ) {h : ℕ → ι → ℝ} {a : ℕ}
    (hh : ∀ i, a < i → h i = fun _ ↦ 1) (c : ℕ) :
    pinMat Q h (a + c) = pinMat Q h a * Q ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have : Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    rw [← add_assoc]
    simp only [pinMat, ih, hh (a + c + 1) (by omega), this, mul_one, pow_succ, mul_assoc]

theorem pinMat_pin (Q : Matrix ι ι ℝ) {h : ℕ → ι → ℝ} {a : ℕ}
    (hh : ∀ i, i < a → h i = fun _ ↦ 1) :
    pinMat Q h a = Q ^ a * Matrix.diagonal (h a) := by
  cases a with
  | zero => simp [pinMat]
  | succ a =>
    simp only [pinMat]
    rw [pinMat_congr Q (h' := fun _ _ ↦ 1) fun i hi ↦ hh i (by omega), pinMat_one, pow_succ]

/-- One pinned vertex. -/
theorem pinMat_single (Q : Matrix ι ι ℝ) {h : ℕ → ι → ℝ} {a : ℕ}
    (hh : ∀ i, i ≠ a → h i = fun _ ↦ 1) (c : ℕ) :
    pinMat Q h (a + c) = Q ^ a * Matrix.diagonal (h a) * Q ^ c := by
  rw [pinMat_add Q (fun i hi ↦ hh i (by omega)), pinMat_pin Q fun i hi ↦ hh i (by omega)]

/-- Two pinned vertices. -/
theorem pinMat_pair (Q : Matrix ι ι ℝ) {h : ℕ → ι → ℝ} {a k : ℕ} (hk : 1 ≤ k)
    (hh : ∀ i, i ≠ a → i ≠ a + k → h i = fun _ ↦ 1) (c : ℕ) :
    pinMat Q h (a + k + c)
      = Q ^ a * Matrix.diagonal (h a) * Q ^ k * Matrix.diagonal (h (a + k)) * Q ^ c := by
  rw [pinMat_add Q (fun i hi ↦ hh i (by omega) (by omega))]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← add_assoc]
  simp only [pinMat]
  have h1 : pinMat Q h (a + k) = pinMat Q (fun i ↦ if i = a then h a else fun _ ↦ 1) (a + k) := by
    refine pinMat_congr Q fun i hi ↦ ?_
    by_cases hia : i = a
    · simp [hia]
    · simp [hia, hh i hia (by omega)]
  rw [h1, pinMat_single Q (fun i hi ↦ by simp [hi])]
  simp only [if_true, pow_succ, mul_assoc]

theorem pow_apply_nonneg {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (r : ℕ) (i j : ι) :
    0 ≤ (Q ^ r) i j := by
  induction r generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun v _ ↦ mul_nonneg (ih v) (hQ v j)

omit [Fintype ι] [DecidableEq ι] in
theorem walkWeight_nonneg {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {L : ℕ}
    (q : Fin (L + 1) → ι) : 0 ≤ walkWeight Q q :=
  prod_nonneg fun _ _ ↦ hQ _ _

theorem mul_diagonal_ind_mul (A B : Matrix ι ι ℝ) (v x y : ι) :
    (A * Matrix.diagonal (fun u ↦ if u = v then (1 : ℝ) else 0) * B) x y = A x v * B v y := by
  rw [Matrix.mul_apply, sum_eq_single v]
  · rw [Matrix.mul_diagonal]; simp
  · intro j _ hj; rw [Matrix.mul_diagonal]; simp [hj]
  · intro h; exact absurd (mem_univ v) h

/-- The total weight of all walks with `L` arcs from `x` to `y` is `Q ^ L [x, y]`. -/
theorem sum_walks (Q : Matrix ι ι ℝ) (L : ℕ) (x y : ι) :
    ∑ q ∈ walks L x y, walkWeight Q q = (Q ^ L) x y := by
  rw [← pinMat_one, ← sum_walks_pin]
  simp

/-- The walks which are at `z` at time `a` weigh `Q ^ a [x, z] * Q ^ (L - a) [z, y]`. -/
theorem sum_walks_single (Q : Matrix ι ι ℝ) {L a : ℕ} (ha : a ≤ L) (x y z : ι) :
    ∑ q ∈ (walks L x y).filter (fun q ↦ q ⟨a, by omega⟩ = z), walkWeight Q q
      = (Q ^ a) x z * (Q ^ (L - a)) z y := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  set h : ℕ → ι → ℝ := fun i u ↦ if i = a then (if u = z then 1 else 0) else 1 with hh
  have hprod : ∀ q : Fin (a + c + 1) → ι,
      ∏ i : Fin (a + c + 1), h i (q i) = if q ⟨a, by omega⟩ = z then 1 else 0 := by
    intro q
    split_ifs with hq
    · refine prod_eq_one fun i _ ↦ ?_
      simp only [hh]
      split_ifs with h1 h2
      · rfl
      · exact absurd (by rw [← hq]; congr 1; exact Fin.ext h1) h2
      · rfl
    · refine prod_eq_zero (mem_univ (⟨a, by omega⟩ : Fin (a + c + 1))) ?_
      simp [hh, hq]
  rw [sum_filter]
  have := sum_walks_pin Q h (a + c) x y
  simp only [hprod, mul_ite, mul_one, mul_zero] at this
  rw [this, pinMat_single Q (fun i hi ↦ by simp [hh, hi])]
  simp only [hh, if_true, mul_diagonal_ind_mul, Nat.add_sub_cancel_left]

/-- The walks which are at the same vertex at the times `a` and `a + k` weigh
`∑ v, Q ^ a [x, v] * Q ^ k [v, v] * Q ^ (L - (a + k)) [v, y]`. -/
theorem sum_walks_pair (Q : Matrix ι ι ℝ) {L a k : ℕ} (hk : 1 ≤ k) (ha : a + k ≤ L)
    (x y : ι) :
    ∑ q ∈ (walks L x y).filter (fun q ↦ q ⟨a, by omega⟩ = q ⟨a + k, by omega⟩),
        walkWeight Q q
      = ∑ v, (Q ^ a) x v * (Q ^ k) v v * (Q ^ (L - (a + k))) v y := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le ha
  set h : ι → ℕ → ι → ℝ :=
    fun v i u ↦ if i = a ∨ i = a + k then (if u = v then 1 else 0) else 1 with hh
  have hprod : ∀ (v : ι) (q : Fin (a + k + c + 1) → ι),
      ∏ i : Fin (a + k + c + 1), h v i (q i)
        = if q ⟨a, by omega⟩ = v ∧ q ⟨a + k, by omega⟩ = v then 1 else 0 := by
    intro v q
    split_ifs with hq
    · refine prod_eq_one fun i _ ↦ ?_
      simp only [hh]
      split_ifs with h1 h2
      · rfl
      · rcases h1 with h1 | h1
        · exact absurd (by rw [← hq.1]; congr 1; exact Fin.ext h1) h2
        · exact absurd (by rw [← hq.2]; congr 1; exact Fin.ext h1) h2
      · rfl
    · by_cases h1 : q ⟨a, by omega⟩ = v
      · refine prod_eq_zero (mem_univ (⟨a + k, by omega⟩ : Fin (a + k + c + 1))) ?_
        simp only [hh, or_true, if_true]
        exact if_neg fun h2 ↦ hq ⟨h1, h2⟩
      · refine prod_eq_zero (mem_univ (⟨a, by omega⟩ : Fin (a + k + c + 1))) ?_
        simp [hh, h1]
  have key : ∀ v, pinMat Q (h v) (a + k + c) x y = (Q ^ a) x v * (Q ^ k) v v * (Q ^ c) v y := by
    intro v
    rw [pinMat_pair Q hk (fun i h1 h2 ↦ by simp [hh, h1, h2])]
    simp only [hh, true_or, or_true, if_true, mul_diagonal_ind_mul]
  rw [Nat.add_sub_cancel_left]
  simp only [← key, ← sum_walks_pin, hprod, mul_ite, mul_one, mul_zero]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ⟨a, by omega⟩ = q ⟨a + k, by omega⟩
  · rw [if_pos hq, sum_eq_single (q ⟨a, by omega⟩)]
    · rw [if_pos ⟨rfl, hq.symm⟩]
    · intro v _ hv
      exact if_neg fun h1 ↦ hv h1.1.symm
    · intro h1; exact absurd (mem_univ _) h1
  · rw [if_neg hq]
    exact (sum_eq_zero fun v _ ↦ if_neg fun h1 ↦ hq (h1.1.trans h1.2.symm)).symm

/-- The walks from `x` to `y` which avoid `Z` and do not repeat a vertex, except that the two
ends may coincide. -/
def goodWalks (Z : Finset ι) (L : ℕ) (x y : ι) : Finset (Fin (L + 1) → ι) :=
  (walks L x y).filter fun q ↦
    (∀ i j : Fin (L + 1), i < j → ¬(i = 0 ∧ j = Fin.last L) → q i ≠ q j) ∧ ∀ i, q i ∉ Z

theorem sum_goodWalks_le {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) (Z : Finset ι) (L : ℕ)
    (x y : ι) : ∑ q ∈ goodWalks Z L x y, walkWeight Q q ≤ (Q ^ L) x y := by
  rw [← sum_walks]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ walkWeight_nonneg hQ q

/-- The walks with a repeated vertex or a vertex in `Z` weigh at most
`(L + |Z|) ∑_{k=1}^{L-1} c k * c (L - k)`, if the entries of `Q ^ r` are at most `c r`. -/
theorem sub_le_sum_goodWalks {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {c : ℕ → ℝ}
    (hc : ∀ r, 1 ≤ r → ∀ u v, (Q ^ r) u v ≤ c r) {Z : Finset ι} {L : ℕ} {x y : ι}
    (hx : x ∉ Z) (hy : y ∉ Z) :
    (Q ^ L) x y - (L + Z.card) * ∑ k ∈ Ico 1 L, c k * c (L - k)
      ≤ ∑ q ∈ goodWalks Z L x y, walkWeight Q q := by
  have hc0 : ∀ r, 1 ≤ r → 0 ≤ c r := fun r hr ↦ (pow_apply_nonneg hQ r x x).trans (hc r hr x x)
  classical
  -- the two kinds of events
  set E : ℕ × ℕ → (Fin (L + 1) → ι) → Prop := fun ak q ↦
    ∃ h : ak.1 + ak.2 ≤ L, q ⟨ak.1, by omega⟩ = q ⟨ak.1 + ak.2, by omega⟩ with hE
  set F : ℕ × ι → (Fin (L + 1) → ι) → Prop := fun az q ↦
    ∃ h : az.1 ≤ L, q ⟨az.1, by omega⟩ = az.2 with hF
  have hEb : ∀ ak ∈ range L ×ˢ Ico 1 L,
      ∑ q ∈ (walks L x y).filter (E ak), walkWeight Q q ≤ c ak.2 * c (L - ak.2) := by
    rintro ⟨a, k⟩ hak
    simp only [mem_product, mem_range, mem_Ico] at hak
    by_cases h : a + k ≤ L
    · have : (walks L x y).filter (E (a, k))
          = (walks L x y).filter (fun q ↦ q ⟨a, by omega⟩ = q ⟨a + k, by omega⟩) :=
        filter_congr fun q _ ↦ by simp [hE, h]
      rw [this, sum_walks_pair Q hak.2.1 h]
      calc ∑ v, (Q ^ a) x v * (Q ^ k) v v * (Q ^ (L - (a + k))) v y
          ≤ ∑ v, c k * ((Q ^ a) x v * (Q ^ (L - (a + k))) v y) := by
            refine sum_le_sum fun v _ ↦ ?_
            have h1 := pow_apply_nonneg hQ a x v
            have h2 := pow_apply_nonneg hQ (L - (a + k)) v y
            have h3 := hc k hak.2.1 v v
            nlinarith [mul_nonneg h1 h2]
        _ = c k * (Q ^ (L - k)) x y := by
            have e : a + (L - (a + k)) = L - k := by omega
            rw [← mul_sum, ← Matrix.mul_apply, ← pow_add, e]
        _ ≤ c k * c (L - k) :=
            mul_le_mul_of_nonneg_left (hc _ (by omega) x y) (hc0 k hak.2.1)
    · have : (walks L x y).filter (E (a, k)) = ∅ :=
        filter_eq_empty_iff.mpr fun q _ ⟨h', _⟩ ↦ h h'
      rw [this, sum_empty]
      exact mul_nonneg (hc0 k hak.2.1) (hc0 _ (by omega))
  have hFb : ∀ az ∈ Ico 1 L ×ˢ Z,
      ∑ q ∈ (walks L x y).filter (F az), walkWeight Q q ≤ c az.1 * c (L - az.1) := by
    rintro ⟨a, z⟩ haz
    simp only [mem_product, mem_Ico] at haz
    have h : a ≤ L := by omega
    have : (walks L x y).filter (F (a, z))
        = (walks L x y).filter (fun q ↦ q ⟨a, by omega⟩ = z) :=
      filter_congr fun q _ ↦ by simp [hF, h]
    rw [this, sum_walks_single Q h]
    exact mul_le_mul (hc a haz.1.1 x z) (hc _ (by omega) z y) (pow_apply_nonneg hQ _ _ _)
      (hc0 a haz.1.1)
  -- every bad walk is in one of the events
  have hbad : ∀ q ∈ walks L x y, q ∉ goodWalks Z L x y →
      (∃ ak ∈ range L ×ˢ Ico 1 L, E ak q) ∨ ∃ az ∈ Ico 1 L ×ˢ Z, F az q := by
    intro q hq hbad
    have hq' := mem_walks.mp hq
    simp only [goodWalks, mem_filter, hq, true_and, not_and_or] at hbad
    rcases hbad with hbad | hbad
    · left
      push Not at hbad
      obtain ⟨i, j, hij, hne, heq⟩ := hbad
      have hi := i.isLt
      have hj := j.isLt
      have hij' : i.val < j.val := hij
      refine ⟨(i.val, j.val - i.val), ?_, ?_⟩
      · simp only [mem_product, mem_range, mem_Ico]
        refine ⟨by omega, by omega, ?_⟩
        by_contra hcon
        rcases hne with h | h
        · exact h (Fin.ext (by rw [Fin.val_zero]; omega))
        · exact h (Fin.ext (by rw [Fin.val_last]; omega))
      · refine ⟨by simp only; omega, ?_⟩
        convert heq using 2
        exact Fin.ext (by simp only; omega)
    · right
      push Not at hbad
      obtain ⟨i, hi⟩ := hbad
      refine ⟨(i.val, q i), ?_, ?_⟩
      · simp only [mem_product, mem_Ico]
        refine ⟨⟨?_, ?_⟩, hi⟩
        · by_contra hcon
          have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
          rw [this, hq'.1] at hi
          exact hx hi
        · by_contra hcon
          have : i = Fin.last L := Fin.ext (by have := i.isLt; rw [Fin.val_last]; omega)
          rw [this, hq'.2] at hi
          exact hy hi
      · exact ⟨by have := i.isLt; simp only; omega, rfl⟩
  have hpt : ∀ q ∈ walks L x y, (if q ∈ goodWalks Z L x y then 0 else walkWeight Q q)
      ≤ ∑ ak ∈ range L ×ˢ Ico 1 L, (if E ak q then walkWeight Q q else 0)
        + ∑ az ∈ Ico 1 L ×ˢ Z, (if F az q then walkWeight Q q else 0) := by
    intro q hq
    have hw := walkWeight_nonneg hQ q
    have n1 : 0 ≤ ∑ ak ∈ range L ×ˢ Ico 1 L, (if E ak q then walkWeight Q q else 0) :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> simp [hw]
    have n2 : 0 ≤ ∑ az ∈ Ico 1 L ×ˢ Z, (if F az q then walkWeight Q q else 0) :=
      sum_nonneg fun _ _ ↦ by split_ifs <;> simp [hw]
    split_ifs with hg
    · exact add_nonneg n1 n2
    · rcases hbad q hq hg with ⟨ak, hak, hE'⟩ | ⟨az, haz, hF'⟩
      · have := single_le_sum (f := fun ak ↦ if E ak q then walkWeight Q q else 0)
          (fun _ _ ↦ by split_ifs <;> simp [hw]) hak
        simp only [hE', if_true] at this
        linarith
      · have := single_le_sum (f := fun az ↦ if F az q then walkWeight Q q else 0)
          (fun _ _ ↦ by split_ifs <;> simp [hw]) haz
        simp only [hF', if_true] at this
        linarith
  have hsplit : (Q ^ L) x y = ∑ q ∈ goodWalks Z L x y, walkWeight Q q
      + ∑ q ∈ walks L x y, (if q ∈ goodWalks Z L x y then 0 else walkWeight Q q) := by
    have hg : ∑ q ∈ goodWalks Z L x y, walkWeight Q q
        = ∑ q ∈ walks L x y, if q ∈ goodWalks Z L x y then walkWeight Q q else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr (by unfold goodWalks; exact filter_subset _ _)]
    rw [hg, ← sum_walks, ← sum_add_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    split_ifs <;> simp
  have hsum := sum_le_sum hpt
  rw [sum_add_distrib, sum_comm, sum_comm (s := walks L x y) (t := Ico 1 L ×ˢ Z)] at hsum
  have hE2 : ∑ ak ∈ range L ×ˢ Ico 1 L, c ak.2 * c (L - ak.2)
      = L * ∑ k ∈ Ico 1 L, c k * c (L - k) := by
    simp only [sum_product, sum_const, card_range, nsmul_eq_mul]
  have hF2 : ∑ az ∈ Ico 1 L ×ˢ Z, c az.1 * c (L - az.1)
      = Z.card * ∑ k ∈ Ico 1 L, c k * c (L - k) := by
    simp only [sum_product_right, sum_const, nsmul_eq_mul]
  have hA : ∑ ak ∈ range L ×ˢ Ico 1 L, ∑ q ∈ walks L x y,
      (if E ak q then walkWeight Q q else 0) ≤ L * ∑ k ∈ Ico 1 L, c k * c (L - k) := by
    rw [← hE2]
    exact sum_le_sum fun ak hak ↦ (sum_filter _ _).symm.le.trans (hEb ak hak)
  have hB : ∑ az ∈ Ico 1 L ×ˢ Z, ∑ q ∈ walks L x y,
      (if F az q then walkWeight Q q else 0) ≤ Z.card * ∑ k ∈ Ico 1 L, c k * c (L - k) := by
    rw [← hF2]
    exact sum_le_sum fun az haz ↦ (sum_filter _ _).symm.le.trans (hFb az haz)
  rw [add_mul]
  linarith

/-- `W(π)` is the weight of the good closed walks at `x`. -/
theorem closedWalkSum_eq (S : Matrix ι ι ℝ) (Z : Finset ι) (x : ι) (m : ℕ) (π : Equiv.Perm ι) :
    closedWalkSum S Z x m π = ∑ q ∈ goodWalks Z (m + 1) x x, walkWeight (permQ S π) q := by
  unfold closedWalkSum
  refine sum_bij' (fun p _ ↦ (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι)) (fun q _ ↦ Fin.init q)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_simpleTuples] at hp
    obtain ⟨⟨hinj, hZ⟩, hx⟩ := hp
    have h0s : (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι) 0 = p 0 := by
      change (Fin.snoc p (p 0) : Fin (m + 1 + 1) → ι) (Fin.castSucc 0) = p 0
      rw [Fin.snoc_castSucc]
    simp only [goodWalks, mem_filter, mem_walks]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [h0s, hx]
    · rw [Fin.snoc_last, hx]
    · intro i j hij hne
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          intro h
          refine hne ⟨?_, rfl⟩
          rw [hinj h, Fin.castSucc_zero]
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
        | cast i =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          intro h
          rw [hinj h] at hij
          exact lt_irrefl _ hij
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hZ 0
      | cast i => rw [Fin.snoc_castSucc]; exact hZ i
  · intro q hq
    simp only [goodWalks, mem_filter, mem_walks] at hq
    obtain ⟨⟨h0, hl⟩, hd, hZ⟩ := hq
    simp only [mem_filter, mem_simpleTuples]
    refine ⟨⟨?_, fun i ↦ hZ _⟩, h0⟩
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hd i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)
        (fun hh ↦ (Fin.castSucc_lt_last j).ne hh.2) hij
    · exact hd j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)
        (fun hh ↦ (Fin.castSucc_lt_last i).ne hh.2) hij.symm
  · intro p _
    exact Fin.init_snoc _ _
  · intro q hq
    simp only [goodWalks, mem_filter, mem_walks] at hq
    have : Fin.init q 0 = q (Fin.last (m + 1)) := by
      rw [hq.1.2, ← hq.1.1]; rfl
    rw [this, Fin.snoc_init_self]
  · intro p _; rfl

/-- `W'(π)` is the weight of the good walks from `π⁻¹ s` to `x`. -/
theorem openWalkSum_eq (S : Matrix ι ι ℝ) (Z : Finset ι) (x s : ι) (m : ℕ) (π : Equiv.Perm ι)
    (hπ : π x ≠ s) :
    openWalkSum S Z x s m π
      = ∑ q ∈ goodWalks Z m (π.symm s) x, walkWeight (permQ S π) q := by
  unfold openWalkSum
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext q
  simp only [mem_filter, mem_simpleTuples, goodWalks, mem_walks]
  constructor
  · rintro ⟨⟨hinj, hZ⟩, h0, hl⟩
    exact ⟨⟨h0, hl⟩, fun i j hij _ h ↦ hij.ne (hinj h), hZ⟩
  · rintro ⟨⟨h0, hl⟩, hd, hZ⟩
    refine ⟨⟨?_, hZ⟩, h0, hl⟩
    have hends : q 0 ≠ q (Fin.last m) := by
      rw [h0, hl]
      intro h
      exact hπ (by rw [← h, Equiv.apply_symm_apply])
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases hh : i = 0 ∧ j = Fin.last m
      · rw [hh.1, hh.2] at hij; exact hends hij
      · exact hd i j h hh hij
    · by_cases hh : j = 0 ∧ i = Fin.last m
      · rw [hh.1, hh.2] at hij; exact hends hij.symm
      · exact hd j i h hh hij.symm

/-- The error term of Lemma `lem:NS` for walks with `L` arcs and `|Z| = z`:
`N ρ_L + (L + z) [L / N + 2 ∑_{k=1}^{L-1} ρ_k + N ∑_{k=1}^{L-1} ρ_k ρ_{L-k}]`. -/
noncomputable def nsEps (N : ℝ) (ρ : ℕ → ℝ) (z L : ℕ) : ℝ :=
  N * ρ L + (L + z) * (L / N + 2 * ∑ k ∈ Ico 1 L, ρ k
    + N * ∑ k ∈ Ico 1 L, ρ k * ρ (L - k))

/-- The good walks with `L ≥ 1` arcs between vertices outside `Z` have total weight in
`[(1 - nsEps) / N, 1 / N + ρ L]`. -/
theorem sum_goodWalks_bounds {Q : Matrix ι ι ℝ} (hQ : ∀ i j, 0 ≤ Q i j) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 1 ≤ r → ∀ u v, |(Q ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r)
    {Z : Finset ι} {L : ℕ} (hL : 1 ≤ L) {x y : ι} (hx : x ∉ Z) (hy : y ∉ Z) :
    1 - nsEps (Fintype.card ι) ρ Z.card L
        ≤ (Fintype.card ι : ℝ) * ∑ q ∈ goodWalks Z L x y, walkWeight Q q ∧
      (Fintype.card ι : ℝ) * ∑ q ∈ goodWalks Z L x y, walkWeight Q q
        ≤ 1 + (Fintype.card ι : ℝ) * ρ L := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]; exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hρ0 : ∀ r, 1 ≤ r → 0 ≤ ρ r := fun r hr ↦ (abs_nonneg _).trans (hρ r hr x x)
  have hup : ∀ r, 1 ≤ r → ∀ u v, (Q ^ r) u v ≤ 1 / N + ρ r := fun r hr u v ↦ by
    have := (abs_le.mp (hρ r hr u v)).2
    linarith
  have hlow := sub_le_sum_goodWalks hQ hup (L := L) hx hy
  have hQL := abs_le.mp (hρ L hL x y)
  have hinv : N * (1 / N) = 1 := by field_simp
  constructor
  · have hsum : ∑ k ∈ Ico 1 L, (1 / N + ρ k) * (1 / N + ρ (L - k))
        = ((L : ℝ) - 1) / N ^ 2 + 2 / N * ∑ k ∈ Ico 1 L, ρ k
          + ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) := by
      have hrefl : ∑ k ∈ Ico 1 L, ρ (L - k) = ∑ k ∈ Ico 1 L, ρ k := by
        have := sum_Ico_reflect ρ 1 (m := L) (n := L) (by omega)
        simpa using this
      have : ∀ k ∈ Ico 1 L, (1 / N + ρ k) * (1 / N + ρ (L - k))
          = 1 / N ^ 2 + 1 / N * ρ k + 1 / N * ρ (L - k) + ρ k * ρ (L - k) := fun k _ ↦ by ring
      rw [sum_congr rfl this]
      simp only [sum_add_distrib, ← mul_sum, hrefl, sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub hL]
      push_cast
      ring
    rw [hsum] at hlow
    have h1 : 0 ≤ ∑ k ∈ Ico 1 L, ρ k :=
      sum_nonneg fun k hk ↦ hρ0 k (mem_Ico.mp hk).1
    have h2 : 0 ≤ ∑ k ∈ Ico 1 L, ρ k * ρ (L - k) :=
      sum_nonneg fun k hk ↦ mul_nonneg (hρ0 k (mem_Ico.mp hk).1)
        (hρ0 _ (by have := mem_Ico.mp hk; omega))
    have h3 : N * ((Q ^ L) x y - (L + Z.card) * (((L : ℝ) - 1) / N ^ 2
        + 2 / N * ∑ k ∈ Ico 1 L, ρ k + ∑ k ∈ Ico 1 L, ρ k * ρ (L - k)))
        ≤ N * ∑ q ∈ goodWalks Z L x y, walkWeight Q q :=
      mul_le_mul_of_nonneg_left hlow hNpos.le
    refine le_trans ?_ h3
    unfold nsEps
    have e : N * ((Q ^ L) x y - (L + Z.card) * (((L : ℝ) - 1) / N ^ 2
        + 2 / N * ∑ k ∈ Ico 1 L, ρ k + ∑ k ∈ Ico 1 L, ρ k * ρ (L - k)))
        = N * (Q ^ L) x y - (L + Z.card) * (((L : ℝ) - 1) / N
          + 2 * ∑ k ∈ Ico 1 L, ρ k + N * ∑ k ∈ Ico 1 L, ρ k * ρ (L - k)) := by
      field_simp
    rw [e]
    have h4 : 1 - N * ρ L ≤ N * (Q ^ L) x y := by
      have := mul_le_mul_of_nonneg_left hQL.1 hNpos.le
      nlinarith
    have h5 : ((L : ℝ) - 1) / N ≤ L / N := by
      apply div_le_div_of_nonneg_right _ hNpos.le; linarith
    have h6 : (0 : ℝ) ≤ (L : ℝ) + Z.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  · have := sum_goodWalks_le hQ Z L x y
    have h4 : N * (Q ^ L) x y ≤ 1 + N * ρ L := by
      have := mul_le_mul_of_nonneg_left hQL.2 hNpos.le
      nlinarith
    exact (mul_le_mul_of_nonneg_left this hNpos.le).trans h4

/-- **Lemma `lem:NS` (non-simple walks), closed walks.** Let `S ≥ 0`, `x ∉ Z`, and
`|Q_π ^ r [u, v] - 1/N| ≤ ρ r` for all `r ≥ 1`, `u`, `v`. Then, with `ℓ = m + 1`,
`1 - nsEps N ρ |Z| ℓ ≤ N W(π) ≤ 1 + N ρ ℓ`. -/
theorem closedWalkSum_bounds {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) {Z : Finset ι} {x : ι}
    (hx : x ∉ Z) (m : ℕ) (π : Equiv.Perm ι) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 1 ≤ r → ∀ u v, |(permQ S π ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r) :
    1 - nsEps (Fintype.card ι) ρ Z.card (m + 1)
        ≤ (Fintype.card ι : ℝ) * closedWalkSum S Z x m π ∧
      (Fintype.card ι : ℝ) * closedWalkSum S Z x m π
        ≤ 1 + (Fintype.card ι : ℝ) * ρ (m + 1) := by
  rw [closedWalkSum_eq]
  exact sum_goodWalks_bounds (fun i j ↦ hS _ _) hρ (by omega) hx hx

/-- **Lemma `lem:NS` (non-simple walks), open walks.** Let `S ≥ 0`, `x ∉ Z`, `π x ≠ s`,
`π z ≠ s` for `z ∈ Z`, and `|Q_π ^ r [u, v] - 1/N| ≤ ρ r` for all `r ≥ 1`, `u`, `v`. Then, with
`ℓ = m + 1 ≥ 2`, `1 - nsEps N ρ |Z| (ℓ - 1) ≤ N W'(π) ≤ 1 + N ρ (ℓ - 1)`. -/
theorem openWalkSum_bounds {S : Matrix ι ι ℝ} (hS : ∀ i j, 0 ≤ S i j) {Z : Finset ι} {x s : ι}
    (hx : x ∉ Z) {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm ι) (hπ : π x ≠ s)
    (hZ : ∀ z ∈ Z, π z ≠ s) {ρ : ℕ → ℝ}
    (hρ : ∀ r, 1 ≤ r → ∀ u v, |(permQ S π ^ r) u v - 1 / (Fintype.card ι : ℝ)| ≤ ρ r) :
    1 - nsEps (Fintype.card ι) ρ Z.card m
        ≤ (Fintype.card ι : ℝ) * openWalkSum S Z x s m π ∧
      (Fintype.card ι : ℝ) * openWalkSum S Z x s m π
        ≤ 1 + (Fintype.card ι : ℝ) * ρ m := by
  rw [openWalkSum_eq S Z x s m π hπ]
  refine sum_goodWalks_bounds (fun i j ↦ hS _ _) hρ hm ?_ hx
  intro h
  exact hZ _ h (Equiv.apply_symm_apply π s)

end Erdos725Proof.FixedSupport
