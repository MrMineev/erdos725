import Erdos725Proof.Identities

/-!
# Matchings with `K` edges; small matchings cover few vertices (paper, Lemma `lem:few`)

A matching of a bipartite graph `G : Graph n` is a set of cells of `G` with distinct columns and
distinct symbols. `kMatchings G K` is the set of matchings of `G` with `K` edges (the paper's
`m_K(G)` is its cardinality).

* `succ_mul_card_kMatchings`: `(K + 1) m_{K+1} = ∑_{H'} #{edges of G disjoint from H'}`, the sum
  over the `K`-matchings `H'`.
* `card_coversCol_mul_le`, `card_coversSym_mul_le` (Lemma `lem:few`): in a `d`-regular graph, the
  number of `K`-matchings covering a given vertex, times `n - 2K`, is at most `K m_K`.
-/

open Finset

namespace Erdos725Proof.FixedSupport

variable {n : ℕ}

/-- A set of cells with distinct columns and distinct symbols. -/
def IsMatching (H : Graph n) : Prop :=
  Set.InjOn Prod.fst (H : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (H : Set (Fin n × Fin n))

open scoped Classical in
/-- The matchings of `G` with `K` edges. -/
noncomputable def kMatchings (G : Graph n) (K : ℕ) : Finset (Graph n) :=
  (G.powersetCard K).filter IsMatching

theorem mem_kMatchings {G H : Graph n} {K : ℕ} :
    H ∈ kMatchings G K ↔ H ⊆ G ∧ H.card = K ∧ IsMatching H := by
  classical simp [kMatchings, mem_powersetCard, and_assoc]

/-- The column `c` is covered by `H`. -/
def CoversCol (H : Graph n) (c : Fin n) : Prop := ∃ p ∈ H, p.1 = c

/-- The symbol `s` is covered by `H`. -/
def CoversSym (H : Graph n) (s : Fin n) : Prop := ∃ p ∈ H, p.2 = s

/-- The edges of `G` which share no vertex with `H`. -/
def freeEdges (G H : Graph n) : Graph n :=
  G.filter fun e ↦ ∀ p ∈ H, p.1 ≠ e.1 ∧ p.2 ≠ e.2

theorem mem_freeEdges {G H : Graph n} {e : Fin n × Fin n} :
    e ∈ freeEdges G H ↔ e ∈ G ∧ ∀ p ∈ H, p.1 ≠ e.1 ∧ p.2 ≠ e.2 := by
  simp [freeEdges]

theorem IsMatching.erase {H : Graph n} (hH : IsMatching H) (e : Fin n × Fin n) :
    IsMatching (H.erase e) :=
  ⟨hH.1.mono (by simp), hH.2.mono (by simp)⟩

theorem IsMatching.insert {H : Graph n} (hH : IsMatching H) {e : Fin n × Fin n}
    (he : ∀ p ∈ H, p.1 ≠ e.1 ∧ p.2 ≠ e.2) : IsMatching (insert e H) := by
  constructor
  · intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (he b hb).1
    · exact absurd hab (he a ha).1
    · exact hH.1 ha hb hab
  · intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (he b hb).2
    · exact absurd hab (he a ha).2
    · exact hH.2 ha hb hab

/-- Double counting of the pairs (matching, edge of the matching satisfying `P`). -/
theorem sum_card_filter_kMatchings (G : Graph n) (K : ℕ) (P : Fin n × Fin n → Prop)
    [DecidablePred P] :
    ∑ H ∈ kMatchings G (K + 1), (H.filter P).card
      = ∑ H' ∈ kMatchings G K, ((freeEdges G H').filter P).card := by
  classical
  rw [← card_sigma, ← card_sigma]
  refine card_bij' (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) (fun x _ ↦ ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨H, e⟩ hx
    simp only [mem_sigma, mem_kMatchings, mem_filter, mem_freeEdges] at hx ⊢
    obtain ⟨⟨hG, hc, hM⟩, he, hP⟩ := hx
    refine ⟨⟨(erase_subset _ _).trans hG, by rw [card_erase_of_mem he, hc]; rfl, hM.erase e⟩,
      ⟨hG he, fun p hp ↦ ?_⟩, hP⟩
    have hp' := mem_erase.mp hp
    exact ⟨fun h ↦ hp'.1 (hM.1 hp'.2 he h), fun h ↦ hp'.1 (hM.2 hp'.2 he h)⟩
  · rintro ⟨H, e⟩ hx
    simp only [mem_sigma, mem_kMatchings, mem_filter, mem_freeEdges] at hx ⊢
    obtain ⟨⟨hG, hc, hM⟩, ⟨heG, he⟩, hP⟩ := hx
    have hnot : e ∉ H := fun h ↦ (he e h).1 rfl
    exact ⟨⟨insert_subset heG hG, by rw [card_insert_of_notMem hnot, hc], hM.insert he⟩,
      mem_insert_self _ _, hP⟩
  · rintro ⟨H, e⟩ hx
    simp only [mem_sigma, mem_filter] at hx
    simp [insert_erase hx.2.1]
  · rintro ⟨H, e⟩ hx
    simp only [mem_sigma, mem_filter, mem_freeEdges] at hx
    have hnot : e ∉ H := fun h ↦ (hx.2.1.2 e h).1 rfl
    simp [erase_insert hnot]

/-- `(K + 1) m_{K+1} = ∑_{H'} #{edges of G disjoint from H'}`. -/
theorem succ_mul_card_kMatchings (G : Graph n) (K : ℕ) :
    (K + 1) * (kMatchings G (K + 1)).card = ∑ H' ∈ kMatchings G K, (freeEdges G H').card := by
  have h := sum_card_filter_kMatchings G K (fun _ ↦ True)
  simp only [filter_true] at h
  rw [← h, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun H hH ↦ (mem_kMatchings.mp hH).2.1.symm

/-- In a `d`-regular graph a `K`-matching is disjoint from at least `n d - 2 K d` edges. -/
theorem le_card_freeEdges {d K : ℕ} {G H : Graph n} (hG : IsRegular d G) (hH : H.card = K) :
    n * d ≤ (freeEdges G H).card + 2 * K * d := by
  classical
  have hsub : G ⊆ freeEdges G H ∪ H.biUnion fun p ↦ colCells G p.1 ∪ symCells G p.2 := by
    intro e he
    by_cases h : ∀ p ∈ H, p.1 ≠ e.1 ∧ p.2 ≠ e.2
    · exact mem_union_left _ (mem_freeEdges.mpr ⟨he, h⟩)
    · push Not at h
      obtain ⟨p, hp, hpe⟩ := h
      refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, ?_⟩)
      by_cases h1 : p.1 = e.1
      · exact mem_union_left _ (by simp [colCells, he, h1])
      · exact mem_union_right _ (by simp [symCells, he, hpe h1])
  have h1 : (H.biUnion fun p ↦ colCells G p.1 ∪ symCells G p.2).card ≤ K * (2 * d) := by
    rw [← hH, ← smul_eq_mul, ← sum_const]
    refine card_biUnion_le.trans (sum_le_sum fun p _ ↦ ?_)
    refine (card_union_le _ _).trans ?_
    rw [hG.1, hG.2]
    omega
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  rw [hG.card_eq] at h2
  calc n * d ≤ (freeEdges G H).card + K * (2 * d) := h2.trans (by omega)
    _ = (freeEdges G H).card + 2 * K * d := by ring

/-- `m_K (n d - 2 K d) ≤ (K + 1) m_{K+1}` in a `d`-regular graph. -/
theorem card_kMatchings_mul_le {d : ℕ} {G : Graph n} (hG : IsRegular d G) (K : ℕ) :
    (kMatchings G K).card * (n * d - 2 * K * d) ≤ (K + 1) * (kMatchings G (K + 1)).card := by
  rw [succ_mul_card_kMatchings, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun H hH ↦ ?_
  have := le_card_freeEdges hG (mem_kMatchings.mp hH).2.1
  omega

open scoped Classical in
/-- The number of `(K + 1)`-matchings with an edge satisfying `P` is at most the number of pairs
(`K`-matching, edge of `G` satisfying `P`), when at most `d` edges of `G` satisfy `P`. -/
theorem card_filter_exists_le {d : ℕ} (G : Graph n) (K : ℕ) (P : Fin n × Fin n → Prop)
    [DecidablePred P] (hP : (G.filter P).card ≤ d) :
    ((kMatchings G (K + 1)).filter fun H ↦ ∃ p ∈ H, P p).card ≤ (kMatchings G K).card * d := by
  calc ((kMatchings G (K + 1)).filter fun H ↦ ∃ p ∈ H, P p).card
      = ∑ H ∈ kMatchings G (K + 1), if ∃ p ∈ H, P p then 1 else 0 := by
        rw [card_filter]
    _ ≤ ∑ H ∈ kMatchings G (K + 1), (H.filter P).card := by
        refine sum_le_sum fun H _ ↦ ?_
        split_ifs with h
        · obtain ⟨p, hp, hPp⟩ := h
          exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hPp⟩⟩
        · exact Nat.zero_le _
    _ = ∑ H' ∈ kMatchings G K, ((freeEdges G H').filter P).card :=
        sum_card_filter_kMatchings G K P
    _ ≤ ∑ H' ∈ kMatchings G K, d := by
        refine sum_le_sum fun H' _ ↦ le_trans (card_le_card ?_) hP
        exact filter_subset_filter _ (filter_subset _ _)
    _ = (kMatchings G K).card * d := by rw [sum_const, smul_eq_mul]

open scoped Classical in
/-- The general form of Lemma `lem:few`: if at most `d` edges of the `d`-regular graph `G`
satisfy `P`, then `#{K-matchings with an edge satisfying P} · (n - 2K) ≤ K m_K`. -/
theorem card_filter_exists_mul_le {d : ℕ} {G : Graph n} (hG : IsRegular d G) (K : ℕ)
    (P : Fin n × Fin n → Prop) [DecidablePred P] (hP : (G.filter P).card ≤ d) :
    ((kMatchings G K).filter fun H ↦ ∃ p ∈ H, P p).card * (n - 2 * K)
      ≤ K * (kMatchings G K).card := by
  cases K with
  | zero =>
    have : (kMatchings G 0).filter (fun H ↦ ∃ p ∈ H, P p) = ∅ := by
      refine filter_eq_empty_iff.mpr fun H hH ↦ ?_
      have := card_eq_zero.mp (mem_kMatchings.mp hH).2.1
      simp [this]
    rw [this]; simp
  | succ K =>
    calc ((kMatchings G (K + 1)).filter fun H ↦ ∃ p ∈ H, P p).card * (n - 2 * (K + 1))
        ≤ (kMatchings G K).card * d * (n - 2 * K) :=
          Nat.mul_le_mul (card_filter_exists_le G K P hP) (by omega)
      _ = (kMatchings G K).card * (n * d - 2 * K * d) := by
          rw [mul_assoc, Nat.mul_sub, mul_comm d n, mul_comm d (2 * K)]
      _ ≤ (K + 1) * (kMatchings G (K + 1)).card := card_kMatchings_mul_le hG K

open scoped Classical in
/-- **Lemma `lem:few`, columns.** In a `d`-regular graph on `n + n` vertices, the number of
`K`-matchings covering a given column `c`, times `n - 2K`, is at most `K m_K`: for `2K < n` a
uniformly random `K`-matching covers `c` with probability at most `K/(n - 2K)`. -/
theorem card_coversCol_mul_le {d : ℕ} {G : Graph n} (hG : IsRegular d G) (K : ℕ) (c : Fin n) :
    ((kMatchings G K).filter fun H ↦ CoversCol H c).card * (n - 2 * K)
      ≤ K * (kMatchings G K).card :=
  by convert card_filter_exists_mul_le hG K (fun p ↦ p.1 = c) (hG.1 c).le using 3
     ext H; simp [CoversCol]

open scoped Classical in
/-- **Lemma `lem:few`, symbols.** The same for a symbol `s`. -/
theorem card_coversSym_mul_le {d : ℕ} {G : Graph n} (hG : IsRegular d G) (K : ℕ) (s : Fin n) :
    ((kMatchings G K).filter fun H ↦ CoversSym H s).card * (n - 2 * K)
      ≤ K * (kMatchings G K).card :=
  by convert card_filter_exists_mul_le hG K (fun p ↦ p.2 = s) (hG.2 s).le using 3
     ext H; simp [CoversSym]

open scoped Classical in
/-- **Lemma `lem:few`** as a bound for a probability: for `2K < n`, the proportion of the
`K`-matchings which cover the column `c` is at most `K/(n - 2K)`. -/
theorem coversCol_prob_le {d : ℕ} {G : Graph n} (hG : IsRegular d G) {K : ℕ} (hK : 2 * K < n)
    (c : Fin n) :
    (((kMatchings G K).filter fun H ↦ CoversCol H c).card : ℝ) / (kMatchings G K).card
      ≤ (K : ℝ) / ((n : ℝ) - 2 * K) := by
  have h := card_coversCol_mul_le hG K c
  have h' : ((((kMatchings G K).filter fun H ↦ CoversCol H c).card : ℝ)) * ((n : ℝ) - 2 * K)
      ≤ K * (kMatchings G K).card := by
    have := (Nat.cast_le (α := ℝ)).mpr h
    push_cast [Nat.cast_sub hK.le] at this
    exact this
  have hpos : (0 : ℝ) < (n : ℝ) - 2 * K := by
    have : ((2 * K : ℕ) : ℝ) < n := Nat.cast_lt.mpr hK
    push_cast at this
    linarith
  rcases Nat.eq_zero_or_pos (kMatchings G K).card with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, div_zero]; positivity
  · rw [div_le_div_iff₀ (by exact_mod_cast h0) hpos]
    linarith

end Erdos725Proof.FixedSupport
