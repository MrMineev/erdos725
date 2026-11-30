import Erdos725Proof.FixedSupportDummy
import Erdos725Proof.FixedSupportFew

/-!
# Perfect matchings of `B⁺` and `K`-matchings of `B` (paper, Section 7, proof of Lemma `lem:M`)

Let `G` be a graph on `n + n`, `u ≤ n` and `K = n - u`. A permutation `π` of `Fin n ⊕ Fin u`
is *admissible* (`Adm G π`) if it is a perfect matching of the graph `B⁺` of the paper: real
columns are matched to real symbols along edges of `G` or to dummy symbols, and dummy columns
are matched to real symbols. Its real part `proj π` is a `K`-matching of `G`.

* `permWeight_dummyS`: the weight of `π` under `dummyS G d u` is `α₀ ^ K (1/n) ^ (2u)` if `π`
  is admissible and `0` otherwise.
* `card_fibre`: every `K`-matching of `G` is the real part of exactly `(u!)²` admissible
  permutations.
* `sum_permWeight_proj`: hence, for every property `P` of `K`-matchings, the total weight of the
  permutations with `P (proj π)` is `α₀ ^ K (1/n) ^ (2u) (u!)² #{H : P H}`.
-/

open Finset Matrix

namespace Erdos725Proof.FixedSupport

variable {n u : ℕ}

/-- `π` is a perfect matching of `B⁺`. -/
def Adm (G : Graph n) (π : Equiv.Perm (Fin n ⊕ Fin u)) : Prop :=
  (∀ c s, π (.inl c) = .inl s → (c, s) ∈ G) ∧ ∀ i j, π (.inr i) ≠ .inr j

/-- The real part of `π`: the set of the pairs (real column, real symbol) matched by `π`. -/
def proj (π : Equiv.Perm (Fin n ⊕ Fin u)) : Graph n :=
  univ.filter fun p ↦ π (.inl p.1) = .inl p.2

@[simp] theorem mem_proj {π : Equiv.Perm (Fin n ⊕ Fin u)} {p : Fin n × Fin n} :
    p ∈ proj π ↔ π (.inl p.1) = .inl p.2 := by
  simp [proj]

theorem adm_of_permWeight_ne_zero {G : Graph n} {d : ℕ} {π : Equiv.Perm (Fin n ⊕ Fin u)}
    (hπ : permWeight (dummyS G d u) π ≠ 0) : Adm G π := by
  have hne : ∀ a, dummyS G d u a (π a) ≠ 0 := fun a ↦
    (Finset.prod_ne_zero_iff.mp hπ) a (mem_univ a)
  refine ⟨fun c s h ↦ ?_, fun i j h ↦ ?_⟩
  · have := hne (.inl c)
    rw [h] at this
    by_contra hG
    exact this (by simp [dummyS, adj, hG])
  · have := hne (.inr i)
    rw [h] at this
    exact this rfl

/-- The real columns matched to dummy symbols: there are `u` of them. -/
theorem card_inl_to_inr {G : Graph n} {π : Equiv.Perm (Fin n ⊕ Fin u)} (hπ : Adm G π) :
    (univ.filter fun c : Fin n ↦ (π (.inl c)).isRight).card = u := by
  have h1 : (univ.filter fun c : Fin n ↦ (π (.inl c)).isRight).card
      = ((univ.filter fun c : Fin n ↦ (π (.inl c)).isRight).image Sum.inl).card :=
    (card_image_of_injective _ (Sum.inl_injective (β := Fin u))).symm
  have h2 : (univ.filter fun c : Fin n ↦ (π (.inl c)).isRight).image Sum.inl
      = (univ : Finset (Fin u)).image fun i ↦ π.symm (.inr i) := by
    ext a
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi⟩ := Sum.isRight_iff.mp hc
      exact ⟨i, by rw [← hi]; simp⟩
    · rintro ⟨i, rfl⟩
      rcases h : π.symm (.inr i) with c | j
      · exact ⟨c, by rw [← h]; simp, rfl⟩
      · exact (hπ.2 j i (by rw [← h]; simp)).elim
  rw [h1, h2, card_image_of_injective _ fun i j h ↦ by simpa using h]
  simp

theorem card_inl_to_inl {G : Graph n} (hun : u ≤ n) {π : Equiv.Perm (Fin n ⊕ Fin u)}
    (hπ : Adm G π) : (univ.filter fun c : Fin n ↦ ¬ (π (.inl c)).isRight).card = n - u := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun c : Fin n ↦ (π (.inl c) : Fin n ⊕ Fin u).isRight = true)
  rw [card_inl_to_inr hπ, card_univ, Fintype.card_fin] at this
  omega

/-- The weight of an admissible permutation. -/
theorem permWeight_of_adm {G : Graph n} (d : ℕ) (hun : u ≤ n)
    {π : Equiv.Perm (Fin n ⊕ Fin u)} (hπ : Adm G π) :
    permWeight (dummyS G d u) π = alpha0 n d u ^ (n - u) * (1 / (n : ℝ)) ^ (2 * u) := by
  have hl : ∀ c : Fin n, dummyS G d u (.inl c) (π (.inl c))
      = if (π (.inl c)).isRight then 1 / (n : ℝ) else alpha0 n d u := by
    intro c
    rcases h : π (.inl c) with s | j
    · simp [dummyS, adj, hπ.1 c s h]
    · simp [dummyS]
  have hr : ∀ i : Fin u, dummyS G d u (.inr i) (π (.inr i)) = 1 / (n : ℝ) := by
    intro i
    rcases h : π (.inr i) with s | j
    · simp [dummyS]
    · exact (hπ.2 i j h).elim
  have hc := card_inl_to_inr hπ
  have hc' := card_inl_to_inl hun hπ
  simp only [permWeight, Fintype.prod_sum_type, hl, hr, prod_ite, prod_const, hc, hc',
    card_univ, Fintype.card_fin]
  ring

/-- The weight of a non-admissible permutation is `0`. -/
theorem permWeight_of_not_adm {G : Graph n} (d : ℕ) {π : Equiv.Perm (Fin n ⊕ Fin u)}
    (hπ : ¬ Adm G π) : permWeight (dummyS G d u) π = 0 := by
  by_contra h
  exact hπ (adm_of_permWeight_ne_zero h)

theorem coversCol_proj {π : Equiv.Perm (Fin n ⊕ Fin u)} {c : Fin n} :
    CoversCol (proj π) c ↔ ¬ (π (.inl c)).isRight := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_proj.mp hp]; simp
  · intro h
    rcases h' : π (.inl c) with s | j
    · exact ⟨(c, s), mem_proj.mpr h', rfl⟩
    · rw [h'] at h; simp at h

theorem coversSym_proj {π : Equiv.Perm (Fin n ⊕ Fin u)} {s : Fin n} :
    CoversSym (proj π) s ↔ ¬ (π.symm (.inl s)).isRight := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [← mem_proj.mp hp]; simp
  · intro h
    rcases h' : π.symm (.inl s) with c | j
    · exact ⟨(c, s), mem_proj.mpr (by rw [← h']; simp), rfl⟩
    · rw [h'] at h; simp at h

/-- The real part of a perfect matching of `B⁺` is a `K`-matching of `B`, `K = n - u`. -/
theorem proj_mem_kMatchings {G : Graph n} (hun : u ≤ n) {π : Equiv.Perm (Fin n ⊕ Fin u)}
    (hπ : Adm G π) : proj π ∈ kMatchings G (n - u) := by
  classical
  have hinj : Set.InjOn Prod.fst (proj π : Set (Fin n × Fin n)) := by
    intro p hp q hq hpq
    have h1 := mem_proj.mp (mem_coe.mp hp)
    have h2 := mem_proj.mp (mem_coe.mp hq)
    rw [hpq, h2] at h1
    exact Prod.ext hpq (Sum.inl_injective h1).symm
  refine mem_kMatchings.mpr ⟨fun p hp ↦ hπ.1 _ _ (mem_proj.mp hp), ?_, hinj, ?_⟩
  · rw [← card_inl_to_inl hun hπ, ← card_image_of_injOn hinj]
    congr 1
    ext c
    simp only [mem_image, mem_filter, mem_univ, true_and]
    exact coversCol_proj (π := π) (c := c)
  · intro p hp q hq hpq
    have h1 := mem_proj.mp (mem_coe.mp hp)
    have h2 := mem_proj.mp (mem_coe.mp hq)
    rw [hpq, ← h2] at h1
    exact Prod.ext (Sum.inl_injective (π.injective h1)) hpq

open scoped Classical in
/-- The perfect matching of `B⁺` built from a matching `H`, a labelling `e1` of the columns
not covered by `H` and a labelling `e2` of the symbols not covered by `H`. -/
noncomputable def buildFun (H : Graph n) (e1 : {c // ¬ CoversCol H c} → Fin u)
    (e2 : Fin u → {s // ¬ CoversSym H s}) : Fin n ⊕ Fin u → Fin n ⊕ Fin u
  | .inl c => if h : CoversCol H c then .inl h.choose.2 else .inr (e1 ⟨c, h⟩)
  | .inr i => .inl (e2 i).1

theorem buildFun_injective {H : Graph n} (hH : IsMatching H)
    {e1 : {c // ¬ CoversCol H c} → Fin u} {e2 : Fin u → {s // ¬ CoversSym H s}}
    (h1 : Function.Injective e1) (h2 : Function.Injective e2) :
    Function.Injective (buildFun H e1 e2) := by
  classical
  rintro (c | i) (c' | i') h
  · by_cases hc : CoversCol H c <;> by_cases hc' : CoversCol H c' <;>
      simp only [buildFun, dif_pos, dif_neg, hc, hc', not_false_eq_true, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq] at h
    · have := hH.2 (mem_coe.mpr hc.choose_spec.1) (mem_coe.mpr hc'.choose_spec.1) h
      rw [← hc.choose_spec.2, ← hc'.choose_spec.2, this]
    · have := h1 h
      simpa using this
  · by_cases hc : CoversCol H c <;>
      simp only [buildFun, dif_pos, dif_neg, hc, not_false_eq_true, Sum.inl.injEq,
        reduceCtorEq] at h
    exact ((e2 i').2 ⟨_, hc.choose_spec.1, h⟩).elim
  · by_cases hc : CoversCol H c' <;>
      simp only [buildFun, dif_pos, dif_neg, hc, not_false_eq_true, Sum.inl.injEq,
        reduceCtorEq] at h
    exact ((e2 i).2 ⟨_, hc.choose_spec.1, h.symm⟩).elim
  · simp only [buildFun, Sum.inl.injEq] at h
    rw [h2 (Subtype.ext h)]

/-- `buildFun` as a permutation. -/
noncomputable def build {H : Graph n} (hH : IsMatching H)
    (e : ({c // ¬ CoversCol H c} ≃ Fin u) × (Fin u ≃ {s // ¬ CoversSym H s})) :
    Equiv.Perm (Fin n ⊕ Fin u) :=
  Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (buildFun_injective hH e.1.injective e.2.injective))

theorem build_adm {G H : Graph n} (hHG : H ⊆ G) (hH : IsMatching H)
    (e : ({c // ¬ CoversCol H c} ≃ Fin u) × (Fin u ≃ {s // ¬ CoversSym H s})) :
    Adm G (build hH e) := by
  classical
  refine ⟨fun c s h ↦ ?_, fun i j h ↦ ?_⟩
  · by_cases hc : CoversCol H c <;>
      simp only [build, Equiv.ofBijective_apply, buildFun, dif_pos, dif_neg, hc,
        not_false_eq_true, Sum.inl.injEq, reduceCtorEq] at h
    have h3 : hc.choose = (c, s) := Prod.ext hc.choose_spec.2 h
    exact hHG (h3 ▸ hc.choose_spec.1)
  · simp [build, buildFun] at h

theorem proj_build {H : Graph n} (hH : IsMatching H)
    (e : ({c // ¬ CoversCol H c} ≃ Fin u) × (Fin u ≃ {s // ¬ CoversSym H s})) :
    proj (build hH e) = H := by
  classical
  ext ⟨c, s⟩
  rw [mem_proj]
  constructor
  · intro h
    by_cases hc : CoversCol H c <;>
      simp only [build, Equiv.ofBijective_apply, buildFun, dif_pos, dif_neg, hc,
        not_false_eq_true, Sum.inl.injEq, reduceCtorEq] at h
    have h3 : hc.choose = (c, s) := Prod.ext hc.choose_spec.2 h
    exact h3 ▸ hc.choose_spec.1
  · intro h
    have hc : CoversCol H c := ⟨_, h, rfl⟩
    have h3 : hc.choose = (c, s) :=
      hH.1 (mem_coe.mpr hc.choose_spec.1) (mem_coe.mpr h) hc.choose_spec.2
    simp [build, buildFun, hc, h3]

theorem build_injective {H : Graph n} (hH : IsMatching H) :
    Function.Injective (build (u := u) hH) := by
  classical
  rintro ⟨e1, e2⟩ ⟨e1', e2'⟩ h
  have h1 : e1 = e1' := by
    ext ⟨c, hc⟩
    have := congrArg (fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ π (.inl c)) h
    simp only [build, Equiv.ofBijective_apply, buildFun, hc, dif_neg, not_false_eq_true,
      Sum.inr.injEq] at this
    rw [this]
  have h2 : e2 = e2' := by
    refine Equiv.ext fun i ↦ Subtype.ext ?_
    have := congrArg (fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ π (.inr i)) h
    simpa [build, buildFun] using this
  rw [h1, h2]

open scoped Classical in
theorem card_not_coversCol {H : Graph n} (hH : IsMatching H) :
    Fintype.card {c // ¬ CoversCol H c} = n - H.card := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype,
    ← card_image_of_injOn hH.1]
  congr 2
  ext c
  simp [CoversCol]

open scoped Classical in
theorem card_not_coversSym {H : Graph n} (hH : IsMatching H) :
    Fintype.card {s // ¬ CoversSym H s} = n - H.card := by
  classical
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype,
    ← card_image_of_injOn hH.2]
  congr 2
  ext c
  simp [CoversSym]

theorem exists_build {G : Graph n} {π : Equiv.Perm (Fin n ⊕ Fin u)} (hπ : Adm G π)
    (hun : u ≤ n) (hH : IsMatching (proj π)) : ∃ e, build hH e = π := by
  classical
  have hK := (mem_kMatchings.mp (proj_mem_kMatchings hun hπ)).2.1
  have hr : ∀ c : {c // ¬ CoversCol (proj π) c}, (π (.inl c.1)).isRight := fun c ↦ by
    simpa using coversCol_proj.not.mp c.2
  have hl : ∀ i : Fin u, (π (.inr i)).isLeft := fun i ↦ by
    rcases h : π (.inr i) with s | j
    · rfl
    · exact (hπ.2 i j h).elim
  have hs : ∀ i : Fin u, ¬ CoversSym (proj π) ((π (.inr i)).getLeft (hl i)) := fun i ↦ by
    rw [coversSym_proj]
    simp
  have b1 : Function.Bijective fun c : {c // ¬ CoversCol (proj π) c} ↦
      (π (.inl c.1)).getRight (hr c) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun c c' h ↦ ?_, ?_⟩
    · have : π (.inl c.1) = π (.inl c'.1) := by
        rw [← Sum.inr_getRight _ (hr c), ← Sum.inr_getRight _ (hr c')]
        exact congrArg Sum.inr h
      exact Subtype.ext (Sum.inl_injective (π.injective this))
    · rw [card_not_coversCol hH, hK, Fintype.card_fin]; omega
  have b2 : Function.Bijective fun i : Fin u ↦
      (⟨(π (.inr i)).getLeft (hl i), hs i⟩ : {s // ¬ CoversSym (proj π) s}) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i i' h ↦ ?_, ?_⟩
    · have h' := congrArg Subtype.val h
      have : π (.inr i) = π (.inr i') := by
        rw [← Sum.inl_getLeft _ (hl i), ← Sum.inl_getLeft _ (hl i')]
        exact congrArg Sum.inl h'
      exact Sum.inr_injective (π.injective this)
    · rw [card_not_coversSym hH, hK, Fintype.card_fin]; omega
  refine ⟨(Equiv.ofBijective _ b1, Equiv.ofBijective _ b2), ?_⟩
  ext1 x
  rcases x with c | i
  · by_cases hc : CoversCol (proj π) c
    · have h3 := mem_proj.mp hc.choose_spec.1
      rw [hc.choose_spec.2] at h3
      simp [build, buildFun, hc, h3]
    · simp [build, buildFun, hc]
  · simp [build, buildFun]

/-- Every `K`-matching of `B` is the real part of exactly `(u!)²` perfect matchings of `B⁺`. -/
theorem card_fibre {G H : Graph n} (hun : u ≤ n) (hH : H ∈ kMatchings G (n - u))
    [DecidablePred fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ proj π = H] :
    (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ proj π = H).card
      = u.factorial * u.factorial := by
  classical
  obtain ⟨hHG, hK, hM⟩ := mem_kMatchings.mp hH
  have himg : (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ proj π = H)
      = univ.image (build (u := u) hM) := by
    ext π
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hπ, rfl⟩
      exact exists_build hπ hun hM
    · rintro ⟨e, rfl⟩
      exact ⟨build_adm hHG hM e, proj_build hM e⟩
  have c1 : Fintype.card {c // ¬ CoversCol H c} = u := by
    rw [card_not_coversCol hM, hK]; omega
  have c2 : Fintype.card {s // ¬ CoversSym H s} = u := by
    rw [card_not_coversSym hM, hK]; omega
  rw [himg, card_image_of_injective _ (build_injective hM), card_univ, Fintype.card_prod,
    Fintype.card_equiv (Fintype.equivFinOfCardEq c1),
    Fintype.card_equiv (Fintype.equivFinOfCardEq c2).symm, c1, Fintype.card_fin]

/-- For every property `Q` of `K`-matchings, the number of perfect matchings of `B⁺` whose real
part satisfies `Q` is `(u!)²` times the number of `K`-matchings of `B` satisfying `Q`. -/
theorem card_adm_filter {G : Graph n} (hun : u ≤ n) (Q : Graph n → Prop) [DecidablePred Q]
    [DecidablePred fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ Q (proj π)] :
    (univ.filter fun π : Equiv.Perm (Fin n ⊕ Fin u) ↦ Adm G π ∧ Q (proj π)).card
      = u.factorial * u.factorial * ((kMatchings G (n - u)).filter Q).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := proj) (t := (kMatchings G (n - u)).filter Q)
    (fun π hπ ↦ by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hπ
      exact mem_coe.mpr (mem_filter.mpr ⟨proj_mem_kMatchings hun hπ.1, hπ.2⟩))]
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun H hH ↦ ?_
  rw [← card_fibre hun (mem_filter.mp hH).1]
  congr 1
  ext π
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, rfl⟩
    exact ⟨⟨h1, (mem_filter.mp hH).2⟩, rfl⟩

end Erdos725Proof.FixedSupport
