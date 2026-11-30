import Erdos725Proof.BoundedOdds

/-!
# The pattern bound (Section 5, Lemma `lem:pattern`) and union bounds

Notation as in Sections 3 and 4: the degree is `h = k + 2`, `h̄ = n - h`, a configuration is a pair
`(σ, τ) = (M₁, M₂)`, and `Λ'` is any number with `SwitchBound n k Λ'` (i.e. `Λ' ≥ Λ_{h-2}`).

A *pattern* is a pair of lists `S`, `T` of cells: the cells of `S` are prescribed to lie in `M₁`,
those of `T` in `M₂` (`ShPat S T`). The columns of the cells of `S` are assumed distinct, and so are
those of `T`; this is the only case used (a pattern with two different cells in one column of one
row is the empty event).

* `mass_flip`: the two rows of a configuration can be interchanged.
* `shPat_step_snd`: removing one cell prescribed in the second row,
  `(n - |T| - 2h̄ - 3) wt(S, (c,z) :: T) ≤ Λ' wt(S, T)`.
* `shPat_bound`: **Lemma `lem:pattern`**, `ℙ(𝒫) ≤ (Λ'/n₁)^{m₀}` with `n₁ = n - 2h̄ - 23`, for a
  pattern with `m₀` cells, at most 20 in each row.
* `mass_le_card_mul_of_exists`: the union bound over a finite family of events.
* `mass_le_of_forall_config`: to bound the weight of an event one may assume that it is not empty.
-/

open Finset

namespace Erdos725Proof

open LatinAsymptotics LatinAsymptotics.Switching Equiv

variable {n k : ℕ}

/-- The pattern event: the cells of `S` lie in `M₁ = σ` and the cells of `T` lie in `M₂ = τ`. -/
def ShPat (S T : List (Fin n × Fin n)) (σ τ : Perm (Fin n)) : Prop :=
  (∀ p ∈ S, σ p.1 = p.2) ∧ ∀ p ∈ T, τ p.1 = p.2

/-- The number `n₁ = n - 2h̄ - 23` of Lemma `lem:pattern`, `h̄ = n - h`. -/
noncomputable def shN1 (n h : ℕ) : ℝ := (n : ℝ) - 2 * ((n : ℝ) - h) - 23

/-- The two rows of a configuration can be interchanged. -/
theorem mass_flip (k : ℕ) (G : Graph n) (P : Perm (Fin n) → Perm (Fin n) → Prop) :
    mass k G (fun σ τ ↦ P τ σ) = mass k G P := by
  classical
  rw [mass, mass]
  refine (card_filter_iff fun R _ ↦ ?_).trans (card_filter_comp (Equiv.swap 0 1)
    (fun R : PRect (k + 2) n ↦ P (R 0) (R 1)))
  simp

/-- The union bound: if every configuration of `E` lies in one of the events `F z`, `z ∈ T`, each
of weight at most `B`, and `|T| ≤ c`, then `wt(E) ≤ c B`. -/
theorem mass_le_card_mul_of_exists {ι : Type*} {G : Graph n}
    {E : Perm (Fin n) → Perm (Fin n) → Prop} (T : Finset ι)
    (F : ι → Perm (Fin n) → Perm (Fin n) → Prop) {c B : ℝ}
    (hE : ∀ σ τ, IsConfig G σ τ → E σ τ → ∃ z ∈ T, F z σ τ)
    (hB : ∀ z ∈ T, (mass k G (F z) : ℝ) ≤ B) (hc : (T.card : ℝ) ≤ c) (hB0 : 0 ≤ B) :
    (mass k G E : ℝ) ≤ c * B := by
  classical
  have h1 : mass k G E ≤ ∑ z ∈ T, mass k G (F z) := by
    rw [mass]
    calc _ ≤ (T.biUnion fun z ↦ (decomps (k + 2) G).filter fun R ↦ F z (R 0) (R 1)).card := by
          refine card_le_card fun R hR ↦ ?_
          rw [mem_filter] at hR
          obtain ⟨z, hz, hF⟩ := hE _ _ (isConfig_of_mem_decomps hR.1) hR.2
          exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hR.1, hF⟩⟩
      _ ≤ _ := card_biUnion_le
  calc (mass k G E : ℝ) ≤ ∑ z ∈ T, (mass k G (F z) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _z ∈ T, B := sum_le_sum hB
    _ = T.card * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ c * B := mul_le_mul_of_nonneg_right hc hB0

/-- To bound the weight of an event by `B ≥ 0` one may assume that it contains a
configuration. -/
theorem mass_le_of_forall_config {G : Graph n} {E : Perm (Fin n) → Perm (Fin n) → Prop} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ σ τ, IsConfig G σ τ → E σ τ → (mass k G E : ℝ) ≤ B) :
    (mass k G E : ℝ) ≤ B := by
  classical
  by_cases hne : ((decomps (k + 2) G).filter fun R ↦ E (R 0) (R 1)).Nonempty
  · obtain ⟨R, hR⟩ := hne
    rw [mem_filter] at hR
    exact h _ _ (isConfig_of_mem_decomps hR.1) hR.2
  · rw [not_nonempty_iff_eq_empty] at hne
    have h0 : mass k G E = 0 := by rw [mass, hne, card_empty]
    rw [h0]
    simpa using hB

open scoped Classical in
/-- The admissible columns `c''` in the proof of Lemma `lem:pattern` (second row): `c''` is not the
column of a prescribed cell of the second row, the new cells `(c'', z)`, `(c, M₂(c''))` lie in `G`
and not in `M₁`. -/
noncomputable def shAdm (G : Graph n) (c z : Fin n) (T : List (Fin n × Fin n))
    (σ τ : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun d ↦ d ≠ c ∧ d ∉ T.map Prod.fst ∧ (d, z) ∈ G ∧ (c, τ d) ∈ G ∧ σ d ≠ z ∧
    σ c ≠ τ d

/-- At least `n - |T| - 2h̄ - 3` columns are admissible. -/
theorem le_card_shAdm {G : Graph n} {h : ℕ} (hG : IsRegular h G) (c z : Fin n)
    (T : List (Fin n × Fin n)) (σ τ : Perm (Fin n)) :
    n ≤ (shAdm G c z T σ τ).card + (T.length + 2 * (n - h) + 3) := by
  classical
  set s1 : Finset (Fin n) := {c}
  set s2 : Finset (Fin n) := (T.map Prod.fst).toFinset
  set s3 : Finset (Fin n) := univ.filter fun d ↦ (d, z) ∉ G
  set s4 : Finset (Fin n) := (univ.filter fun s ↦ (c, s) ∉ G).image τ.symm
  set s5 : Finset (Fin n) := {σ.symm z}
  set s6 : Finset (Fin n) := {τ.symm (σ c)}
  have hsub : (univ : Finset (Fin n)) ⊆
      shAdm G c z T σ τ ∪ (((((s1 ∪ s2) ∪ s3) ∪ s4) ∪ s5) ∪ s6) := by
    intro d _
    simp only [shAdm, s1, s2, s3, s4, s5, s6, mem_union, mem_filter, mem_univ, true_and,
      mem_singleton, List.mem_toFinset, mem_image]
    by_cases h1 : d = c
    · tauto
    by_cases h2 : d ∈ T.map Prod.fst
    · tauto
    by_cases h3 : (d, z) ∈ G
    swap
    · tauto
    by_cases h4 : (c, τ d) ∈ G
    swap
    · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨τ d, h4, by simp⟩)))
    by_cases h5 : σ d = z
    · exact Or.inr (Or.inl (Or.inr (by rw [← h5]; simp)))
    by_cases h6 : σ c = τ d
    · exact Or.inr (Or.inr (by rw [h6]; simp))
    exact Or.inl ⟨h1, h2, h3, h4, h5, h6⟩
  have hc := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at hc
  have e2 : s2.card ≤ T.length := (List.toFinset_card_le _).trans (by simp)
  have e3 : s3.card = n - h := card_nonNbr_sym hG z
  have e4 : s4.card ≤ n - h := card_image_le.trans (card_nonNbr_col hG c).le
  have e1 : s1.card = 1 := card_singleton _
  have e5 : s5.card = 1 := card_singleton _
  have e6 : s6.card = 1 := card_singleton _
  have b1 := card_union_le (shAdm G c z T σ τ) (((((s1 ∪ s2) ∪ s3) ∪ s4) ∪ s5) ∪ s6)
  have b2 := card_union_le ((((s1 ∪ s2) ∪ s3) ∪ s4) ∪ s5) s6
  have b3 := card_union_le (((s1 ∪ s2) ∪ s3) ∪ s4) s5
  have b4 := card_union_le ((s1 ∪ s2) ∪ s3) s4
  have b5 := card_union_le (s1 ∪ s2) s3
  have b6 := card_union_le s1 s2
  omega

/-- One step of the proof of Lemma `lem:pattern`: removing the cell `(c, z)` prescribed in the
second row, `(n - |T| - 2h̄ - 3) wt(S, (c, z) :: T) ≤ Λ' wt(S, T)`. -/
theorem shPat_step_snd {G : Graph n} (hG : IsRegular (k + 2) G) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') (S T : List (Fin n × Fin n)) (c z : Fin n)
    (hc : c ∉ T.map Prod.fst) :
    ((n : ℝ) - (T.length + 2 * (n - (k + 2) : ℕ) + 3 : ℕ)) * mass k G (ShPat S ((c, z) :: T))
      ≤ Λ' * mass k G (ShPat S T) := by
  classical
  refine le_trans (mass_exchange_le (k := k) (G := G) (P := ShPat S ((c, z) :: T))
    (Q := ShPat S T) (fun _ _ ↦ c) (fun _ τ ↦ τ.symm z) (fun σ τ ↦ shAdm G c z T σ τ)
    (fun _ _ ↦ {c}) (M := 1) hΛ.nonneg ?_ ?_ ?_) (by simp)
  · intro σ τ _ _
    have h1 := le_card_shAdm hG c z T σ τ
    have h2 : (n : ℝ) ≤ (shAdm G c z T σ τ).card + (T.length + 2 * (n - (k + 2)) + 3 : ℕ) := by
      exact_mod_cast h1
    linarith
  · intro σ τ hP hcf d hd
    simp only [shAdm, mem_filter, mem_univ, true_and] at hd
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    have hz : τ c = z := hP.2 (c, z) List.mem_cons_self
    obtain ⟨-, -, -, f4⟩ := fact_one_snd (k := k) hcf (c := c) (c' := d) (Ne.symm d1) d4
      (by rw [hz]; exact d3) d6 (by rw [hz]; exact d5)
    refine ⟨⟨hP.1, fun p hp ↦ ?_⟩, (f4 Λ' hΛ).1, ?_, mem_singleton_self c⟩
    · have hp1 : p.1 ≠ c := fun e ↦ hc (List.mem_map.mpr ⟨p, hp, e⟩)
      have hp2 : p.1 ≠ d := fun e ↦ d2 (List.mem_map.mpr ⟨p, hp, e⟩)
      rw [mul_swap_apply_of_ne τ hp1 hp2]
      exact hP.2 p (List.mem_cons_of_mem _ hp)
    · rw [symm_mul_swap_apply, ← hz, Equiv.symm_apply_apply, swap_apply_left]
  · intro σ τ
    simp

/-- Lemma `lem:pattern` for the cells of the second row. -/
theorem shPat_bound_snd {G : Graph n} (hkn : k + 2 ≤ n) (hG : IsRegular (k + 2) G) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') (hn1 : 0 < shN1 n (k + 2)) (S : List (Fin n × Fin n)) :
    ∀ T : List (Fin n × Fin n), (T.map Prod.fst).Nodup → T.length ≤ 20 →
      (mass k G (ShPat S T) : ℝ) * shN1 n (k + 2) ^ T.length
        ≤ Λ' ^ T.length * mass k G (ShPat S []) := by
  intro T
  induction T with
  | nil => intro _ _; simp
  | cons p T ih =>
    intro hnd hlen
    obtain ⟨c, z⟩ := p
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.length_cons] at hlen
    have h1 := shPat_step_snd hG hΛ S T c z hnd.1
    have h2 := ih hnd.2 (by omega)
    have h3 : shN1 n (k + 2) ≤ (n : ℝ) - (T.length + 2 * (n - (k + 2) : ℕ) + 3 : ℕ) := by
      have : (T.length : ℝ) ≤ 19 := by exact_mod_cast (by omega : T.length ≤ 19)
      rw [shN1]
      push_cast [Nat.cast_sub hkn]
      linarith
    have hm : (0 : ℝ) ≤ mass k G (ShPat S ((c, z) :: T)) := Nat.cast_nonneg _
    have h4 : shN1 n (k + 2) * mass k G (ShPat S ((c, z) :: T)) ≤ Λ' * mass k G (ShPat S T) :=
      (mul_le_mul_of_nonneg_right h3 hm).trans h1
    have hp : (0 : ℝ) ≤ shN1 n (k + 2) ^ T.length := pow_nonneg hn1.le _
    rw [List.length_cons, pow_succ, pow_succ]
    calc (mass k G (ShPat S ((c, z) :: T)) : ℝ) * (shN1 n (k + 2) ^ T.length * shN1 n (k + 2))
        = (shN1 n (k + 2) * mass k G (ShPat S ((c, z) :: T))) * shN1 n (k + 2) ^ T.length := by
          ring
      _ ≤ (Λ' * mass k G (ShPat S T)) * shN1 n (k + 2) ^ T.length :=
          mul_le_mul_of_nonneg_right h4 hp
      _ = Λ' * (mass k G (ShPat S T) * shN1 n (k + 2) ^ T.length) := by ring
      _ ≤ Λ' * (Λ' ^ T.length * mass k G (ShPat S [])) :=
          mul_le_mul_of_nonneg_left h2 hΛ.nonneg
      _ = _ := by ring

/-- **Lemma `lem:pattern`** (pattern bound). Let `S` and `T` be lists of cells, with distinct
columns in each list and at most 20 cells in each, and assume `n₁ = n - 2h̄ - 23 > 0`. Then the
weight of the configurations `(M₁, M₂)` with `S ⊆ M₁` and `T ⊆ M₂` is at most
`(Λ'/n₁)^{|S| + |T|} f(G)`. (The paper has at most 20 cells in total.) -/
theorem shPat_bound {G : Graph n} (hkn : k + 2 ≤ n) (hG : IsRegular (k + 2) G) {Λ' : ℝ}
    (hΛ : SwitchBound n k Λ') (hn1 : 0 < shN1 n (k + 2)) (S T : List (Fin n × Fin n))
    (hS : (S.map Prod.fst).Nodup) (hT : (T.map Prod.fst).Nodup) (hSl : S.length ≤ 20)
    (hTl : T.length ≤ 20) :
    (mass k G (ShPat S T) : ℝ)
      ≤ (Λ' / shN1 n (k + 2)) ^ (S.length + T.length) * decompCount (k + 2) G := by
  have h1 := shPat_bound_snd hkn hG hΛ hn1 S T hT hTl
  have h2 := shPat_bound_snd hkn hG hΛ hn1 [] S hS hSl
  have e : mass k G (ShPat S []) = mass k G (ShPat ([] : List (Fin n × Fin n)) S) := by
    rw [← mass_flip k G (ShPat [] S)]
    exact mass_congr fun σ τ _ ↦ by simp [ShPat]
  have h3 : (mass k G (ShPat ([] : List (Fin n × Fin n)) []) : ℝ) ≤ decompCount (k + 2) G := by
    exact_mod_cast mass_le_decompCount k G _
  rw [← e] at h2
  have hΛ0 := hΛ.nonneg
  have hpS : (0 : ℝ) < shN1 n (k + 2) ^ S.length := pow_pos hn1 _
  have hpT : (0 : ℝ) < shN1 n (k + 2) ^ T.length := pow_pos hn1 _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hn1 _), pow_add, pow_add]
  calc (mass k G (ShPat S T) : ℝ) * (shN1 n (k + 2) ^ S.length * shN1 n (k + 2) ^ T.length)
      = (mass k G (ShPat S T) * shN1 n (k + 2) ^ T.length) * shN1 n (k + 2) ^ S.length := by ring
    _ ≤ (Λ' ^ T.length * mass k G (ShPat S [])) * shN1 n (k + 2) ^ S.length :=
        mul_le_mul_of_nonneg_right h1 hpS.le
    _ = Λ' ^ T.length * (mass k G (ShPat S []) * shN1 n (k + 2) ^ S.length) := by ring
    _ ≤ Λ' ^ T.length * (Λ' ^ S.length * mass k G (ShPat [] [])) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hΛ0 _)
    _ ≤ Λ' ^ T.length * (Λ' ^ S.length * decompCount (k + 2) G) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hΛ0 _))
          (pow_nonneg hΛ0 _)
    _ = _ := by ring

end Erdos725Proof
