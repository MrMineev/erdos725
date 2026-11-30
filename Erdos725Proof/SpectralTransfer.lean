import Erdos725Proof.SpectralGap
import Erdos725Proof.FixedSupportFew
import Erdos725Proof.Setting

/-!
# Section 8, Lemma `lem:T`: the transfer identity

`Spectral.transfer_count`: for sets `C` of columns and `S` of symbols which are free for `K`, and
a property `P` of rectangles invariant under the pairs of permutations fixing `C` and `S`
pointwise, `h · #{R ∈ Ω_K : P R} = ∑_{R Latin, P R} #{K-matchings of B_R avoiding C ∪ S}`, where
`h` is the number of `K`-matchings of the complete bipartite graph avoiding `C ∪ S` and
`B_R = (supp R)ᶜ` is the leftover graph.
-/

open Finset LatinAsymptotics.Switching

namespace Erdos725Proof.Spectral

open Erdos725Proof.FixedSupport

variable {m n : ℕ}

/-- The leftover graph `B_R` of a rectangle. -/
noncomputable def leftover (R : PRect m n) : Graph n := (supp R)ᶜ

theorem mem_leftover {R : PRect m n} {p : Fin n × Fin n} :
    p ∈ leftover R ↔ ¬ Occ p.1 p.2 R := by
  simp [leftover, mem_supp, Occ]

/-- The relabelling of cells by a pair of permutations. -/
def relabel (π π' : Equiv.Perm (Fin n)) : Fin n × Fin n ≃ Fin n × Fin n := Equiv.prodCongr π π'

theorem leftover_act (π π' : Equiv.Perm (Fin n)) (R : PRect m n) :
    leftover (act π π' R) = (leftover R).map (relabel π π').toEmbedding := by
  ext ⟨c, s⟩
  rw [mem_leftover, mem_map_equiv, mem_leftover, occ_act]
  exact Iff.rfl

/-- The first `K` diagonal cells. -/
def diagCells (n K : ℕ) : Graph n := (univ.filter fun i : Fin n ↦ i.val < K).image fun i ↦ (i, i)

theorem avoids_iff {K : ℕ} {R : PRect m n} : Avoids K R ↔ diagCells n K ⊆ leftover R := by
  constructor
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    rw [mem_leftover]
    rintro ⟨r, hr⟩
    exact h r i (mem_filter.1 hi).2 hr
  · intro h r i hi hr
    have := h (mem_image_of_mem (fun i : Fin n ↦ (i, i)) (mem_filter.2 ⟨mem_univ _, hi⟩))
    rw [mem_leftover] at this
    exact this ⟨r, hr⟩

/-- The matching avoids the columns of `C` and the symbols of `S`. -/
def AvoidsCS (C S : Finset (Fin n)) (H : Graph n) : Prop :=
  (∀ c ∈ C, ¬ CoversCol H c) ∧ ∀ s ∈ S, ¬ CoversSym H s

theorem exists_perm_aux {α : Type*} [Finite α] {K : ℕ} (ι : α → Fin n)
    (hι : Function.Injective ι) (hιK : ∀ a, (ι a).val < K) (f : α → Fin n)
    (hf : Function.Injective f) (T : Finset (Fin n)) (hfT : ∀ a, f a ∉ T)
    (hT : ∀ t ∈ T, K ≤ t.val) :
    ∃ π : Equiv.Perm (Fin n), (∀ t ∈ T, π t = t) ∧ ∀ a, π (f a) = ι a := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (α := α ⊕ T)
    (Sum.elim f fun t ↦ t.1) (Sum.elim ι fun t ↦ t.1)
    (hf.sumElim Subtype.val_injective fun a t h ↦ hfT a (h ▸ t.2))
    (hι.sumElim Subtype.val_injective fun a t h ↦ by
      have := hT _ t.2; have := hιK a; rw [h] at this; omega)
  exact ⟨σ, fun t ht ↦ hσ (Sum.inr ⟨t, ht⟩), fun a ↦ hσ (Sum.inl a)⟩

theorem exists_relabel {K : ℕ} {H : Graph n} (hH : IsMatching H) (hK : H.card = K)
    (C S : Finset (Fin n)) (hC : ∀ c ∈ C, K ≤ c.val) (hS : ∀ s ∈ S, K ≤ s.val)
    (hav : AvoidsCS C S H) :
    ∃ π π' : Equiv.Perm (Fin n), (∀ c ∈ C, π c = c) ∧ (∀ s ∈ S, π' s = s) ∧
      H.map (relabel π π').toEmbedding = diagCells n K := by
  classical
  have hKn : K ≤ n := by
    rw [← hK, ← card_image_of_injOn hH.1]
    exact (card_le_univ _).trans (by simp)
  let e : H ≃ Fin K := H.equivFinOfCardEq hK
  let ι : H → Fin n := fun h ↦ ⟨(e h).val, lt_of_lt_of_le (e h).2 hKn⟩
  have hι : Function.Injective ι := fun a b h ↦ e.injective (Fin.ext (by simpa [ι] using h))
  have hιK : ∀ a, (ι a).val < K := fun a ↦ (e a).2
  obtain ⟨π, hπC, hπ⟩ := exists_perm_aux ι hι hιK (fun h : H ↦ h.1.1)
    (fun a b h ↦ Subtype.ext (hH.1 a.2 b.2 h)) C (fun a ha ↦ hav.1 _ ha ⟨a.1, a.2, rfl⟩) hC
  obtain ⟨π', hπS, hπ'⟩ := exists_perm_aux ι hι hιK (fun h : H ↦ h.1.2)
    (fun a b h ↦ Subtype.ext (hH.2 a.2 b.2 h)) S (fun a ha ↦ hav.2 _ ha ⟨a.1, a.2, rfl⟩) hS
  refine ⟨π, π', hπC, hπS, ?_⟩
  ext p
  rw [mem_map_equiv]
  constructor
  · intro hp
    have h1 : p.1 = ι ⟨_, hp⟩ := by
      rw [← hπ ⟨_, hp⟩]; exact (π.apply_symm_apply p.1).symm
    have h2 : p.2 = ι ⟨_, hp⟩ := by
      rw [← hπ' ⟨_, hp⟩]; exact (π'.apply_symm_apply p.2).symm
    exact mem_image.2 ⟨ι ⟨_, hp⟩, mem_filter.2 ⟨mem_univ _, hιK _⟩, Prod.ext h1.symm h2.symm⟩
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
    set h := e.symm ⟨i.val, (mem_filter.1 hi).2⟩ with hh
    have hi' : ι h = i := Fin.ext (by simp [ι, hh])
    have h1 := hπ h
    have h2 := hπ' h
    rw [hi'] at h1 h2
    have : (relabel π π').symm (i, i) = h.1 := by
      rw [Equiv.symm_apply_eq]
      exact Prod.ext h1.symm h2.symm
    rw [this]
    exact h.2

open scoped Classical in
/-- **Lemma `lem:T` (transfer)**, as a counting identity. -/
theorem transfer_count {K : ℕ} (C S : Finset (Fin n)) (hC : ∀ c ∈ C, K ≤ c.val)
    (hS : ∀ s ∈ S, K ≤ s.val) (P : PRect m n → Prop)
    (hP : ∀ π π' : Equiv.Perm (Fin n), (∀ c ∈ C, π c = c) → (∀ s ∈ S, π' s = s) →
      ∀ R, IsLatin R → (P (act π π' R) ↔ P R)) :
    ((kMatchings (univ : Graph n) K).filter (AvoidsCS C S)).card * cnt K P
      = ∑ R ∈ univ.filter fun R : PRect m n ↦ IsLatin R ∧ P R,
          ((kMatchings (leftover R) K).filter (AvoidsCS C S)).card := by
  set Mall := (kMatchings (univ : Graph n) K).filter (AvoidsCS C S) with hMall
  set LP := univ.filter fun R : PRect m n ↦ IsLatin R ∧ P R with hLP
  have hH : ∀ H ∈ Mall, cnt K P = (LP.filter fun R ↦ H ⊆ leftover R).card := by
    intro H hHm
    rw [hMall, mem_filter, mem_kMatchings] at hHm
    obtain ⟨π, π', hπC, hπS, hmap⟩ := exists_relabel hHm.1.2.2 hHm.1.2.1 C S hC hS hHm.2
    have hav : ∀ R : PRect m n, H ⊆ leftover R ↔ Avoids K (act π π' R) := by
      intro R
      rw [avoids_iff, leftover_act, ← hmap, map_subset_map]
    have hinv : ∀ R : PRect m n, act π π' (act π⁻¹ π'⁻¹ R) = R := by
      intro R; rw [act_act, mul_inv_cancel, mul_inv_cancel, act_one]
    have hinv' : ∀ R : PRect m n, act π⁻¹ π'⁻¹ (act π π' R) = R := by
      intro R; rw [act_act, inv_mul_cancel, inv_mul_cancel, act_one]
    rw [cnt_eq]
    symm
    refine card_nbij' (act π π') (act π⁻¹ π'⁻¹) ?_ ?_ (fun R _ ↦ hinv' R) (fun R _ ↦ hinv R)
    · intro R hR
      obtain ⟨hR1, hR2⟩ := mem_filter.1 (mem_coe.1 hR)
      rw [hLP, mem_filter] at hR1
      exact mem_coe.2 (mem_filter.2 ⟨mem_Om.2 ⟨isLatin_act π π' hR1.2.1, (hav R).1 hR2⟩,
        (hP π π' hπC hπS R hR1.2.1).2 hR1.2.2⟩)
    · intro R hR
      obtain ⟨hR1, hR2⟩ := mem_filter.1 (mem_coe.1 hR)
      rw [mem_Om] at hR1
      have hl := isLatin_act π⁻¹ π'⁻¹ hR1.1
      have hp := (hP π π' hπC hπS _ hl).1
      rw [hinv] at hp
      refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
      · rw [hLP, mem_filter]; exact ⟨mem_univ _, hl, hp hR2⟩
      · rw [hav, hinv]; exact hR1.2
  calc Mall.card * cnt K P = ∑ H ∈ Mall, cnt K P := by rw [sum_const, smul_eq_mul]
    _ = ∑ H ∈ Mall, (LP.filter fun R ↦ H ⊆ leftover R).card := sum_congr rfl hH
    _ = ∑ R ∈ LP, (Mall.filter fun H ↦ H ⊆ leftover R).card := by
        simp_rw [card_filter]
        exact sum_comm
    _ = _ := by
        refine sum_congr rfl fun R _ ↦ ?_
        congr 1
        ext H
        simp only [hMall, mem_filter, mem_kMatchings]
        constructor
        · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
        · rintro ⟨⟨h4, h2⟩, h3⟩; exact ⟨⟨⟨subset_univ _, h2⟩, h3⟩, h4⟩

end Erdos725Proof.Spectral
