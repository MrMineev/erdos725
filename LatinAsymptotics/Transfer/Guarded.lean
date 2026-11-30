import LatinAsymptotics.Transfer.Decision

/-!
# Guarded programs

A guarded program goes through a list `L` of vertices and queries `τ` if all vertices of
`Req τ` were queried before with answer `1`. Its state is the set `O` of the vertices with
answer `1`. In the tree model the probability that `τ` is queried is at most `s ^ |Req τ|`,
and similarly for pairs (`reach_run_le`, `reach1_run_le`, `hit_run_le`, with `pb_le_pow`).
-/

open Finset

namespace LatinAsymptotics

namespace DTree

variable {V : Type*} [DecidableEq V] (Req : V → Finset V)

/-- The guarded program. -/
def run : List V → Finset V → DTree V (Finset V)
  | [], O => leaf O
  | τ :: L, O => if Req τ ⊆ O then node τ (run L O) (run L (insert τ O)) else run L O

variable {Req}

theorem reach_run_eq_zero (s : ℝ) {τ : V} : ∀ (L : List V) (O : Finset V), τ ∉ L →
    reach s τ (run Req L O) = 0
  | [], _, _ => rfl
  | σ :: L, O, h => by
    have hσ : σ ≠ τ := fun e ↦ h (e ▸ List.mem_cons_self)
    have hL : τ ∉ L := fun e ↦ h (List.mem_cons_of_mem _ e)
    simp only [run]
    split_ifs
    · simp [reach, hσ, reach_run_eq_zero s L _ hL]
    · exact reach_run_eq_zero s L O hL

theorem reach1_run_eq_zero (s : ℝ) {τ : V} : ∀ (L : List V) (O : Finset V), τ ∉ L →
    reach1 s τ (run Req L O) = 0
  | [], _, _ => rfl
  | σ :: L, O, h => by
    have hσ : σ ≠ τ := fun e ↦ h (e ▸ List.mem_cons_self)
    have hL : τ ∉ L := fun e ↦ h (List.mem_cons_of_mem _ e)
    simp only [run]
    split_ifs
    · simp [reach1, hσ, reach1_run_eq_zero s L _ hL]
    · exact reach1_run_eq_zero s L O hL

theorem hit_run_eq_zero (s : ℝ) {τ' : V} (τ : V) : ∀ (L : List V) (O : Finset V), τ' ∉ L →
    hit s τ' τ (run Req L O) = 0
  | [], _, _ => rfl
  | σ :: L, O, h => by
    have hσ : σ ≠ τ' := fun e ↦ h (e ▸ List.mem_cons_self)
    have hL : τ' ∉ L := fun e ↦ h (List.mem_cons_of_mem _ e)
    simp only [run]
    split_ifs
    · simp [hit, hσ, hit_run_eq_zero s τ L _ hL]
    · exact hit_run_eq_zero s τ L O hL

/-- The bound for the probability that all of `Z` gets answer `1`: the vertices of `Z` not yet
in `O` must still be in the list. -/
noncomputable def pb (s : ℝ) (Z : Finset V) (L : List V) (O : Finset V) : ℝ :=
  if Z \ O ⊆ L.toFinset then s ^ (Z \ O).card else 0

theorem pb_nonneg {s : ℝ} (hs0 : 0 ≤ s) (Z : Finset V) (L : List V) (O : Finset V) :
    0 ≤ pb s Z L O := by
  unfold pb; split_ifs
  · positivity
  · exact le_rfl

theorem pb_le_pow {s : ℝ} (hs0 : 0 ≤ s) (Z : Finset V) (L : List V) (O : Finset V) :
    pb s Z L O ≤ s ^ (Z \ O).card := by
  unfold pb; split_ifs
  · exact le_rfl
  · positivity

theorem pb_le_cons {s : ℝ} (hs0 : 0 ≤ s) (Z : Finset V) (L : List V) (O : Finset V) (σ : V) :
    pb s Z L O ≤ pb s Z (σ :: L) O := by
  unfold pb
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans (by rw [List.toFinset_cons]; exact subset_insert _ _)) h2
  · positivity
  · exact le_rfl

theorem mix_pb_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (Z O : Finset V) {L : List V} {σ : V}
    (hσ : σ ∉ O) (hσL : σ ∉ L) {r0 r1 : ℝ} (h0 : r0 ≤ pb s Z L O)
    (h1 : r1 ≤ pb s Z L (insert σ O)) :
    (1 - s) * r0 + s * r1 ≤ pb s Z (σ :: L) O := by
  have hs1' := sub_nonneg.2 hs1
  by_cases hz : σ ∈ Z
  · have e : Z \ insert σ O = (Z \ O).erase σ := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
    have hm : σ ∈ Z \ O := mem_sdiff.2 ⟨hz, hσ⟩
    have hr0 : r0 ≤ 0 := by
      refine h0.trans (le_of_eq ?_)
      unfold pb
      rw [if_neg]
      exact fun h ↦ hσL (List.mem_toFinset.1 (h hm))
    have a0 : (1 - s) * r0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs1' hr0
    by_cases hsub : Z \ O ⊆ (σ :: L).toFinset
    · have hr1 : r1 ≤ s ^ ((Z \ O).card - 1) := by
        refine h1.trans ((pb_le_pow hs0 _ _ _).trans (le_of_eq ?_))
        rw [e, card_erase_of_mem hm]
      have hc : (Z \ O).card = (Z \ O).card - 1 + 1 := by
        have := card_pos.2 ⟨σ, hm⟩; omega
      have a1 := mul_le_mul_of_nonneg_left hr1 hs0
      have : pb s Z (σ :: L) O = s * s ^ ((Z \ O).card - 1) := by
        unfold pb; rw [if_pos hsub]
        conv_lhs => rw [hc, pow_succ]
        rw [mul_comm]
      linarith
    · have hr1 : r1 ≤ 0 := by
        refine h1.trans (le_of_eq ?_)
        unfold pb
        rw [if_neg]
        intro h
        apply hsub
        intro x hx
        rw [List.toFinset_cons, mem_insert]
        by_cases ex : x = σ
        · exact Or.inl ex
        · exact Or.inr (h (by rw [e]; exact mem_erase.2 ⟨ex, hx⟩))
      have a1 : s * r1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 hr1
      have := pb_nonneg hs0 Z (σ :: L) O
      linarith
  · have k : Z \ insert σ O = Z \ O := by
      ext x; simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h ↦ h2 (Or.inr h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h ↦ h.elim (fun e ↦ hz (e ▸ h1)) h2⟩
    have h1' : r1 ≤ pb s Z L O := by
      refine h1.trans (le_of_eq ?_); unfold pb; rw [k]
    have hc := pb_le_cons hs0 Z L O σ
    have a0 := mul_le_mul_of_nonneg_left (h0.trans hc) hs1'
    have a1 := mul_le_mul_of_nonneg_left (h1'.trans hc) hs0
    linarith

theorem reach_run_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : V) : ∀ (L : List V) (O : Finset V),
    L.Nodup → (∀ σ ∈ L, σ ∉ O) → reach s τ (run Req L O) ≤ pb s (Req τ) L O
  | [], _, _, _ => by simp only [run, reach]; exact pb_nonneg hs0 _ _ _
  | σ :: L, O, hnd, hO => by
    obtain ⟨hσL, hnd'⟩ := List.nodup_cons.1 hnd
    have hσO : σ ∉ O := hO σ List.mem_cons_self
    have hO0 : ∀ ρ ∈ L, ρ ∉ O := fun ρ h ↦ hO ρ (List.mem_cons_of_mem _ h)
    have hO1 : ∀ ρ ∈ L, ρ ∉ insert σ O := fun ρ h h' ↦ by
      rcases mem_insert.1 h' with e | e
      · exact hσL (e ▸ h)
      · exact hO0 ρ h e
    simp only [run]
    split_ifs with hc
    · simp only [reach]
      by_cases e : σ = τ
      · subst e
        rw [if_pos rfl, reach_run_eq_zero s L _ hσL, reach_run_eq_zero s L _ hσL]
        unfold pb
        rw [sdiff_eq_empty_iff_subset.2 hc]
        simp
      · rw [if_neg e, zero_add]
        exact mix_pb_le hs0 hs1 _ _ hσO hσL (reach_run_le hs0 hs1 τ L O hnd' hO0)
          (reach_run_le hs0 hs1 τ L _ hnd' hO1)
    · exact (reach_run_le hs0 hs1 τ L O hnd' hO0).trans (pb_le_cons hs0 _ _ _ _)

theorem reach1_run_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ : V) :
    ∀ (L : List V) (O : Finset V), L.Nodup → (∀ σ ∈ L, σ ∉ O) →
      reach1 s τ (run Req L O) ≤ pb s (insert τ (Req τ)) L O
  | [], _, _, _ => by simp only [run, reach1]; exact pb_nonneg hs0 _ _ _
  | σ :: L, O, hnd, hO => by
    obtain ⟨hσL, hnd'⟩ := List.nodup_cons.1 hnd
    have hσO : σ ∉ O := hO σ List.mem_cons_self
    have hO0 : ∀ ρ ∈ L, ρ ∉ O := fun ρ h ↦ hO ρ (List.mem_cons_of_mem _ h)
    have hO1 : ∀ ρ ∈ L, ρ ∉ insert σ O := fun ρ h h' ↦ by
      rcases mem_insert.1 h' with e | e
      · exact hσL (e ▸ h)
      · exact hO0 ρ h e
    simp only [run]
    split_ifs with hc
    · simp only [reach1]
      by_cases e : σ = τ
      · subst e
        have hset : insert σ (Req σ) \ O = {σ} := by
          ext x; simp only [mem_sdiff, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact h1
            · exact absurd (hc h1) h2
          · rintro rfl; exact ⟨Or.inl rfl, hσO⟩
        rw [if_pos rfl, reach1_run_eq_zero s L _ hσL, reach1_run_eq_zero s L _ hσL]
        unfold pb
        rw [hset]
        simp
      · rw [if_neg e, zero_add]
        exact mix_pb_le hs0 hs1 _ _ hσO hσL (reach1_run_le hs0 hs1 τ L O hnd' hO0)
          (reach1_run_le hs0 hs1 τ L _ hnd' hO1)
    · exact (reach1_run_le hs0 hs1 τ L O hnd' hO0).trans (pb_le_cons hs0 _ _ _ _)

theorem hit_run_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (τ' τ : V) :
    ∀ (L : List V) (O : Finset V), L.Nodup → (∀ σ ∈ L, σ ∉ O) →
      hit s τ' τ (run Req L O) ≤ pb s (Req τ ∪ Req τ' ∪ {τ'}) L O
        + pb s (Req τ ∪ Req τ' ∪ {τ}) L O
  | [], _, _, _ => by
    simp only [run, hit]
    exact add_nonneg (pb_nonneg hs0 _ _ _) (pb_nonneg hs0 _ _ _)
  | σ :: L, O, hnd, hO => by
    obtain ⟨hσL, hnd'⟩ := List.nodup_cons.1 hnd
    have hσO : σ ∉ O := hO σ List.mem_cons_self
    have hO0 : ∀ ρ ∈ L, ρ ∉ O := fun ρ h ↦ hO ρ (List.mem_cons_of_mem _ h)
    have hO1 : ∀ ρ ∈ L, ρ ∉ insert σ O := fun ρ h h' ↦ by
      rcases mem_insert.1 h' with e | e
      · exact hσL (e ▸ h)
      · exact hO0 ρ h e
    simp only [run]
    split_ifs with hc
    · simp only [hit]
      by_cases e : σ = τ'
      · subst e
        rw [if_pos rfl, hit_run_eq_zero s τ L _ hσL, hit_run_eq_zero s τ L _ hσL]
        have h1 := reach1_run_le (Req := Req) hs0 hs1 τ L O hnd' hO0
        have h2 := reach_run_le (Req := Req) hs0 hs1 τ L (insert σ O) hnd' hO1
        have e1 : insert τ (Req τ) \ O = (Req τ ∪ Req σ ∪ {τ}) \ O := by
          ext x; simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact ⟨Or.inr h, h'⟩
            · exact ⟨Or.inl (Or.inl h), h'⟩
          · rintro ⟨(h | h) | h, h'⟩
            · exact ⟨Or.inr h, h'⟩
            · exact absurd (hc h) h'
            · exact ⟨Or.inl h, h'⟩
        have e2 : (Req τ ∪ Req σ ∪ {σ}) \ O = insert σ (Req τ \ insert σ O) := by
          ext x; simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
          constructor
          · rintro ⟨(h | h) | h, h'⟩
            · by_cases ex : x = σ
              · exact Or.inl ex
              · exact Or.inr ⟨h, fun h'' ↦ h''.elim ex h'⟩
            · exact absurd (hc h) h'
            · exact Or.inl h
          · rintro (h | ⟨h, h'⟩)
            · exact ⟨Or.inr h, h ▸ hσO⟩
            · exact ⟨Or.inl (Or.inl h), fun h'' ↦ h' (Or.inr h'')⟩
        have hn : σ ∉ Req τ \ insert σ O := fun h ↦ (mem_sdiff.1 h).2 (mem_insert_self _ _)
        have k1 : pb s (insert τ (Req τ)) L O ≤ pb s (Req τ ∪ Req σ ∪ {τ}) (σ :: L) O := by
          refine le_trans (le_of_eq ?_) (pb_le_cons hs0 _ _ _ _)
          unfold pb; rw [e1]
        have k2 : s * pb s (Req τ) L (insert σ O) ≤ pb s (Req τ ∪ Req σ ∪ {σ}) (σ :: L) O := by
          unfold pb
          rw [e2, card_insert_of_notMem hn, List.toFinset_cons]
          by_cases hsub : Req τ \ insert σ O ⊆ L.toFinset
          · rw [if_pos hsub, if_pos (insert_subset_insert _ hsub), pow_succ, mul_comm]
          · rw [if_neg hsub, mul_zero]
            split_ifs
            · positivity
            · exact le_rfl
        have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hs1)
        have a2 := mul_le_mul_of_nonneg_left h2 hs0
        have a3 : (1 - s) * pb s (insert τ (Req τ)) L O ≤ pb s (insert τ (Req τ)) L O := by
          have := pb_nonneg hs0 (insert τ (Req τ)) L O
          nlinarith
        linarith
      · rw [if_neg e, zero_add]
        have i0 := hit_run_le hs0 hs1 τ' τ L O hnd' hO0
        have i1 := hit_run_le hs0 hs1 τ' τ L _ hnd' hO1
        have b0 := mix_pb_le hs0 hs1 (Req τ ∪ Req τ' ∪ {τ'}) O hσO hσL
          (le_refl (pb s (Req τ ∪ Req τ' ∪ {τ'}) L O)) le_rfl
        have b1 := mix_pb_le hs0 hs1 (Req τ ∪ Req τ' ∪ {τ}) O hσO hσL
          (le_refl (pb s (Req τ ∪ Req τ' ∪ {τ}) L O)) le_rfl
        have a0 := mul_le_mul_of_nonneg_left i0 (sub_nonneg.2 hs1)
        have a1 := mul_le_mul_of_nonneg_left i1 hs0
        linarith
    · exact (hit_run_le hs0 hs1 τ' τ L O hnd' hO0).trans
        (add_le_add (pb_le_cons hs0 _ _ _ _) (pb_le_cons hs0 _ _ _ _))

/-- The final state of the guarded program on the answers `η`. -/
def runSet (Req : V → Finset V) (η : V → Bool) : List V → Finset V → Finset V
  | [], O => O
  | τ :: L, O => if Req τ ⊆ O ∧ η τ = true then runSet Req η L (insert τ O) else runSet Req η L O

theorem eval_run (η : V → Bool) : ∀ (L : List V) (O : Finset V),
    eval η (run Req L O) = runSet Req η L O
  | [], _ => rfl
  | τ :: L, O => by
    simp only [run, runSet]
    by_cases hc : Req τ ⊆ O
    · rw [if_pos hc]
      simp only [eval]
      by_cases hη : η τ = true
      · rw [if_pos hη, if_pos ⟨hc, hη⟩]; exact eval_run η L _
      · rw [if_neg hη, if_neg fun h ↦ hη h.2]; exact eval_run η L _
    · rw [if_neg hc, if_neg fun h ↦ hc h.1]; exact eval_run η L _

theorem subset_runSet (η : V → Bool) : ∀ (L : List V) (O : Finset V), O ⊆ runSet Req η L O
  | [], _ => Subset.rfl
  | τ :: L, O => by
    simp only [runSet]
    split_ifs
    · exact (subset_insert _ _).trans (subset_runSet η L _)
    · exact subset_runSet η L _

theorem runSet_subset (η : V → Bool) : ∀ (L : List V) (O : Finset V),
    runSet Req η L O ⊆ O ∪ L.toFinset
  | [], _ => by simp [runSet]
  | τ :: L, O => by
    simp only [runSet]
    split_ifs
    · refine (runSet_subset η L _).trans ?_
      intro x; simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    · refine (runSet_subset η L _).trans ?_
      intro x; simp only [mem_union, List.mem_toFinset, List.mem_cons]; tauto

/-- The final state: `τ` gets in if it is in the list, its answer is `1` and its requirements
are in the final state, provided that the requirements of a vertex precede it in the list. -/
theorem mem_runSet (η : V → Bool) : ∀ (L : List V) (O : Finset V),
    L.Pairwise (fun a b ↦ b ∉ Req a) → (∀ a ∈ L, a ∉ Req a) → ∀ x,
      (x ∈ runSet Req η L O ↔ x ∈ O ∨ (x ∈ L ∧ η x = true ∧ Req x ⊆ runSet Req η L O))
  | [], O, _, _, x => by simp [runSet]
  | τ :: L, O, hp, hs, x => by
    obtain ⟨hτ, hp'⟩ := List.pairwise_cons.1 hp
    have hs' : ∀ a ∈ L, a ∉ Req a := fun a h ↦ hs a (List.mem_cons_of_mem _ h)
    have hττ : τ ∉ Req τ := hs τ List.mem_cons_self
    have key : ∀ O' : Finset V, O' = O ∨ O' = insert τ O →
        (Req τ ⊆ runSet Req η L O' ↔ Req τ ⊆ O) := by
      intro O' hO'
      constructor
      · intro h y hy
        have := runSet_subset η L O' (h hy)
        rcases mem_union.1 this with h1 | h1
        · rcases hO' with rfl | rfl
          · exact h1
          · rcases mem_insert.1 h1 with rfl | h2
            · exact absurd hy hττ
            · exact h2
        · exact absurd hy (hτ y (List.mem_toFinset.1 h1))
      · intro h
        refine h.trans (Subset.trans ?_ (subset_runSet η L O'))
        rcases hO' with rfl | rfl
        · exact Subset.rfl
        · exact subset_insert _ _
    simp only [runSet]
    by_cases hc : Req τ ⊆ O ∧ η τ = true
    · rw [if_pos hc, mem_runSet η L _ hp' hs' x]
      simp only [mem_insert, List.mem_cons]
      constructor
      · rintro ((rfl | h) | ⟨h1, h2, h3⟩)
        · exact Or.inr ⟨Or.inl rfl, hc.2, (key _ (Or.inr rfl)).2 hc.1⟩
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2, h3⟩
      · rintro (h | ⟨rfl | h1, h2, h3⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨h1, h2, h3⟩
    · rw [if_neg hc, mem_runSet η L _ hp' hs' x]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2, h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2, h3⟩
      · rintro (h | ⟨rfl | h1, h2, h3⟩)
        · exact Or.inl h
        · exact absurd ⟨(key _ (Or.inl rfl)).1 h3, h2⟩ hc
        · exact Or.inr ⟨h1, h2, h3⟩

end DTree

end LatinAsymptotics
