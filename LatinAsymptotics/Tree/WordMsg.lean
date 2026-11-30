import LatinAsymptotics.Tree.WordLaw
import LatinAsymptotics.Transfer.Words

/-!
# The messages on the tree of words under independent answers

If the even reduced words of length at most `2 N` are open independently with probability `s`,
the messages `msgT` at height `j` have the laws `msgLaw s d j` (`msg_law`), `d` the number of
letters.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {I : Type*} [Fintype I] [DecidableEq I] (o : I)

/-- The message of a column word depends only on the answers at the words which end with one
more letter and the column word; the message of a symbol word only on the answers at the longer
words which end with it. -/
theorem msgT_dep : ∀ j : ℕ,
    (∀ (p : List I) (η η' : List I → Bool), (∀ b τ, (b :: p) <:+ τ → η τ = η' τ) →
      (msgT o η j).1 p = (msgT o η' j).1 p) ∧
    (∀ (q : List I) (η η' : List I → Bool), (∀ τ, q <:+ τ → τ ≠ q → η τ = η' τ) →
      (msgT o η j).2 q = (msgT o η' j).2 q)
  | 0 => ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
  | j + 1 => by
    obtain ⟨ihC, ihS⟩ := msgT_dep j
    refine ⟨fun p η η' h ↦ ?_, fun q η η' h ↦ ?_⟩
    · show (∑ b ∈ (excl p).filter (fun b ↦ b = o ∨ η (o :: b :: p) = true),
          (msgT o η j).2 (b :: p))⁻¹
        = (∑ b ∈ (excl p).filter (fun b ↦ b = o ∨ η' (o :: b :: p) = true),
          (msgT o η' j).2 (b :: p))⁻¹
      have e : (excl p).filter (fun b ↦ b = o ∨ η (o :: b :: p) = true)
          = (excl p).filter (fun b ↦ b = o ∨ η' (o :: b :: p) = true) :=
        filter_congr fun b _ ↦ by rw [h b _ (List.suffix_cons o (b :: p))]
      rw [e]
      congr 1
      refine sum_congr rfl fun b _ ↦ ihS (b :: p) η η' fun τ hτ _ ↦ h b τ hτ
    · show (∑ b ∈ (excl q).filter (fun b ↦ η (b :: q) = true), (msgT o η j).1 (b :: q))⁻¹
        = (∑ b ∈ (excl q).filter (fun b ↦ η' (b :: q) = true), (msgT o η' j).1 (b :: q))⁻¹
      have hne : ∀ b : I, b :: q ≠ q := fun b hb ↦ by
        have := congrArg List.length hb
        simp at this
      have e : (excl q).filter (fun b ↦ η (b :: q) = true)
          = (excl q).filter (fun b ↦ η' (b :: q) = true) :=
        filter_congr fun b _ ↦ by rw [h _ (List.suffix_cons b q) (hne b)]
      rw [e]
      congr 1
      refine sum_congr rfl fun b _ ↦ ihC (b :: q) η η' fun c τ hτ ↦ ?_
      have h1 : q <:+ τ := ((List.suffix_cons b q).trans (List.suffix_cons c _)).trans hτ
      refine h τ h1 fun hτq ↦ ?_
      have := hτ.length_le
      rw [hτq] at this
      simp at this

/-- The answers given by a set of words, inside the set of the queries. -/
noncomputable def etaQ (N : ℕ) (U : Finset (List I)) (τ : List I) : Bool :=
  decide (τ ∈ U ∧ τ ∈ Lset N)

/-- The queries which end with `w`. -/
noncomputable def subQ (N : ℕ) (w : List I) : Finset (List I) :=
  (Lset N).filter fun τ ↦ w <:+ τ

theorem subQ_subset (N : ℕ) (w : List I) : subQ N w ⊆ Lset N := filter_subset _ _

theorem subQ_disjoint (N : ℕ) {b b' : I} (h : b ≠ b') (p : List I) :
    Disjoint (subQ N (b :: p)) (subQ N (b' :: p)) := by
  rw [disjoint_left]
  intro τ h1 h2
  have s1 := (mem_filter.1 h1).2
  have s2 := (mem_filter.1 h2).2
  have := List.suffix_of_suffix_length_le s1 s2 (by simp)
  have := this.eq_of_length (by simp)
  exact h (List.cons.inj this).1

theorem etaQ_inter (N : ℕ) (U : Finset (List I)) {w τ : List I} (h : w <:+ τ) :
    etaQ N (U ∩ subQ N w) τ = etaQ N U τ := by
  unfold etaQ subQ
  simp only [mem_inter, mem_filter, h, and_true]
  by_cases h1 : τ ∈ Lset N <;> simp [h1]

theorem etaQ_insert (N : ℕ) (U : Finset (List I)) {x τ : List I} (h : τ ≠ x) :
    etaQ N (insert x U) τ = etaQ N U τ := by
  unfold etaQ
  simp [h]

theorem etaQ_of_subset (N : ℕ) {U : Finset (List I)} (h : U ⊆ Lset N) (τ : List I) :
    etaQ N U τ = decide (τ ∈ U) := by
  unfold etaQ
  by_cases h1 : τ ∈ U
  · simp [h1, h h1]
  · simp [h1]

variable {ι : Type*} [DecidableEq ι]

/-- A function of `U ∩ A` has the same expectation over `A` and over a larger set. -/
theorem Eb_sub {X : Type*} (s : ℝ) {A V : Finset ι} (hA : A ⊆ V) (g : Finset ι → X)
    (hdep : ∀ U, g U = g (U ∩ A)) (h : X → ℝ) :
    Eb s A (fun U ↦ h (g U)) = Eb s V (fun U ↦ h (g U)) := by
  rw [← Eb_restrict s hA fun U ↦ h (g U)]
  exact Eb_congr s V fun U _ ↦ by rw [← hdep U]

/-- The law of `B X` for the bit `B` of `x` and `X` given `B = 1`. -/
theorem Eb_thin {X : Type*} [Zero X] (s : ℝ) {V : Finset ι} {x : ι} (hx : x ∈ V)
    (g : Finset ι → X) (h : X → ℝ) (L : (X → ℝ) → ℝ)
    (hL : Eb s (V.erase x) (fun U ↦ h (g (insert x U))) = L h) :
    Eb s V (fun U ↦ h (if x ∈ U then g U else 0)) = s * L h + (1 - s) * h 0 := by
  rw [Eb_erase s hx, ← hL]
  congr 1
  · congr 1
    exact Eb_congr s _ fun U _ ↦ by rw [if_pos (mem_insert_self x U)]
  · congr 1
    rw [← Eb_const s (V.erase x) (h 0)]
    refine Eb_congr s _ fun U hU ↦ ?_
    rw [if_neg fun hxU ↦ (mem_erase.1 (hU hxU)).1 rfl]

/-- A function which does not depend on the bit of `x`. -/
theorem Eb_indep (s : ℝ) {V : Finset ι} {x : ι} (hx : x ∈ V) (F : Finset ι → ℝ)
    (h : ∀ U, F (insert x U) = F U) : Eb s (V.erase x) F = Eb s V F := by
  rw [Eb_erase s hx F, show (fun U ↦ F (insert x U)) = F from funext h]
  ring

variable {κ : Type*}

/-- `Eb_sum_inv` for a sum over a finset. -/
theorem Eb_sum_inv' (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → ℝ≥0∞) (L : Law)
    (B : Finset κ) (V : Finset ι) (hd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (A b) (A b'))
    (hsub : ∀ b ∈ B, A b ⊆ V) (hdep : ∀ b ∈ B, ∀ U, g b U = g b (U ∩ A b))
    (hL : ∀ b ∈ B, ∀ h : ℝ≥0∞ → ℝ, Eb s (A b) (fun U ↦ h (g b U)) = L h) (f : ℝ≥0∞ → ℝ) :
    Eb s V (fun U ↦ f (∑ b ∈ B, g b U)⁻¹) = L.sumN B.card fun y ↦ f y⁻¹ := by
  have h := Eb_sum_inv s A g L B.toList V
    (B.nodup_toList.pairwise_of_forall_ne fun b hb b' hb' ↦
      hd b (mem_toList.1 hb) b' (mem_toList.1 hb'))
    (fun b hb ↦ hsub b (mem_toList.1 hb)) (fun b hb ↦ hdep b (mem_toList.1 hb))
    (fun b hb ↦ hL b (mem_toList.1 hb)) f
  rw [Finset.length_toList] at h
  refine Eq.trans (Eb_congr s V fun U _ ↦ ?_) h
  exact congrArg (fun y ↦ f y⁻¹) (Finset.sum_map_toList B fun b ↦ g b U).symm

/-- `Eb_add_sum_inv` for a sum over a finset. -/
theorem Eb_add_sum_inv' (s : ℝ) (A₀ : Finset ι) (g₀ : Finset ι → ℝ≥0∞) (A : κ → Finset ι)
    (g : κ → Finset ι → ℝ≥0∞) (L₀ L : Law) (B : Finset κ) (V : Finset ι)
    (hd₀ : ∀ b ∈ B, Disjoint A₀ (A b))
    (hd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (A b) (A b'))
    (hsub₀ : A₀ ⊆ V) (hsub : ∀ b ∈ B, A b ⊆ V)
    (hdep₀ : ∀ U, g₀ U = g₀ (U ∩ A₀)) (hdep : ∀ b ∈ B, ∀ U, g b U = g b (U ∩ A b))
    (hL₀ : ∀ h : ℝ≥0∞ → ℝ, Eb s A₀ (fun U ↦ h (g₀ U)) = L₀ h)
    (hL : ∀ b ∈ B, ∀ h : ℝ≥0∞ → ℝ, Eb s (A b) (fun U ↦ h (g b U)) = L h) (f : ℝ≥0∞ → ℝ) :
    Eb s V (fun U ↦ f (g₀ U + ∑ b ∈ B, g b U)⁻¹)
      = L₀ fun x ↦ L.sumN B.card fun y ↦ f (x + y)⁻¹ := by
  have hm : ∀ c ∈ B.toList.map some, ∃ b ∈ B, c = some b := fun c hc ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact ⟨b, mem_toList.1 hb, rfl⟩
  have h := Eb_add_sum_inv s (fun c : Option κ ↦ c.elim A₀ A) (fun c : Option κ ↦ c.elim g₀ g)
    L₀ L none (B.toList.map some) V
    (List.pairwise_cons.2 ⟨fun c hc ↦ by
        obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hd₀ b hb,
      (List.pairwise_map).2 (B.nodup_toList.pairwise_of_forall_ne fun b hb b' hb' ↦
        hd b (mem_toList.1 hb) b' (mem_toList.1 hb'))⟩)
    (fun c hc ↦ by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hsub₀
      · obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hsub b hb)
    (fun c hc ↦ by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hdep₀
      · obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hdep b hb)
    hL₀
    (fun c hc ↦ by
      obtain ⟨b, hb, rfl⟩ := hm c hc
      exact hL b hb) f
  simp only [List.map_map, List.length_map, Finset.length_toList, Option.elim_none] at h
  rw [← h]
  refine Eb_congr s V fun U _ ↦ ?_
  exact congrArg (fun y ↦ f (g₀ U + y)⁻¹) (Finset.sum_map_toList B fun b ↦ g b U).symm

/-- A message which is present only if the word `x` is open. -/
noncomputable def th (N : ℕ) (x : List I) (G : Finset (List I) → ℝ≥0∞) (U : Finset (List I)) :
    ℝ≥0∞ :=
  if etaQ N U x = true then G U else 0

theorem th_inter (N : ℕ) {x w : List I} (hw : w <:+ x) {G : Finset (List I) → ℝ≥0∞}
    (hG : ∀ U, G (U ∩ subQ N w) = G U) (U : Finset (List I)) :
    th N x G U = th N x G (U ∩ subQ N w) := by
  unfold th
  rw [etaQ_inter N U hw, hG]

theorem th_law (N : ℕ) (s : ℝ) {x w : List I} (hx : x ∈ Lset N) (hw : w <:+ x)
    {G : Finset (List I) → ℝ≥0∞} (hG : ∀ U, G (U ∩ subQ N w) = G U) (h : ℝ≥0∞ → ℝ) (L : Law)
    (hL : Eb s (Lset N) (fun U ↦ h (G (insert x U))) = L h) :
    Eb s (subQ N w) (fun U ↦ h (th N x G U)) = L.thin s h := by
  rw [Eb_sub s (subQ_subset N w) (th N x G) (th_inter N hw hG) h]
  have e : ∀ U ⊆ Lset N, h (th N x G U) = h (if x ∈ U then G U else 0) := fun U _ ↦ by
    unfold th etaQ
    simp [hx]
  rw [Eb_congr s _ e]
  refine Eb_thin s hx G h L ?_
  rw [Eb_indep s hx (fun U ↦ h (G (insert x U))) fun U ↦ by rw [insert_idem]]
  exact hL

theorem mC_inter (N j : ℕ) (b : I) (q : List I) (U : Finset (List I)) :
    (msgT o (etaQ N (U ∩ subQ N (b :: q))) j).1 (b :: q) = (msgT o (etaQ N U) j).1 (b :: q) :=
  (msgT_dep o j).1 _ _ _ fun c _ h ↦ etaQ_inter N U ((List.suffix_cons c _).trans h)

theorem mS_inter (N j : ℕ) (q : List I) (U : Finset (List I)) :
    (msgT o (etaQ N (U ∩ subQ N q)) j).2 q = (msgT o (etaQ N U) j).2 q :=
  (msgT_dep o j).2 _ _ _ fun _ h _ ↦ etaQ_inter N U h

theorem mC_insert (N j : ℕ) {x p : List I} (hx : x.length ≤ p.length) (U : Finset (List I)) :
    (msgT o (etaQ N (insert x U)) j).1 p = (msgT o (etaQ N U) j).1 p :=
  (msgT_dep o j).1 _ _ _ fun c τ h ↦ etaQ_insert N U fun e ↦ by
    have := h.length_le
    rw [e] at this
    simp at this
    omega

theorem mS_insert (N j : ℕ) {x q : List I} (hx : x.length ≤ q.length) (U : Finset (List I)) :
    (msgT o (etaQ N (insert x U)) j).2 q = (msgT o (etaQ N U) j).2 q :=
  (msgT_dep o j).2 _ _ _ fun τ h hne ↦ etaQ_insert N U fun e ↦ by
    have h1 := h.length_le
    rw [e] at h1
    exact hne (e ▸ (h.eq_of_length (by rw [e] at h ⊢; omega)).symm)

/-- **The laws of the messages**: if the queries are open independently with probability `s`,
the messages at height `j` of a partner column, a chooser column, a partner symbol and an
available nonpartner symbol have the laws `msgLaw s d j`. -/
theorem msg_law (N : ℕ) (s : ℝ) : ∀ j : ℕ,
    (∀ (a : I) (p : List I), Red (a :: p) →
      (∃ i, (a :: p).length = 2 * i ∧ 2 * i + j + 1 ≤ 2 * N) → ∀ f : ℝ≥0∞ → ℝ,
      Eb s (Lset N) (fun U ↦ f ((msgT o (etaQ N U) j).1 (a :: p)))
        = if a = o then (msgLaw s (Fintype.card I) j).cp f
          else (msgLaw s (Fintype.card I) j).cc f) ∧
    (∀ p : List I, Red (o :: p) → (∃ i, p.length = 2 * i ∧ 2 * i + j + 2 ≤ 2 * N) →
      ∀ f : ℝ≥0∞ → ℝ, Eb s (Lset N) (fun U ↦ f ((msgT o (etaQ N U) j).2 (o :: p)))
        = (msgLaw s (Fintype.card I) j).sp f) ∧
    (∀ (a : I) (p : List I), a ≠ o → Red (a :: p) →
      (∃ i, p.length = 2 * i ∧ 2 * i + j + 2 ≤ 2 * N) → ∀ f : ℝ≥0∞ → ℝ,
      Eb s (Lset N) (fun U ↦ f ((msgT o (etaQ N (insert (o :: a :: p) U)) j).2 (a :: p)))
        = (msgLaw s (Fintype.card I) j).sn f)
  | 0 => by
    refine ⟨fun a p _ _ f ↦ ?_, fun p _ _ f ↦ ?_, fun a p _ _ _ f ↦ ?_⟩
    · show Eb s _ (fun _ ↦ f 1) = _
      rw [Eb_const]
      split_ifs <;> rfl
    · show Eb s _ (fun _ ↦ f 1) = _
      rw [Eb_const]; rfl
    · show Eb s _ (fun _ ↦ f 1) = _
      rw [Eb_const]; rfl
  | j + 1 => by
    obtain ⟨ihC, ihP, ihN⟩ := msg_law N s j
    have hc1 : ∀ a : I, (univ.erase a).card = Fintype.card I - 1 := fun a ↦ by
      rw [card_erase_of_mem (mem_univ a), card_univ]
    have hc2 : ∀ a : I, a ≠ o → ((univ.erase a).erase o).card = Fintype.card I - 2 :=
      fun a ha ↦ by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm ha, mem_univ o⟩), hc1]
        omega
    refine ⟨fun a p hred ⟨i, hi, hN⟩ f ↦ ?_, fun p hred ⟨i, hi, hN⟩ f ↦ ?_,
      fun a p ha hred ⟨i, hi, hN⟩ f ↦ ?_⟩
    · -- column words
      have hlen : p.length + 1 = 2 * i := by simpa using hi
      have hx : ∀ b : I, b ≠ o → b ≠ a → o :: b :: a :: p ∈ Lset N := fun b hbo hba ↦
        mem_Lset.2 ⟨Red.cons (Ne.symm hbo) (Red.cons hba hred), i, by omega, by simp; omega⟩
      have hL : ∀ b : I, b ≠ o → b ≠ a → ∀ h : ℝ≥0∞ → ℝ,
          Eb s (subQ N (b :: a :: p)) (fun U ↦ h (th N (o :: b :: a :: p)
            (fun U ↦ (msgT o (etaQ N U) j).2 (b :: a :: p)) U))
            = ((msgLaw s (Fintype.card I) j).sn.thin s) h := fun b hbo hba h ↦
        th_law N s (hx b hbo hba) (List.suffix_cons o _) (mS_inter o N j _) h _
          (ihN b (a :: p) hbo (Red.cons hba hred) ⟨i, by simpa using hi, by omega⟩ h)
      by_cases ha : a = o
      · subst ha
        rw [if_pos rfl]
        have key : ∀ U, (msgT a (etaQ N U) (j + 1)).1 (a :: p)
            = (∑ b ∈ univ.erase a, th N (a :: b :: a :: p)
                (fun U ↦ (msgT a (etaQ N U) j).2 (b :: a :: p)) U)⁻¹ := fun U ↦ by
          show (∑ b ∈ (univ.erase a).filter
            (fun b ↦ b = a ∨ etaQ N U (a :: b :: a :: p) = true), _)⁻¹ = _
          congr 1
          rw [sum_filter]
          refine sum_congr rfl fun b hb ↦ ?_
          have : b ≠ a := (mem_erase.1 hb).1
          simp [th, this]
        rw [show (fun U ↦ f ((msgT a (etaQ N U) (j + 1)).1 (a :: p))) = _ from
          funext fun U ↦ by rw [key U]]
        have h := Eb_sum_inv' s (fun b ↦ subQ N (b :: a :: p))
          (fun b ↦ th N (a :: b :: a :: p) (fun U ↦ (msgT a (etaQ N U) j).2 (b :: a :: p)))
          ((msgLaw s (Fintype.card I) j).sn.thin s) (univ.erase a) (Lset N)
          (fun b _ b' _ hne ↦ subQ_disjoint N hne _) (fun b _ ↦ subQ_subset N _)
          (fun b _ ↦ th_inter N (List.suffix_cons a _) (mS_inter a N j _))
          (fun b hb ↦ hL b (mem_erase.1 hb).1 (mem_erase.1 hb).1) f
        rw [hc1] at h
        exact h
      · rw [if_neg ha]
        have ho : o ∈ univ.erase a := mem_erase.2 ⟨Ne.symm ha, mem_univ o⟩
        have key : ∀ U, (msgT o (etaQ N U) (j + 1)).1 (a :: p)
            = ((msgT o (etaQ N U) j).2 (o :: a :: p)
              + ∑ b ∈ (univ.erase a).erase o, th N (o :: b :: a :: p)
                (fun U ↦ (msgT o (etaQ N U) j).2 (b :: a :: p)) U)⁻¹ := fun U ↦ by
          show (∑ b ∈ (univ.erase a).filter
            (fun b ↦ b = o ∨ etaQ N U (o :: b :: a :: p) = true), _)⁻¹ = _
          congr 1
          rw [sum_filter, ← add_sum_erase _ _ ho]
          congr 1
          · simp
          · refine sum_congr rfl fun b hb ↦ ?_
            have : b ≠ o := (mem_erase.1 hb).1
            simp [th, this]
        rw [show (fun U ↦ f ((msgT o (etaQ N U) (j + 1)).1 (a :: p))) = _ from
          funext fun U ↦ by rw [key U]]
        have h := Eb_add_sum_inv' s (subQ N (o :: a :: p))
          (fun U ↦ (msgT o (etaQ N U) j).2 (o :: a :: p))
          (fun b ↦ subQ N (b :: a :: p))
          (fun b ↦ th N (o :: b :: a :: p) (fun U ↦ (msgT o (etaQ N U) j).2 (b :: a :: p)))
          (msgLaw s (Fintype.card I) j).sp
          ((msgLaw s (Fintype.card I) j).sn.thin s) ((univ.erase a).erase o) (Lset N)
          (fun b hb ↦ subQ_disjoint N (Ne.symm (mem_erase.1 hb).1) _)
          (fun b _ b' _ hne ↦ subQ_disjoint N hne _) (subQ_subset N _)
          (fun b _ ↦ subQ_subset N _) (fun U ↦ (mS_inter o N j _ U).symm)
          (fun b _ ↦ th_inter N (List.suffix_cons o _) (mS_inter o N j _))
          (fun h ↦ by
            rw [Eb_sub s (subQ_subset N _) (fun U ↦ (msgT o (etaQ N U) j).2 (o :: a :: p))
              (fun U ↦ (mS_inter o N j _ U).symm) h]
            exact ihP (a :: p) (Red.cons (Ne.symm ha) hred)
              ⟨i, by simpa using hi, by omega⟩ h)
          (fun b hb ↦ hL b (mem_erase.1 hb).1 (mem_erase.1 (mem_erase.1 hb).2).1) f
        rw [hc2 a ha] at h
        exact h
    · -- partner symbols
      have hx : ∀ b : I, b ≠ o → b :: o :: p ∈ Lset N := fun b hbo ↦
        mem_Lset.2 ⟨Red.cons hbo hred, i, by omega, by simp; omega⟩
      have key : ∀ U, (msgT o (etaQ N U) (j + 1)).2 (o :: p)
          = (∑ b ∈ univ.erase o, th N (b :: o :: p)
              (fun U ↦ (msgT o (etaQ N U) j).1 (b :: o :: p)) U)⁻¹ := fun U ↦ by
        show (∑ b ∈ (univ.erase o).filter (fun b ↦ etaQ N U (b :: o :: p) = true), _)⁻¹ = _
        rw [sum_filter]
        rfl
      rw [show (fun U ↦ f ((msgT o (etaQ N U) (j + 1)).2 (o :: p))) = _ from
        funext fun U ↦ by rw [key U]]
      have h := Eb_sum_inv' s (fun b ↦ subQ N (b :: o :: p))
        (fun b ↦ th N (b :: o :: p) (fun U ↦ (msgT o (etaQ N U) j).1 (b :: o :: p)))
        ((msgLaw s (Fintype.card I) j).cc.thin s) (univ.erase o) (Lset N)
        (fun b _ b' _ hne ↦ subQ_disjoint N hne _) (fun b _ ↦ subQ_subset N _)
        (fun b _ ↦ th_inter N List.suffix_rfl (mC_inter o N j _ _))
        (fun b hb h ↦ th_law N s (hx b (mem_erase.1 hb).1) List.suffix_rfl
          (mC_inter o N j _ _) h _
          ((Eb_congr s _ fun U _ ↦ by rw [mC_insert o N j le_rfl]).trans
            ((ihC b (o :: p) (Red.cons (mem_erase.1 hb).1 hred)
              ⟨i + 1, by simp; omega, by omega⟩ h).trans (if_neg (mem_erase.1 hb).1)))) f
      rw [hc1] at h
      exact h
    · -- nonpartner symbols
      have ho : o ∈ univ.erase a := mem_erase.2 ⟨Ne.symm ha, mem_univ o⟩
      have hx : ∀ b : I, b ≠ a → b :: a :: p ∈ Lset N := fun b hba ↦
        mem_Lset.2 ⟨Red.cons hba hred, i, by omega, by simp; omega⟩
      have key : ∀ U, (msgT o (etaQ N (insert (o :: a :: p) U)) (j + 1)).2 (a :: p)
          = ((msgT o (etaQ N U) j).1 (o :: a :: p)
            + ∑ b ∈ (univ.erase a).erase o, th N (b :: a :: p)
              (fun U ↦ (msgT o (etaQ N U) j).1 (b :: a :: p)) U)⁻¹ := fun U ↦ by
        show (∑ b ∈ (univ.erase a).filter
          (fun b ↦ etaQ N (insert (o :: a :: p) U) (b :: a :: p) = true),
          (msgT o (etaQ N (insert (o :: a :: p) U)) j).1 (b :: a :: p))⁻¹ = _
        congr 1
        rw [sum_filter, ← add_sum_erase _ _ ho]
        congr 1
        · rw [if_pos (by simp [etaQ, hx o (Ne.symm ha)]), mC_insert o N j le_rfl]
        · refine sum_congr rfl fun b hb ↦ ?_
          have hbo : b ≠ o := (mem_erase.1 hb).1
          rw [etaQ_insert N U (by simp [hbo]), mC_insert o N j (by simp)]
          rfl
      rw [show (fun U ↦ f ((msgT o (etaQ N (insert (o :: a :: p) U)) (j + 1)).2 (a :: p))) = _
        from funext fun U ↦ by rw [key U]]
      have hCl : ∀ b : I, b ≠ a → ∀ h : ℝ≥0∞ → ℝ,
          Eb s (Lset N) (fun U ↦ h ((msgT o (etaQ N U) j).1 (b :: a :: p)))
            = if b = o then (msgLaw s (Fintype.card I) j).cp h
              else (msgLaw s (Fintype.card I) j).cc h := fun b hba h ↦
        ihC b (a :: p) (Red.cons hba hred) ⟨i + 1, by simp; omega, by omega⟩ h
      have h := Eb_add_sum_inv' s (subQ N (o :: a :: p))
        (fun U ↦ (msgT o (etaQ N U) j).1 (o :: a :: p))
        (fun b ↦ subQ N (b :: a :: p))
        (fun b ↦ th N (b :: a :: p) (fun U ↦ (msgT o (etaQ N U) j).1 (b :: a :: p)))
        (msgLaw s (Fintype.card I) j).cp
        ((msgLaw s (Fintype.card I) j).cc.thin s) ((univ.erase a).erase o) (Lset N)
        (fun b hb ↦ subQ_disjoint N (Ne.symm (mem_erase.1 hb).1) _)
        (fun b _ b' _ hne ↦ subQ_disjoint N hne _) (subQ_subset N _)
        (fun b _ ↦ subQ_subset N _) (fun U ↦ (mC_inter o N j _ _ U).symm)
        (fun b _ ↦ th_inter N List.suffix_rfl (mC_inter o N j _ _))
        (fun h ↦ by
          rw [Eb_sub s (subQ_subset N _) (fun U ↦ (msgT o (etaQ N U) j).1 (o :: a :: p))
            (fun U ↦ (mC_inter o N j _ _ U).symm) h]
          exact (hCl o (Ne.symm ha) h).trans (if_pos rfl))
        (fun b hb h ↦ th_law N s (hx b (mem_erase.1 (mem_erase.1 hb).2).1) List.suffix_rfl
          (mC_inter o N j _ _) h _
          ((Eb_congr s _ fun U _ ↦ by rw [mC_insert o N j le_rfl]).trans
            ((hCl b (mem_erase.1 (mem_erase.1 hb).2).1 h).trans
              (if_neg (mem_erase.1 hb).1)))) f
      rw [hc2 a ha] at h
      exact h

end LatinAsymptotics
