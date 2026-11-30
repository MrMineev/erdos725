import LatinAsymptotics.Tree.WordMsg
import LatinAsymptotics.Transfer.TreeModel

/-!
# The cost at the root as a functional of the message laws

`treeCost_law`: the tree cost of the cavity rule is the integral of the function `rootCost` of
the message of the partner symbol and of the messages of the available nonpartner symbols
against the laws `msgLaw`.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

/-- The law of a list of `n` independent variables, each present with probability `s` and then
of law `L`. -/
noncomputable def Law.listB (s : ℝ) (L : Law) : ℕ → (List (Option ℝ≥0∞) → ℝ) → ℝ
  | 0, F => F []
  | n + 1, F => s * L (fun x ↦ Law.listB s L n fun ys ↦ F (some x :: ys))
      + (1 - s) * Law.listB s L n fun ys ↦ F (none :: ys)

/-- The sum of the cavity weights of the entries of a list, `c` being the sum of the messages
outside of the list. -/
noncomputable def wsum : ℝ≥0∞ → List ℝ≥0∞ → ℝ
  | _, [] => 0
  | c, z :: zs => ((1 + (c + zs.sum) * z⁻¹)⁻¹).toReal + wsum (c + z) zs

/-- The bounded cost of the cavity rule at the root: `x` is the message of the partner symbol
and `zs` are the messages of the other available symbols. -/
noncomputable def rootCost (m : ℕ) (ε : ℝ) (x : ℝ≥0∞) (zs : List ℝ≥0∞) : ℝ :=
  if zs.length + 1 ≤ m then
    -Real.log ((1 - ε) * (((1 + zs.sum * x⁻¹)⁻¹).toReal
        / max 1 (((1 + zs.sum * x⁻¹)⁻¹).toReal + wsum x zs))
      + ε / ((zs.length + 1 : ℕ) : ℝ))
  else 0

section
variable {ι κ : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem iterE_listB (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → Option ℝ≥0∞) (L : Law) :
    ∀ l : List κ, (∀ b ∈ l, ∀ h : Option ℝ≥0∞ → ℝ,
        Eb s (A b) (fun U ↦ h (g b U)) = s * L (fun y ↦ h (some y)) + (1 - s) * h none) →
      ∀ F : List (Option ℝ≥0∞) → ℝ, iterE s A g l F = L.listB s l.length F
  | [], _, _ => rfl
  | b :: l, hL, F =>
    (Eb_congr s _ fun _ _ ↦ iterE_listB s A g L l
      (fun b' hb' ↦ hL b' (List.mem_cons_of_mem _ hb')) _).trans
      (hL b List.mem_cons_self fun y ↦ L.listB s l.length fun xs ↦ F (y :: xs))

/-- A function of one variable of law `L₀` and of independent variables which are present
with probability `s`. -/
theorem Eb_root (s : ℝ) (A₀ : Finset ι) (g₀ : Finset ι → ℝ≥0∞) (A : κ → Finset ι)
    (g : κ → Finset ι → Option ℝ≥0∞) (L₀ L : Law) (l : List κ) (V : Finset ι)
    (hd₀ : ∀ b ∈ l, Disjoint A₀ (A b))
    (hd : l.Pairwise fun b b' ↦ Disjoint (A b) (A b'))
    (hsub₀ : A₀ ⊆ V) (hsub : ∀ b ∈ l, A b ⊆ V)
    (hdep₀ : ∀ U, g₀ U = g₀ (U ∩ A₀)) (hdep : ∀ b ∈ l, ∀ U, g b U = g b (U ∩ A b))
    (hL₀ : ∀ h : ℝ≥0∞ → ℝ, Eb s A₀ (fun U ↦ h (g₀ U)) = L₀ h)
    (hL : ∀ b ∈ l, ∀ h : Option ℝ≥0∞ → ℝ,
      Eb s (A b) (fun U ↦ h (g b U)) = s * L (fun y ↦ h (some y)) + (1 - s) * h none)
    (Φ : ℝ≥0∞ → List (Option ℝ≥0∞) → ℝ) :
    Eb s V (fun U ↦ Φ (g₀ U) (l.map fun b ↦ g b U)) = L₀ fun x ↦ L.listB s l.length (Φ x) := by
  let A' : Option κ → Finset ι := fun c ↦ c.elim A₀ A
  let g' : Option κ → Finset ι → Option ℝ≥0∞ := fun c U ↦ c.elim (some (g₀ U)) fun b ↦ g b U
  let F' : List (Option ℝ≥0∞) → ℝ := fun xs ↦
    match xs with
    | some x :: os => Φ x os
    | _ => 0
  have hm : ∀ c ∈ l.map some, ∃ b ∈ l, c = some b := fun c hc ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact ⟨b, hb, rfl⟩
  have h := Eb_list s A' g' (none :: l.map some) V
    (List.pairwise_cons.2 ⟨fun c hc ↦ by
        obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hd₀ b hb, (List.pairwise_map).2 hd⟩)
    (fun c hc ↦ by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hsub₀
      · obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hsub b hb)
    (fun c hc U ↦ by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact congrArg some (hdep₀ U)
      · obtain ⟨b, hb, rfl⟩ := hm c hc
        exact hdep b hb U) F'
  have e1 : Eb s V (fun U ↦ Φ (g₀ U) (l.map fun b ↦ g b U))
      = Eb s V (fun U ↦ F' ((none :: l.map some).map fun c ↦ g' c U)) := by
    refine Eb_congr s V fun U _ ↦ ?_
    rw [List.map_cons, List.map_map]
    rfl
  rw [e1, h, ← hL₀]
  show Eb s A₀ (fun U ↦ iterE s A' g' (l.map some) fun xs ↦ Φ (g₀ U) xs) = _
  refine Eb_congr s _ fun U _ ↦ ?_
  rw [iterE_listB s A' g' L (l.map some) (fun c hc h ↦ by
    obtain ⟨b, hb, rfl⟩ := hm c hc
    exact hL b hb h), List.length_map]

theorem Eb_thinO (s : ℝ) {V : Finset ι} {x : ι} (hx : x ∈ V)
    (g : Finset ι → ℝ≥0∞) (h : Option ℝ≥0∞ → ℝ) (L : Law)
    (hL : Eb s (V.erase x) (fun U ↦ h (some (g (insert x U)))) = L fun y ↦ h (some y)) :
    Eb s V (fun U ↦ h (if x ∈ U then some (g U) else none))
      = s * L (fun y ↦ h (some y)) + (1 - s) * h none := by
  rw [Eb_erase s hx, ← hL]
  congr 1
  · congr 1
    exact Eb_congr s _ fun U _ ↦ by rw [if_pos (mem_insert_self x U)]
  · congr 1
    rw [← Eb_const s (V.erase x) (h none)]
    refine Eb_congr s _ fun U hU ↦ ?_
    rw [if_neg fun hxU ↦ (mem_erase.1 (hU hxU)).1 rfl]

end

/-- Sums over a filtered finset as sums over a filtered list. -/
theorem filter_list {κ : Type*} [DecidableEq κ] (M : κ → ℝ≥0∞) (P : κ → Prop)
    [DecidablePred P] : ∀ l : List κ, l.Nodup →
    (l.toFinset.filter P).card
        = (l.filterMap fun b ↦ if P b then some (M b) else none).length ∧
      ∑ b ∈ l.toFinset.filter P, M b
        = (l.filterMap fun b ↦ if P b then some (M b) else none).sum ∧
      ∀ c : ℝ≥0∞, ∑ b ∈ l.toFinset.filter P,
          ((1 + (c + ∑ b' ∈ (l.toFinset.filter P).erase b, M b') * (M b)⁻¹)⁻¹).toReal
        = wsum c (l.filterMap fun b ↦ if P b then some (M b) else none)
  | [], _ => by simp [wsum]
  | a :: l, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hnd
    have ih := filter_list M P l hl
    have haS : a ∉ l.toFinset.filter P := by simp [ha]
    by_cases hP : P a
    · have e1 : (a :: l).toFinset.filter P = insert a (l.toFinset.filter P) := by
        rw [List.toFinset_cons, filter_insert, if_pos hP]
      have e2 : ((a :: l).filterMap fun b ↦ if P b then some (M b) else none)
          = M a :: l.filterMap fun b ↦ if P b then some (M b) else none := by
        simp [hP]
      rw [e1, e2]
      refine ⟨?_, ?_, fun c ↦ ?_⟩
      · rw [card_insert_of_notMem haS, ih.1]
        rfl
      · rw [sum_insert haS, ih.2.1, List.sum_cons]
      · rw [sum_insert haS, erase_insert haS, ih.2.1, wsum]
        congr 1
        rw [← ih.2.2 (c + M a)]
        refine sum_congr rfl fun b hb ↦ ?_
        have hba : b ≠ a := fun h ↦ haS (h ▸ hb)
        rw [erase_insert_of_ne (Ne.symm hba), sum_insert (fun h ↦ haS (mem_of_mem_erase h)),
          add_assoc]
    · have e1 : (a :: l).toFinset.filter P = l.toFinset.filter P := by
        rw [List.toFinset_cons, filter_insert, if_neg hP]
      have e2 : ((a :: l).filterMap fun b ↦ if P b then some (M b) else none)
          = l.filterMap fun b ↦ if P b then some (M b) else none := by
        simp [hP]
      rw [e1, e2]
      exact ih

variable {I : Type*} [Fintype I] [DecidableEq I] (o : I)

/-- The cost at the root in terms of the messages of the symbols at the root. -/
theorem costT_eq (η : List I → Bool) (r m : ℕ) (ε : ℝ) :
    costT o r m ε η = rootCost m ε ((msgT o η r).2 [o])
      ((univ.erase o).toList.filterMap fun b ↦
        if η [o, b] = true then some ((msgT o η r).2 [b]) else none) := by
  obtain ⟨h1, h2, h3⟩ := filter_list (fun b ↦ (msgT o η r).2 [b]) (fun b ↦ η [o, b] = true)
    (univ.erase o).toList (nodup_toList _)
  rw [toList_toFinset] at h1 h2 h3
  have hoS : o ∉ (univ.erase o).filter fun b ↦ η [o, b] = true := by simp
  have hav : availT o η = insert o ((univ.erase o).filter fun b ↦ η [o, b] = true) := by
    ext b
    by_cases hb : b = o <;> simp [availT, hb]
  have h4 : ∑ b ∈ (univ.erase o).filter fun b ↦ η [o, b] = true,
      ((1 + (∑ b' ∈ (insert o ((univ.erase o).filter fun b ↦ η [o, b] = true)).erase b,
        (msgT o η r).2 [b']) * ((msgT o η r).2 [b])⁻¹)⁻¹).toReal
      = wsum ((msgT o η r).2 [o]) ((univ.erase o).toList.filterMap fun b ↦
        if η [o, b] = true then some ((msgT o η r).2 [b]) else none) := by
    rw [← h3]
    refine sum_congr rfl fun b hb ↦ ?_
    have hbo : b ≠ o := fun h ↦ hoS (h ▸ hb)
    rw [erase_insert_of_ne (Ne.symm hbo), sum_insert (fun h ↦ hoS (mem_of_mem_erase h))]
  unfold costT guessT rootCost cavWT
  rw [hav, card_insert_of_notMem hoS, h1]
  by_cases hm : ((univ.erase o).toList.filterMap fun b ↦
      if η [o, b] = true then some ((msgT o η r).2 [b]) else none).length + 1 ≤ m
  · rw [if_pos hm, if_pos hm, if_pos hm, sum_insert hoS, erase_insert hoS, h2, h4]
  · rw [if_neg hm, if_neg hm]

/-- **The tree cost as a functional of the message laws.** -/
theorem treeCost_law {d : ℕ} (o : Fin d) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε s : ℝ) :
    treeCost o N r m ε s = (msgLaw s d r).sp fun x ↦
      (msgLaw s d r).sn.listB s (d - 1) fun os ↦ rootCost m ε x os.reduceOption := by
  rw [treeCost_eq o hr]
  obtain ⟨-, hP, hNn⟩ := msg_law o N s r
  rw [Fintype.card_fin] at hP hNn
  have hred : ∀ b : Fin d, Red [b] := fun b ↦ by unfold Red; simp
  have hx : ∀ b : Fin d, b ≠ o → [o, b] ∈ Lset N := fun b hbo ↦
    mem_Lset.2 ⟨Red.cons (Ne.symm hbo) (hred b), 0, by omega, rfl⟩
  have hmem : ∀ b ∈ (univ.erase o).toList, b ≠ o := fun b hb ↦ (mem_erase.1 (mem_toList.1 hb)).1
  have e : ∀ U ⊆ Lset N, costT o r m ε (fun τ ↦ decide (τ ∈ U))
      = (fun x os ↦ rootCost m ε x os.reduceOption) ((msgT o (etaQ N U) r).2 [o])
        ((univ.erase o).toList.map fun b ↦ if etaQ N U [o, b] = true
          then some ((msgT o (etaQ N U) r).2 [b]) else none) := fun U hU ↦ by
    rw [show (fun τ ↦ decide (τ ∈ U)) = etaQ N U from
      funext fun τ ↦ (etaQ_of_subset N hU τ).symm, costT_eq]
    show _ = rootCost m ε _ (List.reduceOption _)
    rw [List.reduceOption, List.filterMap_map]
    rfl
  rw [Eb_congr s _ e]
  have hdep : ∀ (b : Fin d) (U : Finset (List (Fin d))),
      (if etaQ N U [o, b] = true then some ((msgT o (etaQ N U) r).2 [b]) else none)
        = if etaQ N (U ∩ subQ N [b]) [o, b] = true
          then some ((msgT o (etaQ N (U ∩ subQ N [b])) r).2 [b]) else none := fun b U ↦ by
    rw [etaQ_inter N U (List.suffix_cons o [b]), mS_inter]
  have h := Eb_root s (subQ N [o]) (fun U ↦ (msgT o (etaQ N U) r).2 [o])
    (fun b ↦ subQ N [b])
    (fun b U ↦ if etaQ N U [o, b] = true then some ((msgT o (etaQ N U) r).2 [b]) else none)
    (msgLaw s d r).sp (msgLaw s d r).sn (univ.erase o).toList (Lset N)
    (fun b hb ↦ subQ_disjoint N (Ne.symm (hmem b hb)) [])
    ((nodup_toList _).pairwise_of_forall_ne fun b _ b' _ hne ↦ subQ_disjoint N hne [])
    (subQ_subset N _) (fun b _ ↦ subQ_subset N _)
    (fun U ↦ (mS_inter o N r [o] U).symm) (fun b _ ↦ hdep b)
    (fun h ↦ by
      rw [Eb_sub s (subQ_subset N _) (fun U ↦ (msgT o (etaQ N U) r).2 [o])
        (fun U ↦ (mS_inter o N r [o] U).symm) h]
      exact hP [] (hred o) ⟨0, rfl, by omega⟩ h)
    (fun b hb h ↦ by
      rw [Eb_sub s (subQ_subset N [b]) (fun U ↦ if etaQ N U [o, b] = true
        then some ((msgT o (etaQ N U) r).2 [b]) else none) (hdep b) h]
      have e2 : ∀ U ⊆ Lset N, h (if etaQ N U [o, b] = true
          then some ((msgT o (etaQ N U) r).2 [b]) else none)
          = h (if [o, b] ∈ U then some ((msgT o (etaQ N U) r).2 [b]) else none) :=
        fun U _ ↦ by simp [etaQ, hx b (hmem b hb)]
      rw [Eb_congr s _ e2]
      refine Eb_thinO s (hx b (hmem b hb)) _ h _ ?_
      rw [Eb_indep s (hx b (hmem b hb))
        (fun U ↦ h (some ((msgT o (etaQ N (insert [o, b] U)) r).2 [b])))
        fun U ↦ by rw [insert_idem]]
      exact hNn b [] (hmem b hb) (hred b) ⟨0, rfl, by omega⟩ fun y ↦ h (some y))
    (fun x os ↦ rootCost m ε x os.reduceOption)
  rw [length_toList, card_erase_of_mem (mem_univ o), card_univ, Fintype.card_fin] at h
  exact h

end LatinAsymptotics
