import LatinAsymptotics.Transfer.Cover
import LatinAsymptotics.Transfer.Guarded

/-!
# The exploration of the tree of words

The cavity rule reads the answer of a column word only if all the column words on the path to
it are unrevealed and all the symbols on the path are available. So it is computed by a guarded
program (`guessT_eq_eval`), whose queries are the reduced words of even length.
-/

open Finset

namespace LatinAsymptotics

variable {I : Type*} [Fintype I] [DecidableEq I] (o : I)

/-- The words whose answers must be `1` for the column word `p` to be reached, `p` included. -/
def need : List I → Finset (List I)
  | b :: a :: p => insert (b :: a :: p) (need p ∪ if b = o ∨ a = o then ∅ else {o :: a :: p})
  | _ => ∅

/-- The words whose answers must be `1` for the column word to be queried. -/
def Req : List I → Finset (List I)
  | b :: a :: p => need o p ∪ if b = o ∨ a = o then ∅ else {o :: a :: p}
  | _ => ∅

omit [Fintype I] in
theorem need_cons_cons (b a : I) (p : List I) :
    need o (b :: a :: p) = insert (b :: a :: p) (Req o (b :: a :: p)) := rfl

/-- The column word is reached by the exploration. -/
def act (η : List I → Bool) : List I → Bool
  | b :: a :: p => η (b :: a :: p) && act η p && (decide (a = o) || η (o :: a :: p))
  | [] => true
  | [_] => false

/-- The order of the queries: by length, the words starting with `o` first. -/
def rank (τ : List I) : ℕ := 2 * τ.length + if τ.head? = some o then 0 else 1

omit [Fintype I] in
theorem length_le_of_mem_need : ∀ (n : ℕ) (p : List I), p.length = n →
    ∀ ρ ∈ need o p, ρ.length ≤ p.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp ρ hρ
    rcases p with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp [need] at hρ
    · simp [need] at hρ
    · simp only [need, mem_insert, mem_union] at hρ
      rcases hρ with rfl | h | h
      · exact le_rfl
      · have := ih p.length (by simp only [List.length_cons] at hp; omega) p rfl ρ h
        simp only [List.length_cons]; omega
      · split_ifs at h
        · simp at h
        · rw [mem_singleton] at h; subst h; simp

omit [Fintype I] in
theorem rank_lt_of_length_lt {ρ τ : List I} (h : ρ.length < τ.length) : rank o ρ < rank o τ := by
  unfold rank; split_ifs <;> omega

omit [Fintype I] in
theorem rank_lt_of_mem_Req {τ ρ : List I} (h : ρ ∈ Req o τ) : rank o ρ < rank o τ := by
  rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
  · simp [Req] at h
  · simp [Req] at h
  · simp only [Req, mem_union] at h
    rcases h with h | h
    · have := length_le_of_mem_need o _ p rfl ρ h
      exact rank_lt_of_length_lt o (by simp only [List.length_cons]; omega)
    · split_ifs at h with hc
      · simp at h
      · rw [mem_singleton] at h; subst h
        push Not at hc
        simp [rank, hc.1]

omit [Fintype I] in
theorem not_mem_Req_self (τ : List I) : τ ∉ Req o τ :=
  fun h ↦ lt_irrefl _ (rank_lt_of_mem_Req o h)

/-- The words of length `n`. -/
def wordsOf : ℕ → Finset (List I)
  | 0 => {[]}
  | n + 1 => (univ ×ˢ wordsOf n).image fun x ↦ x.1 :: x.2

theorem mem_wordsOf : ∀ (n : ℕ) (p : List I), p ∈ wordsOf n ↔ p.length = n
  | 0, p => by simp [wordsOf]
  | n + 1, p => by
    simp only [wordsOf, mem_image, mem_product, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a, q, hq, rfl⟩
      simp [(mem_wordsOf n q).1 hq]
    · intro h
      cases p with
      | nil => simp at h
      | cons a q => exact ⟨a, q, (mem_wordsOf n q).2 (by simpa using h), rfl⟩

/-- Reduced words: consecutive letters are distinct. -/
def Red (p : List I) : Prop := p.IsChain (· ≠ ·)

omit [Fintype I] [DecidableEq I] in
theorem Red.cons {b a : I} {p : List I} (h : b ≠ a) (hp : Red (a :: p)) : Red (b :: a :: p) :=
  List.isChain_cons_cons.2 ⟨h, hp⟩

omit [Fintype I] [DecidableEq I] in
theorem Red.tail {b : I} {p : List I} (hp : Red (b :: p)) : Red p := by
  cases p with
  | nil => exact List.isChain_nil
  | cons a p => exact (List.isChain_cons_cons.1 hp).2

theorem red_cons_of_mem_excl {b : I} {p : List I} (hb : b ∈ excl p) (hp : Red p) :
    Red (b :: p) := by
  cases p with
  | nil => exact List.isChain_singleton _
  | cons a p => exact Red.cons (mem_erase.1 hb).1 hp

/-- The queries: the reduced words of even length between `2` and `2 N`. -/
noncomputable def Lset (N : ℕ) : Finset (List I) := by
  classical exact ((range N).biUnion fun i ↦ wordsOf (2 * i + 2)).filter Red

theorem mem_Lset {N : ℕ} {τ : List I} :
    τ ∈ Lset N ↔ Red τ ∧ ∃ i < N, τ.length = 2 * i + 2 := by
  classical
  simp only [Lset, mem_filter, mem_biUnion, mem_range, mem_wordsOf]
  exact and_comm

/-- The queries in the order of `rank`. -/
noncomputable def Llist (N : ℕ) : List (List I) :=
  (Lset N).toList.mergeSort fun a b ↦ decide (rank o a ≤ rank o b)

theorem mem_Llist {N : ℕ} {τ : List I} : τ ∈ Llist o N ↔ τ ∈ Lset N :=
  ((List.mergeSort_perm _ _).mem_iff).trans Finset.mem_toList

theorem nodup_Llist (N : ℕ) : (Llist (I := I) o N).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

theorem pairwise_Llist (N : ℕ) : (Llist (I := I) o N).Pairwise fun a b ↦ b ∉ Req o a := by
  have := List.pairwise_mergeSort (le := fun a b : List I ↦ decide (rank o a ≤ rank o b))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (Lset N).toList
  refine this.imp fun {a b} h hb ↦ ?_
  have := rank_lt_of_mem_Req o hb
  simp only [decide_eq_true_eq] at h
  omega

/-- The set of the reached words with answer `1`. -/
noncomputable def finalSet (η : List I → Bool) (N : ℕ) : Finset (List I) :=
  DTree.runSet (Req o) η (Llist o N) ∅

theorem mem_finalSet {η : List I → Bool} {N : ℕ} {τ : List I} :
    τ ∈ finalSet o η N ↔ τ ∈ Lset N ∧ η τ = true ∧ Req o τ ⊆ finalSet o η N := by
  have := DTree.mem_runSet η (Llist o N) ∅ (pairwise_Llist o N)
    (fun a _ ↦ not_mem_Req_self o a) τ
  unfold finalSet
  rw [this, mem_Llist]
  simp

theorem mem_finalSet_iff_act {η : List I → Bool} {N : ℕ} : ∀ (k : ℕ) (τ : List I),
    rank o τ = k → τ ∈ Lset N → (τ ∈ finalSet o η N ↔ act o η τ = true) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro τ hk hτ
    obtain ⟨hred, i, hi, hlen⟩ := mem_Lset.1 hτ
    rcases τ with _ | ⟨b, _ | ⟨a, p⟩⟩
    · simp at hlen
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    simp only [List.length_cons] at hlen
    have hp : need o p ⊆ finalSet o η N ↔ act o η p = true := by
      rcases p with _ | ⟨b', _ | ⟨a', p'⟩⟩
      · simp [need, act]
      · simp only [List.length_cons, List.length_nil] at hlen; omega
      · rw [need_cons_cons, insert_subset_iff]
        have hpL : b' :: a' :: p' ∈ Lset N :=
          mem_Lset.2 ⟨hred.tail.tail, i - 1, by omega, by
            simp only [List.length_cons] at hlen ⊢; omega⟩
        have ih' := ih (rank o (b' :: a' :: p'))
          (hk ▸ rank_lt_of_length_lt o (by simp)) _ rfl hpL
        constructor
        · rintro ⟨h1, _⟩; exact ih'.1 h1
        · intro h
          have := ih'.2 h
          exact ⟨this, ((mem_finalSet o).1 this).2.2⟩
    rw [mem_finalSet]
    have hR : Req o (b :: a :: p) = need o p ∪ if b = o ∨ a = o then ∅ else {o :: a :: p} := rfl
    have hA : act o η (b :: a :: p)
        = (η (b :: a :: p) && act o η p && (decide (a = o) || η (o :: a :: p))) := rfl
    rw [hR, union_subset_iff, hp, hA]
    by_cases hb : b = o ∨ a = o
    · rw [if_pos hb]
      simp only [hτ, true_and, empty_subset, and_true, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq]
      rcases hb with rfl | rfl <;> tauto
    · rw [if_neg hb, singleton_subset_iff]
      push Not at hb
      have hq : o :: a :: p ∈ Lset N :=
        mem_Lset.2 ⟨Red.cons (Ne.symm hb.2) hred.tail, i, hi, by
          simp only [List.length_cons]; omega⟩
      have ih' := ih (rank o (o :: a :: p)) (by rw [← hk]; simp [rank, hb.1]) _ rfl hq
      have hA' : act o η (o :: a :: p)
          = (η (o :: a :: p) && act o η p && (decide (a = o) || η (o :: a :: p))) := rfl
      rw [ih', hA']
      simp only [hτ, true_and, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      tauto

/-- The answers restricted to the reached words. -/
noncomputable def etaF (η : List I → Bool) (N : ℕ) (τ : List I) : Bool :=
  decide (τ ∈ finalSet o η N)

theorem etaF_iff {η : List I → Bool} {N : ℕ} {τ : List I} (hτ : τ ∈ Lset N) :
    etaF o η N τ = true ↔ act o η τ = true := by
  unfold etaF
  rw [decide_eq_true_iff]
  exact mem_finalSet_iff_act o _ τ rfl hτ

theorem avail_final {η : List I → Bool} {N : ℕ} {p : List I} {i : ℕ} (hp : Red p)
    (hlen : p.length = 2 * i) (hact : act o η p = true) (hi : i < N) {b : I} (hb : b ∈ excl p) :
    (b = o ∨ η (o :: b :: p) = true) ↔ (b = o ∨ etaF o η N (o :: b :: p) = true) := by
  by_cases hbo : b = o
  · simp [hbo]
  · refine or_congr Iff.rfl ?_
    have hq : o :: b :: p ∈ Lset N :=
      mem_Lset.2 ⟨Red.cons (Ne.symm hbo) (red_cons_of_mem_excl hb hp), i, hi, by
        simp only [List.length_cons]; omega⟩
    rw [etaF_iff o hq]
    have hA : act o η (o :: b :: p)
        = (η (o :: b :: p) && act o η p && (decide (b = o) || η (o :: b :: p))) := rfl
    rw [hA, hact]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    tauto

theorem msgT_final (η : List I → Bool) (N : ℕ) : ∀ j : ℕ,
    (∀ (p : List I) (i : ℕ), Red p → p.length = 2 * i → act o η p = true →
      2 * i + j + 1 ≤ 2 * N → (msgT o η j).1 p = (msgT o (etaF o η N) j).1 p) ∧
    (∀ (a : I) (p : List I) (i : ℕ), Red (a :: p) → p.length = 2 * i → act o η p = true →
      (a = o ∨ η (o :: a :: p) = true) → 2 * i + j + 2 ≤ 2 * N →
      (msgT o η j).2 (a :: p) = (msgT o (etaF o η N) j).2 (a :: p))
  | 0 => ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩
  | j + 1 => by
    obtain ⟨ihC, ihS⟩ := msgT_final η N j
    constructor
    · intro p i hp hlen hact hb
      simp only [msgT]
      congr 1
      have hfil : (excl p).filter (fun b ↦ b = o ∨ η (o :: b :: p) = true)
          = (excl p).filter (fun b ↦ b = o ∨ etaF o η N (o :: b :: p) = true) :=
        filter_congr fun b hb' ↦ avail_final o hp hlen hact (by omega) hb'
      rw [← hfil]
      refine sum_congr rfl fun b hb' ↦ ?_
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb'
      exact ihS b p i (red_cons_of_mem_excl hb1 hp) hlen hact hb2 (by omega)
    · intro a p i hp hlen hact ha hb
      simp only [msgT]
      congr 1
      have hmem : ∀ b ∈ excl (a :: p), b :: a :: p ∈ Lset N := fun b hb' ↦
        mem_Lset.2 ⟨red_cons_of_mem_excl hb' hp, i, by omega, by
          simp only [List.length_cons]; omega⟩
      have hA : ∀ b, act o η (b :: a :: p)
          = (η (b :: a :: p) && act o η p && (decide (a = o) || η (o :: a :: p))) := fun _ ↦ rfl
      have hiff : ∀ b ∈ excl (a :: p),
          (η (b :: a :: p) = true ↔ etaF o η N (b :: a :: p) = true) := by
        intro b hb'
        rw [etaF_iff o (hmem b hb'), hA, hact]
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        tauto
      rw [← filter_congr hiff]
      refine sum_congr rfl fun b hb' ↦ ?_
      obtain ⟨hb1, hb2⟩ := mem_filter.1 hb'
      refine ihC (b :: a :: p) (i + 1) (red_cons_of_mem_excl hb1 hp)
        (by simp only [List.length_cons]; omega) ?_ (by omega)
      rw [hA, hact, hb2]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      tauto

/-- The cavity guess depends only on the answers of the reached words. -/
theorem guessT_final (η : List I → Bool) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε : ℝ) :
    guessT o η r m ε = guessT o (etaF o η N) r m ε := by
  have hav : availT o η = availT o (etaF o η N) :=
    filter_congr fun b _ ↦ avail_final o (p := []) (i := 0) List.isChain_nil rfl rfl (by omega)
      (mem_univ b)
  have e : ∀ b ∈ availT o η, (msgT o η r).2 [b] = (msgT o (etaF o η N) r).2 [b] := fun b hb ↦
    (msgT_final o η N r).2 b [] 0 (List.isChain_singleton _) rfl rfl (mem_filter.1 hb).2
      (by omega)
  have hW : ∀ b ∈ availT o η, cavWT o η r b = cavWT o (etaF o η N) r b := by
    intro b hb
    unfold cavWT
    rw [← hav, e b hb, sum_congr rfl fun b' hb' ↦ e b' (mem_of_mem_erase hb')]
  have ho : o ∈ availT o η := mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩
  unfold guessT
  rw [← hav, hW o ho, sum_congr rfl fun b hb ↦ by rw [hW b hb]]

/-- The cavity guess is computed by the guarded program on the reduced words. -/
theorem guessT_eq_eval (η : List I → Bool) {N r : ℕ} (hr : r + 2 ≤ 2 * N) (m : ℕ) (ε : ℝ) :
    guessT o η r m ε = DTree.eval η (DTree.map
      (fun O : Finset (List I) ↦ guessT o (fun τ ↦ decide (τ ∈ O)) r m ε)
      (DTree.run (Req o) (Llist o N) ∅)) := by
  rw [DTree.eval_map, DTree.eval_run]
  exact guessT_final o η hr m ε

end LatinAsymptotics
