import LatinAsymptotics.Transfer.Cavity

/-!
# The cavity rule on the universal cover

Let the edges of the bipartite graph `G` be properly coloured by `I`, i.e. `G` is the union of
the perfect matchings `ρ i`, `i : I`, and let `o : I` be the colour of the matching `σ = ρ o`
which is guessed. The universal cover of `G` at the column `u` is the tree of words in `I`
(we write the last letter of a word first): the word `b :: p` is the neighbour of `p` along the
edge of colour `b`. Words of even length are columns, words of odd length are symbols.

The messages of the cavity rule can be computed on the tree of words from the answers
`η τ = (the column of the word τ is unrevealed)` (`cavGuess_eq`).
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

variable {I C S : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype S]
  [DecidableEq S]

/-- A proper colouring of the edges of `G` by `I`. -/
structure Colouring (G : BGraph C S) (I : Type*) where
  /-- the matching of colour `i` -/
  ρ : I → C ≃ S
  adj : ∀ c w, G.Adj c w ↔ ∃ i, ρ i c = w
  inj : ∀ c i j, ρ i c = ρ j c → i = j

/-- The column at the end of a word of even length. -/
def posC (ρ : I → C ≃ S) (u : C) : List I → C
  | [] => u
  | [_] => u
  | a :: b :: p => (ρ a).symm (ρ b (posC ρ u p))

/-- The letters which can be added to a word. -/
def excl : List I → Finset I
  | [] => univ
  | a :: _ => univ.erase a

/-- The messages on the tree of words: of a column word and of a symbol word, towards the
root. -/
noncomputable def msgT (o : I) (η : List I → Bool) : ℕ → (List I → ℝ≥0∞) × (List I → ℝ≥0∞)
  | 0 => (fun _ ↦ 1, fun _ ↦ 1)
  | j + 1 =>
    (fun p ↦ (∑ b ∈ (excl p).filter (fun b ↦ b = o ∨ η (o :: b :: p) = true),
        (msgT o η j).2 (b :: p))⁻¹,
     fun q ↦ (∑ b ∈ (excl q).filter (fun b ↦ η (b :: q) = true), (msgT o η j).1 (b :: q))⁻¹)

/-- The available letters at the root. -/
def availT (o : I) (η : List I → Bool) : Finset I := univ.filter fun b ↦ b = o ∨ η [o, b] = true

/-- The weight of the letter `b` at the root. -/
noncomputable def cavWT (o : I) (η : List I → Bool) (r : ℕ) (b : I) : ℝ≥0∞ :=
  (1 + (∑ b' ∈ (availT o η).erase b, (msgT o η r).2 [b']) * ((msgT o η r).2 [b])⁻¹)⁻¹

/-- The guess of the cavity rule for the letter `o`, computed on the tree. -/
noncomputable def guessT (o : I) (η : List I → Bool) (r m : ℕ) (ε : ℝ) : ℝ :=
  if (availT o η).card ≤ m then
    (1 - ε) * ((cavWT o η r o).toReal / max 1 (∑ b ∈ availT o η, (cavWT o η r b).toReal))
      + ε / (availT o η).card
  else 1 / (availT o η).card

variable {G : BGraph C S} (κ : Colouring G I) (o : I)

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype S] [DecidableEq S] in
theorem Colouring.inj' (w : S) (i j : I) (h : (κ.ρ i).symm w = (κ.ρ j).symm w) : i = j := by
  apply κ.inj ((κ.ρ i).symm w)
  rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]

theorem Colouring.avail_eq {c : C} {B : Finset C} (hc : c ∉ B) :
    G.avail c B (κ.ρ o) = (univ.filter fun b ↦ b = o ∨ (κ.ρ o).symm (κ.ρ b c) ∉ B).image
      fun b ↦ κ.ρ b c := by
  ext w
  simp only [BGraph.avail, BGraph.nbrC, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hadj, hw⟩
    obtain ⟨b, rfl⟩ := (κ.adj c w).1 hadj
    exact ⟨b, Or.inr fun h ↦ hw _ h (Equiv.apply_symm_apply _ _), rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(κ.adj _ _).2 ⟨b, rfl⟩, fun x hx e ↦ ?_⟩
    rcases hb with rfl | hb
    · exact hc ((κ.ρ b).injective e ▸ hx)
    · apply hb; rw [← e, Equiv.symm_apply_apply]; exact hx

theorem Colouring.avail_erase_eq {c : C} {B : Finset C} (hc : c ∉ B) (a : I) :
    (G.avail c B (κ.ρ o)).erase (κ.ρ a c)
      = ((univ.erase a).filter fun b ↦ b = o ∨ (κ.ρ o).symm (κ.ρ b c) ∉ B).image
        fun b ↦ κ.ρ b c := by
  rw [κ.avail_eq o hc]
  ext w
  simp only [mem_erase, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hne, b, hb, rfl⟩
    exact ⟨b, ⟨⟨fun e ↦ hne (by rw [e]), trivial⟩, hb⟩, rfl⟩
  · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
    exact ⟨fun e ↦ hba.1 (κ.inj c _ _ e), b, hb, rfl⟩

omit [Fintype S] [DecidableEq S] in
theorem Colouring.nbrS_erase_eq (B : Finset C) (w : S) (a : I) :
    ((G.nbrS w).filter (· ∉ B)).erase ((κ.ρ a).symm w)
      = ((univ.erase a).filter fun b ↦ (κ.ρ b).symm w ∉ B).image fun b ↦ (κ.ρ b).symm w := by
  ext c
  simp only [BGraph.nbrS, mem_erase, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hne, hadj, hB⟩
    obtain ⟨b, rfl⟩ := (κ.adj c w).1 hadj
    exact ⟨b, ⟨⟨fun e ↦ hne (by rw [← e, Equiv.symm_apply_apply]), trivial⟩, by
      rw [Equiv.symm_apply_apply]; exact hB⟩, by rw [Equiv.symm_apply_apply]⟩
  · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
    exact ⟨fun e ↦ hba.1 (κ.inj' w _ _ e), (κ.adj _ _).2 ⟨b, Equiv.apply_symm_apply _ _⟩, hb⟩

/-- The answers: is the column of the word unrevealed? -/
def Colouring.ans (u : C) (B : Finset C) (τ : List I) : Bool := decide (posC κ.ρ u τ ∉ B)

/-- The messages of the graph are the messages of the tree of words. -/
theorem Colouring.msgs_eq (u : C) (B : Finset C) : ∀ j : ℕ,
    (∀ a b p, posC κ.ρ u (a :: b :: p) ∉ B →
      (G.msgs B (κ.ρ o) j).1 (posC κ.ρ u (a :: b :: p)) (κ.ρ b (posC κ.ρ u p))
        = (msgT o (κ.ans u B) j).1 (a :: b :: p)) ∧
    (∀ a p, (G.msgs B (κ.ρ o) j).2 (κ.ρ a (posC κ.ρ u p)) (posC κ.ρ u p)
        = (msgT o (κ.ans u B) j).2 (a :: p))
  | 0 => ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | j + 1 => by
    obtain ⟨ihC, ihS⟩ := Colouring.msgs_eq u B j
    constructor
    · intro a b p hc
      set c := posC κ.ρ u (a :: b :: p) with hcdef
      have hpar : κ.ρ b (posC κ.ρ u p) = κ.ρ a c := by
        rw [hcdef]; simp only [posC, Equiv.apply_symm_apply]
      simp only [BGraph.msgs, msgT, excl]
      rw [hpar, κ.avail_erase_eq o hc, sum_image (fun x _ y _ e ↦ κ.inj c _ _ e)]
      congr 1
      refine sum_congr (filter_congr fun b' _ ↦ ?_) fun b' _ ↦ ?_
      · refine or_congr Iff.rfl ?_
        unfold Colouring.ans
        rw [decide_eq_true_iff]
        rfl
      · exact ihS b' (a :: b :: p)
    · intro a p
      simp only [BGraph.msgs, msgT, excl]
      have h0 : posC κ.ρ u p = (κ.ρ a).symm (κ.ρ a (posC κ.ρ u p)) := by
        rw [Equiv.symm_apply_apply]
      set w := κ.ρ a (posC κ.ρ u p) with hw
      rw [h0, κ.nbrS_erase_eq B w a, sum_image (fun x _ y _ e ↦ κ.inj' w _ _ e)]
      congr 1
      have hfil : ((univ.erase a).filter fun b ↦ (κ.ρ b).symm w ∉ B)
          = (univ.erase a).filter fun b ↦ κ.ans u B (b :: a :: p) = true :=
        filter_congr fun b' _ ↦ by
          unfold Colouring.ans
          rw [decide_eq_true_iff]
          rfl
      rw [hfil]
      refine sum_congr rfl fun b' hb' ↦ ?_
      have hB : posC κ.ρ u (b' :: a :: p) ∉ B := by
        have := (mem_filter.1 hb').2
        unfold Colouring.ans at this
        exact decide_eq_true_iff.1 this
      have := ihC b' a p hB
      simp only [posC] at this hB ⊢
      rw [← hw] at this
      exact this

omit [Fintype C] [Fintype S] [DecidableEq S] in
theorem Colouring.availT_eq {u : C} {B : Finset C} :
    availT o (κ.ans u B) = univ.filter fun b ↦ b = o ∨ (κ.ρ o).symm (κ.ρ b u) ∉ B :=
  filter_congr fun b _ ↦ by
    refine or_congr Iff.rfl ?_
    unfold Colouring.ans
    rw [decide_eq_true_iff]
    rfl

theorem Colouring.card_avail {u : C} {B : Finset C} (hu : u ∉ B) :
    (G.avail u B (κ.ρ o)).card = (availT o (κ.ans u B)).card := by
  rw [κ.avail_eq o hu, card_image_of_injective _ (fun x y e ↦ κ.inj u _ _ e), κ.availT_eq]

theorem Colouring.cavW_eq {u : C} {B : Finset C} (hu : u ∉ B) (r : ℕ) (b : I) :
    G.cavW r u B (κ.ρ o) (κ.ρ b u) = cavWT o (κ.ans u B) r b := by
  have hS := (κ.msgs_eq o u B r).2
  unfold BGraph.cavW cavWT
  rw [κ.avail_erase_eq o hu, sum_image (fun x _ y _ e ↦ κ.inj u _ _ e), κ.availT_eq,
    filter_erase]
  have h1 := hS b []
  simp only [posC] at h1
  rw [h1]
  congr 3
  refine sum_congr rfl fun b' _ ↦ ?_
  have h2 := hS b' []
  simp only [posC] at h2
  exact h2

/-- The guess of the mixed cavity rule for the true symbol, computed on the tree of words. -/
theorem Colouring.cavGuess_eq {u : C} {B : Finset C} (hu : u ∉ B) (r m : ℕ) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (G.cavGuess r m ε hε0 hε1).ρ u B (κ.ρ o) (κ.ρ o u) = guessT o (κ.ans u B) r m ε := by
  have hmem : κ.ρ o u ∈ G.avail u B (κ.ρ o) := by
    rw [κ.avail_eq o hu]
    exact mem_image.2 ⟨o, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
  have hsum : ∑ w' ∈ G.avail u B (κ.ρ o), (G.cavW r u B (κ.ρ o) w').toReal
      = ∑ b ∈ availT o (κ.ans u B), (cavWT o (κ.ans u B) r b).toReal := by
    rw [κ.avail_eq o hu, sum_image (fun x _ y _ e ↦ κ.inj u _ _ e), κ.availT_eq]
    exact sum_congr rfl fun b _ ↦ by rw [κ.cavW_eq o hu]
  simp only [BGraph.cavGuess, if_pos hmem, guessT, BGraph.cavP, κ.card_avail o hu, hsum,
    κ.cavW_eq o hu]

end LatinAsymptotics
