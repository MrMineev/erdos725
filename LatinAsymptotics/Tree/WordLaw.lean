import LatinAsymptotics.Tree.Indep
import Mathlib.Data.ENNReal.Inv

/-!
# The laws of the messages on the tree of words

A *law* is written as its expectation functional `(ℝ≥0∞ → ℝ) → ℝ`. `msgLaw s d j` are the laws
of the four kinds of messages at height `j` on the tree of words over `d` letters whose words
are open independently with probability `s`:

* `cp`: a column which is the partner of its parent,
* `cc`: a column which is not (a chooser),
* `sp`: a symbol which is the partner of its parent,
* `sn`: an available symbol which is not.

`Eb_sum_inv` and `Eb_add_sum_inv` compute the law of the inverse of a sum of independent
variables.
-/

open Finset
open scoped ENNReal

namespace LatinAsymptotics

/-- A law on `ℝ≥0∞`, as an expectation functional. -/
abbrev Law := (ℝ≥0∞ → ℝ) → ℝ

/-- The law of `B X`, `B` an independent Bernoulli variable with parameter `s`. -/
def Law.thin (s : ℝ) (L : Law) : Law := fun f ↦ s * L f + (1 - s) * f 0

/-- The law of the sum of `n` independent variables with law `L`. -/
def Law.sumN (L : Law) : ℕ → Law
  | 0, f => f 0
  | n + 1, f => L fun x ↦ Law.sumN L n fun y ↦ f (x + y)

/-- The laws of the four kinds of messages. -/
structure MsgLaws where
  cp : Law
  cc : Law
  sp : Law
  sn : Law

/-- The laws of the messages at height `j`. -/
noncomputable def msgLaw (s : ℝ) (d : ℕ) : ℕ → MsgLaws
  | 0 => ⟨fun f ↦ f 1, fun f ↦ f 1, fun f ↦ f 1, fun f ↦ f 1⟩
  | j + 1 =>
    { cp := fun f ↦ ((msgLaw s d j).sn.thin s).sumN (d - 1) fun y ↦ f y⁻¹
      cc := fun f ↦ (msgLaw s d j).sp fun x ↦
        ((msgLaw s d j).sn.thin s).sumN (d - 2) fun y ↦ f (x + y)⁻¹
      sp := fun f ↦ ((msgLaw s d j).cc.thin s).sumN (d - 1) fun y ↦ f y⁻¹
      sn := fun f ↦ (msgLaw s d j).cp fun x ↦
        ((msgLaw s d j).cc.thin s).sumN (d - 2) fun y ↦ f (x + y)⁻¹ }

variable {ι κ : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem iterE_congr (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → ℝ≥0∞) :
    ∀ (l : List κ) {F G : List ℝ≥0∞ → ℝ}, (∀ xs, F xs = G xs) →
      iterE s A g l F = iterE s A g l G
  | [], _, _, h => h []
  | _ :: l, _, _, h => Eb_congr s _ fun _ _ ↦ iterE_congr s A g l fun _ ↦ h _

omit [DecidableEq ι] in
/-- The iterated expectation of a function of the sum of identically distributed variables. -/
theorem iterE_sum (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → ℝ≥0∞) (L : Law) :
    ∀ (l : List κ), (∀ b ∈ l, ∀ h : ℝ≥0∞ → ℝ, Eb s (A b) (fun U ↦ h (g b U)) = L h) →
      ∀ G : ℝ≥0∞ → ℝ, iterE s A g l (fun xs ↦ G xs.sum) = L.sumN l.length G
  | [], _, G => by simp [iterE, Law.sumN]
  | b :: l, hL, G => by
    simp only [iterE, List.length_cons, Law.sumN, List.sum_cons]
    rw [← hL b List.mem_cons_self]
    refine Eb_congr s _ fun U _ ↦ ?_
    exact iterE_sum s A g L l (fun b' hb' ↦ hL b' (List.mem_cons_of_mem _ hb'))
      fun y ↦ G (g b U + y)

/-- The law of the inverse of a sum of independent identically distributed variables. -/
theorem Eb_sum_inv (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → ℝ≥0∞) (L : Law)
    (l : List κ) (V : Finset ι) (hd : l.Pairwise fun b b' ↦ Disjoint (A b) (A b'))
    (hsub : ∀ b ∈ l, A b ⊆ V) (hdep : ∀ b ∈ l, ∀ U, g b U = g b (U ∩ A b))
    (hL : ∀ b ∈ l, ∀ h : ℝ≥0∞ → ℝ, Eb s (A b) (fun U ↦ h (g b U)) = L h) (f : ℝ≥0∞ → ℝ) :
    Eb s V (fun U ↦ f ((l.map fun b ↦ g b U).sum)⁻¹) = L.sumN l.length fun y ↦ f y⁻¹ := by
  rw [Eb_list s A g l V hd hsub hdep fun xs ↦ f xs.sum⁻¹]
  exact iterE_sum s A g L l hL fun y ↦ f y⁻¹

/-- The same with one more independent variable with another law. -/
theorem Eb_add_sum_inv (s : ℝ) (A : κ → Finset ι) (g : κ → Finset ι → ℝ≥0∞) (L₀ L : Law)
    (b₀ : κ) (l : List κ) (V : Finset ι)
    (hd : (b₀ :: l).Pairwise fun b b' ↦ Disjoint (A b) (A b'))
    (hsub : ∀ b ∈ b₀ :: l, A b ⊆ V) (hdep : ∀ b ∈ b₀ :: l, ∀ U, g b U = g b (U ∩ A b))
    (hL₀ : ∀ h : ℝ≥0∞ → ℝ, Eb s (A b₀) (fun U ↦ h (g b₀ U)) = L₀ h)
    (hL : ∀ b ∈ l, ∀ h : ℝ≥0∞ → ℝ, Eb s (A b) (fun U ↦ h (g b U)) = L h) (f : ℝ≥0∞ → ℝ) :
    Eb s V (fun U ↦ f (g b₀ U + (l.map fun b ↦ g b U).sum)⁻¹)
      = L₀ fun x ↦ L.sumN l.length fun y ↦ f (x + y)⁻¹ := by
  have h := Eb_list s A g (b₀ :: l) V hd hsub hdep fun xs ↦ f xs.sum⁻¹
  simp only [List.map_cons, List.sum_cons] at h
  rw [h, iterE, ← hL₀]
  refine Eb_congr s _ fun U _ ↦ ?_
  rw [iterE_congr s A g l (G := fun xs ↦ (fun y ↦ f (g b₀ U + y)⁻¹) xs.sum)
    (fun xs ↦ by simp only [List.sum_cons])]
  exact iterE_sum s A g L l hL fun y ↦ f (g b₀ U + y)⁻¹

end LatinAsymptotics
