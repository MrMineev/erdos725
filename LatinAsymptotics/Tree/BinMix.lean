import LatinAsymptotics.Tree.Poisson

/-!
# Sums of thinned variables as binomial mixtures
-/

open scoped ENNReal

namespace LatinAsymptotics

/-- A law commutes with a binomial mixture of bounded functions. -/
theorem Law.IsProb.comm_binE {L : Law} (hL : L.IsProb) (s : ℝ) :
    ∀ (n : ℕ) (G : ℕ → ℝ≥0∞ → ℝ), (∀ k, Bdd (G k)) →
      Bdd (fun x ↦ binE s n fun k ↦ G k x) ∧
        L (fun x ↦ binE s n fun k ↦ G k x) = binE s n fun k ↦ L (G k)
  | 0, G, hG => ⟨hG 0, rfl⟩
  | n + 1, G, hG => by
    obtain ⟨b1, e1⟩ := Law.IsProb.comm_binE hL s n (fun k ↦ G (k + 1)) fun k ↦ hG (k + 1)
    obtain ⟨b2, e2⟩ := Law.IsProb.comm_binE hL s n G hG
    refine ⟨(b1.const_mul s).add (b2.const_mul (1 - s)), ?_⟩
    show L (fun x ↦ s * binE s n (fun k ↦ G (k + 1) x) + (1 - s) * binE s n fun k ↦ G k x) = _
    rw [hL.add _ _ (b1.const_mul s) (b2.const_mul (1 - s)), hL.smul s _ b1,
      hL.smul (1 - s) _ b2, e1, e2]
    rfl

/-- The sum of `n` thinned variables is a binomial mixture of the sums of `k` variables. -/
theorem Law.thin_sumN {L : Law} (hL : L.IsProb) (s : ℝ) :
    ∀ (n : ℕ) (f : ℝ≥0∞ → ℝ), Bdd f →
      (L.thin s).sumN n f = LatinAsymptotics.binE s n fun k ↦ L.sumN k f
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    obtain ⟨B, hB⟩ := hf
    have hG : ∀ k, Bdd fun x ↦ L.sumN k fun y ↦ f (x + y) := fun k ↦
      ⟨B, fun x ↦ (hL.sumN k).abs_le fun y ↦ hB (x + y)⟩
    show s * L (fun x ↦ (L.thin s).sumN n fun y ↦ f (x + y))
      + (1 - s) * (L.thin s).sumN n (fun y ↦ f (0 + y)) = _
    rw [show (fun x ↦ (L.thin s).sumN n fun y ↦ f (x + y))
        = fun x ↦ LatinAsymptotics.binE s n fun k ↦ L.sumN k fun y ↦ f (x + y) from
      funext fun x ↦ Law.thin_sumN hL s n _ ⟨B, fun y ↦ hB (x + y)⟩,
      (hL.comm_binE s n _ hG).2, show (fun y ↦ f (0 + y)) = f from funext fun y ↦ by rw [zero_add],
      Law.thin_sumN hL s n f ⟨B, hB⟩]
    rfl

end LatinAsymptotics

namespace LatinAsymptotics

theorem Law.IsProb.listK_abs_le {L : Law} (hL : L.IsProb) {B : ℝ} :
    ∀ (k : ℕ) (F : List ℝ≥0∞ → ℝ), (∀ zs, |F zs| ≤ B) → |L.listK k F| ≤ B
  | 0, _, hF => hF []
  | k + 1, F, hF => hL.abs_le fun x ↦
      Law.IsProb.listK_abs_le hL k (fun ys ↦ F (x :: ys)) fun ys ↦ hF (x :: ys)

/-- A list of `n` thinned variables, with the absent ones removed, is a binomial mixture of
lists of `k` variables. -/
theorem Law.listB_reduce {L : Law} (hL : L.IsProb) (s : ℝ) {B : ℝ} :
    ∀ (n : ℕ) (F : List ℝ≥0∞ → ℝ), (∀ zs, |F zs| ≤ B) →
      L.listB s n (fun os ↦ F os.reduceOption) = LatinAsymptotics.binE s n fun k ↦ L.listK k F
  | 0, _, _ => rfl
  | n + 1, F, hF => by
    have hG : ∀ k, Bdd fun x ↦ L.listK k fun ys ↦ F (x :: ys) := fun k ↦
      ⟨B, fun x ↦ hL.listK_abs_le k _ fun ys ↦ hF (x :: ys)⟩
    show s * L (fun x ↦ L.listB s n fun ys ↦ F (some x :: ys).reduceOption)
      + (1 - s) * L.listB s n (fun ys ↦ F (none :: ys).reduceOption) = _
    simp only [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]
    rw [show (fun x ↦ L.listB s n fun ys ↦ F (x :: ys.reduceOption))
        = fun x ↦ LatinAsymptotics.binE s n fun k ↦ L.listK k fun ys ↦ F (x :: ys) from
      funext fun x ↦ Law.listB_reduce hL s n (fun ys ↦ F (x :: ys)) fun ys ↦ hF (x :: ys),
      (hL.comm_binE s n _ hG).2, Law.listB_reduce hL s n F hF]
    rfl

end LatinAsymptotics
