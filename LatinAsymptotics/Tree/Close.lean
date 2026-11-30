import LatinAsymptotics.Tree.PoBin
import LatinAsymptotics.Tree.BinMix
import LatinAsymptotics.Upper.BernoulliMore

/-!
# Closeness of laws, and its propagation through the recursion
-/

open scoped ENNReal

namespace LatinAsymptotics

theorem Law.IsProb.abs_sub_le {L : Law} (hL : L.IsProb) {f g : ℝ≥0∞ → ℝ} (hf : Bdd f) (hg : Bdd g)
    {δ : ℝ} (h : ∀ x, |f x - g x| ≤ δ) : |L f - L g| ≤ δ := by
  rw [_root_.abs_le]
  constructor
  · have := hL.mono (fun x ↦ g x + -δ) f (hg.add (Bdd.const _)) hf fun x ↦ by
      have := (_root_.abs_le.1 (h x)).1; linarith
    rw [hL.add _ _ hg (Bdd.const _), hL.const] at this
    linarith
  · have := hL.mono f (fun x ↦ g x + δ) hf (hg.add (Bdd.const _)) fun x ↦ by
      have := (_root_.abs_le.1 (h x)).2; linarith
    rw [hL.add _ _ hg (Bdd.const _), hL.const] at this
    linarith

/-- Two laws are `η`-close if they differ by at most `η B` on functions bounded by `B`. -/
def Law.Close (L L' : Law) (η : ℝ) : Prop :=
  ∀ (f : ℝ≥0∞ → ℝ) (B : ℝ), (∀ x, |f x| ≤ B) → |L f - L' f| ≤ η * B

theorem Law.Close.map {L L' : Law} {η : ℝ} (h : L.Close L' η) (φ : ℝ≥0∞ → ℝ≥0∞) :
    Law.Close (fun f ↦ L fun x ↦ f (φ x)) (fun f ↦ L' fun x ↦ f (φ x)) η :=
  fun _ B hf ↦ h _ B fun x ↦ hf (φ x)

theorem Law.Close.bind {L L' : Law} {η η' : ℝ} (h : L.Close L' η) (hL : L.IsProb)
    {K K' : ℝ≥0∞ → Law} (hK : ∀ x, (K x).IsProb) (hK' : ∀ x, (K' x).IsProb)
    (hc : ∀ x, (K x).Close (K' x) η') :
    Law.Close (fun f ↦ L fun x ↦ K x f) (fun f ↦ L' fun x ↦ K' x f) (η + η') := fun f B hf ↦ by
  have h1 : |L (fun x ↦ K x f) - L (fun x ↦ K' x f)| ≤ η' * B :=
    hL.abs_sub_le ⟨B, fun x ↦ (hK x).abs_le hf⟩ ⟨B, fun x ↦ (hK' x).abs_le hf⟩ fun x ↦ hc x f B hf
  have h2 := h (fun x ↦ K' x f) B fun x ↦ (hK' x).abs_le hf
  have := abs_sub_le (L fun x ↦ K x f) (L fun x ↦ K' x f) (L' fun x ↦ K' x f)
  show |L (fun x ↦ K x f) - L' (fun x ↦ K' x f)| ≤ (η + η') * B
  linarith

theorem Law.IsProb.listK_bdd {L : Law} (hL : L.IsProb) (k : ℕ) {F : List ℝ≥0∞ → ℝ} {B : ℝ}
    (hF : ∀ zs, |F zs| ≤ B) : Bdd fun x ↦ L.listK k fun ys ↦ F (x :: ys) :=
  ⟨B, fun x ↦ hL.listK_abs_le k _ fun ys ↦ hF (x :: ys)⟩

/-- Lists of `k` variables with close laws. -/
theorem Law.Close.listK {L L' : Law} {η : ℝ} (h : L.Close L' η) (hL : L.IsProb) (hL' : L'.IsProb)
    {B : ℝ} : ∀ (k : ℕ) (F : List ℝ≥0∞ → ℝ), (∀ zs, |F zs| ≤ B) →
      |L.listK k F - L'.listK k F| ≤ k * (η * B)
  | 0, F, _ => by simp [Law.listK]
  | k + 1, F, hF => by
    have h1 : |L (fun x ↦ L.listK k fun ys ↦ F (x :: ys))
        - L (fun x ↦ L'.listK k fun ys ↦ F (x :: ys))| ≤ k * (η * B) :=
      hL.abs_sub_le (hL.listK_bdd k hF) (hL'.listK_bdd k hF) fun x ↦
        Law.Close.listK h hL hL' k _ fun ys ↦ hF (x :: ys)
    have h2 := h (fun x ↦ L'.listK k fun ys ↦ F (x :: ys)) B fun x ↦
      hL'.listK_abs_le k _ fun ys ↦ hF (x :: ys)
    have := abs_sub_le (L fun x ↦ L.listK k fun ys ↦ F (x :: ys))
      (L fun x ↦ L'.listK k fun ys ↦ F (x :: ys)) (L' fun x ↦ L'.listK k fun ys ↦ F (x :: ys))
    show |L (fun x ↦ L.listK k fun ys ↦ F (x :: ys))
      - L' (fun x ↦ L'.listK k fun ys ↦ F (x :: ys))| ≤ ((k + 1 : ℕ) : ℝ) * (η * B)
    push_cast
    linarith

theorem Law.sumN_eq_listK (L : Law) : ∀ (k : ℕ) (f : ℝ≥0∞ → ℝ),
    L.sumN k f = L.listK k fun zs ↦ f zs.sum
  | 0, f => by simp [Law.sumN, Law.listK]
  | k + 1, f => by
    show L (fun x ↦ L.sumN k fun y ↦ f (x + y)) = L fun x ↦ L.listK k fun ys ↦ f (x :: ys).sum
    congr 1
    funext x
    rw [Law.sumN_eq_listK L k]
    simp

theorem binE_id (s : ℝ) (n : ℕ) : binE s n (fun j ↦ (j : ℝ)) = n * s := by
  cases n with
  | zero => simp [binE]
  | succ n =>
    have := binE_mul_self s n fun _ ↦ 1
    simp only [mul_one, binE_one] at this
    rw [this]; push_cast; ring

/-- Binomial mixtures against Poisson mixtures of lists with close laws. -/
theorem binE_listK_poE {L L' : Law} {η : ℝ} (h : L.Close L' η) (hL : L.IsProb) (hL' : L'.IsProb)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {n d : ℕ} (hnd : n ≤ d) {B : ℝ}
    {F : List ℝ≥0∞ → ℝ} (hF : ∀ zs, |F zs| ≤ B) :
    |binE s n (fun k ↦ L.listK k F) - poE (d * s) fun k ↦ L'.listK k F|
      ≤ n * s * (η * B) + n * (2 * s ^ 2 * B)
        + (2 * ((d - n : ℕ) * s) * B + 2 * ((d - n : ℕ) * s) ^ 2 * B) := by
  have ha : ∀ k, |L'.listK k F| ≤ B := fun k ↦ hL'.listK_abs_le k F hF
  have h1 : |binE s n (fun k ↦ L.listK k F) - binE s n fun k ↦ L'.listK k F|
      ≤ n * s * (η * B) := by
    rw [← binE_sub, abs_le]
    have e : binE s n (fun k ↦ (k : ℝ) * (η * B)) = n * s * (η * B) := by
      rw [show (fun k : ℕ ↦ (k : ℝ) * (η * B)) = fun k : ℕ ↦ (η * B) * (k : ℝ) from
        funext fun k ↦ mul_comm _ _, binE_smul, binE_id]; ring
    have e' : binE s n (fun k ↦ -((k : ℝ) * (η * B))) = -(n * s * (η * B)) := by
      rw [show (fun k : ℕ ↦ -((k : ℝ) * (η * B))) = fun k : ℕ ↦ (-(η * B)) * (k : ℝ) from
        funext fun k ↦ by ring, binE_smul, binE_id]; ring
    constructor
    · rw [← e']
      exact binE_mono hs0 hs1 n fun k ↦ (abs_le.1 (h.listK hL hL' k F hF)).1
    · rw [← e]
      exact binE_mono hs0 hs1 n fun k ↦ (abs_le.1 (h.listK hL hL' k F hF)).2
  have h2 := binE_poE' hs0 hs1 ha n
  have h3 := poE_shift (x := n * s) (t := (d - n : ℕ) * s) (mul_nonneg (Nat.cast_nonneg _) hs0)
    (mul_nonneg (Nat.cast_nonneg _) hs0) ha
  have e3 : ((d - n : ℕ) : ℝ) * s + n * s = d * s := by
    rw [Nat.cast_sub hnd]; ring
  rw [e3] at h3
  have t1 := abs_sub_le (binE s n fun k ↦ L.listK k F) (binE s n fun k ↦ L'.listK k F)
    (poE (d * s) fun k ↦ L'.listK k F)
  have t2 := abs_sub_le (binE s n fun k ↦ L'.listK k F) (poE (n * s) fun k ↦ L'.listK k F)
    (poE (d * s) fun k ↦ L'.listK k F)
  rw [abs_sub_comm (poE (n * s) _)] at t2
  linarith

end LatinAsymptotics
