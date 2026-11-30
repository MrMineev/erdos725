import LatinAsymptotics.Tree.LawProp
import LatinAsymptotics.Tree.RootLaw

/-!
# The Poisson recursion

The recursion of `msgLaw` with the binomial numbers of children replaced by Poisson numbers of
mean `lam`, and the corresponding cost at the root.
-/

open scoped ENNReal

namespace LatinAsymptotics

/-- The Poisson weights. -/
noncomputable def poW (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam) * (lam ^ k / k.factorial)

theorem poW_nonneg {lam : ℝ} (h : 0 ≤ lam) (k : ℕ) : 0 ≤ poW lam k :=
  mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg h k) (Nat.cast_nonneg _))

theorem poW_summable (lam : ℝ) : Summable (poW lam) :=
  (Real.summable_pow_div_factorial lam).mul_left _

theorem poW_tsum (lam : ℝ) : ∑' k, poW lam k = 1 := by
  unfold poW
  have h : ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) = Real.exp lam := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, h, ← Real.exp_add]
  simp

/-- The law of the sum of a Poisson number of independent variables of law `L`. -/
noncomputable def Law.poSum (lam : ℝ) (L : Law) : Law :=
  fun f ↦ ∑' k, poW lam k * L.sumN k f

/-- The law of a list of `k` independent variables of law `L`. -/
def Law.listK (L : Law) : ℕ → (List ℝ≥0∞ → ℝ) → ℝ
  | 0, F => F []
  | k + 1, F => L fun x ↦ Law.listK L k fun ys ↦ F (x :: ys)

/-- The law of a list of a Poisson number of independent variables of law `L`. -/
noncomputable def Law.poList (lam : ℝ) (L : Law) (F : List ℝ≥0∞ → ℝ) : ℝ :=
  ∑' k, poW lam k * L.listK k F

/-- The laws of the messages at height `j` on the Poisson tree. -/
noncomputable def msgLawP (lam : ℝ) : ℕ → MsgLaws
  | 0 => ⟨fun f ↦ f 1, fun f ↦ f 1, fun f ↦ f 1, fun f ↦ f 1⟩
  | j + 1 =>
    { cp := fun f ↦ (msgLawP lam j).sn.poSum lam fun y ↦ f y⁻¹
      cc := fun f ↦ (msgLawP lam j).sp fun x ↦
        (msgLawP lam j).sn.poSum lam fun y ↦ f (x + y)⁻¹
      sp := fun f ↦ (msgLawP lam j).cc.poSum lam fun y ↦ f y⁻¹
      sn := fun f ↦ (msgLawP lam j).cp fun x ↦
        (msgLawP lam j).cc.poSum lam fun y ↦ f (x + y)⁻¹ }

/-- The cost of the radius-`r` cavity rule on the Poisson tree. -/
noncomputable def costP (r m : ℕ) (ε lam : ℝ) : ℝ :=
  (msgLawP lam r).sp fun x ↦ (msgLawP lam r).sn.poList lam (rootCost m ε x)

theorem poW_mul_summable {lam : ℝ} (h : 0 ≤ lam) {a : ℕ → ℝ} {B : ℝ} (ha : ∀ k, |a k| ≤ B) :
    Summable fun k ↦ poW lam k * a k :=
  Summable.of_norm_bounded ((poW_summable lam).mul_right B) fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poW_nonneg h k)]
    exact mul_le_mul_of_nonneg_left (ha k) (poW_nonneg h k)

theorem Law.IsProb.poSum {L : Law} (hL : L.IsProb) {lam : ℝ} (h : 0 ≤ lam) :
    (L.poSum lam).IsProb := by
  have hs : ∀ {f : ℝ≥0∞ → ℝ}, Bdd f → Summable fun k ↦ poW lam k * L.sumN k f := fun hf ↦ by
    obtain ⟨B, hB⟩ := hf
    exact poW_mul_summable h fun k ↦ (hL.sumN k).abs_le hB
  refine ⟨fun c ↦ ?_, fun f g hf hg ↦ ?_, fun c f hf ↦ ?_, fun f g hf hg hfg ↦ ?_⟩
  · show ∑' k, poW lam k * L.sumN k (fun _ ↦ c) = c
    simp_rw [(hL.sumN _).const]
    rw [tsum_mul_right, poW_tsum, one_mul]
  · show ∑' k, poW lam k * L.sumN k (fun x ↦ f x + g x) = _
    simp_rw [(hL.sumN _).add f g hf hg, mul_add]
    exact (hs hf).tsum_add (hs hg)
  · show ∑' k, poW lam k * L.sumN k (fun x ↦ c * f x) = c * ∑' k, poW lam k * L.sumN k f
    simp_rw [(hL.sumN _).smul c f hf]
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by ring
  · exact (hs hf).tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
      ((hL.sumN k).mono f g hf hg hfg) (poW_nonneg h k)) (hs hg)

/-- The four Poisson laws of the messages are laws. -/
theorem msgLawP_isProb {lam : ℝ} (h : 0 ≤ lam) : ∀ j : ℕ,
    (msgLawP lam j).cp.IsProb ∧ (msgLawP lam j).cc.IsProb ∧ (msgLawP lam j).sp.IsProb ∧
      (msgLawP lam j).sn.IsProb
  | 0 => ⟨.dirac 1, .dirac 1, .dirac 1, .dirac 1⟩
  | j + 1 => by
    obtain ⟨hcp, hcc, hsp, hsn⟩ := msgLawP_isProb h j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hsn.poSum h).map _
    · exact hsp.bind (K := fun x f ↦ (msgLawP lam j).sn.poSum lam fun y ↦ f (x + y)⁻¹)
        fun x ↦ (hsn.poSum h).map _
    · exact (hcc.poSum h).map _
    · exact hcp.bind (K := fun x f ↦ (msgLawP lam j).cc.poSum lam fun y ↦ f (x + y)⁻¹)
        fun x ↦ (hcc.poSum h).map _

end LatinAsymptotics
