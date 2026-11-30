import LatinAsymptotics.Tree.WordLaw

/-!
# Laws as positive normalised linear functionals on bounded functions
-/

open scoped ENNReal

namespace LatinAsymptotics

/-- A bounded function. -/
def Bdd {X : Type*} (f : X → ℝ) : Prop := ∃ B : ℝ, ∀ x, |f x| ≤ B

theorem Bdd.const {X : Type*} (c : ℝ) : Bdd fun _ : X ↦ c := ⟨|c|, fun _ ↦ le_rfl⟩

theorem Bdd.add {X : Type*} {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd fun x ↦ f x + g x := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  exact ⟨B + C, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB x) (hC x))⟩

theorem Bdd.const_mul {X : Type*} (c : ℝ) {f : X → ℝ} (hf : Bdd f) : Bdd fun x ↦ c * f x := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨|c| * B, fun x ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)⟩

theorem Bdd.comp {X Y : Type*} {f : X → ℝ} (hf : Bdd f) (φ : Y → X) : Bdd fun y ↦ f (φ y) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun y ↦ hB (φ y)⟩

/-- A law: a positive normalised linear functional on the bounded functions. -/
structure Law.IsProb (L : Law) : Prop where
  const : ∀ c : ℝ, L (fun _ ↦ c) = c
  add : ∀ f g : ℝ≥0∞ → ℝ, Bdd f → Bdd g → L (fun x ↦ f x + g x) = L f + L g
  smul : ∀ (c : ℝ) (f : ℝ≥0∞ → ℝ), Bdd f → L (fun x ↦ c * f x) = c * L f
  mono : ∀ f g : ℝ≥0∞ → ℝ, Bdd f → Bdd g → (∀ x, f x ≤ g x) → L f ≤ L g

namespace Law.IsProb

theorem abs_le {L : Law} (hL : L.IsProb) {f : ℝ≥0∞ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    |L f| ≤ B := by
  have hf : Bdd f := ⟨B, hB⟩
  rw [_root_.abs_le]
  constructor
  · rw [← hL.const (-B)]
    exact hL.mono _ _ (Bdd.const _) hf fun x ↦ (_root_.abs_le.1 (hB x)).1
  · rw [← hL.const B]
    exact hL.mono _ _ hf (Bdd.const _) fun x ↦ (_root_.abs_le.1 (hB x)).2

theorem dirac (a : ℝ≥0∞) : Law.IsProb fun f ↦ f a :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ h ↦ h a⟩

theorem map {L : Law} (hL : L.IsProb) (φ : ℝ≥0∞ → ℝ≥0∞) : Law.IsProb fun f ↦ L fun x ↦ f (φ x) :=
  ⟨fun c ↦ hL.const c, fun _ _ hf hg ↦ hL.add _ _ (hf.comp φ) (hg.comp φ),
    fun c _ hf ↦ hL.smul c _ (hf.comp φ),
    fun _ _ hf hg h ↦ hL.mono _ _ (hf.comp φ) (hg.comp φ) fun x ↦ h (φ x)⟩

theorem bdd_bind {K : ℝ≥0∞ → Law} (hK : ∀ x, (K x).IsProb) {f : ℝ≥0∞ → ℝ} (hf : Bdd f) :
    Bdd fun x ↦ K x f := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun x ↦ (hK x).abs_le hB⟩

theorem bind {L : Law} (hL : L.IsProb) {K : ℝ≥0∞ → Law} (hK : ∀ x, (K x).IsProb) :
    Law.IsProb fun f ↦ L fun x ↦ K x f := by
  refine ⟨fun c ↦ ?_, fun f g hf hg ↦ ?_, fun c f hf ↦ ?_, fun f g hf hg h ↦ ?_⟩
  · show L (fun x ↦ K x fun _ ↦ c) = c
    rw [show (fun x ↦ K x fun _ ↦ c) = fun _ ↦ c from funext fun x ↦ (hK x).const c]
    exact hL.const c
  · show L (fun x ↦ K x fun y ↦ f y + g y) = _
    rw [show (fun x ↦ K x fun y ↦ f y + g y) = fun x ↦ K x f + K x g from
      funext fun x ↦ (hK x).add f g hf hg]
    exact hL.add _ _ (bdd_bind hK hf) (bdd_bind hK hg)
  · show L (fun x ↦ K x fun y ↦ c * f y) = _
    rw [show (fun x ↦ K x fun y ↦ c * f y) = fun x ↦ c * K x f from
      funext fun x ↦ (hK x).smul c f hf]
    exact hL.smul c _ (bdd_bind hK hf)
  · exact hL.mono _ _ (bdd_bind hK hf) (bdd_bind hK hg) fun x ↦ (hK x).mono f g hf hg h

theorem thin {L : Law} (hL : L.IsProb) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (L.thin s).IsProb := by
  refine ⟨fun c ↦ ?_, fun f g hf hg ↦ ?_, fun c f hf ↦ ?_, fun f g hf hg h ↦ ?_⟩
  · show s * L (fun _ ↦ c) + (1 - s) * c = c
    rw [hL.const]; ring
  · show s * L (fun x ↦ f x + g x) + (1 - s) * (f 0 + g 0) = (s * L f + (1 - s) * f 0)
      + (s * L g + (1 - s) * g 0)
    rw [hL.add f g hf hg]; ring
  · show s * L (fun x ↦ c * f x) + (1 - s) * (c * f 0) = c * (s * L f + (1 - s) * f 0)
    rw [hL.smul c f hf]; ring
  · exact add_le_add (mul_le_mul_of_nonneg_left (hL.mono f g hf hg h) h0)
      (mul_le_mul_of_nonneg_left (h 0) (by linarith))

theorem sumN {L : Law} (hL : L.IsProb) : ∀ n : ℕ, (L.sumN n).IsProb
  | 0 => dirac 0
  | n + 1 => hL.bind (K := fun x f ↦ L.sumN n fun y ↦ f (x + y)) fun _ ↦ (sumN hL n).map _

end Law.IsProb

/-- The four laws of the messages are laws. -/
theorem msgLaw_isProb {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (d : ℕ) : ∀ j : ℕ,
    (msgLaw s d j).cp.IsProb ∧ (msgLaw s d j).cc.IsProb ∧ (msgLaw s d j).sp.IsProb ∧
      (msgLaw s d j).sn.IsProb
  | 0 => ⟨.dirac 1, .dirac 1, .dirac 1, .dirac 1⟩
  | j + 1 => by
    obtain ⟨hcp, hcc, hsp, hsn⟩ := msgLaw_isProb h0 h1 d j
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ((hsn.thin h0 h1).sumN (d - 1)).map _
    · exact hsp.bind (K := fun x f ↦ ((msgLaw s d j).sn.thin s).sumN (d - 2)
        fun y ↦ f (x + y)⁻¹) fun x ↦ ((hsn.thin h0 h1).sumN (d - 2)).map _
    · exact ((hcc.thin h0 h1).sumN (d - 1)).map _
    · exact hcp.bind (K := fun x f ↦ ((msgLaw s d j).cc.thin s).sumN (d - 2)
        fun y ↦ f (x + y)⁻¹) fun x ↦ ((hcc.thin h0 h1).sumN (d - 2)).map _

end LatinAsymptotics
