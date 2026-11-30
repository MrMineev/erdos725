import LatinAsymptotics.Tree.Laws

/-!
# Images of the laws of the parents

Pushing the law of a parent forward, and replacing the marks of the children by their images,
both amount to changing the mark map `g`.
-/

open MeasureTheory
open scoped ENNReal

namespace LatinAsymptotics

variable {E E' E'' : Type*} [MeasurableSpace E] [MeasurableSpace E'] [MeasurableSpace E'']

theorem parentU_map (lam : ℝ) (κD : Measure E) {g : ∀ k, (Fin k → E) → E'}
    (hg : ∀ k, Measurable (g k)) {φ : E' → E''} (hφ : Measurable φ) :
    (parentU lam κD g).map φ = parentU lam κD fun k y ↦ φ (g k y) := by
  unfold parentU
  rw [Measure.map_sum hφ.aemeasurable]
  congr 1
  funext k
  rw [Measure.map_smul, Measure.map_map hφ (hg k)]
  rfl

theorem parentD_map (lam : ℝ) (κU κD : Measure E) {g : ∀ k, (Fin k → E) → E'}
    (hg : ∀ k, Measurable (g k)) {φ : E' → E''} (hφ : Measurable φ) :
    (parentD lam κU κD g).map φ = parentD lam κU κD fun k y ↦ φ (g k y) := by
  unfold parentD
  rw [Measure.map_sum hφ.aemeasurable]
  congr 1
  funext k
  have hm : Measurable fun p : E × (Fin k → E) ↦ g (k + 1) (Fin.cons p.1 p.2) :=
    (hg _).comp (measurable_finCons k)
  rw [Measure.map_smul, Measure.map_map hφ hm]
  rfl

theorem iid_map (κ : Measure E) [IsProbabilityMeasure κ] {ψ : E → E'} (hψ : Measurable ψ)
    (k : ℕ) : iid (κ.map ψ) k = (iid κ k).map fun y i ↦ ψ (y i) := by
  have : IsProbabilityMeasure (κ.map ψ) := Measure.isProbabilityMeasure_map hψ.aemeasurable
  unfold iid
  rw [Measure.pi_map_pi (μ := fun _ : Fin k ↦ κ) (f := fun _ ↦ ψ) fun _ ↦ hψ.aemeasurable]

theorem parentU_of_map (lam : ℝ) (κD : Measure E) [IsProbabilityMeasure κD] {ψ : E → E'}
    (hψ : Measurable ψ) {g : ∀ k, (Fin k → E') → E''} (hg : ∀ k, Measurable (g k)) :
    parentU lam (κD.map ψ) g = parentU lam κD fun k y ↦ g k fun i ↦ ψ (y i) := by
  unfold parentU
  congr 1
  funext k
  have hpi : Measurable fun y : Fin k → E ↦ fun i ↦ ψ (y i) :=
    measurable_pi_lambda _ fun i ↦ hψ.comp (measurable_pi_apply i)
  rw [iid_map κD hψ, Measure.map_map (hg k) hpi]
  rfl

theorem parentD_of_map (lam : ℝ) (κU κD : Measure E) [IsProbabilityMeasure κU]
    [IsProbabilityMeasure κD] {ψ : E → E'} (hψ : Measurable ψ) {g : ∀ k, (Fin k → E') → E''}
    (hg : ∀ k, Measurable (g k)) :
    parentD lam (κU.map ψ) (κD.map ψ) g
      = parentD lam κU κD fun k y ↦ g k fun i ↦ ψ (y i) := by
  unfold parentD
  congr 1
  funext k
  have hpi : Measurable fun y : Fin k → E ↦ fun i ↦ ψ (y i) :=
    measurable_pi_lambda _ fun i ↦ hψ.comp (measurable_pi_apply i)
  have hm : Measurable fun p : E' × (Fin k → E') ↦ g (k + 1) (Fin.cons p.1 p.2) :=
    (hg _).comp (measurable_finCons k)
  rw [iid_map κD hψ, Measure.map_prod_map _ _ hψ hpi, Measure.map_map hm (hψ.prodMap hpi)]
  congr 2
  funext p
  simp only [Function.comp_apply, Prod.map]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

end LatinAsymptotics
