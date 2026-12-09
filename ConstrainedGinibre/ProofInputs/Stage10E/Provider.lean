module

public import ConstrainedGinibre.ProofInputs.Stage10E.Events
public import ConstrainedGinibre.ProofInputs.Stage10E.Normalization
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixGinibreSpectralLaw

@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre GinibrePoincare
open scoped ENNReal BigOperators
namespace Stage10E
set_option backward.isDefEq.respectTransparency false

theorem ginibreLaw : ConstrainedGinibre.GinibreEigenvalueLawPrinciple := by
  constructor
  intro n hn S hS hsym _
  classical
  let μ : Measure (Fin n → Fin n → ℂ) := matrixGaussianMeasure n
  let F : (Fin n → ℂ) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hf : Measurable F := measurable_const.indicator hS
  have hF (e : Equiv.Perm (Fin n)) (z : Fin n → ℂ) : F (z ∘ e) = F z := by
    by_cases hz : z ∈ S
    · simp [F, hz, (hsym e z).mp hz]
    · have he : z ∘ e ∉ S := fun h => hz ((hsym e z).mpr h)
      simp only [F, indicator_of_notMem hz, indicator_of_notMem he]
  have hi := matrixGaussian_symmetric_spectral_lintegral hn F hf hF
  change (∫⁻ A : Fin n → Fin n → ℂ, F (matrixMeasurableEigenvalues n A) ∂μ) = _ at hi
  have hp : MeasurableSet (matrixMeasurableEigenvalues n ⁻¹' S) := (matrixMeasurableEigenvalues_measurable n) hS
  have hpre (A : Fin n → Fin n → ℂ) : F (matrixMeasurableEigenvalues n A) =
      (matrixMeasurableEigenvalues n ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) A := by
    by_cases hx : matrixMeasurableEigenvalues n A ∈ S <;> simp [F, hx]
  calc
    ginibreMatrixLaw n (spectralEvent n S) =
        μ (matrixMeasurableEigenvalues n ⁻¹' S) := by
      rw [measure_congr (spectralEvent_ae hn hsym)]
      exact congrArg (fun ν : Measure (Fin n → Fin n → ℂ) => ν (matrixMeasurableEigenvalues n ⁻¹' S)) (matrixLaw hn).symm
    _ = ∫⁻ A, (matrixMeasurableEigenvalues n ⁻¹' S).indicator
          (fun _ => (1 : ℝ≥0∞)) A ∂μ := by
      rw [lintegral_indicator hp]
      simp
    _ = ∫⁻ A, F (matrixMeasurableEigenvalues n A) ∂μ :=
      lintegral_congr fun A => (hpre A).symm
    _ = ∫⁻ z, F z ∂ginibreMeasure n := hi
    _ = ginibreMeasure n S := by
      dsimp only [F]
      rw [lintegral_indicator hS]
      simp
    _ = _ := configurationMass hn S hS

end Stage10E
end
