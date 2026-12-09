module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixGaussianMeasure
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.GinibreMassPositivity
public import ConstrainedGinibre.Stage6.Proofs.Gaussian

@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre GinibrePoincare
open scoped ENNReal BigOperators
namespace Stage10E

theorem coordinateLaw {n : ℕ} (hn : 0 < n) :
    (complexCoordinateGaussianProbability n : Measure ℂ) =
      normalisedArea.withDensity (fun z => ENNReal.ofReal ((n : ℝ) * Real.exp (-(n : ℝ) * ‖z‖ ^ 2))) := by
  rw [complexCoordinateGaussianMeasure_eq_withDensity hn, normalisedArea,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [complexCoordinateGaussianDensity, Pi.smul_apply, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / Real.pi), Complex.normSq_eq_norm_sq]
  congr 1
  ring

theorem matrixLaw {n : ℕ} (hn : 0 < n) :
    matrixGaussianMeasure n = ginibreMatrixLaw n := by
  change Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n =>
    (complexCoordinateGaussianProbability n : Measure ℂ))) = _
  simp only [coordinateLaw hn, ginibreMatrixLaw]

theorem weight_eq (n : ℕ) (z : Fin n → ℂ) :
    ConstrainedGinibre.ginibreWeight n z = vandermondeWeight z * ∏ i, Real.exp (-(n : ℝ) * ‖z i‖ ^ 2) := by
  unfold ConstrainedGinibre.ginibreWeight vandermondeWeight
  rw [Complex.normSq_eq_norm_sq, vandermonde_eq_product, norm_prod, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [norm_prod, ← Finset.prod_pow]
  apply Finset.prod_congr (by ext j; simp)
  intro j _
  rw [norm_sub_rev]

theorem rawMeasure {n : ℕ} (hn : 0 < n) :
    rawGinibreMeasure n = ENNReal.ofReal ((n : ℝ) ^ n) •
      (configArea n).withDensity (fun z => ENNReal.ofReal (ConstrainedGinibre.ginibreWeight n z)) := by
  classical
  let f (z : ℂ) := ENNReal.ofReal ((n : ℝ) * Real.exp (-(n : ℝ) * ‖z‖ ^ 2))
  have hf : Measurable f := by unfold f; fun_prop
  let : IsLocallyFiniteMeasure normalisedArea := volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  letI : SigmaFinite (normalisedArea.withDensity f) := by
    change SigmaFinite (normalisedArea.withDensity _)
    rw [← coordinateLaw hn]
    infer_instance
  have hpi : complexGaussianMeasure n =
      (configArea n).withDensity (fun z => ∏ i, f (z i)) := by
    change Measure.pi (fun _ : Fin n => (complexCoordinateGaussianProbability n : Measure ℂ)) = _
    rw [coordinateLaw hn]
    exact GinibrePoincare.Measure.pi_withDensity (fun _ : Fin n => normalisedArea)
      (fun _ => f) (fun _ => hf)
  have hv : Measurable (@vandermondeDensity n) := by
    exact measurable_vandermondeDensity
  rw [rawGinibreMeasure, hpi, ← withDensity_mul _ (by fun_prop : Measurable (fun z : Fin n → ℂ => ∏ i, f (z i))) hv,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, f, vandermondeDensity,
    ENNReal.ofReal_mul (Nat.cast_nonneg n), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, weight_eq, ENNReal.ofReal_pow (Nat.cast_nonneg n),
    ENNReal.ofReal_mul (show 0 ≤ vandermondeWeight z from Complex.normSq_nonneg _), ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  ac_rfl

end Stage10E
end
