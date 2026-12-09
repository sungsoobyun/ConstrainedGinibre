module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Stage 6. Gaussian. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Gaussian

theorem gaussian_integral {b : ℝ} (hb : 0 < b) :
    (∫ z : ℂ, Real.exp (-b * ‖z‖ ^ 2)) = Real.pi / b := by
  simpa [Complex.finrank_real_complex] using GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) hb

theorem gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖ ^ 2)) := by
  by_contra h
  have he := gaussian_integral hb
  rw [integral_undef h] at he
  exact (div_pos Real.pi_pos hb).ne' he.symm

theorem matrix_probability (N : ℕ) (hN : 0 < N) : IsProbabilityMeasure (ginibreMatrixLaw N) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let f (z : ℂ) := (N : ℝ) * Real.exp (-(N : ℝ) * ‖z‖ ^ 2)
  have hf : Integrable f normalisedArea :=
    ((gaussian_integrable hn).const_mul (N : ℝ)).smul_measure ENNReal.ofReal_ne_top
  have he : (∫ z, f z ∂normalisedArea) = 1 := by
    rw [normalisedArea, integral_smul_measure]
    simp only [f, integral_const_mul, gaussian_integral hn, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / Real.pi), smul_eq_mul]
    field_simp [Real.pi_ne_zero, hn.ne']
  let : IsProbabilityMeasure (normalisedArea.withDensity (fun z => ENNReal.ofReal (f z))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ (fun z => mul_nonneg hn.le (Real.exp_pos _).le)), he,
      ENNReal.ofReal_one]
  unfold ginibreMatrixLaw
  infer_instance

end ConstrainedGinibre.Stage6.Proofs.Gaussian
end
