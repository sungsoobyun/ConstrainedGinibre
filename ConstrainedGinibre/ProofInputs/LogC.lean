module
public import ConstrainedGinibre.ProofInputs.DensityC
public import ConstrainedGinibre.Stage3.Frozen.NewtonianDensityPrinciple
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public noncomputable section
open MeasureTheory ConstrainedGinibre Complex Set Filter
open scoped ENNReal NNReal Topology
namespace Stage10C
def logK (z w : ℂ) : ℝ := -Real.log ‖z-w‖
def U (ρ : ℂ → ℝ≥0) (z : ℂ) : ℝ := ∫ w, logK z w ∂densityMeasure ρ
def D (c : ℂ) : ℂ →L[ℝ] ℝ := -(Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ c))
@[simp] theorem D_apply (c h : ℂ) : D c h = -(c*h).re := rfl

theorem continuous_D : Continuous D := by
  unfold D
  fun_prop

theorem kernel_deriv {z w : ℂ} (hzw : z ≠ w) :
    HasFDerivAt (fun y => logK y w) (D (z-w)⁻¹) z := by
  have hn := sub_ne_zero.mpr hzw
  have ha : HasDerivAt (fun y : ℂ => (y-w)/(z-w)) (z-w)⁻¹ z := by
    simpa using ((hasDerivAt_id z).sub_const w).div_const (z-w)
  have hl := ha.clog (by simp [hn])
  have hd := (Complex.reCLM.hasFDerivAt.comp z (hl.hasFDerivAt.restrictScalars ℝ)).neg.sub_const
    (Real.log ‖z-w‖)
  apply (hd.congr_of_eventuallyEq ?_).congr_fderiv
  · ext h
    simp [ContinuousLinearMap.comp_apply, mul_comm, hn, D]
  · filter_upwards [eventually_ne_nhds hzw] with y hy
    simp [logK, Function.comp_def, Complex.log_re,
      Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)) (norm_ne_zero_iff.mpr hn)]

theorem logK_integrable {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    Integrable (logK z) (densityMeasure ρ) := by
  have subc : Continuous (fun w : ℂ => z-w) := continuous_const.sub continuous_id
  have hd := Stage10B.integrable_density_of_locallyIntegrable ρ hρ subc.measurable subc.locallyIntegrable
  apply (hd.norm.add (inv_integrable hρ z).norm).mono'
  · exact (Real.measurable_log.comp subc.norm.measurable).neg.aestronglyMeasurable
  · apply ae_of_all
    intro w
    by_cases e : z = w
    · simp [e, logK]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    have h₁ := Real.log_le_sub_one_of_pos hp
    have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h₂
    simp only [logK, Real.norm_eq_abs, abs_neg, Pi.add_apply, norm_inv]
    apply abs_le.mpr
    constructor <;> linarith [inv_nonneg.mpr hp.le]

theorem log_value {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    HasLogPotentialValue (densityMeasure ρ) z (U ρ z : EReal) := by
  obtain ⟨hp,hn⟩ := Stage10B.logMass_finite ρ hρ z
  have hne := measure_eq_zero_iff_ae_notMem.mp (cauchy_value hρ z).1
  have ha : ∀ᵐ w ∂densityMeasure ρ, planeLogKernel z w = (logK z w : EReal) := by
    filter_upwards [hne] with w hw
    exact (weightedPairKernel_spec 0 z w).2.2 (Ne.symm hw)
  have p : logPositiveMass (densityMeasure ρ) z = ∫⁻ w, ENNReal.ofReal (logK z w) ∂densityMeasure ρ :=
    lintegral_congr_ae (ha.mono fun w hw => by simp only [hw, EReal.real_coe_toENNReal])
  have n : logNegativeMass (densityMeasure ρ) z = ∫⁻ w, ENNReal.ofReal (-logK z w) ∂densityMeasure ρ :=
    lintegral_congr_ae (ha.mono fun w hw => by simp only [hw, ← EReal.coe_neg, EReal.real_coe_toENNReal])
  refine ⟨Or.inl hp.ne, ?_⟩
  rw [U, integral_eq_lintegral_pos_part_sub_lintegral_neg_part (logK_integrable hρ z), ← p, ← n, EReal.coe_sub]
  rw [EReal.coe_ennreal_toReal hp.ne, EReal.coe_ennreal_toReal hn.ne]
end Stage10C
end
