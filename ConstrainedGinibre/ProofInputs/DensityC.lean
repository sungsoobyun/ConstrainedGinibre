module
public import ConstrainedGinibre.ProofInputs.ShiftC
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public noncomputable section
open MeasureTheory Set Filter Metric ConstrainedGinibre
open scoped ENNReal NNReal Topology
namespace Stage10C

def C (ρ : ℂ → ℝ≥0) (z : ℂ) : ℂ := ∫ w, (z-w)⁻¹ ∂densityMeasure ρ

theorem inv_integrable {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    Integrable (fun w : ℂ => (z-w)⁻¹) (densityMeasure ρ) :=
  Stage10B.integrable_density_of_locallyIntegrable ρ hρ
    ((measurable_const.sub measurable_id).inv) (Stage10B.inv_locallyIntegrable z)

theorem cauchy_value {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    HasCauchyValue (densityMeasure ρ) z (C ρ z) := by
  have h := Stage10B.cauchyValue_of_boundedCompactDensity ρ hρ z
  refine ⟨h.1, h.2.1, ?_⟩
  unfold C
  rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp h.1)]

theorem density_le_ball {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) :
    ∃ (R : ℝ) (b : ℝ≥0∞), b ≠ ⊤ ∧ densityMeasure ρ ≤ b • volume.restrict (closedBall (0:ℂ) R) := by
  obtain ⟨_, hc, M, hM⟩ := hρ
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0:ℂ)
  let K := closedBall (0:ℂ) R
  use R, (M : ℝ≥0∞) * ENNReal.ofReal (1 / Real.pi)
  refine ⟨by finiteness, ?_⟩
  unfold densityMeasure
  calc normalisedArea.withDensity (fun w => (ρ w : ℝ≥0∞))
      ≤ normalisedArea.withDensity (K.indicator (fun _ => (M : ℝ≥0∞))) := by
        apply withDensity_mono
        apply ae_of_all
        intro w
        by_cases hw : w ∈ K
        · simpa [hw] using hM w
        · simp [hw, image_eq_zero_of_notMem_tsupport (fun h => hw (hR h))]
    _ = _ := by rw [withDensity_indicator measurableSet_closedBall, withDensity_const,
      normalisedArea, Measure.restrict_smul, smul_smul]

theorem shift_density {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    Tendsto (fun y => ∫ w, ‖(y-w)⁻¹ - (z-w)⁻¹‖ ∂densityMeasure ρ) (𝓝 z) (𝓝 0) := by
  obtain ⟨R,b,hb,hbound⟩ := density_le_ball hρ
  have h := tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall (tendsto_id (x := 𝓝 z)) 0 R
  have eqn (y w : ℂ) : ‖(w-y)⁻¹-(w-z)⁻¹‖ = ‖(y-w)⁻¹-(z-w)⁻¹‖ := by
    rw [← neg_sub y w, ← neg_sub z w, inv_neg, inv_neg, neg_sub_neg, norm_sub_rev]
  simp_rw [eqn] at h
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ (by simpa using h.const_mul b.toReal)
  intro y
  have hi := (((Stage10B.inv_locallyIntegrable y).integrableOn_isCompact (isCompact_closedBall 0 R)).sub
    ((Stage10B.inv_locallyIntegrable z).integrableOn_isCompact (isCompact_closedBall 0 R))).norm
  have hi' := hi.smul_measure hb
  simpa [integral_smul_measure, smul_eq_mul] using
    (integral_mono_measure hbound (ae_of_all _ fun w => norm_nonneg ((y-w)⁻¹-(z-w)⁻¹)) hi')

theorem continuous_C {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) : Continuous (C ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (shift_density hρ z)
  intro y
  unfold C
  rw [← integral_sub (inv_integrable hρ y) (inv_integrable hρ z)]
  exact norm_integral_le_integral_norm _

end Stage10C
end
