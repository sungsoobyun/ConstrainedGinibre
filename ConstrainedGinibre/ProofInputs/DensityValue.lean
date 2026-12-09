module
public import ConstrainedGinibre.Stage3.Frozen.CauchyDensityPrinciple
public import ConstrainedGinibre.Stage3.Frozen.WeightedPairKernelSpec
public import ConstrainedGinibre.Stage3.Frozen.HasLogPotentialValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre
open scoped ENNReal NNReal
namespace Stage10B

theorem inv_locallyIntegrable (z : ℂ) : LocallyIntegrable (fun w : ℂ => (z-w)⁻¹) volume := by
  have hi : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp)
    · simp
    · exact ae_of_all _ fun w => by simp [Real.rpow_neg_one]
    · exact measurable_inv.aestronglyMeasurable
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℂ) z
  apply (locallyIntegrable_map_homeomorph (Homeomorph.subLeft z) (f := fun w : ℂ => w⁻¹)).mp
  change LocallyIntegrable _ (volume.map (fun w : ℂ => z - w))
  rwa [hm.map_eq]

theorem integrable_density_of_locallyIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ρ : ℂ → ℝ≥0) (hρ : BoundedCompactDensity ρ) {f : ℂ → E}
    (hf : Measurable f) (hi : LocallyIntegrable f volume) :
    Integrable f (densityMeasure ρ) := by
  obtain ⟨hmeas, hc, M, hM⟩ := hρ
  have hk := hi.integrableOn_isCompact hc
  have hfull : Integrable (fun w : ℂ => (ρ w : ℝ) • f w) volume := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport ρ)
    · apply Integrable.mono' (hk.norm.const_mul (M : ℝ))
      · exact ((NNReal.continuous_coe.measurable.comp hmeas).smul hf).aestronglyMeasurable
      · exact ae_of_all _ fun w => by
          simp only [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((abs_of_nonneg (ρ w).property).le.trans
            (show (ρ w : ℝ) ≤ (M : ℝ) from hM w)) (norm_nonneg _)
    · intro w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  exact (integrable_withDensity_iff_integrable_coe_smul hmeas).mpr
    (hfull.smul_measure ENNReal.ofReal_ne_top)

theorem cauchyValue_of_boundedCompactDensity (ρ : ℂ → ℝ≥0) (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    HasCauchyValue (densityMeasure ρ) z (∫ w in ({z}ᶜ : Set ℂ), (z - w)⁻¹ ∂densityMeasure ρ) := by
  have hI := integrable_density_of_locallyIntegrable ρ hρ
    ((measurable_const.sub measurable_id).inv) (inv_locallyIntegrable z)
  refine ⟨?_, hI.integrableOn, rfl⟩
  exact (withDensity_absolutelyContinuous _ _) (by simp [normalisedArea])

/-- Both Jordan parts of the logarithmic potential are finite at every point of the plane. -/
theorem logMass_finite (ρ : ℂ → ℝ≥0) (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    logPositiveMass (densityMeasure ρ) z < ⊤ ∧ logNegativeMass (densityMeasure ρ) z < ⊤ := by
  let μ := densityMeasure ρ
  have hsub : Continuous (fun w : ℂ => z-w) := continuous_const.sub continuous_id
  have hd := integrable_density_of_locallyIntegrable ρ hρ hsub.measurable hsub.locallyIntegrable
  have hi := integrable_density_of_locallyIntegrable ρ hρ hsub.measurable.inv (inv_locallyIntegrable z)
  have hnull : μ {z} = 0 := (cauchyValue_of_boundedCompactDensity ρ hρ z).1
  have hne : ∀ᵐ w ∂μ, z ≠ w := (measure_eq_zero_iff_ae_notMem.mp hnull).mono fun _ hw ↦ Ne.symm hw
  have cmp (w : ℂ) (h : z ≠ w) : -Real.log ‖z-w‖ ≤ ‖(z-w)⁻¹‖ ∧ Real.log ‖z-w‖ ≤ ‖z-w‖ := by
    have hp : 0 < ‖z-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at h1
    rw [norm_inv]
    constructor <;> linarith [Real.log_le_sub_one_of_pos hp]
  constructor
  · apply lt_of_le_of_lt (lintegral_mono_ae ?_) hi.hasFiniteIntegral
    filter_upwards [hne] with w hw
    rw [(weightedPairKernel_spec 0 z w).2.2 hw, EReal.real_coe_toENNReal, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (cmp w hw).1
  · apply lt_of_le_of_lt (lintegral_mono_ae ?_) hd.hasFiniteIntegral
    filter_upwards [hne] with w hw
    rw [(weightedPairKernel_spec 0 z w).2.2 hw, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (cmp w hw).2

theorem logValue_of_boundedCompactDensity (ρ : ℂ → ℝ≥0) (hρ : BoundedCompactDensity ρ) (z : ℂ) :
    ∃ u : ℝ, HasLogPotentialValue (densityMeasure ρ) z (u : EReal) := by
  obtain ⟨hp, hn⟩ := logMass_finite ρ hρ z
  let p : EReal := (logPositiveMass (densityMeasure ρ) z : EReal)
  let n : EReal := (logNegativeMass (densityMeasure ρ) z : EReal)
  refine ⟨p.toReal - n.toReal, Or.inl hp.ne, ?_⟩
  rw [EReal.coe_sub, EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hp.ne) (EReal.coe_ennreal_ne_bot _),
    EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hn.ne) (EReal.coe_ennreal_ne_bot _)]

end Stage10B
end
