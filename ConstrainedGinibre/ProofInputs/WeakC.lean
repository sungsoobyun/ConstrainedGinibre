module
public import ConstrainedGinibre.ProofInputs.PolarC
public import ConstrainedGinibre.ProofInputs.DensityC
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public noncomputable section
open MeasureTheory Set Filter Metric ConstrainedGinibre Complex
open scoped ENNReal NNReal Topology
namespace Stage10C

theorem density_finite {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) :
    IsFiniteMeasure (densityMeasure ρ) := by
  obtain ⟨R,b,hb,h⟩ := density_le_ball hρ
  constructor
  exact (h univ).trans_lt (by simp [ ENNReal.mul_lt_top hb.lt_top
    (isCompact_closedBall (0:ℂ) R).measure_lt_top])

theorem continuous_absC {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) :
    Continuous (fun z => ∫ w, ‖(z-w)⁻¹‖ ∂densityMeasure ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (shift_density hρ z)
  intro y
  rw [← integral_sub (inv_integrable hρ y).norm (inv_integrable hρ z).norm]
  refine (norm_integral_le_integral_norm _).trans (integral_mono
    (((inv_integrable hρ y).norm.sub (inv_integrable hρ z).norm).norm)
    (((inv_integrable hρ y).sub (inv_integrable hρ z)).norm) (fun w => ?_))
  exact abs_norm_sub_norm_le _ _

theorem fundamental {φ : ℂ → ℂ} (hc : HasCompactSupport φ) (hφ : ContDiff ℝ 1 φ) (z : ℂ) :
    ∫ w, (w-z)⁻¹ * dbar φ w ∂normalisedArea = -φ z := by
  have hand := hc.two_pi_inv_smul_integral_sub_inv_smul_fderiv_apply_one_add_I_smul_apply_I hφ z
  let F := fun w : ℂ => (z-w)⁻¹ • (fderiv ℝ φ w 1 + I • fderiv ℝ φ w I)
  have pt (w : ℂ) : (w-z)⁻¹ * dbar φ w = (-(2:ℂ)⁻¹) * F w := by
    simp only [F, dbar, smul_eq_mul, ← neg_sub z w, inv_neg]
    ring
  simp_rw [pt]
  rw [normalisedArea, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_const_mul,
      ← Complex.coe_smul, smul_eq_mul]
  change (2 * (Real.pi : ℂ))⁻¹ * (∫ w, F w) = φ z at hand
  rw [← hand]
  push_cast
  ring_nf

theorem weak_C {ρ : ℂ → ℝ≥0} (hρ : BoundedCompactDensity ρ) :
    HasWeakDbarOn (C ρ) (fun z => ((ρ z : ℝ) : ℂ)) univ := by
  let : IsLocallyFiniteMeasure normalisedArea := volume.isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  let := density_finite hρ
  obtain ⟨M,hM⟩ := hρ.2.2
  have hr : Measurable fun w => ((ρ w : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (NNReal.continuous_coe.measurable.comp hρ.1)
  have hloc : LocallyIntegrable (fun w => ((ρ w : ℝ) : ℂ)) normalisedArea := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply (integrableOn_const (C := (M:ℝ)) (hs := hK.measure_lt_top.ne)).mono' hr.aestronglyMeasurable
    exact ae_of_all _ fun w => by simpa using hM w
  refine ⟨(continuous_C hρ).locallyIntegrable.locallyIntegrableOn univ, hloc.locallyIntegrableOn univ, ?_⟩
  intro φ hφ hc _
  rw [Measure.restrict_univ]
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hd : Continuous (dbar φ) := by unfold dbar; fun_prop (disch := exact h1.continuous_fderiv one_ne_zero)
  have hs : HasCompactSupport (dbar φ) := by
    apply hc.mono'
    intro w hw
    by_contra hn
    exact hw (by simp [dbar, fderiv_of_notMem_tsupport ℝ hn])
  have prodI : Integrable (fun p : ℂ × ℂ => (p.1-p.2)⁻¹ * dbar φ p.1)
      (normalisedArea.prod (densityMeasure ρ)) := by
    apply (integrable_prod_iff (f := fun p : ℂ × ℂ => (p.1-p.2)⁻¹ * dbar φ p.1) (((measurable_fst.sub measurable_snd).inv.mul
      (hd.measurable.comp measurable_fst)).aestronglyMeasurable)).mpr
    refine ⟨ae_of_all _ fun z => (inv_integrable hρ z).mul_const (dbar φ z), ?_⟩
    simp_rw [norm_mul, integral_mul_const]
    exact ((continuous_absC hρ).mul hd.norm).integrable_of_hasCompactSupport hs.norm.mul_left
  calc ∫ w, C ρ w * dbar φ w ∂normalisedArea =
      ∫ w, ∫ z, (w-z)⁻¹ * dbar φ w ∂densityMeasure ρ ∂normalisedArea := by
        simp only [C, integral_mul_const]
    _ = ∫ z, ∫ w, (w-z)⁻¹ * dbar φ w ∂normalisedArea ∂densityMeasure ρ :=
        integral_integral_swap prodI
    _ = -(∫ z, φ z ∂densityMeasure ρ) := by simp_rw [fundamental hc h1, integral_neg]
    _ = _ := by
      rw [densityMeasure, integral_withDensity_eq_integral_smul hρ.1]
      rfl

theorem cauchyDensity : CauchyDensityPrinciple :=
  ⟨fun ρ hρ => ⟨C ρ, cauchy_value hρ, continuous_C hρ, weak_C hρ⟩⟩
end Stage10C
end
