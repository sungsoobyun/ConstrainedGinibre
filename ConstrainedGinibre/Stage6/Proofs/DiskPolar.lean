module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-! Stage 6. DiskPolar. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.DiskPolar

open Metric Real
open scoped Interval

theorem angle_interval (f : ℂ → ℝ) (r : ℝ) :
    (∫ t in Ioo (-Real.pi) Real.pi, f (circleMap 0 r t)) = (2*Real.pi) * circleAverage f 0 r := by
  have h := circleAverage_eq_integral_add (f := f) (c := 0) (R := r) (-Real.pi)
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ))] at h
  rw [zero_add, show 2*Real.pi + -Real.pi = Real.pi by ring, smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at h
  rw [h]
  field_simp

theorem polar_circle (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]

theorem integral_disk (f : ℂ → ℝ) (hm : Measurable f) (hf : Integrable f circularLaw) :
    (∫ z, f z ∂circularLaw) = 2 * ∫ r in (0:ℝ)..1, r * circleAverage f 0 r := by
  let D := closedBall (0:ℂ) 1
  let F := D.indicator f
  let T := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  let G (p : ℝ × ℝ) := p.1 * F (Complex.polarCoord.symm p)
  have hD : MeasurableSet D := isClosed_closedBall.measurableSet
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  have hμ : circularLaw = ENNReal.ofReal (1/Real.pi) • (volume : Measure ℂ).restrict D := by
    rw [circularLaw, normalisedArea, Measure.restrict_smul]
  have hf' : IntegrableOn f D := by
    rw [hμ] at hf
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top).mp hf
  have hF : Integrable F := hf'.integrable_indicator hD
  have hG : IntegrableOn G T := by
    constructor
    · apply Measurable.aestronglyMeasurable
      exact measurable_fst.mul ((hm.indicator hD).comp (by rw [show (Complex.polarCoord.symm : (ℝ × ℝ) → ℂ) = fun p => circleMap 0 p.1 p.2 from funext polar_circle]; unfold circleMap; fun_prop))
    · rw [hasFiniteIntegral_iff_eNorm]
      have h := hF.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_eNorm, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target] at h
      apply lt_of_eq_of_lt _ h
      apply setLIntegral_congr_fun hT
      intro p hp
      simp only [G, eNorm_mul, Real.eNorm_eq_ofReal (le_of_lt hp.1), smul_eq_mul]
  have hg (r : ℝ) (hr : 0 < r) :
      (∫ t in Ioo (-Real.pi) Real.pi, G (r,t)) =
        (Iic 1).indicator (fun x => (2*Real.pi)*(x * circleAverage f 0 x)) r := by
    have hnorm (t : ℝ) : Complex.polarCoord.symm (r,t) ∈ D ↔ r ≤ 1 := by
      simp [D, Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases h : r ≤ 1
    · rw [indicator_of_mem h]
      have he (t : ℝ) : G (r,t) = r * f (circleMap 0 r t) := by
        change r * D.indicator f (Complex.polarCoord.symm (r,t)) = _
        rw [indicator_of_mem ((hnorm t).mpr h), polar_circle]
      simp_rw [he]
      rw [integral_const_mul, angle_interval]
      ring
    · rw [indicator_of_notMem h]
      simp only [G,F,indicator_of_notMem (fun hh => h ((hnorm _).mp hh)), mul_zero, integral_zero]
  rw [hμ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 1/Real.pi), smul_eq_mul,
    ← integral_indicator hD, ← Complex.integral_comp_polarCoord_symm]
  change 1/Real.pi * (∫ p in T, G p) = _
  rw [show T = Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl, Measure.volume_eq_prod, setIntegral_prod _ (by simpa only [← Measure.volume_eq_prod] using hG),
    setIntegral_congr_fun (s := Ioi (0:ℝ)) (f := fun r => ∫ t in Ioo (-Real.pi) Real.pi, G (r,t)) (g := (Iic (1:ℝ)).indicator (fun r => (2*Real.pi)*(r*circleAverage f 0 r))) measurableSet_Ioi (fun r hr => hg r hr), setIntegral_indicator measurableSet_Iic]
  rw [show Ioi (0:ℝ) ∩ Iic 1 = Ioc 0 1 from rfl, integral_const_mul, intervalIntegral.integral_of_le zero_le_one]
  field_simp

end ConstrainedGinibre.Stage6.Proofs.DiskPolar
end
