module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.FiniteEnergy

/-! Stage 5. Truncation. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Truncation

theorem logarithmic_truncation_error (μ : Measure ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, ∀ r : ℝ, 0 < r → μ (Metric.ball z r) ≤ ENNReal.ofReal (C * r))
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    (∫⁻ w, (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal ∂μ) ≤
      ENNReal.ofReal (C * r) := by
  have hk := Stage4.Proofs.SignedEnergy.log_cont.comp (continuous_const.prodMk continuous_id :
    Continuous (fun w : ℂ => (z,w)))
  have hc : Measurable (fun w => (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal) :=
    EReal.continuous_toENNReal.measurable.comp (hk.measurable.add measurable_const)
  rw [lintegral_eq_lintegral_measure_ofReal_le _ hc.aemeasurable]
  calc _ ≤ ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal ((C*r) * Real.exp (-t)) := by
         apply setLIntegral_mono' measurableSet_Ioi
         intro t ht
         have ht' : 0 < t := ht
         have hrad : 0 < r * Real.exp (-t) := mul_pos hr (Real.exp_pos _)
         refine (measure_mono (t := Metric.closedBall z (r*Real.exp (-t))) ?_).trans ?_
         · intro w hw
           change ENNReal.ofReal t ≤ (planeLogKernel z w + ((Real.log r : ℝ) : EReal)).toENNReal at hw
           by_cases hz : z = w
           · subst w; exact Metric.mem_closedBall_self hrad.le
           have hd := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
           rw [Stage3.Proofs.Energy.pair_off 0 hz,← EReal.coe_add,EReal.real_coe_toENNReal] at hw
           have h := (ENNReal.ofReal_le_ofReal_iff'.mp hw).resolve_right ht'.not_ge
           rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,← Real.exp_log hr,← Real.exp_add,← Real.exp_log hd]
           exact Real.exp_le_exp.mpr (by linarith)
         · rw [mul_assoc]
           apply ge_of_tendsto (x := 𝓝[>] (r*Real.exp (-t)))
             ((ENNReal.continuous_ofReal.comp ((continuous_const (y := C)).mul continuous_id)).continuousWithinAt)
           filter_upwards [self_mem_nhdsWithin] with s hs
           exact (measure_mono (Metric.closedBall_subset_ball hs)).trans (hb z s (hrad.trans hs))
       _ = _ := by
         rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).const_mul (C*r))
           (.of_forall fun t => mul_nonneg (mul_nonneg hC hr.le) (Real.exp_pos _).le),integral_const_mul,
           integral_exp_neg_Ioi_zero,mul_one]

end ConstrainedGinibre.Stage5.Proofs.Truncation
end
