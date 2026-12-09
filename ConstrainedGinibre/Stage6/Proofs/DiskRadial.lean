module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Stage 6. DiskRadial. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.DiskRadial

open Real
open scoped Interval

def profile (d : ℝ) : ℝ := (1 - (min d 1)^2)/2 - Real.log (max d 1)

theorem profile_cont : Continuous profile := by
  unfold profile
  fun_prop (disch := intro x; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')

theorem angular (z : ℂ) {r : ℝ} (hr : 0 < r) :
    circleAverage (fun w : ℂ => Real.log ‖w-z‖) 0 r = Real.log (max r ‖z‖) := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hr.ne']
  simp only [zero_sub, norm_neg, inv_mul_eq_div]
  by_cases h : ‖z‖ ≤ r
  · rw [max_eq_left h, (Real.posLog_eq_zero_iff _).mpr (by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hr.le)]; exact (div_le_one hr).mpr h), add_zero]
  · have hz := lt_of_not_ge h
    rw [max_eq_right hz.le, Real.posLog_eq_log (by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hr.le)]; exact (one_le_div hr).mpr hz.le),
      Real.log_div (hr.trans hz).ne' hr.ne']
    ring

theorem integral_rlog {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ r in a..b, r * Real.log r) =
      (b*(b*Real.log b)/2 - b^2/4) - (a*(a*Real.log a)/2 - a^2/4) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact ((continuous_id.mul Real.continuous_mul_log).div_const 2 |>.sub ((continuous_id.pow 2).div_const 4)).continuousOn
  · intro r hr
    have h := ((((hasDerivAt_id r).mul (Real.hasDerivAt_mul_log (ha.trans_lt hr.1).ne')).div_const 2).sub ((hasDerivAt_pow 2 r).div_const 4))
    convert h using 1 <;> first | rfl | (ext x; dsimp; ring) | (simp; ring)
  · exact Real.continuous_mul_log.intervalIntegrable _ _

theorem integral_const_log (d a b : ℝ) :
    (∫ r in a..b, r * Real.log d) = (b^2-a^2)/2 * Real.log d := by
  rw [intervalIntegral.integral_mul_const, integral_id]

theorem radial (d : ℝ) (hd : 0 ≤ d) :
    -(2 * ∫ r in (0:ℝ)..1, r * Real.log (max r d)) = profile d := by
  by_cases h : d ≤ 1
  · have hl : Set.EqOn (fun r => r * Real.log (max r d)) (fun r => r * Real.log d) (uIcc 0 d) := by
      intro r hr
      rw [uIcc_of_le hd] at hr
      simp [max_eq_right hr.2]
    have hr : Set.EqOn (fun r => r * Real.log (max r d)) (fun r => r * Real.log r) (uIcc d 1) := by
      intro r hr
      rw [uIcc_of_le h] at hr
      simp [max_eq_left hr.1]
    have il : IntervalIntegrable (fun r => r * Real.log (max r d)) volume 0 d :=
      ((continuous_id.mul continuous_const).intervalIntegrable 0 d).congr (fun x hx => (hl (uIoc_subset_uIcc hx)).symm)
    have ir : IntervalIntegrable (fun r => r * Real.log (max r d)) volume d 1 :=
      (Real.continuous_mul_log.intervalIntegrable d 1).congr (fun x hx => (hr (uIoc_subset_uIcc hx)).symm)
    rw [← intervalIntegral.integral_add_adjacent_intervals il ir, intervalIntegral.integral_congr hl,
      intervalIntegral.integral_congr hr, integral_const_log, integral_rlog hd h, profile, min_eq_left h, max_eq_right h]
    simp
    ring
  · have k := (lt_of_not_ge h).le
    rw [intervalIntegral.integral_congr (g := fun r : ℝ => r * Real.log d) (by
      intro r hr
      rw [uIcc_of_le zero_le_one] at hr
      simp [max_eq_right (hr.2.trans k)]), integral_const_log, profile, min_eq_right k, max_eq_left k]
    ring

end ConstrainedGinibre.Stage6.Proofs.DiskRadial
end
