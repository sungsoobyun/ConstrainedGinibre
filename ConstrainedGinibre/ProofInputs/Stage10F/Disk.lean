/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
Modified for Stage 10F, December 2026. The disk law, logarithm integrability proof and imports use the pinned local library.
-/
module

public import ConstrainedGinibre.ProofInputs.Stage10F.Polar
public import ConstrainedGinibre.Stage3.Proofs.FiniteEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Tactic

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real
namespace Stage10F

def disk : Measure ℂ := ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball 0 1)
instance : IsProbabilityMeasure disk := by
  constructor
  simp [disk, Complex.volume_ball, ENNReal.ofReal_inv_of_pos Real.pi_pos, Real.pi_pos.ne',
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne']
  rw [show (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi by
    exact (@ENNReal.ofReal_coe_nnreal NNReal.pi).symm]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

theorem disk_ae : ∀ᵐ z ∂disk, ‖z‖ ≤ 1 := by
  apply Measure.ae_smul_measure (c := ENNReal.ofReal Real.pi⁻¹)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) (isOpen_ball (x := (0:ℂ)) (ε := 1)).measurableSet] with z hz
  exact (mem_ball_zero_iff.mp hz).le

theorem disk_le : disk ≤ ENNReal.ofReal Real.pi⁻¹ • volume :=
  smul_mono_right _ Measure.restrict_le_self

theorem integrableOn_neg_log_norm_sub_ball (w : ℂ) :
    IntegrableOn (fun z : ℂ ↦ -Real.log ‖w - z‖) (ball (0 : ℂ) 1) volume := by
  let R := ‖w‖ + 1
  have h : IntegrableOn (fun z : ℂ => -Real.log ‖z‖) (ball 0 R) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := R^2+1) (α := 1) (by simp) (by simp) _ (Real.measurable_log.comp continuous_norm.measurable).neg.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) (isOpen_ball (x := (0:ℂ)) (ε := R)).measurableSet,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℂ) 0)] with z hz hz0
    have ht := norm_pos_iff.mpr hz0
    have hr := mem_ball_zero_iff.mp hz
    change ‖-Real.log ‖z‖‖ ≤ (R^2+1)*‖z‖ ^ (-(1:ℝ))
    rw [Real.rpow_neg_one, Real.norm_eq_abs, abs_neg, ← div_eq_mul_inv, abs_le]
    constructor
    · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      rw [Real.log_inv] at hlog
      have h1 : ‖z‖⁻¹ ≤ (R^2+1) / ‖z‖ := by
        rw [inv_eq_one_div]; gcongr; nlinarith [sq_nonneg R]
      linarith
    · apply (le_div_iff₀ ht).mpr
      have hlog := Real.log_le_sub_one_of_pos ht
      nlinarith [mul_le_mul_of_nonneg_right hlog ht.le, sq_nonneg (R-‖z‖), mul_self_le_mul_self ht.le hr.le]
  have hpre := ((volume.measurePreserving_sub_left w).integrableOn_comp_preimage
    (Homeomorph.subLeft w).measurableEmbedding).2 h
  apply hpre.mono_set
  intro z hz
  exact mem_ball_zero_iff.mpr ((norm_sub_le w z).trans_lt (add_lt_add_right (mem_ball_zero_iff.mp hz) _))

theorem disk_integrable_log (w : ℂ) :
    Integrable (fun z : ℂ => -Real.log ‖w - z‖) disk :=
  (integrableOn_neg_log_norm_sub_ball w).integrable.smul_measure ENNReal.ofReal_ne_top

private lemma circleIntegral_neg_log_norm_sub_point {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (∫ θ in -Real.pi..Real.pi, -Real.log ‖circleMap 0 a θ - w‖) =
      2 * Real.pi * (-Real.log a - Real.posLog (a⁻¹ * ‖w‖)) := by
  have hper : Function.Periodic (fun θ ↦ -Real.log ‖circleMap 0 a θ - w‖) (2 * Real.pi) :=
    fun θ ↦ by simp [periodic_circleMap 0 a θ]
  rw [show (∫ θ in -Real.pi..Real.pi, -Real.log ‖circleMap 0 a θ - w‖) =
      ∫ θ in 0..2 * Real.pi, -Real.log ‖circleMap 0 a θ - w‖ by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using
      hper.intervalIntegral_add_eq (-Real.pi) 0,
    intervalIntegral.integral_neg,
    show (∫ θ in 0..2 * Real.pi, Real.log ‖circleMap 0 a θ - w‖) =
      (2 * Real.pi) * Real.circleAverage (fun z ↦ Real.log ‖z - w‖) 0 a by
    rw [Real.circleAverage_def, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)],
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog ha.ne', zero_sub, norm_neg]
  ring

private lemma hasDerivAt_quarter_sq_sub_half_sq_mul_log (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 - x ^ 2 * Real.log x / 2) (-(r * Real.log r)) r := by
  by_cases hr : r = 0
  · subst hr; rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦
        t⁻¹ • ((0 + t) ^ 2 / 4 - (0 + t) ^ 2 * Real.log (0 + t) / 2 -
          ((0 : ℝ) ^ 2 / 4 - (0 : ℝ) ^ 2 * Real.log 0 / 2))) =
        fun t : ℝ ↦ t / 4 - t * Real.log t / 2 := by
      ext t; by_cases ht : t = 0
      · simp [ht]
      · rw [zero_add, smul_eq_mul]; field_simp [ht]; ring
    rw [hslope]
    have hcont : Continuous fun t : ℝ ↦ t / 4 - t * Real.log t / 2 :=
      (continuous_id.div_const 4).sub (Real.continuous_mul_log.div_const 2)
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    convert (hpow.div_const 4).sub ((hpow.mul (Real.hasDerivAt_log hr)).div_const 2) using 1
    field_simp [hr]; ring

/-- Closed-form Bochner complex logarithmic potential of `TauCeti.Probability.circularLaw`:
$$\mathfrak{u}_\omega(w) = \begin{cases}
  \frac{1 - \|w\|^2}{2}, & \|w\| \le 1,\\
  -\log\|w\|, & \|w\| > 1.
\end{cases}$$ -/
theorem diskPotential (w : ℂ) :
    (∫ z, -Real.log ‖w - z‖ ∂disk) =
      if ‖w‖ ≤ 1 then (1 - ‖w‖ ^ 2) / 2 else -Real.log ‖w‖ := by
  let f : ℂ → ℝ := (Metric.ball (0 : ℂ) 1).indicator (fun z ↦ -Real.log ‖w - z‖)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_neg_log_norm_sub_ball w)
  have hpot_eq : (∫ z, -Real.log ‖w - z‖ ∂disk) =
      Real.pi⁻¹ * ∫ z : ℂ, f z ∂volume := by
    rw [disk,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le), smul_eq_mul,
      integral_indicator measurableSet_ball]
  have hpolar : ∫ z : ℂ, f z ∂volume =
      ∫ r in Set.Ioi (0 : ℝ), r • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) :=
    hf_int.integral_eq_integral_circleMap 0
  have hrad_eq : Set.EqOn
      (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ))
      ((Set.Ioo (0 : ℝ) 1).indicator fun r : ℝ ↦
        2 * Real.pi * (r * (-Real.log r - Real.posLog (r⁻¹ * ‖w‖))))
      (Set.Ioi (0 : ℝ)) := by
    intro r hr
    have hr_pos : 0 < r := hr
    by_cases hr1 : r < 1
    · have hmem : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr_pos, hr1⟩
      rw [Set.indicator_of_mem hmem]
      have hcongr : ∀ θ : ℝ, f (circleMap 0 r θ) = -Real.log ‖circleMap 0 r θ - w‖ := by
        intro θ
        have hball : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos]
          exact hr1
        dsimp only [f]
        rw [Set.indicator_of_mem hball, norm_sub_rev]
      simp_rw [hcongr]
      rw [circleIntegral_neg_log_norm_sub_point hr_pos w, smul_eq_mul]
      ring
    · push Not at hr1
      have hnotmem : r ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hr1.not_gt h.2
      rw [Set.indicator_of_notMem hnotmem]
      have hzero : ∀ θ : ℝ, f (circleMap 0 r θ) = 0 := by
        intro θ
        have hnotball : circleMap 0 r θ ∉ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr_pos, not_lt]
          exact hr1
        exact Set.indicator_of_notMem hnotball _
      simp_rw [hzero]
      simp
  rw [hpot_eq, hpolar, setIntegral_congr_fun measurableSet_Ioi hrad_eq,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioi_self), integral_const_mul, ← mul_assoc,
    show Real.pi⁻¹ * (2 * Real.pi) = 2 by field_simp [Real.pi_pos.ne'],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hlog_int : IntervalIntegrable (fun r : ℝ ↦ -(r * Real.log r)) volume 0 1 :=
    Real.continuous_mul_log.neg.intervalIntegrable 0 1
  by_cases hw0 : w = 0
  · subst hw0
    simp only [norm_zero, zero_le_one, ↓reduceIte, mul_zero, Real.posLog_zero, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hfun : (fun r : ℝ ↦ r * -Real.log r) = fun r : ℝ ↦ -(r * Real.log r) := by
      ext r; ring
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_quarter_sq_sub_half_sq_mul_log r) hlog_int]
    norm_num
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let g : ℝ → ℝ := fun r ↦ r * (-Real.log r - Real.posLog (r⁻¹ * ‖w‖))
    let g₁ : ℝ → ℝ := fun r ↦ r * (-Real.log ‖w‖)
    let g₂ : ℝ → ℝ := fun r ↦ -(r * Real.log r)
    have hg₁_int : ∀ a b : ℝ, IntervalIntegrable g₁ volume a b := fun a b ↦
      (continuous_id.mul continuous_const).intervalIntegrable a b
    have hg₂_int : ∀ a b : ℝ, IntervalIntegrable g₂ volume a b := fun a b ↦
      Real.continuous_mul_log.neg.intervalIntegrable a b
    have h_eq₁ : ∀ r : ℝ, 0 ≤ r → r ≤ ‖w‖ → g r = g₁ r := fun r hr0 hrw ↦ by
      dsimp only [g, g₁]
      rcases eq_or_lt_of_le hr0 with rfl | hr_pos
      · simp
      · have hle : 1 ≤ r⁻¹ * ‖w‖ := by
          rw [← div_eq_inv_mul, one_le_div hr_pos]; exact hrw
        rw [Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hle),
          Real.log_mul (inv_ne_zero hr_pos.ne') hw_pos.ne', Real.log_inv]
        ring
    have h_eq₂ : ∀ r : ℝ, ‖w‖ ≤ r → g r = g₂ r := fun r hwr ↦ by
      dsimp only [g, g₂]
      have hr_pos : 0 < r := hw_pos.trans_le hwr
      have hle : r⁻¹ * ‖w‖ ≤ 1 := by
        rw [← div_eq_inv_mul, div_le_one hr_pos]; exact hwr
      rw [(Real.posLog_eq_zero_iff _).mpr (by rw [abs_of_nonneg (by positivity)]; exact hle),
        sub_zero, neg_mul_eq_mul_neg]
    have hg₁_eval : ∀ a b : ℝ, ∫ r in a..b, g₁ r = (-Real.log ‖w‖) * (b ^ 2 - a ^ 2) / 2 := by
      intro a b
      dsimp only [g₁]
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    have hg₂_eval : ∀ a b : ℝ, ∫ r in a..b, g₂ r =
        (b ^ 2 / 4 - b ^ 2 * Real.log b / 2) - (a ^ 2 / 4 - a ^ 2 * Real.log a / 2) := by
      intro a b
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_quarter_sq_sub_half_sq_mul_log r) (hg₂_int a b)
    by_cases hw1 : ‖w‖ ≤ 1
    · simp only [hw1, ↓reduceIte]
      have h_int1 : IntervalIntegrable g volume 0 ‖w‖ := by
        refine (hg₁_int 0 ‖w‖).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hw_pos.le] at hr
        exact (h_eq₁ r hr.1.le hr.2).symm
      have h_int2 : IntervalIntegrable g volume ‖w‖ 1 := by
        refine (hg₂_int ‖w‖ 1).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
        rw [Set.uIoc_of_le hw1] at hr
        exact (h_eq₂ r hr.1.le).symm
      have h_i1 : ∫ r in (0 : ℝ)..‖w‖, g r = (-Real.log ‖w‖) * ‖w‖ ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := g₁) (a := 0) (b := ‖w‖) (fun r hr ↦ by
          rw [Set.uIcc_of_le hw_pos.le] at hr; exact h_eq₁ r hr.1 hr.2), hg₁_eval]
        ring
      have h_i2 : ∫ r in ‖w‖..(1 : ℝ), g r =
          1 / 4 - (‖w‖ ^ 2 / 4 - ‖w‖ ^ 2 * Real.log ‖w‖ / 2) := by
        rw [intervalIntegral.integral_congr (g := g₂) (a := ‖w‖) (b := 1) (fun r hr ↦ by
          rw [Set.uIcc_of_le hw1] at hr; exact h_eq₂ r hr.1), hg₂_eval]
        norm_num
      change 2 * (∫ r in (0 : ℝ)..1, g r) = (1 - ‖w‖ ^ 2) / 2
      rw [← intervalIntegral.integral_add_adjacent_intervals h_int1 h_int2, h_i1, h_i2]
      ring
    · push Not at hw1
      simp only [hw1.not_ge, ↓reduceIte]
      change 2 * (∫ r in (0 : ℝ)..1, g r) = -Real.log ‖w‖
      rw [intervalIntegral.integral_congr (g := g₁) (a := 0) (b := 1) (fun r hr ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hr; exact h_eq₁ r hr.1 (hr.2.trans hw1.le)), hg₁_eval]
      ring


end Stage10F
end
