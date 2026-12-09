module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.WeakCalculus
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.DifferenceQuotient

/- Adapted from the real-valued translation argument of Mathlib.Analysis.Calculus.Rademacher
   (copyright 2023 Sébastien Gouëzel, Apache License 2.0). The functions here are complex-valued and their
   real differentiability almost everywhere is supplied by the application. -/
open Metric WeakCalculus
variable {f g : ℂ → ℂ} {C D : ℝ≥0}

theorem difference_limit
    (hD : ∀ᵐ x ∂normalisedArea, DifferentiableAt ℝ f x) (hf : LipschitzWith C f) (hg : Integrable g normalisedArea) (v : ℂ) :
    Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂normalisedArea) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ f x v * g x ∂normalisedArea)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ (C * ‖v‖) * ‖g x‖)
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub _ hf.continuous.measurable.aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    exact hf.continuous.measurable.comp_aemeasurable' (aemeasurable_id'.add_const _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x
    calc ‖t⁻¹ • (f (x + t • v) - f x) * g x‖
      = (t⁻¹ * ‖f (x + t • v) - f x‖) * ‖g x‖ := by simp [norm_mul,norm_smul,abs_of_nonneg ht.le]
    _ ≤ (t⁻¹ * (C * ‖(x + t • v) - x‖)) * ‖g x‖ := by
      gcongr; exact LipschitzWith.norm_sub_le hf (x + t • v) x
    _ = (C * ‖v‖) * ‖g x‖ := by simp [field, norm_smul, abs_of_nonneg ht.le]
  · exact hg.norm.const_mul _
  · filter_upwards [hD] with x hx
    exact (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.mul tendsto_const_nhds

theorem compact_difference_limit
    (hD : ∀ᵐ x ∂normalisedArea, DifferentiableAt ℝ f x) (hf : LipschitzWith C f) (h'f : HasCompactSupport f) (hg : Continuous g) (v : ℂ) :
    Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂normalisedArea) (𝓝[>] 0)
      (𝓝 (∫ x, fderiv ℝ f x v * g x ∂normalisedArea)) := by
  let K := cthickening (‖v‖) (tsupport f)
  have K_compact : IsCompact K := IsCompact.cthickening h'f
  apply tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun x ↦ (C * ‖v‖) * ‖g x‖))
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub _ hf.continuous.measurable.aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    exact hf.continuous.measurable.comp_aemeasurable' (aemeasurable_id'.add_const _)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have t_pos : 0 < t := ht.1
    filter_upwards with x
    by_cases hx : x ∈ K
    · calc ‖t⁻¹ • (f (x + t • v) - f x) * g x‖
        = (t⁻¹ * ‖f (x + t • v) - f x‖) * ‖g x‖ := by simp [norm_mul,norm_smul,abs_of_nonneg t_pos.le]
      _ ≤ (t⁻¹ * (C * ‖(x + t • v) - x‖)) * ‖g x‖ := by
        gcongr; exact LipschitzWith.norm_sub_le hf (x + t • v) x
      _ = (C * ‖v‖) * ‖g x‖ := by simp [field, norm_smul, abs_of_nonneg t_pos.le]
      _ = K.indicator (fun x ↦ (C * ‖v‖) * ‖g x‖) x := by rw [indicator_of_mem hx]
    · have A : f x = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        exact self_subset_cthickening _ (subset_tsupport _ hx)
      have B : f (x + t • v) = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        apply mem_cthickening_of_dist_le _ _ (‖v‖) (tsupport f) (subset_tsupport _ hx)
        simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg t_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      simp only [B, A, _root_.sub_self, smul_zero, zero_mul, norm_zero]
      exact indicator_nonneg (fun y _hy ↦ by positivity) _
  · rw [integrable_indicator_iff K_compact.measurableSet]
    exact ContinuousOn.integrableOn_compact K_compact (by fun_prop)
  · filter_upwards [hD] with x hx
    exact (hx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.mul tendsto_const_nhds

/-- Integration by parts formula for the line derivative of Lipschitz functions, assuming one of
them is compactly supported. -/
theorem directional_parts
    (hD : ∀ᵐ x ∂normalisedArea, DifferentiableAt ℝ f x) (hf : LipschitzWith C f) (hE : Differentiable ℝ g) (hg : LipschitzWith D g) (h'g : HasCompactSupport g) (v : ℂ) :
    ∫ x, fderiv ℝ f x v * g x ∂normalisedArea = ∫ x, fderiv ℝ g x (-v) * f x ∂normalisedArea := by
  /- Write down the line derivative as the limit of `(f (x + t v) - f x) / t` and
  `(g (x - t v) - g x) / t`, and therefore the integrals as limits of the corresponding integrals
  thanks to the dominated convergence theorem. At fixed positive `t`, the integrals coincide
  (with the change of variables `y = x + t v`), so the limits also coincide. -/
  have A : Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂normalisedArea) (𝓝[>] 0)
              (𝓝 (∫ x, fderiv ℝ f x v * g x ∂normalisedArea)) :=
    difference_limit
      hD hf (hg.continuous.integrable_of_hasCompactSupport h'g) v
  have B : Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (g (x + t • (-v)) - g x)) * f x ∂normalisedArea) (𝓝[>] 0)
              (𝓝 (∫ x, fderiv ℝ g x (-v) * f x ∂normalisedArea)) :=
    compact_difference_limit (ae_of_all _ hE) hg h'g hf.continuous (-v)
  suffices S1 : ∀ (t : ℝ), ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂normalisedArea =
                            ∫ x, (t⁻¹ • (g (x + t • (-v)) - g x)) * f x ∂normalisedArea by
    simp only [S1] at A; exact tendsto_nhds_unique A B
  intro t
  suffices S2 : ∫ x, (f (x + t • v) - f x) * g x ∂normalisedArea = ∫ x, f x * (g (x + t • (-v)) - g x) ∂normalisedArea by
    simp only [Complex.real_smul] at S2
    simp only [Complex.real_smul, mul_assoc, integral_const_mul, S2, mul_comm (f _)]
  have S3 : ∫ x, f (x + t • v) * g x ∂normalisedArea = ∫ x, f x * g (x + t • (-v)) ∂normalisedArea := by
    rw [← integral_add_right_eq_self _ (t • (-v))]; simp
  simp_rw [_root_.sub_mul, _root_.mul_sub]
  rw [integral_sub, integral_sub, S3]
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (hg.continuous.comp (continuous_add_const _))
    · exact (h'g.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport h'g.mul_left
  · apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.continuous.comp (continuous_add_const _)).mul hg.continuous
    · exact h'g.mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport h'g.mul_left

end ConstrainedGinibre.Stage3.Proofs.DifferenceQuotient
end
