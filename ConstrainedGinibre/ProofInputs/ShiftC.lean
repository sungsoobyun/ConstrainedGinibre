/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
/- Modified excerpts for Stage 10C, TauCeti d91980bdc255e6e50506be147ad9bcb88eb9fcc0; see LICENSE.TauCeti. -/
public import ConstrainedGinibre.ProofInputs.DensityValue
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal Topology
namespace MeasureTheory
namespace Lp
variable {E F : Type*} [Add E] [MeasurableSpace E] [TopologicalSpace E] [ContinuousAdd E]
  [BorelSpace E] [R1Space E] [NormedAddCommGroup F] {mu : Measure E} [mu.IsAddRightInvariant]
  [mu.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure mu] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Translation of a fixed `Lᵖ` class depends continuously on the translation parameter when
`p < ∞`. -/
theorem continuous_compMeasurePreserving_add_right (hp : p ≠ ∞) (f : Lp F p mu) :
    Continuous fun h : E ↦ compMeasurePreserving (· + h) (measurePreserving_add_right mu h) f := by
  let T : E → C(E, E) := fun h ↦ ⟨(· + h), by fun_prop⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <| by
    dsimp only [T, Function.uncurry_apply_pair, ContinuousMap.coe_mk]
    fun_prop
  exact continuous_const.compMeasurePreservingLp hT
    (fun h ↦ measurePreserving_add_right mu h) hp
end Lp

/-- Translation is continuous in the `L¹` distance from a fixed translate. -/
theorem Integrable.continuous_integral_norm_translate_sub
    {G E : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] {μ : Measure G} [μ.IsAddRightInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {k : G → E} (hk : Integrable k μ) (b : G) :
    Continuous (fun c : G ↦ ∫ z : G, ‖k (z - c) - k (z - b)‖ ∂μ) := by
  let f : G → Lp E 1 μ := fun c ↦
    Lp.compMeasurePreserving (· + -c) (measurePreserving_add_right μ (-c)) (hk.toL1 k)
  have hf : Continuous f :=
    (Lp.continuous_compMeasurePreserving_add_right (by simp) (hk.toL1 k)).comp continuous_neg
  have hae (c : G) : f c =ᵐ[μ] fun z ↦ k (z - c) := by
    simpa only [f, sub_eq_add_neg, Function.comp_def] using
      (Lp.coeFn_compMeasurePreserving (hk.toL1 k) (measurePreserving_add_right μ (-c))).trans
        ((measurePreserving_add_right μ (-c)).quasiMeasurePreserving.ae_eq_comp hk.coeFn_toL1)
  have heq (c : G) : ‖f c - f b‖ = ∫ z : G, ‖k (z - c) - k (z - b)‖ ∂μ := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae
      (((Lp.coeFn_sub (f c) (f b)).trans ((hae c).sub (hae b))).fun_comp (fun x : E ↦ ‖x‖))
  exact ((hf.sub continuous_const).norm).congr heq

/-- Convergent shifts of an integrable function converge in `L¹`. -/
theorem Integrable.tendsto_integral_norm_translate_sub
    {G E α : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] {μ : Measure G} [μ.IsAddRightInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {k : G → E} (hk : Integrable k μ) {c : α → G} {b : G} {l : Filter α}
    (hc : Filter.Tendsto c l (nhds b)) :
    Filter.Tendsto (fun a ↦ ∫ z : G, ‖k (z - c a) - k (z - b)‖ ∂μ) l (nhds 0) := by
  simpa only [Function.comp_def, sub_self, norm_zero, integral_zero] using
    (hk.continuous_integral_norm_translate_sub b).continuousAt.tendsto.comp hc
end MeasureTheory
namespace Stage10C
def truncatedCauchyKernel (R : ℝ) : ℂ → ℂ := (closedBall 0 R).indicator (fun z ↦ z⁻¹)

/-- The cutoff kernel is the indicator of the reciprocal on its closed disk. -/
theorem truncatedCauchyKernel_def (R : ℝ) :
    truncatedCauchyKernel R = (closedBall 0 R).indicator (fun z ↦ z⁻¹) := (rfl)

/-- The truncated Cauchy kernel is measurable. -/
theorem measurable_truncatedCauchyKernel (R : ℝ) : Measurable (truncatedCauchyKernel R) :=
  measurable_id.inv.indicator isClosed_closedBall.measurableSet

/-- The truncated Cauchy kernel is integrable. -/
theorem integrable_truncatedCauchyKernel (R : ℝ) : Integrable (truncatedCauchyKernel R) :=
  (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
    (((Stage10B.inv_locallyIntegrable 0).neg.congr (ae_of_all _ fun x => by simp)).integrableOn_isCompact (isCompact_closedBall 0 R))

theorem tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall {ι : Type*} {l : Filter ι}
    {wn : ι → ℂ} {w : ℂ} (hw : Tendsto wn l (𝓝 w)) (c : ℂ) (R : ℝ) :
    Tendsto (fun n ↦ ∫ z in closedBall c R, ‖(z - wn n)⁻¹ - (z - w)⁻¹‖) l (𝓝 0) := by
  let T := ‖c‖ + R + ‖w‖ + 1
  have hk := integrable_truncatedCauchyKernel T
  have hlim := hk.tendsto_integral_norm_translate_sub hw
  apply squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    hlim
  filter_upwards [hw.eventually (ball_mem_nhds w zero_lt_one)] with n hn
  have hnNorm : ‖wn n‖ ≤ ‖w‖ + 1 := norm_le_norm_add_const_of_dist_le (mem_ball.mp hn).le
  have heq : (∫ z in closedBall c R, ‖(z - wn n)⁻¹ - (z - w)⁻¹‖) =
      ∫ z in closedBall c R, ‖truncatedCauchyKernel T (z - wn n) -
        truncatedCauchyKernel T (z - w)‖ := by
    apply setIntegral_congr_fun isClosed_closedBall.measurableSet
    intro z hz
    have hzNorm : ‖z‖ ≤ ‖c‖ + R := norm_le_norm_add_const_of_dist_le (mem_closedBall.mp hz)
    have hzn : z - wn n ∈ closedBall 0 T :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le z (wn n)).trans (by dsimp [T]; linarith))
    have hzw : z - w ∈ closedBall 0 T :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le z w).trans (by dsimp [T]; linarith))
    simp only [truncatedCauchyKernel_def, Set.indicator_of_mem hzn, Set.indicator_of_mem hzw]
  rw [heq]
  exact setIntegral_le_integral ((hk.comp_sub_right (wn n)).sub (hk.comp_sub_right w)).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
end Stage10C
end
