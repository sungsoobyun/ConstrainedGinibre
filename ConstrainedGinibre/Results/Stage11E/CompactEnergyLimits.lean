module

public import ConstrainedGinibre.Stage4.Frozen.CompactEnergyLimits
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weak limits of probabilities eventually supported in a common compact set. -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace ConstrainedGinibre
noncomputable section

/-- Eventual support in a common compact set already forces the weak limit to be supported there. -/
public theorem compactEnergy_limits_of_eventually_supported (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ)
    (ν : ProbabilityMeasure ℂ)
    (hw : Tendsto m atTop (𝓝 ν)) (K : Set ℂ) (hK : IsCompact K)
    (hm : ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K) :
    Tendsto (fun t => (m t).prod (m t)) atTop (𝓝 (ν.prod ν)) ∧
    compactLogEnergy (ν : Measure ℂ) ≤
      Filter.liminf (fun t => compactLogEnergy (m t : Measure ℂ)) atTop ∧
    Tendsto (fun t => ∫ z, ‖z‖ ^ 2 ∂(m t : Measure ℂ)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(ν : Measure ℂ))) ∧
    quadraticWeightedEnergy 0 (ν : Measure ℂ) ≤
      Filter.liminf (fun t => quadraticWeightedEnergy 0 (m t : Measure ℂ)) atTop := by
  have hz : (fun t => (m t : Measure ℂ) Kᶜ) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [hm] with t ht
    exact measure_mono_null (compl_subset_compl.mpr ht) Measure.measure_compl_support
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hK.isClosed.isOpen_compl
  rw [Filter.liminf_congr hz,liminf_const] at h
  exact compactEnergy_limits m ν hw K hK
    (Measure.support_subset_of_isClosed hK.isClosed (nonpos_iff_eq_zero.mp h)) hm

end
end ConstrainedGinibre
