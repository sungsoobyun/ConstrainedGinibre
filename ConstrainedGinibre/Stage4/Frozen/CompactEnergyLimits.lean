module

public import ConstrainedGinibre.Stage4.Proofs.LowerSemicontinuity

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem compactEnergy_limits (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hw : Tendsto m atTop (𝓝 ν)) (K : Set ℂ) (hK : IsCompact K)
    (hν : (ν : Measure ℂ).support ⊆ K) (hm : ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K) :
    Tendsto (fun t => (m t).prod (m t)) atTop (𝓝 (ν.prod ν)) ∧
    compactLogEnergy (ν : Measure ℂ) ≤ Filter.liminf (fun t => compactLogEnergy (m t : Measure ℂ)) atTop ∧
    Tendsto (fun t => ∫ z, ‖z‖ ^ 2 ∂(m t : Measure ℂ)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(ν : Measure ℂ))) ∧
    quadraticWeightedEnergy 0 (ν : Measure ℂ) ≤
      Filter.liminf (fun t => quadraticWeightedEnergy 0 (m t : Measure ℂ)) atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.LowerSemicontinuity.compactEnergy_limits m ν hw K hK hν hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
