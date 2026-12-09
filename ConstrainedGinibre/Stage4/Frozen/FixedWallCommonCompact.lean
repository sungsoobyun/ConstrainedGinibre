module

public import ConstrainedGinibre.Stage4.Proofs.HardSlices

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem fixedWall_common_compact (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ)
    (hm : TracksRegularised (qWall q) m) :
    ∃ K : Set ℂ, IsCompact K ∧ (sliceLimit q).support ⊆ K ∧
      ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.HardSlices.fixedWall_common_compact q m hm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
