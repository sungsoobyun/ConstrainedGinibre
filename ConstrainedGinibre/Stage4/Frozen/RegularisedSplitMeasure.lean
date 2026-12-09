module

public import ConstrainedGinibre.Stage4.Proofs.Sections

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_split_measure (p : MixedWall) :
    regularisedMeasure p =
      normalisedArea.restrict (filledRegion p ∩ {z : ℂ | (p.wall : ℝ) < z.re}) +
      ENNReal.ofReal (1 / (1 - (p.strength : ℝ))) •
        normalisedArea.restrict (filledRegion p ∩ {z : ℂ | z.re < (p.wall : ℝ)}) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Sections.regularised_split_measure p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
