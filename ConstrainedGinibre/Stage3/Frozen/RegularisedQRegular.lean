module

public import ConstrainedGinibre.Stage3.Proofs.Field

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedQ_regular (t : Ici (0 : ℝ)) (a : ℝ) :
    Continuous (wallPenalty t a) ∧ ContDiff ℝ 1 (regularisedQ t a) ∧
    LipschitzWith (Real.toNNReal (2 * (1 + (t : ℝ)))) (fderiv ℝ (regularisedQ t a)) ∧
    ∀ z h : ℂ, fderiv ℝ (regularisedQ t a) z h = 2 * (wallDz t a z * h).re :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.Field.regularisedQ_regular t a
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
