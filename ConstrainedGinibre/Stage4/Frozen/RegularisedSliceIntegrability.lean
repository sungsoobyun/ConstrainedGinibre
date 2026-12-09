module

public import ConstrainedGinibre.Stage4.Proofs.Fubini

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularised_slice_integrability (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    MeasurableSet (filledRegion p) ∧ Measurable (angularSlice p φ) ∧
    IntegrableOn (angularSlice p φ) (Icc 0 Real.pi) ∧
    ∀ θ ∈ Icc 0 Real.pi, IntegrableOn (fun y => φ (Complex.mk (boundaryX p θ) y))
      (Icc (-boundaryY p θ) (boundaryY p θ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage4.Proofs.Fubini.regularised_slice_integrability p φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
