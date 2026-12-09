module

public import ConstrainedGinibre.Stage3.Proofs.FarField

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem regularisedCauchy_asymptotic (p : MixedWall) :
    (fun z : ℂ => regularisedCauchy p z - (((regularisedMeasure p) univ).toReal : ℂ) / z)
      =O[cocompact ℂ] (fun z : ℂ => (z ^ 2)⁻¹) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage3.Proofs.FarField.regularisedCauchy_asymptotic p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
