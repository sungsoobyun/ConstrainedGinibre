module

public import ConstrainedGinibre.Stage9.Proofs.Reflection

/-! Stage 9 v1. hardMeasure_reflection. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hardMeasure_reflection (q : QParam) :
    Measure.map (fun z : ℂ => star z) (explicitHardMeasure q) = explicitHardMeasure q ∧
      Function.Even (wallDensity q) ∧ Continuous (wallDensity q) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Reflection.hardMeasure_reflection q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
