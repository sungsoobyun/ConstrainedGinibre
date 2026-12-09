module

public import ConstrainedGinibre.Stage9.Proofs.Basic

/-! Stage 9 v1. sine_tail_identity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem sine_tail_identity (v : ℝ) (hv : v ∈ Ioo 0 Real.pi) :
    Real.pi-v+Real.sin v*Real.cos v = 2*∫ s in v..Real.pi, Real.sin s^2 ∧
      0 < Real.pi-v+Real.sin v*Real.cos v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9.Proofs.Basic.sine_tail_identity v hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
