module

public import ConstrainedGinibre.Stage2.Proofs.RealKernel

/-! Stage 2 v1. realKernel_derivatives. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem realKernel_derivatives {x : ℝ} (hx : 1 < |x|) (v : ℝ) :
    0 < denAt x v ∧
    deriv (fun y : ℝ => (y ^ 2 - 1) / denAt y v) x =
      -2 * deriv (fun u : ℝ => Real.sin u / denAt x u) v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.RealKernel.realKernel_derivatives hx v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
