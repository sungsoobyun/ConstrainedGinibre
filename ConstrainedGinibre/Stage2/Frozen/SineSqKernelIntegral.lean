module

public import ConstrainedGinibre.Stage2.Proofs.RealKernel

/-! Stage 2 v1. sineSq_kernel_integral. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem sineSq_kernel_integral {x : ℝ} (hx : 1 < |x|) :
    (∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v) = Real.pi / (2 * x ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.RealKernel.sineSq_kernel_integral hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
