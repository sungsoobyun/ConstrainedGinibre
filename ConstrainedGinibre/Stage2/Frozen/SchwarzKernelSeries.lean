module

public import ConstrainedGinibre.Stage2.Proofs.SchwarzKernel

/-! Stage 2 v1. schwarzKernel_series. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem schwarzKernel_series (w : openExterior) :
    TendstoUniformly (fun (N : ℕ) (v : ℝ) =>
      1 + 2 * ∑ n ∈ Finset.range N, (unitAt v / (w : ℂ)) ^ (n+1))
      (kernelAt w) atTop :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.SchwarzKernel.schwarzKernel_series w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
