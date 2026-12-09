module

public import ConstrainedGinibre.Stage2.Proofs.Poisson

/-! Stage 2 v1. schwarz_poisson_value. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem schwarz_poisson_value (p : MixedWall) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    (Hform p (circleMap 0 r θ)).re = 1 / (2 * Real.pi) *
      ∫ v in -Real.pi..Real.pi, (r ^ 2 - 1) / denAt r (θ - v) * boundaryX p v :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Poisson.schwarz_poisson_value p hr θ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
