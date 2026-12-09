module

public import ConstrainedGinibre.Stage2.Proofs.RealDerivative

/-! Stage 2 v1. schwarz_real_deriv. -/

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
theorem schwarz_real_deriv (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    let d := -(2 * p.radius / Real.pi) *
      ((∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v) -
        p.strength * ∫ v in (p.angle : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v)
    HasDerivAt (Hform p) (d : ℂ) (x : ℂ) ∧ -(p.radius / x ^ 2) ≤ d ∧ d ≤ 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.RealDerivative.schwarz_real_deriv p hx
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
