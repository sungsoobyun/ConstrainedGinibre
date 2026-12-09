module

public import ConstrainedGinibre.Stage2.Proofs.SchwarzFourier

/-! Stage 2 v1. schwarz_fourier_integral. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem schwarz_fourier_integral (p : MixedWall) (w : openExterior) :
    IntervalIntegrable (fun v : ℝ => kernelAt (w : ℂ) v * (boundaryX p v : ℂ))
      volume (-Real.pi) Real.pi ∧
    HasSum (fun n : ℕ =>
      ((1 / Real.pi * ∫ v in -Real.pi..Real.pi,
        boundaryX p v * Real.cos (((n+1 : ℕ) : ℝ) * v) : ℝ) : ℂ) / (w : ℂ) ^ (n+1))
      (exteriorSchwarz p w -
        ((1 / (2 * Real.pi) * ∫ v in -Real.pi..Real.pi, boundaryX p v : ℝ) : ℂ)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.SchwarzFourier.schwarz_fourier_integral p w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
