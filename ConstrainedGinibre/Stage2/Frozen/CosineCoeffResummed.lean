module

public import ConstrainedGinibre.Stage2.Proofs.Resummation

/-! Stage 2 v1. cosineCoeff_resummed. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem cosineCoeff_resummed (α : OpenAngle) (w : openExterior) :
    HasSum (fun n : ℕ => modeAt α n w)
      (((α : ℝ) : ℂ) / ((Real.pi : ℂ) * w) - (Real.sin α / Real.pi : ℝ) +
        ((w : ℂ) + (w : ℂ)⁻¹ - 2 * (Real.cos α : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I) * exteriorLogRatio α w) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.Resummation.cosineCoeff_resummed α w
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
