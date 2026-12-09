module

public import ConstrainedGinibre.Stage9B.Proofs.Position

/-! Stage 9B v1. contact_position_expansion. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem contact_position_expansion (q : QParam) :
    let R := qRadius q
    let α := Real.arccos (q : ℝ)
    let s := fun h : ℝ => contactHeight q - (freeBoundaryArc q 1 h).im
    ((fun h : ℝ => s h - h / Real.pi *
        (Real.log (2 * R * (1 - (q : ℝ)^2) / h) +
         (2 * Real.pi - α) * (q : ℝ) / Real.sqrt (1 - (q : ℝ)^2)))
      =O[𝓝[>] 0] (fun h : ℝ => h^2)) ∧
    ((fun h : ℝ => s h - h / Real.pi * Real.log (1 / h))
      =O[𝓝[>] 0] (fun h : ℝ => h)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Position.contact_position_expansion q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
