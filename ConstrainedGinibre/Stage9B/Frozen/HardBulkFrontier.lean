module

public import ConstrainedGinibre.Stage9B.Proofs.Frontier

/-! Stage 9B v1. hard_bulk_frontier. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem hard_bulk_frontier (q : QParam) :
    let Γ := (fun u : ℝ =>
      Complex.mk (qWall q + qRadius q * (u - (q : ℝ))) (hardHeight q u)) '' Icc (q : ℝ) 1
    frontier (hardBulk q) =
      {z : ℂ | z.re = qWall q ∧ |z.im| ≤ contactHeight q} ∪
        Γ ∪ (fun z : ℂ => star z) '' Γ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage9B.Proofs.Frontier.hard_bulk_frontier q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
