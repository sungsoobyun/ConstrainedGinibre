module

public import ConstrainedGinibre.Stage2.Proofs.CosineSeries

/-! Stage 2 v1. positivePart_cosine_series. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem positivePart_cosine_series (α : OpenAngle) (v : ℝ) :
    HasSum (fun n : ℕ => cosineCoeff α (n+1) * Real.cos (((n+1 : ℕ) : ℝ) * v))
      (max (Real.cos v - Real.cos α) 0 - (Real.sin α - α * Real.cos α) / Real.pi) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.CosineSeries.positivePart_cosine_series α v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
