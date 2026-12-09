module

public import ConstrainedGinibre.Stage2.Proofs.SineSeries

/-! Stage 2 v1. sine_boundary_series. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

-- FROZEN_ANCHOR_PREFIX_BEGIN
theorem sine_boundary_series (α : OpenAngle) (v : Angle) :
    HasSum (fun n : ℕ => cosineCoeff α (n+1) * Real.sin (((n+1 : ℕ) : ℝ) * v))
      (((α : ℝ) * Real.sin v + junctionTerm α v) / Real.pi) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ConstrainedGinibre.Stage2.Proofs.SineSeries.sine_boundary_series α v
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ConstrainedGinibre
end
-- FROZEN_ANCHOR_SUFFIX_END
