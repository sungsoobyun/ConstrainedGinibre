module

public import ConstrainedGinibre.Stage2.Frozen.ClosedExterior
public import ConstrainedGinibre.Stage2.Frozen.MixedWallConstantTerm
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeff

/-! Stage 2 v1. closedSchwarz. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

def closedSchwarz (p : MixedWall) (w : closedExterior) : ℂ :=
  (p.constantTerm : ℂ) + ((1 - p.strength) * p.radius : ℝ) / (w : ℂ) +
    ((p.strength * p.radius : ℝ) : ℂ) * ∑' n : ℕ, modeAt p.angle n w

end ConstrainedGinibre
end
