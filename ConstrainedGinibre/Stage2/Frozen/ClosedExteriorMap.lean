module

public import ConstrainedGinibre.Stage2.Frozen.ClosedSchwarz

/-! Stage 2 v1. closedExteriorMap. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def closedExteriorMap (p : MixedWall) (w : closedExterior) : ℂ :=
  (p.radius : ℂ) * ((w : ℂ) - (w : ℂ)⁻¹) + closedSchwarz p w

end ConstrainedGinibre
end
