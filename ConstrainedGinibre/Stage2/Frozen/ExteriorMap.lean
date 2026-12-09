module

public import ConstrainedGinibre.Stage2.Frozen.ExteriorSchwarz
public import ConstrainedGinibre.Stage2.Frozen.MixedWallRadius

/-! Stage 2 v1. exteriorMap. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

def exteriorMap (p : MixedWall) (w : openExterior) : ℂ :=
  (p.radius : ℂ) * ((w : ℂ) - (w : ℂ)⁻¹) + exteriorSchwarz p w

end ConstrainedGinibre
end
