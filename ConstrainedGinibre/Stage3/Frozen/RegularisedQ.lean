module

public import ConstrainedGinibre.Stage3.Frozen.QuadraticField
public import ConstrainedGinibre.Stage3.Frozen.WallPenalty

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def regularisedQ (t : Ici (0 : ℝ)) (a : ℝ) : ℂ → ℝ :=
  quadraticField (wallPenalty t a)

end ConstrainedGinibre
end
