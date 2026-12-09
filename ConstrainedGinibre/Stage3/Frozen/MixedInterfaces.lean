module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def mixedInterfaces (p : MixedWall) : Set ℂ :=
  frontier (filledRegion p) ∪ (filledRegion p ∩ {z : ℂ | z.re = p.wall})

end ConstrainedGinibre
end
