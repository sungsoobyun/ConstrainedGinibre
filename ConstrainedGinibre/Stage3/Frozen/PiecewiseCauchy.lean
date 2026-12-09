module

public import ConstrainedGinibre.Stage3.Frozen.WallDz
public import ConstrainedGinibre.Stage3.Frozen.MixedExteriorInverse
public import ConstrainedGinibre.Stage3.Frozen.ExteriorCauchyValue

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def piecewiseCauchy (ap : AnnularArgumentPrinciple) (p : MixedWall) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ filledRegion p then wallDz p.time p.wall z
    else exteriorCauchyValue p (mixedExteriorInverse ap p ⟨z, h⟩) z

end ConstrainedGinibre
end
