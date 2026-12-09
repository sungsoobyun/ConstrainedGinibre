module

public import ConstrainedGinibre.Stage3.Base

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def mixedExteriorInverse (ap : AnnularArgumentPrinciple) (p : MixedWall)
    (z : ↥((filledRegion p)ᶜ)) : openExterior :=
  Classical.choose (((exteriorMap_preimages ap p (z : ℂ)).1 z.property).exists)

end ConstrainedGinibre
end
