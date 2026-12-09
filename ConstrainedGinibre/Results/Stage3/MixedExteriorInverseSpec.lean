module

public import ConstrainedGinibre.Stage3.Frozen.MixedExteriorInverseSpec
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem mixedExteriorInverse_spec  (p : MixedWall)
    (z : ↥((filledRegion p)ᶜ)) (w : openExterior) :
    exteriorMap p w = (z : ℂ) ↔ w = mixedExteriorInverse Stage10D.Annulus.annularArgument p z := by
  exact @ConstrainedGinibre.Conditional.mixedExteriorInverse_spec Stage10D.Annulus.annularArgument p z w

end ConstrainedGinibre
end
