module

public import ConstrainedGinibre.Stage3.Frozen.ExteriorMapHalfPlane
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem exteriorMap_halfPlane  (p : MixedWall) (w : openExterior) :
    ((exteriorMap p w).im = 0 ↔ (w : ℂ).im = 0) ∧ ((exteriorMap p w).im > 0 ↔ (w : ℂ).im > 0) := by
  exact @ConstrainedGinibre.Conditional.exteriorMap_halfPlane Stage10D.Annulus.annularArgument p w

end ConstrainedGinibre
end
