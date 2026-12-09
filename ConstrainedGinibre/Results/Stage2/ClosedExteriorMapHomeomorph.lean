module

public import ConstrainedGinibre.Stage2.Frozen.ClosedExteriorMapHomeomorph
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem closedExteriorMap_homeomorph  (p : MixedWall) :
    ∃ e : (↥closedExterior) ≃ₜ {z : ℂ // z ∉ interior (filledRegion p)},
      ∀ w : closedExterior, (e w : ℂ) = closedExteriorMap p w := by
  exact @ConstrainedGinibre.Conditional.closedExteriorMap_homeomorph Stage10D.Annulus.annularArgument p

end ConstrainedGinibre
end
