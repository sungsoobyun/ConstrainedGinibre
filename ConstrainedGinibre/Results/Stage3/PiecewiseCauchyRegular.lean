module

public import ConstrainedGinibre.Stage3.Frozen.PiecewiseCauchyRegular
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem piecewiseCauchy_regular  (p : MixedWall) :
    Continuous (piecewiseCauchy Stage10D.Annulus.annularArgument p) ∧ AnalyticOnNhd ℂ (piecewiseCauchy Stage10D.Annulus.annularArgument p) (filledRegion p)ᶜ ∧
    (∀ z ∈ filledRegion p, piecewiseCauchy Stage10D.Annulus.annularArgument p z = wallDz p.time p.wall z) ∧
    ∀ w : openExterior, piecewiseCauchy Stage10D.Annulus.annularArgument p (exteriorMap p w) = exteriorCauchyValue p w (exteriorMap p w) := by
  exact @ConstrainedGinibre.Conditional.piecewiseCauchy_regular Stage10D.Annulus.annularArgument p

end ConstrainedGinibre
end
