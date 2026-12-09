module

public import ConstrainedGinibre.Stage3.Frozen.PiecewiseCauchyAsymptotic
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem piecewiseCauchy_asymptotic  (p : MixedWall) :
    (fun z : ℂ => piecewiseCauchy Stage10D.Annulus.annularArgument p z - z⁻¹) =O[cocompact ℂ] (fun z : ℂ => (z ^ 2)⁻¹) := by
  exact @ConstrainedGinibre.Conditional.piecewiseCauchy_asymptotic Stage10D.Annulus.annularArgument p

end ConstrainedGinibre
end
