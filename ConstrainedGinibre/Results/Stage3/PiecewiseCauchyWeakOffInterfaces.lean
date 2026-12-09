module

public import ConstrainedGinibre.Stage3.Frozen.PiecewiseCauchyWeakOffInterfaces
public import ConstrainedGinibre.ProofInputs.AnnularProofD

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem piecewiseCauchy_weak_off_interfaces  (p : MixedWall) :
    HasWeakDbarOn (piecewiseCauchy Stage10D.Annulus.annularArgument p) (fun z => ((regularisedDensity p z : ℝ) : ℂ))
      (mixedInterfaces p)ᶜ := by
  exact @ConstrainedGinibre.Conditional.piecewiseCauchy_weak_off_interfaces Stage10D.Annulus.annularArgument p

end ConstrainedGinibre
end
