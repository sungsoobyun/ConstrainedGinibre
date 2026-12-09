module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedCauchyDistribution
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedCauchy_distribution
      (p : MixedWall) :
    let ρ := fun z => ((regularisedDensity p z : ℝ) : ℂ)
    HasWeakDbarOn (piecewiseCauchy Stage10D.Annulus.annularArgument p) ρ univ ∧ HasWeakDbarOn (regularisedCauchy p) ρ univ := by
  exact @ConstrainedGinibre.Conditional.regularisedCauchy_distribution Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval p

end ConstrainedGinibre
end
