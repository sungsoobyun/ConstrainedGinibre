module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEffectivePotentialOnRegion
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEffectivePotential_on_region
     (p : MixedWall) :
    ∀ z ∈ filledRegion p, regularisedEffectivePotential p z = regularisedRobin p := by
  exact @ConstrainedGinibre.Conditional.regularisedEffectivePotential_on_region Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity p

end ConstrainedGinibre
end
