module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEulerLagrange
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

theorem regularisedEulerLagrange
    (p : MixedWall) :
    (∀ z ∈ (regularisedMeasure p).support, regularisedEffectivePotential p z = regularisedRobin p) ∧
    ∀ z : ℂ, regularisedRobin p ≤ regularisedEffectivePotential p z := by
  exact @ConstrainedGinibre.Conditional.regularisedEulerLagrange Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity p

end ConstrainedGinibre
end
