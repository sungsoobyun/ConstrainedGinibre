module

public import ConstrainedGinibre.Stage3.Frozen.RegularisedEquilibriumMixed
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.NewtonC
public import ConstrainedGinibre.ProofInputs.Providers
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedEquilibrium_mixed
     (p : MixedWall) :
    IsProbabilityMeasure (regularisedMeasure p) ∧ (regularisedMeasure p).support = filledRegion p ∧
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty p.time p.wall) μ ↔ μ = regularisedMeasure p := by
  exact @ConstrainedGinibre.Conditional.regularisedEquilibrium_mixed Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman p

end ConstrainedGinibre
end
