module

public import ConstrainedGinibre.Stage5.Frozen.RegularisedRobinBoundaryMean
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

theorem regularisedRobin_boundary_mean
     (p : MixedWall) :
    regularisedRobin p = -2 * Real.log p.radius +
      circularMean (fun θ => regularisedQ p.time p.wall (boundaryPoint p θ)) := by
  exact @ConstrainedGinibre.Conditional.regularisedRobin_boundary_mean Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity p

end ConstrainedGinibre
end
