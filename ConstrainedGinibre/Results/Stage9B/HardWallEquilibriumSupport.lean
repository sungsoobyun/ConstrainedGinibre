module

public import ConstrainedGinibre.Stage9B.Frozen.HardWallEquilibriumSupport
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

theorem hard_wall_equilibrium_support
    (q : QParam) (μ : Measure ℂ) (hμ : IsHardWallEquilibrium (qWall q) μ) :
    μ.support = closure (hardBulk q) ∪
      {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} := by
  exact @ConstrainedGinibre.Conditional.hard_wall_equilibrium_support Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique q μ hμ

end ConstrainedGinibre
end
