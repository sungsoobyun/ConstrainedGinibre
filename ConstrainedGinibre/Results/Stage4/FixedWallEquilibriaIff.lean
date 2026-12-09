module

public import ConstrainedGinibre.Stage4.Frozen.FixedWallEquilibriaIff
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

theorem fixedWall_equilibria_iff
    (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) :
    (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t (qWall q)) (m t : Measure ℂ)) ↔
      TracksRegularised (qWall q) m := by
  exact @ConstrainedGinibre.Conditional.fixedWall_equilibria_iff Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman q m

end ConstrainedGinibre
end
