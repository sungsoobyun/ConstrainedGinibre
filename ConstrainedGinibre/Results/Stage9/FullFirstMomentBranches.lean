module

public import ConstrainedGinibre.Stage9.Frozen.FullFirstMomentBranches
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem fullFirstMoment_branches
      :
    (∀ a : ℝ, IsProbabilityMeasure (explicitWallFamily a) ∧
      Integrable (fun z : ℂ => z.re) (explicitWallFamily a)) ∧
    (∀ a ≤ (-1:ℝ), fullFirstMoment a = 0) ∧
      (∀ q : QParam, fullFirstMoment (qWall q) =
        (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ))) ∧
      ∀ a ≥ Real.sqrt 2, fullFirstMoment a = a := by
  exact @ConstrainedGinibre.Conditional.fullFirstMoment_branches Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval

end ConstrainedGinibre
end
