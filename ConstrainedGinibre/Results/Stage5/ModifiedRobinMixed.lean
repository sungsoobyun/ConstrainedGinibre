module

public import ConstrainedGinibre.Stage5.Frozen.ModifiedRobinMixed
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

theorem modifiedRobin_mixed
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧ ∀ ℓ : ℝ, IsHardRobin q ℓ ↔
      ℓ = 1 - 2 * Real.log (qRadius q) + 2 * a * (a - qRadius q * (q : ℝ)) := by
  exact @ConstrainedGinibre.Conditional.modifiedRobin_mixed Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity a ha

end ConstrainedGinibre
end
