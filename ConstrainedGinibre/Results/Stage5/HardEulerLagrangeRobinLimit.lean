module

public import ConstrainedGinibre.Stage5.Frozen.HardEulerLagrangeRobinLimit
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

theorem hardEulerLagrange_robin_limit
     (q : QParam) :
    ∃ ℓ : ℝ, IsHardRobin q ℓ ∧ Tendsto regularisedRobin (fixedWallFilter q) (𝓝 ℓ) ∧
      ∀ c : ℝ, IsHardRobin q c → c = ℓ := by
  exact @ConstrainedGinibre.Conditional.hardEulerLagrange_robin_limit Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity q

end ConstrainedGinibre
end
