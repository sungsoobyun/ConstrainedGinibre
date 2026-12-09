module

public import ConstrainedGinibre.Stage5.Frozen.HardEnergyRobin
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem hard_energy_robin
      (q : QParam) (ℓ : ℝ) (hℓ : IsHardRobin q ℓ) :
    (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) =
      (((ℓ + ∫ z : ℂ, ‖z‖ ^ 2 ∂explicitHardMeasure q) / 2 : ℝ) : EReal) := by
  exact @ConstrainedGinibre.Conditional.hard_energy_robin Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q ℓ hℓ

end ConstrainedGinibre
end
