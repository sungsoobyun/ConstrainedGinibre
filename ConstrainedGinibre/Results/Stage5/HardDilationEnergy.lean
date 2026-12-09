module

public import ConstrainedGinibre.Stage5.Frozen.HardDilationEnergy
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem hard_dilation_energy
      (q : QParam) (v : ℝ) (hv : 0 < v) :
    (hardWallEnergy (qWall q) (Measure.map (hardDilation (qWall q) v) (explicitHardMeasure q)) : EReal) =
      (hardWallEnergy (qWall q) (explicitHardMeasure q) : EReal) +
        ((-Real.log v + ∫ z : ℂ, (‖hardDilation (qWall q) v z‖ ^ 2 - ‖z‖ ^ 2)
          ∂explicitHardMeasure q : ℝ) : EReal) := by
  exact @ConstrainedGinibre.Conditional.hard_dilation_energy Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q v hv

end ConstrainedGinibre
end
