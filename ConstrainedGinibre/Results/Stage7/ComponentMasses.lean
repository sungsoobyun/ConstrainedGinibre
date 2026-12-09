module

public import ConstrainedGinibre.Stage7.Frozen.ComponentMasses
public import ConstrainedGinibre.ProofInputs.AnnularProofD
public import ConstrainedGinibre.ProofInputs.RemovalProofD
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.ProofInputs.WeylC

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem component_masses
      (q : QParam) :
    let m := (Real.arccos (q : ℝ) - qWall q * qRadius q * Real.sqrt (1 - (q : ℝ)^2)) / Real.pi
    (normalisedArea (hardBulk q) : EReal) = (m : EReal) ∧
      (∫ y : ℝ, wallDensity q y) = 1 - m ∧ (wallPart q univ : EReal) = ((1 - m : ℝ) : EReal) := by
  exact @ConstrainedGinibre.Conditional.component_masses Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval q

end ConstrainedGinibre
end
