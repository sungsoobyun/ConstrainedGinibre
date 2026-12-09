module

public import ConstrainedGinibre.Stage5.Frozen.EquilibriumEnergyMixed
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

theorem equilibriumEnergy_mixed
     (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧ IsHardWallEquilibrium a (explicitHardMeasure q) ∧
      ∀ μ : Measure ℂ, IsHardWallEquilibrium a μ →
        (hardWallEnergy a μ : EReal) = (((3 / 4 : ℝ) + mixedRate q : ℝ) : EReal) := by
  exact @ConstrainedGinibre.Conditional.equilibriumEnergy_mixed Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique a ha

end ConstrainedGinibre
end
