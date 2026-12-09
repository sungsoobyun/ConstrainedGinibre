module

public import ConstrainedGinibre.Stage4.Frozen.ConstrainedEquilibriumMixed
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

theorem constrainedEquilibrium_mixed
     (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      IsProbabilityMeasure (explicitHardMeasure q) ∧ (explicitHardMeasure q).support ⊆ hardHalfPlane a ∧
      hardWallEnergy a (explicitHardMeasure q) < ⊤ ∧
      (∃! μ : Measure ℂ, IsHardWallEquilibrium a μ) ∧
      (∀ μ : Measure ℂ, IsHardWallEquilibrium a μ ↔ μ = explicitHardMeasure q) ∧
      explicitHardMeasure q = normalisedArea.restrict (hardBulk q) +
        Measure.map (Complex.mk a)
          ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (wallDensity q y))) := by
  exact @ConstrainedGinibre.Conditional.constrainedEquilibrium_mixed Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman Stage10B.gaussianUnique a ha

end ConstrainedGinibre
end
