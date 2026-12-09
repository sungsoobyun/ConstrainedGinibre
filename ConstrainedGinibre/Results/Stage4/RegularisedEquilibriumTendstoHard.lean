module

public import ConstrainedGinibre.Stage4.Frozen.RegularisedEquilibriumTendstoHard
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

theorem regularisedEquilibrium_tendsto_hard
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ (q : QParam) (ν : ProbabilityMeasure ℂ), qWall q = a ∧
      (ν : Measure ℂ) = sliceLimit q ∧ (ν : Measure ℂ) = explicitHardMeasure q ∧
      (∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        ∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) ∧
      ∀ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        (∀ᶠ t in atTop, IsQuadraticEquilibrium (wallPenalty t a) (m t : Measure ℂ)) →
        Tendsto m atTop (𝓝 ν) ∧ ∀ φ : BoundedContinuousFunction ℂ ℝ,
          Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop
            (𝓝 ((∫ z in hardBulk q, φ z ∂normalisedArea) +
              ∫ y in Icc (-peakHeight q) (peakHeight q),
                φ (Complex.mk a y) * wallDensity q y)) := by
  exact @ConstrainedGinibre.Conditional.regularisedEquilibrium_tendsto_hard Stage10D.Annulus.annularArgument Stage10C.cauchyDensity Stage10C.dbarWeyl Stage10D.Removal.continuousRemoval Stage10C.newtonianDensity Stage10B.frostman a ha

end ConstrainedGinibre
end
