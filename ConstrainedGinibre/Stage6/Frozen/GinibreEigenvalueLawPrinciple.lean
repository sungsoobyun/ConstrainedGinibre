module

public import ConstrainedGinibre.Stage5
public import ConstrainedGinibre.Stage6.Frozen.ConfigArea
public import ConstrainedGinibre.Stage6.Frozen.GinibreWeight
public import ConstrainedGinibre.Stage6.Frozen.GinibreMatrixLaw
public import ConstrainedGinibre.Stage6.Frozen.SpectralEvent

/-! Stage 6 v2. GinibreEigenvalueLawPrinciple. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

structure GinibreEigenvalueLawPrinciple : Prop where
  event_mass : ∀ (N : ℕ), 0 < N → ∀ S : Set (Fin N → ℂ), MeasurableSet S →
    (∀ (σ : Equiv.Perm (Fin N)) (z : Fin N → ℂ), z ∈ S ↔ z ∘ σ ∈ S) →
    MeasurableSet (spectralEvent N S) →
    ginibreMatrixLaw N (spectralEvent N S) =
      (∫⁻ z in S, ENNReal.ofReal (ginibreWeight N z) ∂configArea N) /
        ENNReal.ofReal ((N.factorial : ℝ) * (∏ j ∈ Finset.range N, (j.factorial : ℝ)) /
          (N : ℝ) ^ (N * (N+1) / 2))

end ConstrainedGinibre
end
