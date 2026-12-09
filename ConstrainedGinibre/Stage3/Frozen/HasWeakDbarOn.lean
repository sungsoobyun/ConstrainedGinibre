module

public import ConstrainedGinibre.Stage3.Frozen.NormalisedArea
public import ConstrainedGinibre.Stage3.Frozen.Dbar

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def HasWeakDbarOn (f g : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  LocallyIntegrableOn f Ω normalisedArea ∧ LocallyIntegrableOn g Ω normalisedArea ∧
    ∀ φ : ℂ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z in Ω, f z * dbar φ z ∂normalisedArea) = -(∫ z in Ω, g z * φ z ∂normalisedArea)

end ConstrainedGinibre
end
