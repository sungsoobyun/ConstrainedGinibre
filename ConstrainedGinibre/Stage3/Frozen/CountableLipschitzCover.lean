module

public import ConstrainedGinibre.Stage3.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def CountableLipschitzCover (K : Set ℂ) : Prop :=
  ∃ γ : ℕ → ℝ → ℂ, (∀ n, ∃ L : ℝ≥0, LipschitzOnWith L (γ n) (Icc 0 1)) ∧
    K ⊆ ⋃ n, γ n '' Icc 0 1

end ConstrainedGinibre
end
