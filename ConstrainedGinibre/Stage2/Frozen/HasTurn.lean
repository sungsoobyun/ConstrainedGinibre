module

public import ConstrainedGinibre.Stage2.Base

/-! Stage 2 v1. HasTurn. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

local notation "unitAt" => circleMap (0 : ℂ) 1

def HasTurn (γ : ℝ → ℂ) (k : ℤ) : Prop :=
  let J := Icc (0 : ℝ) (2 * Real.pi)
  ContinuousOn γ J ∧ γ (2 * Real.pi) = γ 0 ∧ (∀ v ∈ J, γ v ≠ 0) ∧
    ∃ φ : ℝ → ℝ, ContinuousOn φ J ∧
      (∀ v ∈ J, γ v = (‖γ v‖ : ℂ) * unitAt (φ v)) ∧
      φ (2 * Real.pi) - φ 0 = 2 * Real.pi * (k : ℝ)

end ConstrainedGinibre
end
