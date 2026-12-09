module

public import ConstrainedGinibre.Stage2.Frozen.HasTurn

/-! Stage 2 v1. AnnularArgumentPrinciple. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre

structure AnnularArgumentPrinciple : Prop where
  count : ∀ (g : ℂ → ℂ) (r R : ℝ), 0 < r → r < R →
    AnalyticOnNhd ℂ g {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R} →
    ∀ (inner outer : ℤ),
      HasTurn (fun v => g (circleMap 0 r v)) inner →
      HasTurn (fun v => g (circleMap 0 R v)) outer →
      ∃ Z : Finset ℂ, (∀ w : ℂ, w ∈ Z ↔ r < ‖w‖ ∧ ‖w‖ < R ∧ g w = 0) ∧
        (∑ w ∈ Z, (analyticOrderNatAt g w : ℤ)) = outer - inner

end ConstrainedGinibre
end
