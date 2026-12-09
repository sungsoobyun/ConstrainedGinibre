module

public import ConstrainedGinibre.Stage9.Frozen.RegularisedZeroAllWalls
public import ConstrainedGinibre.ProofInputs.Providers

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory ConstrainedGinibre
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre

theorem regularisedZero_all_walls  (a : ℝ) :
    let t : Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw := by
  exact @ConstrainedGinibre.Conditional.regularisedZero_all_walls Stage10B.frostman a

end ConstrainedGinibre
end
