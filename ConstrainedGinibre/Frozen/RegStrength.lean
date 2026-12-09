module

public import ConstrainedGinibre.Frozen.Strength
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Approved stage 1 definition `regStrength`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def regStrength (t : Ici (0 : ℝ)) : Strength := by
  have ht : 0 ≤ (t : ℝ) := t.property
  have hden : 0 < (t : ℝ) + 2 := by linarith
  exact ⟨(t : ℝ) / (t + 2), div_nonneg ht hden.le, (div_le_one hden).2 (by linarith)⟩

end ConstrainedGinibre
end
