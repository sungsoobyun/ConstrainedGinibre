module

public import ConstrainedGinibre.Frozen.Strength
public import Mathlib.Tactic.NormNum

/-! Approved stage 1 definition `hardStrength`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def hardStrength : Strength := ⟨1, by norm_num, le_rfl⟩

end ConstrainedGinibre
end
