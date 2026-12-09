module

public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.OpenAngle
public import ConstrainedGinibre.Frozen.MixedWalls
public import ConstrainedGinibre.Frozen.ExistsUniqueAngle

/-! Approved stage 1 definition `angleAtWall`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def angleAtWall (s : Strength) (a : mixedWalls s) : OpenAngle :=
  (existsUnique_angle s a).exists.choose

end ConstrainedGinibre
end
