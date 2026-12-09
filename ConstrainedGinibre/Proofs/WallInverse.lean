module

public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.OpenAngle
public import ConstrainedGinibre.Frozen.ClosedPoint
public import ConstrainedGinibre.Frozen.MixedWalls
public import ConstrainedGinibre.Frozen.AngularWall
public import ConstrainedGinibre.Frozen.ExistsUniqueAngle
public import ConstrainedGinibre.Frozen.AngleAtWall

/-! Proofs for the WallInverse part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.WallInverse

theorem angleAtWall_spec (s : Strength) (a : mixedWalls s) (θ : OpenAngle) :
    angularWall s (closedPoint θ) = (a : ℝ) ↔ θ = angleAtWall s a := by
  have h := (existsUnique_angle s a).exists.choose_spec
  exact ⟨fun ht => (existsUnique_angle s a).unique ht h, fun ht => ht ▸ h⟩

end ConstrainedGinibre.Proofs.WallInverse
end
