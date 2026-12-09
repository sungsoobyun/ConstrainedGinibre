module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.ContactHeight
public import ConstrainedGinibre.Frozen.Height
public import ConstrainedGinibre.Frozen.PeakPoint
public import ConstrainedGinibre.Frozen.PeakHeight
public import ConstrainedGinibre.Frozen.ExistsUniqueLowerPreimage
public import ConstrainedGinibre.Frozen.ExistsUniqueUpperPreimage
public import ConstrainedGinibre.Frozen.UMinus
public import ConstrainedGinibre.Frozen.UPlus

/-! Proofs for the Branches part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.Branches

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

theorem uMinus_spec (q : QParam) (y : Icc (0 : ℝ) (peakHeight q))
    (u : Icc (-1 : ℝ) (peakPoint q : ℝ)) :
    (Y q) (u : ℝ) = y ↔ u = uMinus q y := by
  have h := (existsUnique_lowerPreimage q y).exists.choose_spec
  exact ⟨fun ht => (existsUnique_lowerPreimage q y).unique ht h, fun ht => ht ▸ h⟩

theorem uPlus_spec (q : QParam) (y : Icc (contactHeight q) (peakHeight q))
    (u : Icc (peakPoint q : ℝ) (q : ℝ)) :
    (Y q) (u : ℝ) = y ↔ u = uPlus q y := by
  have h := (existsUnique_upperPreimage q y).exists.choose_spec
  exact ⟨fun ht => (existsUnique_upperPreimage q y).unique ht h, fun ht => ht ▸ h⟩

end ConstrainedGinibre.Proofs.Branches
end
