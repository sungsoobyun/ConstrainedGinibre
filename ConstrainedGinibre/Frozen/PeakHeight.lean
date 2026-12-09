module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.Height
public import ConstrainedGinibre.Frozen.PeakPoint
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.NormNum

/-! Approved stage 1 definition `peakHeight`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

def peakHeight (q : QParam) : ℝ := (Y q) (peakPoint q)

end ConstrainedGinibre
end
