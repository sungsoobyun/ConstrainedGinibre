module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.PeakPoint
public import ConstrainedGinibre.Frozen.PeakHeight
public import ConstrainedGinibre.Frozen.ExistsUniqueLowerPreimage

/-! Approved stage 1 definition `uMinus`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def uMinus (q : QParam) (y : Icc (0 : ℝ) (peakHeight q)) : Icc (-1 : ℝ) (peakPoint q : ℝ) :=
  (existsUnique_lowerPreimage q y).exists.choose

end ConstrainedGinibre
end
