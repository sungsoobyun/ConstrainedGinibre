module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.ContactHeight
public import ConstrainedGinibre.Frozen.PeakPoint
public import ConstrainedGinibre.Frozen.PeakHeight
public import ConstrainedGinibre.Frozen.ExistsUniqueUpperPreimage

/-! Approved stage 1 definition `uPlus`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def uPlus (q : QParam) (y : Icc (contactHeight q) (peakHeight q)) :
    Icc (peakPoint q : ℝ) (q : ℝ) :=
  (existsUnique_upperPreimage q y).exists.choose

end ConstrainedGinibre
end
