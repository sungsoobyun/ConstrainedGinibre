module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.ExistsUniqueCriticalPoint

/-! Approved stage 1 definition `peakPoint`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def peakPoint (q : QParam) : Ioo (-1 : ℝ) (q : ℝ) :=
  (existsUnique_criticalPoint q).exists.choose

end ConstrainedGinibre
end
