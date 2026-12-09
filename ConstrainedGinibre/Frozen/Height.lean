module

public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.HeightDomain
public import ConstrainedGinibre.Frozen.QRadius
public import ConstrainedGinibre.Frozen.ContactHeight
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Approved stage 1 definition `height`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

def height (q : QParam) (u : HeightDomain) : ℝ :=
  if (u : ℝ) = (q : ℝ) then contactHeight q
  else qRadius q / Real.pi *
    ((2 * Real.pi - Real.arccos q) * Real.sqrt (1 - (u : ℝ) ^ 2) -
      (u - (q : ℝ)) * Real.log
        ((1 - q * (u : ℝ) + Real.sqrt ((1 - (q : ℝ) ^ 2) * (1 - (u : ℝ) ^ 2))) /
          |(u : ℝ) - q|))

end ConstrainedGinibre
end
