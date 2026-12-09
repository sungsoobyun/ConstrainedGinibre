module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Approved stage 1 definition `HeightDomain`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

abbrev HeightDomain := Icc (-1 : ℝ) 1

end ConstrainedGinibre
end
