module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Approved stage 1 definition `OpenAngle`. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre

abbrev OpenAngle := Ioo (0 : ℝ) Real.pi

end ConstrainedGinibre
end
