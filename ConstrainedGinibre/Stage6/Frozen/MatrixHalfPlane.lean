module

public import ConstrainedGinibre.Stage5
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! Stage 6 v2. matrixHalfPlane. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def matrixHalfPlane (N : ℕ) (a : ℝ) : Set (Fin N → Fin N → ℂ) :=
  {M | spectrum ℂ (Matrix.of M) ⊆ hardHalfPlane a}

end ConstrainedGinibre
end
