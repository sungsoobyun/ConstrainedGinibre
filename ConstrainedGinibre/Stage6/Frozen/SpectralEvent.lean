module

public import ConstrainedGinibre.Stage5
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! Stage 6 v2. spectralEvent. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre

def spectralEvent (N : ℕ) (S : Set (Fin N → ℂ)) : Set (Fin N → Fin N → ℂ) :=
  {M | ∃ z ∈ S, (Matrix.of M).charpoly = ∏ i : Fin N, (Polynomial.X - Polynomial.C (z i))}

end ConstrainedGinibre
end
