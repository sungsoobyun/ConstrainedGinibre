module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixSpectralLaw
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixSchurDensity

@[expose] public section

open Matrix
open scoped BigOperators
namespace GinibrePoincare
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem matrix_charpoly_unitary_conjugation {n : ℕ} (T U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (U * T * Uᴴ).charpoly = T.charpoly := by
  have hh : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hh]
  simp

theorem schur_diagonal_roots {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j, j < i → T i j = 0) (i : Fin n) : T.charpoly.eval (T i i) = 0 := by
  classical
  rw [Matrix.charpoly_of_isUpperTriangular T hT, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp


end
end GinibrePoincare
