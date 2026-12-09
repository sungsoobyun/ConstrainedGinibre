module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Concrete.Weights

@[expose] public section
namespace GinibrePoincare
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem vandermondeWeight_symmetric (n : ℕ) : IsSymmetric (vandermondeWeight : Configuration n → ℝ) := by
  intro σ z
  unfold vandermondeWeight
  rw [vandermonde_permute, map_mul]
  have hs : Complex.normSq (permutationSign σ) = 1 := by
    unfold permutationSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs, one_mul]


end
end GinibrePoincare
