module

public import ConstrainedGinibre.ProofInputs.Stage10E.Measures
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixSpectralLaw
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.MatrixLabelPermutation
public import ConstrainedGinibre.Stage6.Proofs.Spectral

@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre GinibrePoincare Polynomial
open scoped ENNReal BigOperators
namespace Stage10E

theorem spectralEvent_iff_of_separable {n : ℕ} {S : Set (Fin n → ℂ)}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), z ∈ S ↔ z ∘ σ ∈ S)
    (A : Fin n → Fin n → ℂ) (hA : (Matrix.of A).charpoly.Separable) :
    A ∈ spectralEvent n S ↔ matrixMeasurableEigenvalues n A ∈ S := by
  have hc := matrixMeasurableEigenvalues_spec n A hA
  have hz (z : Fin n → ℂ) (he : (Matrix.of A).charpoly = ∏ i, (X - C (z i))) :
      z ∈ S ↔ matrixMeasurableEigenvalues n A ∈ S := by
    have hi : Function.Injective z := separable_prod_X_sub_C_iff.mp (he ▸ hA)
    have hr (i : Fin n) : (Matrix.of A).charpoly.eval (z i) = 0 := by
      rw [he, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    obtain ⟨σ, hσ⟩ := matrixSimpleSpectrum_labels_permutation n (Matrix.of A) hA z
      (matrixMeasurableEigenvalues n A) hi hc.1 hr hc.2
    rw [show matrixMeasurableEigenvalues n A = z ∘ σ from funext hσ]
    exact hsym σ z
  constructor
  · rintro ⟨z, hS, he⟩
    exact (hz z he).mp hS
  · intro hS
    obtain ⟨z, he⟩ := ConstrainedGinibre.Stage6.Proofs.Spectral.label_matrix (Matrix.of A)
    exact ⟨z, (hz z he).mpr hS, he⟩

theorem spectralEvent_ae {n : ℕ} (hn : 0 < n) {S : Set (Fin n → ℂ)}
    (hsym : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), z ∈ S ↔ z ∘ σ ∈ S) :
    spectralEvent n S =ᵐ[ginibreMatrixLaw n] (matrixMeasurableEigenvalues n ⁻¹' S) := by
  rw [← matrixLaw hn]
  filter_upwards [matrixGaussian_charpoly_separable_ae n] with A hA
  exact spectralEvent_iff_of_separable hsym A hA

end Stage10E
end
