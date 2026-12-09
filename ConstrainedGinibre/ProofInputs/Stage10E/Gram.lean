module

public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.ComplexGaussianMoments
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.ComplexGaussianProductIntegral
public import ConstrainedGinibre.ProofInputs.GinibrePoincare.Analysis.GinibreMassFiniteness

@[expose] public noncomputable section
open MeasureTheory GinibrePoincare
open scoped ComplexConjugate BigOperators
namespace Stage10E

private def detTerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Configuration n) : ℂ :=
  (Equiv.Perm.sign σ : ℂ) * ∏ i, z i ^ (σ i).val

private theorem vandermonde_sum {n : ℕ} (z : Configuration n) :
    vandermonde z = ∑ σ : Equiv.Perm (Fin n), detTerm σ z := by
  unfold vandermonde
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

private def mixed {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (z : Configuration n) : ℂ :=
  ∏ i, z i ^ (σ i).val * conj (z i) ^ (τ i).val

private theorem mixed_integrable {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    Integrable (mixed σ τ) (complexGaussianMeasure n) :=
  integrable_prod_coordinateFunctions_complexGaussianMeasure n _
    (fun i => integrable_mixedComplexMonomial n (σ i).val (τ i).val)

private theorem mixed_integral {n : ℕ} (hn : 0 < n) (σ τ : Equiv.Perm (Fin n)) :
    (∫ z, mixed σ τ z ∂complexGaussianMeasure n) = if σ = τ then
      ∏ i : Fin n, (i.val.factorial : ℂ) / (n : ℂ)^i.val else 0 := by
  classical
  unfold mixed
  rw [integral_prod_coordinateFunctions_complexGaussianMeasure n (fun i z => z ^ (σ i).val * conj z ^ (τ i).val)]
  change (∏ i, complexGaussianMixedMoment n (σ i).val (τ i).val) = _
  simp_rw [complexGaussianMixedMoment_formula hn]
  split_ifs with h
  · subst τ
    simp only [ite_true]
    exact Equiv.prod_comp σ (fun i : Fin n => (i.val.factorial : ℂ) / (n : ℂ) ^ i.val)
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra! he
      exact h (Equiv.ext he)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg (fun e => hi (Fin.ext e))]

theorem vandermonde_integral {n : ℕ} (hn : 0 < n) :
    (∫ z, vandermondeWeight z ∂complexGaussianMeasure n) =
      (n.factorial : ℝ) * ∏ i : Fin n, (i.val.factorial : ℝ) / (n : ℝ)^i.val := by
  classical
  let c (σ τ : Equiv.Perm (Fin n)) := (Equiv.Perm.sign σ : ℂ) * conj (Equiv.Perm.sign τ : ℂ)
  have expansion (z : Configuration n) : (vandermondeWeight z : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), c σ τ * mixed σ τ z := by
    rw [show (vandermondeWeight z : ℂ) = vandermonde z * conj (vandermonde z) from (Complex.mul_conj _).symm,
      vandermonde_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    simp only [detTerm, c, mixed, map_mul, map_prod, map_pow, Finset.prod_mul_distrib]
    ring
  have hd (σ : Equiv.Perm (Fin n)) : c σ σ = 1 := by
    simp only [c, map_intCast]
    norm_cast
    exact congrArg (fun u : ℤˣ => (u : ℤ)) (Int.units_mul_self (Equiv.Perm.sign σ))
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [expansion]
  rw [integral_finsetSum _ (fun σ _ => integrable_finsetSum _ (fun τ _ => (mixed_integrable σ τ).const_mul _))]
  simp_rw [integral_finsetSum _ (fun τ _ => (mixed_integrable _ τ).const_mul _),
    integral_const_mul, mixed_integral hn, mul_ite, mul_zero]
  simp [hd, Fintype.card_perm]

end Stage10E
end
