module

public import ConstrainedGinibre.ProofInputs.Stage10E.Measures
public import ConstrainedGinibre.ProofInputs.Stage10E.Gram
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre GinibrePoincare
open scoped ENNReal BigOperators ComplexConjugate
namespace Stage10E

theorem normalizingMass {n : ℕ} (hn : 0 < n) :
    ginibreNormalizingMass n = ENNReal.ofReal
      ((n.factorial : ℝ) * ∏ i : Fin n, ((i.val.factorial : ℝ) / (n : ℝ)^i.val)) := by
  rw [ginibreNormalizingMass, rawGinibreMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  change (∫⁻ z, ENNReal.ofReal (vandermondeWeight z) ∂complexGaussianMeasure n) = _
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_vandermondeWeight_complexGaussianMeasure n)
    (ae_of_all _ fun z => Complex.normSq_nonneg (vandermonde z)), vandermonde_integral hn]

private theorem sum_exponent (n : ℕ) :
    n + ∑ i : Fin n, i.val = n * (n+1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Nat.add_comm, ← Finset.sum_range_succ,
    Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]

theorem normalizingMass_scaled {n : ℕ} (hn : 0 < n) :
    ginibreNormalizingMass n = ENNReal.ofReal ((n : ℝ)^n) * ENNReal.ofReal
      ((n.factorial : ℝ) * (∏ j ∈ Finset.range n, (j.factorial : ℝ)) /
        (n : ℝ)^(n*(n+1)/2)) := by
  rw [normalizingMass hn, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ)^n)]
  congr 1
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    ← Fin.prod_univ_eq_prod_range (fun j => (j.factorial : ℝ)), ← sum_exponent, pow_add]
  field_simp [show (n : ℝ) ≠ 0 by positivity]

theorem configurationMass {n : ℕ} (hn : 0 < n) (S : Set (Fin n → ℂ)) (hS : MeasurableSet S) :
    ginibreMeasure n S = (∫⁻ z in S, ENNReal.ofReal (ConstrainedGinibre.ginibreWeight n z) ∂configArea n) /
      ENNReal.ofReal ((n.factorial : ℝ) * (∏ j ∈ Finset.range n, (j.factorial : ℝ)) /
        (n : ℝ) ^ (n * (n+1) / 2)) := by
  rw [ginibreMeasure, Measure.smul_apply, rawMeasure hn, Measure.smul_apply,
    withDensity_apply _ hS, normalizingMass_scaled hn]
  simp only [smul_eq_mul, div_eq_mul_inv]
  have hc : ENNReal.ofReal ((n : ℝ)^n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [ENNReal.mul_inv (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top)]
  rw [show ∀ x y : ℝ≥0∞, (ENNReal.ofReal ((n : ℝ)^n))⁻¹ * x *
      (ENNReal.ofReal ((n : ℝ)^n) * y) = ((ENNReal.ofReal ((n : ℝ)^n))⁻¹ *
      ENNReal.ofReal ((n : ℝ)^n)) * (y*x) by intros; ac_rfl,
    ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]

end Stage10E
end
