module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic

/-! Proofs for the Coefficients results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Coefficients

private def primitive (k v : ℝ) := if k = 0 then v else Real.sin (k*v) / k

private theorem primitive_zero (k : ℝ) : primitive k 0 = 0 := by
  simp [primitive]

private theorem primitive_deriv (k v : ℝ) : HasDerivAt (primitive k) (Real.cos (k*v)) v := by
  by_cases h : k = 0
  · subst k
    change HasDerivAt (fun y : ℝ => if (0:ℝ) = 0 then y else _) _ _
    simp only [ite_true, zero_mul, Real.cos_zero]
    exact hasDerivAt_id v
  · unfold primitive
    simp only [ite_eq_right h]
    apply (((Real.hasDerivAt_sin _).comp v ((hasDerivAt_id v).const_mul k)).div_const k).congr_deriv
    simp [h]

private theorem coeff_formula (α : OpenAngle) (n : ℕ) :
    cosineCoeff α n = (primitive ((n:ℝ)-1) α + primitive ((n:ℝ)+1) α -
      2 * Real.cos α * primitive n α) / Real.pi := by
  let k : ℝ := n
  let F := fun v : ℝ => (primitive (k-1) v + primitive (k+1) v -
    2 * Real.cos α * primitive k v) / 2
  have H (v : ℝ) : HasDerivAt F ((Real.cos v - Real.cos α) * Real.cos (k*v)) v := by
    apply ((((primitive_deriv (k-1) v).add (primitive_deriv (k+1) v)).sub
      ((primitive_deriv k v).const_mul (2 * Real.cos α))).div_const 2).congr_deriv
    have ht := Real.two_mul_cos_mul_cos (k*v) v
    rw [show (k-1)*v = k*v-v by ring, show (k+1)*v = k*v+v by ring]
    linarith only [ht]
  have hc : Continuous (fun v : ℝ => (Real.cos v - Real.cos α) * Real.cos (k*v)) := by fun_prop
  unfold cosineCoeff
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => H v) (hc.intervalIntegrable ..)]
  simp [F, primitive_zero, k]

theorem cosineCoeff_values (α : OpenAngle) :
    cosineCoeff α 0 = 2 * (Real.sin α - α * Real.cos α) / Real.pi ∧
    cosineCoeff α 1 = ((α : ℝ) + Real.sin (2 * α) / 2 -
      2 * Real.cos α * Real.sin α) / Real.pi ∧
    cosineCoeff α 2 = 2 * Real.sin α ^ 3 / (3 * Real.pi) ∧
    ∀ n : ℕ, 2 ≤ n → cosineCoeff α n =
      (Real.sin (((n : ℝ) - 1) * α) / ((n : ℝ) - 1) +
       Real.sin (((n : ℝ) + 1) * α) / ((n : ℝ) + 1) -
       2 * Real.cos α * Real.sin ((n : ℝ) * α) / (n : ℝ)) / Real.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [coeff_formula]
    norm_num [primitive]
    ring
  · rw [coeff_formula]
    norm_num [primitive]
  · rw [coeff_formula]
    norm_num [primitive, Real.sin_three_mul, Real.sin_two_mul]
    have h := Real.sin_sq_add_cos_sq (α : ℝ)
    field_simp
    linear_combination (norm := ring_nf) -6 * Real.sin (α : ℝ) * h
  · intro n hn
    have hk : (2:ℝ) ≤ n := by exact_mod_cast hn
    rw [coeff_formula]
    simp [primitive, show (n:ℝ)-1 ≠ 0 by linarith,
      show (n:ℝ)+1 ≠ 0 by linarith, show (n:ℝ) ≠ 0 by linarith, mul_div_assoc]

end ConstrainedGinibre.Stage2.Proofs.Coefficients
end
