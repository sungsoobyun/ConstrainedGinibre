module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Stage 9. IntegrateOrder. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.IntegrateOrder

theorem integrate {f g : ℝ → ℝ} (n : ℕ) (hf : Continuous f) (h0 : f 0=0)
    (hd : ∀ x > 0, HasDerivAt f (g x) x) (hg : g =O[𝓝[>] 0] (fun x : ℝ => x^n)) :
    f =O[𝓝[>] 0] (fun x : ℝ => x^(n+1)) := by
  obtain ⟨K,hK,h⟩ := Asymptotics.isBigO_iff'.mp hg
  obtain ⟨ε,hε,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨K,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε] with x hx
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hx.1 hf.continuousOn (fun u hu => hd u hu.1)
  have hb := h (show z ∈ Ioo 0 ε from ⟨hz.1,hz.2.trans hx.2⟩)
  change ‖g z‖ ≤ K*‖z^n‖ at hb
  rw [h0,sub_zero,sub_zero] at he
  have he' := (eq_div_iff hx.1.ne').mp he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1.le _),←he',abs_mul,abs_of_pos hx.1,pow_succ]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz.1.le _)] at hb
  exact (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.1.le hz.2.le n) hK.le)) hx.1.le).trans_eq (mul_assoc _ _ _)

theorem descend {f g : ℝ → ℝ} {c p : ℝ} (n : ℕ) (hp : 1 < p) (hf : Continuous f) (h0 : f 0=0)
    (hd : ∀ x > 0, HasDerivAt f (g x) x)
    (hg : (fun x : ℝ => g x-c*p*x^(p-1)) =O[𝓝[>] 0] (fun x : ℝ => x^n)) :
    (fun x : ℝ => f x-c*x^p) =O[𝓝[>] 0] (fun x : ℝ => x^(n+1)) := by
  apply integrate n (hf.sub (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ p))))
    (by simp [h0,Real.zero_rpow (show p≠0 by linarith)]) _ hg
  intro x hx
  apply ((hd x hx).sub ((Real.hasDerivAt_rpow_const (x:=x) (p:=p) (Or.inl hx.ne')).const_mul c)).congr_deriv
  ring

end ConstrainedGinibre.Stage9.Proofs.IntegrateOrder
end
