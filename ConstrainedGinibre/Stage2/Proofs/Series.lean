module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffValues
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Tactic

/-! Proofs for the Series results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Series

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

private theorem coeff_bound (α : OpenAngle) (n : ℕ) (hn : 2 ≤ n) :
    |cosineCoeff α n| ≤ 4 * ((n:ℝ)^2)⁻¹ := by
  let k : ℝ := n
  have hk : 2 ≤ k := by dsimp [k]; exact_mod_cast hn
  have h₀ : 0 < k := by linarith
  have hm : 0 < k - 1 := by linarith
  have hp : 0 < k + 1 := by linarith
  have hd : 0 < k^2 - 1 := by nlinarith
  have hf : cosineCoeff α n =
      2 * (Real.sin (k*α) * Real.cos α / k - Real.cos (k*α) * Real.sin α) /
        ((k^2-1) * Real.pi) := by
    rw [(cosineCoeff_values α).2.2.2 n hn]
    change (Real.sin ((k-1)*α)/(k-1) + Real.sin ((k+1)*α)/(k+1) -
      2*Real.cos α * Real.sin (k*α) / k) / Real.pi = _
    rw [sub_mul, add_mul, one_mul, Real.sin_sub, Real.sin_add]
    field_simp [hm.ne', hp.ne', h₀.ne', hd.ne', Real.pi_ne_zero]
    ring
  have htrig (v u : ℝ) : |Real.sin v * Real.cos u| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |Real.cos u| := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) (abs_nonneg _)
      _ ≤ 1 := by simpa using (abs_le.mpr ⟨Real.neg_one_le_cos u, Real.cos_le_one u⟩)
  have ha : |Real.sin (k*α) * Real.cos α / k| ≤ 1 := by
    rw [abs_div, abs_of_pos h₀, div_le_one h₀]
    linarith [htrig (k*α) α]
  have hb : |Real.cos (k*α) * Real.sin α| ≤ 1 := by rw [mul_comm]; exact htrig _ _
  have hnum := abs_sub _ _ |>.trans (add_le_add ha hb)
  have hden : k^2 ≤ (k^2-1)*Real.pi := by
    nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr Real.two_le_pi), hk, sq_nonneg (k-1)]
  rw [hf, abs_div, abs_mul, abs_of_pos (show 0 < (2:ℝ) by norm_num),
    abs_of_pos (mul_pos hd Real.pi_pos), div_le_iff₀ (mul_pos hd Real.pi_pos)]
  change _ ≤ 4 * (k^2)⁻¹ * _
  rw [mul_assoc, ← div_eq_inv_mul]
  have hc := (one_le_div (sq_pos_of_pos h₀)).2 hden
  linarith only [hnum, hc]

theorem cosineCoeff_decay (α : OpenAngle) :
    (cosineCoeff α =O[atTop] fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) ∧
    Summable (fun n : ℕ => |cosineCoeff α (n+1)|) := by
  have hO : cosineCoeff α =O[atTop] fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨4, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ((n:ℝ)^2)⁻¹ by positivity)] using coeff_bound α n hn
  refine ⟨hO, (summable_nat_add_iff (f := fun n : ℕ => |cosineCoeff α n|) 1).mpr ?_⟩
  exact (summable_of_isBigO_nat (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)) hO).abs

theorem exteriorSeries_uniform (α : OpenAngle) :
    (∀ w : closedExterior, Summable (fun n : ℕ => ‖modeAt α n (w : ℂ)‖)) ∧
    TendstoUniformlyOn (fun (N : ℕ) (w : ℂ) => ∑ n ∈ Finset.range N, modeAt α n w)
      (fun w : ℂ => ∑' n : ℕ, modeAt α n w) atTop closedExterior := by
  have hs := (cosineCoeff_decay α).2
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ closedExterior) :
      ‖modeAt α n w‖ ≤ |cosineCoeff α (n+1)| := by
    have h : 1 ≤ ‖w‖ := hw
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ h)
  exact ⟨fun w => Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n w w.property) hs,
    tendstoUniformlyOn_tsum_nat hs hb⟩

end ConstrainedGinibre.Stage2.Proofs.Series
end
