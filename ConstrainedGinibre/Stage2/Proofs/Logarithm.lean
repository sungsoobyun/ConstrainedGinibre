module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Proofs for the Logarithm results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Logarithm

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "Lform" => fun (α : OpenAngle) (w : ℂ) =>
  Complex.log (1 - unitAt (-(α : ℝ)) / w) - Complex.log (1 - unitAt (α : ℝ) / w)

private theorem unit_norm (v : ℝ) : ‖unitAt v‖ = 1 := by simp [norm_circleMap_zero]

private theorem ratio_lt (w : openExterior) (v : ℝ) : ‖unitAt v / (w : ℂ)‖ < 1 := by
  have hw : 1 < ‖(w : ℂ)‖ := w.property
  rw [norm_div, unit_norm]
  exact (div_lt_one (by linarith)).2 hw

private theorem unit_slit (w : openExterior) (v : ℝ) :
    1 - unitAt v / (w : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (ratio_lt w v))))

theorem logRatio_branch (α : OpenAngle) :
    AnalyticOnNhd ℂ (Lform α) openExterior ∧ Tendsto (Lform α) (cocompact ℂ) (𝓝 0) ∧
    ∀ w : openExterior, Complex.exp (exteriorLogRatio α w) =
      ((w : ℂ) - unitAt (-(α : ℝ))) / ((w : ℂ) - unitAt (α : ℝ)) := by
  have hz (w : openExterior) : (w : ℂ) ≠ 0 := by
    have h : 1 < ‖(w : ℂ)‖ := w.property
    intro hw
    norm_num [hw] at h
  have ha (v : ℝ) : AnalyticOnNhd ℂ (fun w : ℂ => Complex.log (1 - unitAt v / w)) openExterior := by
    intro w hw
    have h : AnalyticAt ℂ (fun z : ℂ => 1 - unitAt v / z) w :=
      analyticAt_const.sub (analyticAt_const.div analyticAt_id (hz ⟨w,hw⟩))
    exact h.clog (unit_slit ⟨w, hw⟩ v)
  have ht (v : ℝ) : Tendsto (fun w : ℂ => Complex.log (1 - unitAt v / w)) (cocompact ℂ) (𝓝 0) := by
    have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have h1 := (tendsto_const_nhds (x := (1 : ℂ))).sub (hi.const_mul (unitAt v))
    have h2 := (analyticAt_clog (z := (1:ℂ)) (by simp)).continuousAt.tendsto
    have h3 : Tendsto (fun w : ℂ => 1 - unitAt v * w⁻¹) (cocompact ℂ) (𝓝 1) := by simpa using h1
    simpa [Function.comp_def, div_eq_mul_inv] using h2.comp h3
  refine ⟨(ha _).sub (ha _), ?_, ?_⟩
  · simpa using (ht (-(α:ℝ))).sub (ht (α:ℝ))
  · intro w
    unfold exteriorLogRatio
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (unit_slit w _)),
      Complex.exp_log (Complex.slitPlane_ne_zero (unit_slit w _))]
    rw [← div_self (hz w), ← sub_div, ← sub_div, div_div_div_cancel_right₀ (hz w)]

private theorem unit_pow (v : ℝ) (k : ℕ) : (unitAt v) ^ k = unitAt ((k:ℝ)*v) := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem logRatio_sine_series (α : OpenAngle) (w : openExterior) :
    HasSum (fun n : ℕ => (Real.sin (((n+1 : ℕ) : ℝ) * α) : ℂ) /
      (((n+1 : ℕ) : ℂ) * (w : ℂ) ^ (n+1))) (exteriorLogRatio α w / (2 * Complex.I)) := by
  have hs (v : ℝ) := Complex.hasSum_taylorSeries_neg_log' (ratio_lt w v)
  have H := ((hs (α:ℝ)).sub (hs (-(α:ℝ)))).div_const (2 * Complex.I)
  convert H using 1
  · funext n
    simp only [div_pow, unit_pow, mul_neg]
    simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_neg,
      Complex.ofReal_sin, Complex.sin, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring
  · unfold exteriorLogRatio
    ring

end ConstrainedGinibre.Stage2.Proofs.Logarithm
end
