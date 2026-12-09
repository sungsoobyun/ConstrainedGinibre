module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Proofs for the RealKernel results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.RealKernel

local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

private theorem abs_one_lt {x : ℝ} (hx : 1 < |x|) (v : ℝ) :
    x - Real.cos v ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h] at hx
  exact (not_lt_of_ge (abs_le.mpr ⟨Real.neg_one_le_cos v, Real.cos_le_one v⟩)) hx

private theorem den_pos {x : ℝ} (hx : 1 < |x|) (v : ℝ) : 0 < denAt x v := by
  have h := sq_pos_of_ne_zero (abs_one_lt hx v)
  nlinarith [Real.sin_sq_add_cos_sq v, sq_nonneg (Real.sin v)]

private theorem exterior_ne_zero {x : ℝ} (hx : 1 < |x|) : x ≠ 0 := by
  rintro rfl
  norm_num at hx

theorem realKernel_derivatives {x : ℝ} (hx : 1 < |x|) (v : ℝ) :
    0 < denAt x v ∧
    deriv (fun y : ℝ => (y ^ 2 - 1) / denAt y v) x =
      -2 * deriv (fun u : ℝ => Real.sin u / denAt x u) v := by
  have h := (den_pos hx v).ne'
  refine ⟨den_pos hx v, ?_⟩
  have hd := (((hasDerivAt_id x).pow 2).sub
    (((hasDerivAt_id x).const_mul 2).mul_const (Real.cos v))).add_const 1
  have hu := (((Real.hasDerivAt_cos v).const_mul (2 * x)).const_sub (x ^ 2)).add_const 1
  have ha := ((((hasDerivAt_id x).pow 2).sub_const 1).div hd h).deriv
  have hb := ((Real.hasDerivAt_sin v).div hu h).deriv
  rw [show deriv (fun y : ℝ => (y ^ 2 - 1) / denAt y v) x = _ from ha,
    show deriv (fun u : ℝ => Real.sin u / denAt x u) v = _ from hb]
  dsimp
  rw [← mul_div_assoc]
  congr 1
  have hs := Real.sin_sq_add_cos_sq v
  linear_combination (norm := ring_nf) -4 * x * hs

theorem sineSq_kernel_integral {x : ℝ} (hx : 1 < |x|) :
    (∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / denAt x v) = Real.pi / (2 * x ^ 2) := by
  have h₀ := exterior_ne_zero hx
  let F := fun v : ℝ => v / (2 * x ^ 2) + Real.sin v / (2 * x) -
    ((x ^ 2 - 1) / (2 * x ^ 2)) * Real.arctan (Real.sin v / (x - Real.cos v))
  have H (v : ℝ) : HasDerivAt F (Real.sin v ^ 2 / denAt x v) v := by
    have hn := abs_one_lt hx v
    have hd := (den_pos hx v).ne'
    have hu := (Real.hasDerivAt_sin v).div ((Real.hasDerivAt_cos v).const_sub x) hn
    have ha := (Real.hasDerivAt_arctan _).comp v hu
    have hs := Real.sin_sq_add_cos_sq v
    have hsum : (x - Real.cos v)^2 + Real.sin v^2 = denAt x v := by
      dsimp
      linarith only [hs]
    have hc : Real.cos v * (x - Real.cos v) - Real.sin v * - -Real.sin v =
        x * Real.cos v - 1 := by linarith only [hs]
    have hden : 1 + (Real.sin v / (x - Real.cos v)) ^ 2 =
        denAt x v / (x - Real.cos v)^2 := by
      rw [div_pow, ← hsum]
      field_simp
    have hat : HasDerivAt (fun y => Real.arctan (Real.sin y / (x - Real.cos y)))
        ((x * Real.cos v - 1) / denAt x v) v := by
      apply ha.congr_deriv
      simp only [Pi.div_apply, hden, hc, one_div, inv_div]
      rw [div_mul_div_comm, mul_comm, mul_div_mul_right _ _ (pow_ne_zero 2 hn)]
    have hh := (((hasDerivAt_id v).div_const (2 * x ^ 2)).add
      ((Real.hasDerivAt_sin v).div_const (2 * x))).sub
        (hat.const_mul ((x ^ 2 - 1) / (2 * x ^ 2)))
    apply hh.congr_deriv
    dsimp
    change _ = Real.sin v ^ 2 / (x ^ 2 - 2 * x * Real.cos v + 1)
    have hd' : x ^ 2 - 2 * x * Real.cos v + 1 ≠ 0 := hd
    have hfac : x * (x - 2 * Real.cos v) + 1 ≠ 0 := by convert hd' using 1 <;> ring
    field_simp [hfac]
    linear_combination (norm := ring_nf) -2 * x ^ 2 * hs
  have hc : Continuous (fun v : ℝ => Real.sin v ^ 2 / denAt x v) :=
    (Real.continuous_sin.pow 2).div (by fun_prop) (fun v => (den_pos hx v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => H v) (hc.intervalIntegrable ..)]
  simp [F]

end ConstrainedGinibre.Stage2.Proofs.RealKernel
end
