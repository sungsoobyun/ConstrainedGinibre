module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.BoundaryRegularity
public import Mathlib.Tactic

/-! Proofs for the Poisson results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Poisson

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "denAt" => fun (x v : ℝ) => x ^ 2 - 2 * x * Real.cos v + 1

theorem kernel_continuous {w : ℂ} (hw : 1 < ‖w‖) : Continuous (kernelAt w) := by
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro v h
  rw [sub_eq_zero.mp h, norm_circleMap_zero] at hw
  norm_num at hw

private theorem circle_kernel_re (r θ v : ℝ) :
    (kernelAt (circleMap 0 r θ) v).re = (r^2 - 1) / denAt r (θ-v) := by
  simp only [Complex.div_re, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, circleMap_zero_re, circleMap_zero_im, one_mul]
  have hd : Complex.normSq (circleMap 0 r θ - unitAt v) = denAt r (θ-v) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, circleMap_zero_re,
      circleMap_zero_im, one_mul, Real.cos_sub]
    linear_combination (norm := ring_nf) r^2 * (Real.sin_sq_add_cos_sq θ) + (Real.sin_sq_add_cos_sq v)
  rw [hd]
  rw [← add_div]
  congr 1
  linear_combination (norm := ring_nf) r^2 * (Real.sin_sq_add_cos_sq θ) - (Real.sin_sq_add_cos_sq v)

theorem reflect_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) :
    (∫ v in -Real.pi..Real.pi, f v) = ∫ v in (0:ℝ)..Real.pi, f (-v) + f v := by
  have hn : Continuous (fun x : ℝ => f (-x)) := hf.comp continuous_neg
  rw [intervalIntegral.integral_add (hn.intervalIntegrable ..) (hf.intervalIntegrable ..),
    intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable ..) (hf.intervalIntegrable ..)]

theorem schwarz_poisson_value (p : MixedWall) {r : ℝ} (hr : 1 < r) (θ : ℝ) :
    (Hform p (circleMap 0 r θ)).re = 1 / (2 * Real.pi) *
      ∫ v in -Real.pi..Real.pi, (r ^ 2 - 1) / denAt r (θ - v) * boundaryX p v := by
  let f := fun v : ℝ => kernelAt (circleMap 0 r θ) v * (boundaryX p v : ℂ)
  have hw : 1 < ‖circleMap 0 r θ‖ := by simpa [norm_circleMap_zero, abs_of_pos (by linarith : 0 < r)] using hr
  have hf : Continuous f := (kernel_continuous hw).mul (Complex.continuous_ofReal.comp (boundary_regularity p).1)
  change ((1 / (2 * (Real.pi:ℂ))) * ∫ v in -Real.pi..Real.pi, f v).re = _
  rw [show 1 / (2 * (Real.pi:ℂ)) = ((1/(2*Real.pi):ℝ):ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  congr 1
  change RCLike.re (∫ v in -Real.pi..Real.pi, f v) = _
  rw [← intervalIntegral.intervalIntegral_re (hf.intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro v _
  simp [f, circle_kernel_re]

theorem schwarz_real_value (p : MixedWall) {x : ℝ} (hx : 1 < |x|) :
    Hform p (x : ℂ) = ((1 / Real.pi *
      ∫ v in (0 : ℝ)..Real.pi, (x ^ 2 - 1) / denAt x v * boundaryX p v : ℝ) : ℂ) := by
  let f := fun v : ℝ => kernelAt (x:ℂ) v * (boundaryX p v : ℂ)
  have hw : 1 < ‖(x:ℂ)‖ := by simpa using hx
  have hf : Continuous f := (kernel_continuous hw).mul (Complex.continuous_ofReal.comp (boundary_regularity p).1)
  have hconj (v : ℝ) : f (-v) = star (f v) := by
    have hs : boundaryX p (-v) = boundaryX p v := by simp [boundaryX]
    simp only [f, hs, star_mul', star_div₀, star_add, star_sub, Complex.star_def,
      Complex.conj_ofReal, conj_circleMap_zero]
  have hreal (v : ℝ) : (f v).re = (x^2-1)/denAt x v * boundaryX p v := by
    have h := circle_kernel_re x 0 v
    simpa [f, circleMap] using congrArg (fun a : ℝ => a * boundaryX p v) h
  change _ * (∫ v in -Real.pi..Real.pi, f v) = _
  rw [reflect_integral hf]
  simp_rw [hconj]
  have he (v : ℝ) : star (f v) + f v = ((2*((x^2-1)/denAt x v * boundaryX p v):ℝ):ℂ) := by
    rw [← hreal]
    apply Complex.ext <;> simp <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  push_cast
  ring

end ConstrainedGinibre.Stage2.Proofs.Poisson
end
