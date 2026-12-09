module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.Poisson
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

/-! Proofs for the SchwarzFourier results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.SchwarzFourier

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)

private theorem unit_pow (k : ℕ) (v : ℝ) :
    (unitAt v)^k = unitAt ((k:ℝ)*v) := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem moment (g : ℝ → ℝ) (hg : Continuous g) (he : ∀ v, g (-v) = g v) (k : ℕ) :
    (∫ v in -Real.pi..Real.pi, (unitAt v)^k * (g v : ℂ)) =
      ((∫ v in -Real.pi..Real.pi, g v * Real.cos ((k:ℝ)*v) : ℝ):ℂ) := by
  simp_rw [unit_pow]
  have h1 : Continuous (fun v : ℝ => unitAt ((k:ℝ)*v) * (g v : ℂ)) := by fun_prop
  have h2 : Continuous (fun v : ℝ => g v * Real.cos ((k:ℝ)*v)) := by fun_prop
  rw [Poisson.reflect_integral h1, Poisson.reflect_integral h2, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro v _
  simp only [he, mul_neg, Real.cos_neg, Complex.ofReal_add, Complex.ofReal_mul]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im,
    Real.cos_neg, Real.sin_neg, zero_mul, mul_zero, one_mul] <;> ring

theorem schwarz_fourier_integral (p : MixedWall) (w : openExterior) :
    IntervalIntegrable (fun v : ℝ => kernelAt (w : ℂ) v * (boundaryX p v : ℂ))
      volume (-Real.pi) Real.pi ∧
    HasSum (fun n : ℕ =>
      ((1 / Real.pi * ∫ v in -Real.pi..Real.pi,
        boundaryX p v * Real.cos (((n+1 : ℕ) : ℝ) * v) : ℝ) : ℂ) / (w : ℂ) ^ (n+1))
      (exteriorSchwarz p w -
        ((1 / (2 * Real.pi) * ∫ v in -Real.pi..Real.pi, boundaryX p v : ℝ) : ℂ)) := by
  let X := boundaryX p
  let z := fun v : ℝ => unitAt v / (w:ℂ)
  let r := ‖(w:ℂ)‖⁻¹
  have hw : 1 < ‖(w:ℂ)‖ := w.property
  have hw₀ : (w:ℂ) ≠ 0 := by intro h; norm_num [h] at hw
  have hden (v : ℝ) : (w:ℂ) - unitAt v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,norm_circleMap_zero] at hw
    norm_num at hw
  have hn (v : ℝ) : ‖z v‖ = r := by simp [z,r,norm_circleMap_zero]
  have hc : Continuous X := (boundary_regularity p).1
  have hx : Continuous (fun v : ℝ => (X v : ℂ)) := Complex.continuous_ofReal.comp hc
  have hK : Continuous (fun v : ℝ => kernelAt (w:ℂ) v * (X v:ℂ)) := (Poisson.kernel_continuous hw).mul hx
  refine ⟨hK.intervalIntegrable .., ?_⟩
  have hr : r < 1 := inv_lt_one_of_one_lt₀ hw
  have hs := (summable_nat_add_iff (f := fun n : ℕ => r^n) 1).mpr
    (summable_geometric_of_lt_one (show 0 ≤ r by positivity) hr)
  let f := fun (n : ℕ) (v : ℝ) => z v ^ (n+1) * (X v : ℂ)
  have hp (v : ℝ) : HasSum (fun n => f n v)
      ((kernelAt (w:ℂ) v * (X v:ℂ) - (X v:ℂ)) / 2) := by
    have H := (((hasSum_geometric_of_norm_lt_one ((hn v).trans_lt hr)).mul_right (z v)).mul_right (X v:ℂ))
    simp only [← pow_succ] at H
    convert H using 1
    dsimp [z]
    have hd := hden v
    field_simp
    ring
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -Real.pi) (b := Real.pi) (μ := volume)
    (F := f) (fun n v => r^(n+1) * |X v|)
    (fun n => (by unfold f z; fun_prop : Continuous (f n)).aestronglyMeasurable)
    (fun n => ae_of_all _ (fun v _ => by simp [f,hn,norm_mul,norm_pow]))
    (ae_of_all _ (fun v _ => hs.mul_right _))
    (by simp_rw [tsum_mul_right]; exact (continuous_const.mul hc.abs).intervalIntegrable ..)
    (ae_of_all _ (fun v _ => hp v))
  have he (v : ℝ) : X (-v) = X v := by simp [X,boundaryX]
  convert H.div_const (Real.pi:ℂ) using 1
  · funext n
    have hh (v : ℝ) : f n v = ((unitAt v)^(n+1)*(X v:ℂ)) / (w:ℂ)^(n+1) := by
      dsimp [f,z]; rw [div_pow]; ring
    simp_rw [hh]
    rw [intervalIntegral.integral_div, moment X hc he]
    push_cast
    ring
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hK.intervalIntegrable ..)
      (hx.intervalIntegrable ..), intervalIntegral.integral_ofReal]
    unfold exteriorSchwarz
    dsimp only [X]
    push_cast
    ring

end ConstrainedGinibre.Stage2.Proofs.SchwarzFourier
end
