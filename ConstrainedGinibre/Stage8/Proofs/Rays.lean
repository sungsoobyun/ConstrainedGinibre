module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Cauchy

/-! Stage 8. Rays. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Rays

open Geometry ConstrainedGinibre.Stage8.Proofs.Cauchy

def ray (t : Time) (a : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  centre t a + (r:ℂ)*(z-centre t a)

theorem ray_deriv (t : Time) (a : ℝ) (z : ℂ) (r : ℝ) :
    HasDerivAt (ray t a z) (z-centre t a) r := by
  change HasDerivAt (fun x : ℝ => centre t a + (x:ℂ)*(z-centre t a)) _ r
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (z-centre t a)).const_add (centre t a)

theorem ray_mem (t : Time) (a : ℝ) {z : ℂ} (hz : z ∈ K t a) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ray t a z r ∈ K t a := by
  change ((z.re-C t a)/A t)^2+(z.im/B t)^2 ≤ 1 at hz
  change (((ray t a z r).re-C t a)/A t)^2+((ray t a z r).im/B t)^2 ≤ 1
  simp [ray,Complex.mul_re,Complex.mul_im]
  calc
    _ = r^2*(((z.re-C t a)/A t)^2+(z.im/B t)^2) := by ring
    _ ≤ r^2*1 := mul_le_mul_of_nonneg_left hz (sq_nonneg _)
    _ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2.le) (show 0 ≤ r+1 by linarith [hr.1])]

theorem ray_test (t : Time) (a : ℝ) (F : ℂ → ℝ) (hF : Differentiable ℝ F)
    (hin : ∀ z ∈ K t a, ∀ d : ℂ, fderiv ℝ F z d = 0)
    (hout : ∀ z ∉ K t a, 0 ≤ fderiv ℝ F z (z-centre t a)) :
    (∀ z ∈ K t a, F z = F (centre t a)) ∧ ∀ z, F (centre t a) ≤ F z := by
  have hm (z : ℂ) : ∃ r ∈ Ioo (0:ℝ) 1, fderiv ℝ F (ray t a z r) (z-centre t a) = F z - F (centre t a) := by
    let f (x : ℝ) := F (ray t a z x)
    let d (x : ℝ) := fderiv ℝ F (ray t a z x) (z-centre t a)
    have hd (x : ℝ) : HasDerivAt f (d x) x := (hF _).hasFDerivAt.comp_hasDerivAt x (ray_deriv t a z x)
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
      (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).continuousOn
      (fun x _ => hd x)
    exact ⟨r,hr,by simpa [f,d,ray] using he⟩
  constructor
  · intro z hz
    obtain ⟨r,hr,he⟩ := hm z
    rw [hin _ (ray_mem t a hz hr)] at he
    linarith
  · intro z
    obtain ⟨r,hr,he⟩ := hm z
    by_cases h : ray t a z r ∈ K t a
    · rw [hin _ h] at he
      linarith
    · have hp := hout _ h
      have hh : ray t a z r - centre t a = r • (z-centre t a) := by simp [ray,Complex.real_smul]
      rw [hh, map_smul, smul_eq_mul, he] at hp
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp hr.1)

end ConstrainedGinibre.Stage8.Proofs.Rays
end
