module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Cauchy

/-! Stage 8. Gradient. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Gradient

open Geometry ConstrainedGinibre.Stage8.Proofs.Cauchy

theorem axis_ratio (t : Time) : (1+(t:ℝ))*A t = B t := by
  have ht : 0 ≤ (t:ℝ) := t.property
  have hl : L t * ((t:ℝ)+2) = t := div_mul_cancel₀ _ (by linarith)
  have hb := (axes t).2.1
  change (1+(t:ℝ))*((1-L t)/B t) = B t
  rw [← mul_div_assoc, div_eq_iff hb.ne']
  linear_combination -hl - (axes t).2.2.1

theorem interior_coeff (t : Time) :
    scale t * (1-(A t-B t)/(A t+B t)) = 1+(t:ℝ) ∧
    scale t * (1+(A t-B t)/(A t+B t)) = 1 := by
  obtain ⟨hu,hv,_,_⟩ := axes t
  have hs := add_pos hu hv
  have he : 2 = (1+(t:ℝ))*(A t*(A t+B t)) := by
    rw [← mul_assoc,axis_ratio,mul_comm]
    exact (sum_axes t).symm
  constructor
  · calc
      _ = 2/(A t*(A t+B t)) := by unfold scale; field_simp [hu.ne',hv.ne',hs.ne'] <;> ring
      _ = _ := (div_eq_iff (mul_pos hu hs).ne').mpr he
  · calc
      _ = 2/((A t+B t)*B t) := by unfold scale; field_simp [hu.ne',hv.ne',hs.ne'] <;> ring
      _ = _ := by rw [sum_axes]; norm_num

theorem inside_value (ellipse : EllipseCauchyPrinciple) (t : Time) (ht : 0 < (t:ℝ))
    (a : ℝ) (ha : B t ≤ a) {z : ℂ} (hz : z ∈ K t a) :
    HasCauchyValue (regEllipseMeasure t a) z (wallDz t a z) := by
  have h := inside ellipse t ht a hz
  have hx : z.re ≤ a := ((regularisedEllipse_geometry t a).2.2.2.2.mpr ha) hz
  obtain ⟨h1,h2⟩ := interior_coeff t
  convert h using 2
  apply Complex.ext
  · simp only [wallDz, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, centre, min_eq_left (sub_nonpos.mpr hx), zero_mul, sub_zero]
    linear_combination -(z.re-C t a)*h1 + centre_identity t a
  · simp only [wallDz, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_im,
      Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, centre, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero, sub_zero]
    linear_combination z.im*h2

theorem sign_products (t : Time) (a : ℝ) (ha : B t ≤ a) {z w : ℂ} (hw : 1 < ‖w‖)
    (he : z-centre t a = (mid t : ℂ)*w + (dif t : ℂ)/w) :
    0 ≤ (((wallDz t a z).re - ((B t:ℂ)/w).re) * (z.re-C t a)) ∧
    0 ≤ ((z.im + ((B t:ℂ)/w).im) * z.im) := by
  let p := (Complex.normSq w)⁻¹
  have hns : 1 < Complex.normSq w := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖w‖-1)]
  have hp : 0 ≤ p := inv_nonneg.mpr (zero_le_one.trans hns.le)
  have hp1 : 0 ≤ 1-p := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hns).le
  have hX : z.re-C t a = (mid t + dif t*p)*w.re := by
    have := congrArg Complex.re he
    simp [Complex.div_re,Complex.mul_re,div_eq_mul_inv] at this
    dsimp [p,mid,dif,centre] at *
    linarith only [this]
  have hY : z.im = (mid t - dif t*p)*w.im := by
    have := congrArg Complex.im he
    simp [Complex.div_im,Complex.mul_im,div_eq_mul_inv] at this
    dsimp [p,mid,dif,centre] at *
    linarith only [this]
  have hVr : ((B t:ℂ)/w).re = B t*p*w.re := by
    simp [Complex.div_re,p,div_eq_mul_inv]; ring
  have hVi : ((B t:ℂ)/w).im = -(B t*p*w.im) := by
    simp [Complex.div_im,p,div_eq_mul_inv]; ring
  have hM : 0 < mid t := half_pos (add_pos (axes t).1 (axes t).2.1)
  have hmx : 0 ≤ mid t + dif t*p := by
    have heq : mid t + dif t*p = mid t*(1-p)+A t*p := by unfold mid dif; ring
    rw [heq]; exact add_nonneg (mul_nonneg hM.le hp1) (mul_nonneg (axes t).1.le hp)
  have hmy : 0 ≤ mid t - dif t*p := by
    have heq : mid t - dif t*p = mid t*(1-p)+B t*p := by unfold mid dif; ring
    rw [heq]; exact add_nonneg (mul_nonneg hM.le hp1) (mul_nonneg (axes t).2.1.le hp)
  have hxform : (1+(t:ℝ))*(mid t+dif t*p)-B t*p = (1+(t:ℝ))*mid t*(1-p) := by
    dsimp [mid,dif]
    linear_combination p * axis_ratio t
  have hyform : mid t-dif t*p-B t*p = mid t*(1-p) := by unfold mid dif; ring
  constructor
  · by_cases hleft : z.re ≤ a
    · have heq : (wallDz t a z).re = (1+(t:ℝ))*(z.re-C t a) := by
        simp [wallDz,min_eq_left (sub_nonpos.mpr hleft)]
        linear_combination centre_identity t a
      rw [heq,hX,hVr]
      have hpure := mul_nonneg (mul_nonneg (by linarith [show 0 ≤ (t:ℝ) from t.property] : 0 ≤ 1+(t:ℝ)) hM.le) hp1
      have hh := mul_nonneg (mul_nonneg hpure hmx) (sq_nonneg w.re)
      convert hh using 1
      calc
        _ = ((1+(t:ℝ))*(mid t+dif t*p)-B t*p) * (mid t+dif t*p) * w.re^2 := by ring
        _ = _ := by rw [hxform]
    · have hc : C t a + A t ≤ a := (rightmost (v := B t) (axes t).1).mp
          ((regularisedEllipse_geometry t a).2.2.2.2.mpr ha)
      have hnorm : ‖(B t:ℂ)/w‖ ≤ B t := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (axes t).2.1]
        exact (div_le_iff₀ (zero_lt_one.trans hw)).2 (by nlinarith [mul_nonneg (axes t).2.1.le (sub_nonneg.mpr hw.le)])
      have hre := (Complex.re_le_norm ((B t:ℂ)/w)).trans hnorm
      simp [wallDz,min_eq_right (sub_nonneg.mpr (le_of_not_ge hleft))]
      exact mul_nonneg (by linarith) (by linarith [(axes t).1])
  · rw [hVi,hY]
    have hh := mul_nonneg (mul_nonneg (mul_nonneg hM.le hp1) hmy) (sq_nonneg w.im)
    convert hh using 1
    calc
      _ = (mid t-dif t*p-B t*p) * (mid t-dif t*p) * w.im^2 := by ring
      _ = _ := by rw [hyform]

end ConstrainedGinibre.Stage8.Proofs.Gradient
end
