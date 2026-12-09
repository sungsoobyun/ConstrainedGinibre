module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Gradient
public import ConstrainedGinibre.Stage8.Proofs.Rays
public import ConstrainedGinibre.Stage8.Proofs.Density

/-! Stage 8. Potential. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Potential

open Geometry ConstrainedGinibre.Stage8.Proofs.Cauchy

theorem regularisedEllipse_eulerLagrange (ellipse : EllipseCauchyPrinciple)
    (newton : NewtonianDensityPrinciple) (t : Ici (0 : ℝ)) (ht : 0 < (t : ℝ))
    (a : ℝ) (ha : Real.sqrt (1 + (regStrength t : ℝ)) ≤ a) :
    ∃ (u : ℂ → ℝ) (k : ℝ), Continuous u ∧
      (∀ z, HasLogPotentialValue (regEllipseMeasure t a) z (u z : EReal)) ∧
      (∀ z ∈ closedAxisEllipse (regEllipseCentre t a) (regEllipseXRadius t) (regEllipseYRadius t),
        2 * u z + quadraticField (wallPenalty t a) z = k) ∧
      ∀ z, k ≤ 2 * u z + quadraticField (wallPenalty t a) z := by
  obtain ⟨hρ,hμ⟩ := Density.density_spec t a
  obtain ⟨u,huc,hu,hgrad⟩ := newton.potential _ hρ
  rw [hμ] at hu hgrad
  let F (z : ℂ) := 2*u z + quadraticField (wallPenalty t a) z
  have hF (z : ℂ) : DifferentiableAt ℝ F z :=
    ((huc.differentiable (by norm_num) z).const_mul 2).add (Stage3.Proofs.Field.q_diff t a z).1
  have hdiff (z v : ℂ) (hv : HasCauchyValue (regEllipseMeasure t a) z v) (d : ℂ) :
      fderiv ℝ F z d = 2*((wallDz t a z-v)*d).re := by
    obtain ⟨b,hb,hb'⟩ := hgrad z
    have he : b = v := hb.2.2.trans hv.2.2.symm
    subst b
    have hd := (((huc.differentiable (by norm_num) z).hasFDerivAt.const_mul 2).add
      (Stage3.Proofs.Field.q_diff t a z).1.hasFDerivAt)
    change HasFDerivAt F _ z at hd
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
      hb', (Stage3.Proofs.Field.q_diff t a z).2, sub_mul, Complex.sub_re]
    ring
  refine ⟨u,F (centre t a),huc.continuous,hu,Rays.ray_test t a F hF ?_ ?_⟩
  · intro z hz d
    rw [hdiff _ _ (Gradient.inside_value ellipse t ht a ha hz)]
    simp
  · intro z hz
    obtain ⟨w,hw,he,hv⟩ := outside ellipse t ht a hz
    rw [hdiff _ _ hv]
    obtain ⟨hx,hy⟩ := Gradient.sign_products t a ha hw he
    have him : (wallDz t a z).im = -z.im := by simp [wallDz]
    rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, him]
    simp only [Complex.sub_re,Complex.sub_im,centre,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    linarith only [hx,hy]

end ConstrainedGinibre.Stage8.Proofs.Potential
end
