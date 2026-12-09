module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Field
public import ConstrainedGinibre.Stage3.Proofs.Density
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Wall

open Density

theorem affine_wall (t : Ici (0:ℝ)) (a : ℝ) (z : ℂ) (hz : z.re ≠ a) :
    ContDiffAt ℝ 1 (wallDz t a) z ∧ dbar (wallDz t a) z = (wallLaplacian t a z : ℂ) := by
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
  let r := Complex.ofRealCLM.comp Complex.reCLM
  rcases lt_or_gt_of_ne hz with h | h
  · let f := fun w : ℂ => c w + (t:ℝ) • (r w - (a:ℂ))
    have he : wallDz t a =ᶠ[𝓝 z] f := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt_const h] with w hw
      simp [wallDz, min_eq_left (sub_nonpos.mpr hw.le), f,c,r, Complex.real_smul, Complex.star_def]
      <;> rfl
    have hd := c.hasFDerivAt (x := z) |>.add ((r.hasFDerivAt.sub (hasFDerivAt_const (𝕜 := ℝ) (a:ℂ) z)).const_smul (t:ℝ))
    change HasFDerivAt f _ z at hd
    have hc : ContDiff ℝ 1 f := c.contDiff.add ((r.contDiff.sub contDiff_const).const_smul _)
    refine ⟨hc.contDiffAt.congr_of_eventuallyEq he, ?_⟩
    rw [dbar, he.fderiv_eq, hd.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, Complex.real_smul]
    simp [wallLaplacian,h,h.asymm,c,r,← mul_assoc, Complex.I_mul_I] 
    <;> push_cast <;> ring
  · have he : wallDz t a =ᶠ[𝓝 z] c := by
      filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt h] with w hw
      simp [wallDz, min_eq_right (sub_nonneg.mpr hw.le), c, Complex.star_def]
    refine ⟨c.contDiff.contDiffAt.congr_of_eventuallyEq he, ?_⟩
    rw [dbar, he.fderiv_eq, c.fderiv]
    simp [c,wallLaplacian,h,Complex.I_mul_I]

theorem wall_wirtinger (t : Ici (0:ℝ)) (a : ℝ) :
    wirtingerReal (regularisedQ t a) = wallDz t a := by
  funext z
  simp only [wirtingerReal, (Field.q_diff t a z).2]
  generalize wallDz t a z = w
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring


end ConstrainedGinibre.Stage3.Proofs.Wall
end
