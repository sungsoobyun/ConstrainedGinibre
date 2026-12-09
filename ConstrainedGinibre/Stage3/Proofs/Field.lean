module

public import ConstrainedGinibre.Stage3.Definitions
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Field

theorem hinge_derivative (x : ℝ) : HasDerivAt (fun u : ℝ => (max u 0)^2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right hy.le]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun u : ℝ => (max u 0)^2) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr_of_mem _ (by simp)
      intro y hy
      simp [max_eq_right (show y ≤ 0 from hy)]
    have hr : HasDerivWithinAt (fun u : ℝ => (max u 0)^2) 0 (Ici 0) 0 := by
      have hh : HasDerivAt (fun u : ℝ => u^2) 0 0 := by simpa using (hasDerivAt_pow 2 (0:ℝ))
      apply hh.hasDerivWithinAt.congr_of_mem _ (by simp)
      intro y hy
      simp [max_eq_left (show 0 ≤ y from hy)]
    simpa using hl.union hr
  · rw [max_eq_left hx.le]
    apply (show HasDerivAt (fun u : ℝ => u^2) (2*x) x by simpa using hasDerivAt_pow 2 x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [max_eq_left hy.le]

theorem q_as_sum (t : Ici (0:ℝ)) (a : ℝ) :
    regularisedQ t a = fun z : ℂ => z.re^2 + z.im^2 + (t:ℝ) * (max (a-z.re) 0)^2 := by
  funext z
  unfold regularisedQ quadraticField wallPenalty
  rw [Real.coe_toNNReal _ (mul_nonneg t.property (sq_nonneg _)), Complex.sq_norm, Complex.normSq_apply]
  ring

theorem q_diff (t : Ici (0:ℝ)) (a : ℝ) (z : ℂ) : DifferentiableAt ℝ (regularisedQ t a) z ∧
    ∀ h : ℂ, fderiv ℝ (regularisedQ t a) z h = 2 * (wallDz t a z * h).re := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have ha := (hasFDerivAt_const (𝕜 := ℝ) a z).sub hr
  have hh := (hinge_derivative (a-z.re)).comp_hasFDerivAt z ha
  have hq := ((hr.pow 2).add (hi.pow 2)).add (hh.const_mul (t:ℝ))
  rw [q_as_sum]
  refine ⟨hq.differentiableAt, fun h => ?_⟩
  change HasFDerivAt (fun z : ℂ => z.re^2 + z.im^2 + (t:ℝ) * (max (a-z.re) 0)^2) _ z at hq
  rw [hq.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] 
  simp [wallDz, Complex.mul_re]
  rcases le_total a z.re with hx | hx
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
    ring

theorem wall_lip (t : Ici (0:ℝ)) (a : ℝ) (z w : ℂ) :
    ‖wallDz t a z - wallDz t a w‖ ≤ (1 + (t:ℝ)) * ‖z-w‖ := by
  have hmin : |min (z.re-a) 0 - min (w.re-a) 0| ≤ ‖z-w‖ := by
    have h := abs_min_sub_min_le_max (z.re-a) 0 (w.re-a) 0
    simp only [sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_left (abs_nonneg (z.re-w.re))] at h
    exact h.trans (Complex.abs_re_le_norm (z-w))
  rw [wallDz, wallDz, add_sub_add_comm, ← star_sub, ← Complex.ofReal_sub, ← mul_sub]
  calc
    _ ≤ ‖star (z-w)‖ + ‖(((t:ℝ) * _ : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (1+(t:ℝ))*‖z-w‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.property, norm_star]
      nlinarith [mul_le_mul_of_nonneg_left hmin t.property]


theorem regularisedQ_regular (t : Ici (0 : ℝ)) (a : ℝ) :
    Continuous (wallPenalty t a) ∧ ContDiff ℝ 1 (regularisedQ t a) ∧
    LipschitzWith (Real.toNNReal (2 * (1 + (t : ℝ)))) (fderiv ℝ (regularisedQ t a)) ∧
    ∀ z h : ℂ, fderiv ℝ (regularisedQ t a) z h = 2 * (wallDz t a z * h).re := by
  have ht : 0 ≤ (t:ℝ) := t.property
  have hl : LipschitzWith (Real.toNNReal (2 * (1 + (t:ℝ)))) (fderiv ℝ (regularisedQ t a)) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro z w
    rw [Real.coe_toNNReal _ (by positivity)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    rw [ContinuousLinearMap.sub_apply, (q_diff t a z).2, (q_diff t a w).2,
      ← mul_sub, ← Complex.sub_re, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * ‖(wallDz t a z - wallDz t a w) * h‖ := by gcongr; exact Complex.abs_re_le_norm _
      _ ≤ _ := by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_right (wall_lip t a z w) (norm_nonneg h)]
  refine ⟨?_, contDiff_one_iff_fderiv.mpr ⟨fun z => (q_diff t a z).1, hl.continuous⟩, hl, fun z => (q_diff t a z).2⟩
  unfold wallPenalty
  fun_prop

end ConstrainedGinibre.Stage3.Proofs.Field
end
