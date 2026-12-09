module
public import ConstrainedGinibre.ProofInputs.Stage10F.Cloud
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace Stage10F

def center (t : ℝ) (b x : ℂ) := (1-t) • x + t • b
theorem center_meas (t : ℝ) (b : ℂ) : Measurable (center t b) := by unfold center; fun_prop

theorem center_dist {t : ℝ} (ht : t < 1) (b x y : ℂ) :
    ‖center t b x-center t b y‖ = (1-t) * ‖x-y‖ := by
  simp only [center, add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht)]

private theorem center_add (t d : ℝ) (b x u : ℂ) :
    center t b x + (t*d) • u = (1-t) • x + t • (b+d • u) := by
  simp only [center, smul_add, smul_smul, add_assoc]

/-- The convex combination of a point in the constraint and a point of the interior disk stays in the constraint. -/
theorem cloud_in {K : Set ℂ} (hK : MeasurableSet K) (hc : Convex ℝ K) {b : ℂ} {d t : ℝ}
    (hd : 0 < d) (hb : closedBall b d ⊆ K) (ht : 0 < t) (ht' : t < 1) {x : ℂ} (hx : x ∈ K) :
    ∀ᵐ z ∂cloud (t*d) (center t b x), z ∈ K := by
  apply (ae_map_iff (by fun_prop) hK).2
  filter_upwards [disk_ae] with u hu
  rw [center_add]
  apply hc hx _ (sub_nonneg.mpr ht'.le) ht.le (by ring)
  apply hb
  simp only [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
  exact mul_le_of_le_one_right hd.le hu

theorem cloud_moment_bound {b x : ℂ} {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1) :
    ∀ᵐ z ∂cloud (t*d) (center t b x), moment z ≤ (1-t)*moment x+t*(‖b‖+d)^2 := by
  apply (ae_map_iff (by fun_prop) (measurableSet_le moment_meas measurable_const)).2
  filter_upwards [disk_ae] with u hu
  rw [center_add]
  have hb : ‖b+d • u‖ ≤ ‖b‖+d := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    linarith [mul_le_of_le_one_right hd.le hu]
  have hn : ‖(1-t) • x + t • (b+d • u)‖ ≤ (1-t)*‖x‖+t*(‖b‖+d) := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht'), abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_left hb ht.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  dsimp [moment]
  nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le)) (sq_nonneg (‖x‖-(‖b‖+d)))]

theorem fiber_moment_bound {b x : ℂ} {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (ht' : t < 1) :
    (∫ z, moment z ∂cloud (t*d) (center t b x)) ≤ (1-t)*moment x+t*(‖b‖+d)^2 := by
  calc
    _ ≤ ∫ _ : ℂ, (1-t)*moment x+t*(‖b‖+d)^2 ∂cloud (t*d) (center t b x) :=
      integral_mono_ae (cloud_moment (mul_pos ht hd) _) (integrable_const _) (cloud_moment_bound hd ht ht')
    _ = _ := by simp
end Stage10F
end
