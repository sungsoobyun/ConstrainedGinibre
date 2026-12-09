module
public import ConstrainedGinibre.ProofInputs.Stage10F.Disk
public import ConstrainedGinibre.ProofInputs.Stage10F.Density
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric
open scoped BigOperators ENNReal Topology
namespace Stage10F

def cloud (r : ℝ) (a : ℂ) : Measure ℂ := disk.map (fun u => a + r • u)
instance (r : ℝ) (a : ℂ) : IsProbabilityMeasure (cloud r a) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
def densityCap (r : ℝ) : ℝ := Real.pi⁻¹ * |(r ^ 2)⁻¹|

theorem cloud_le {r : ℝ} (hr : 0 < r) (a : ℂ) :
    cloud r a ≤ ENNReal.ofReal (densityCap r) • volume := by
  unfold cloud
  refine (Measure.map_mono disk_le (by fun_prop)).trans_eq ?_
  rw [Measure.map_smul]
  have h : (fun u : ℂ => a + r • u) = (a + ·) ∘ (r • ·) := rfl
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hr.ne',
    Measure.map_smul, map_add_left_eq_self]
  all_goals first | fun_prop | simp [densityCap, smul_smul, ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]

theorem cloud_ae {r : ℝ} (hr : 0 < r) (a : ℂ) : ∀ᵐ z ∂cloud r a, ‖z-a‖ ≤ r := by
  apply (ae_map_iff (by fun_prop) (by measurability)).mpr
  filter_upwards [disk_ae] with u hu
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hu

theorem cloud_moment {r : ℝ} (hr : 0 < r) (a : ℂ) : Integrable moment (cloud r a) := by
  apply Integrable.of_bound moment_meas.aestronglyMeasurable ((‖a‖+r)^2)
  filter_upwards [cloud_ae hr a] with z hz
  have h : ‖z‖ ≤ ‖a‖+r := by calc
    ‖z‖ = ‖a+(z-a)‖ := by congr 1; abel
    _ ≤ ‖a‖+‖z-a‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  simpa [moment,Real.norm_eq_abs,abs_of_nonneg] using pow_le_pow_left₀ (norm_nonneg z) h 2

theorem cloud_log_eq {r : ℝ} (hr : 0 < r) (a w : ℂ) :
    (∫ z, -Real.log ‖w-z‖ ∂cloud r a) =
      -Real.log r + (if ‖(w-a)/(r:ℂ)‖ ≤ 1 then (1-‖(w-a)/(r:ℂ)‖^2)/2
        else -Real.log ‖(w-a)/(r:ℂ)‖) := by
  let v := (w-a)/(r:ℂ)
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hv : ∀ᵐ u ∂disk, u ≠ v := by
    apply (Measure.absolutelyContinuous_of_le disk_le).trans Measure.smul_absolutelyContinuous |>.ae_le
    exact Measure.ae_ne volume v
  rw [cloud, integral_map (by fun_prop) (by exact (Real.measurable_log.comp (continuous_const.sub continuous_id).norm.measurable).neg.aestronglyMeasurable)]
  calc
    _ = ∫ u, -Real.log r + -Real.log ‖v-u‖ ∂disk := by
      apply integral_congr_ae
      filter_upwards [hv] with u hu
      have he : w-(a+r • u) = (r:ℂ)*(v-u) := by
        rw [Complex.real_smul]; dsimp [v]; field_simp; ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
        Real.log_mul hr.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hu.symm))]; ring
    _ = _ := by rw [integral_add (integrable_const _) (disk_integrable_log v), integral_const,
      probReal_univ, one_smul, diskPotential]

theorem cloud_log_uniform {r : ℝ} (hr : 0 < r) (a w : ℂ) :
    (∫ z, -Real.log ‖w-z‖ ∂cloud r a) ≤ -Real.log r + 1/2 := by
  rw [cloud_log_eq hr]; split_ifs with h
  · nlinarith [sq_nonneg ‖(w-a)/(r:ℂ)‖]
  · have := Real.log_nonneg (le_of_not_ge h)
    linarith

theorem cloud_log_center {r : ℝ} (hr : 0 < r) {a w : ℂ} (hw : w ≠ a) :
    (∫ z, -Real.log ‖w-z‖ ∂cloud r a) ≤ -Real.log ‖w-a‖ := by
  let t := ‖w-a‖/r
  have ht : 0 < t := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw)) hr
  have he : ‖(w-a)/(r:ℂ)‖ = t := by simp [t, norm_div, abs_of_pos hr]
  have hlog : Real.log t = Real.log ‖w-a‖ - Real.log r :=
    Real.log_div (norm_pos_iff.mpr (sub_ne_zero.mpr hw)).ne' hr.ne'
  rw [cloud_log_eq hr, he]
  split_ifs
  · have h := Real.log_le_sub_one_of_pos (sq_pos_of_pos ht)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  · linarith
end Stage10F
end
