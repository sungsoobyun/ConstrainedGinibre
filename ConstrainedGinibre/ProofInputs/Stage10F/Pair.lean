module
public import ConstrainedGinibre.ProofInputs.Stage10F.Cloud
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Stage10F

def pairCost (r : ℝ) (a b : ℂ) : ℝ :=
  ∫ p, -logDist p ∂(cloud r a).prod (cloud r b)

theorem cloud_log_int {r : ℝ} (hr : 0 < r) (a w : ℂ) :
    Integrable (fun z => -Real.log ‖w-z‖) (cloud r a) := by
  have h := (density_log (μ := Measure.dirac w) ENNReal.ofReal_ne_top (cloud_le hr a)
    (integrable_dirac (by simp)) (cloud_moment hr a)).2.prod_right_ae
  rw [ae_dirac_eq] at h
  exact (Filter.eventually_pure.mp h).neg

theorem pairCost_int {r : ℝ} (hr : 0 < r) (a b : ℂ) :
    Integrable (fun p => -logDist p) ((cloud r a).prod (cloud r b)) :=
  (density_log ENNReal.ofReal_ne_top (cloud_le hr b) (cloud_moment hr a) (cloud_moment hr b)).2.neg

theorem pairCost_uniform {r : ℝ} (hr : 0 < r) (a b : ℂ) :
    pairCost r a b ≤ -Real.log r+1/2 := by
  unfold pairCost
  rw [integral_prod _ (pairCost_int hr a b)]
  calc
    _ ≤ ∫ _ : ℂ, -Real.log r+1/2 ∂cloud r a :=
      integral_mono_ae (pairCost_int hr a b).integral_prod_left (integrable_const _)
        (ae_of_all _ fun x => cloud_log_uniform hr b x)
    _ = _ := by simp

/-- Averaging the logarithmic interaction over two disks decreases the cost for distinct centers. -/
theorem pairCost_center {r : ℝ} (hr : 0 < r) {a b : ℂ} (hab : a ≠ b) :
    pairCost r a b ≤ -Real.log ‖a-b‖ := by
  have ha : cloud r a ≪ (volume : Measure ℂ) :=
    (Measure.absolutelyContinuous_of_le (cloud_le hr a)).trans Measure.smul_absolutelyContinuous
  unfold pairCost
  rw [integral_prod _ (pairCost_int hr a b)]
  calc
    _ ≤ ∫ x, -Real.log ‖b-x‖ ∂cloud r a := by
      apply integral_mono_ae (pairCost_int hr a b).integral_prod_left (cloud_log_int hr a b)
      filter_upwards [ha.ae_le (Measure.ae_ne volume b)] with x hx
      simpa only [logDist, norm_sub_rev b x] using cloud_log_center hr hx
    _ ≤ _ := by simpa only [norm_sub_rev b a] using cloud_log_center hr hab.symm
end Stage10F
end
