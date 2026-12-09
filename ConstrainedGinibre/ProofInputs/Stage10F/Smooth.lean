module
public import ConstrainedGinibre.ProofInputs.Stage10F.Geometry
public import ConstrainedGinibre.ProofInputs.Stage10F.Pair
public import ConstrainedGinibre.ProofInputs.Stage10F.Mix
@[expose] public noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Metric
open scoped Topology ENNReal
namespace Stage10F
variable {X : Type*} [MeasurableSpace X]

abbrev shrink (z : X → ℂ) (hz : Measurable z) (b : ℂ) (d t : ℝ) :=
  cloudKernel (t*d) (center t b ∘ z) ((center_meas t b).comp hz)
abbrev smooth (μ : Measure X) (z : X → ℂ) (hz : Measurable z) (b : ℂ) (d t : ℝ) :=
  shrink z hz b d t ∘ₘ μ

theorem smooth_mem {μ : Measure X} {z : X → ℂ} (hz : Measurable z) {K : Set ℂ}
    (hK : IsClosed K) (hc : Convex ℝ K) {b : ℂ} {d t : ℝ} (hd : 0 < d)
    (hb : closedBall b d ⊆ K) (ht : 0 < t) (ht' : t < 1) (hx : ∀ᵐ x ∂μ, z x ∈ K) :
    ∀ᵐ y ∂smooth μ z hz b d t, y ∈ K :=
  Measure.ae_comp_of_ae_ae hK.measurableSet (hx.mono fun _ hi => cloud_in hK.measurableSet hc hd hb ht ht' hi)

theorem smooth_moment {μ : Measure X} [IsProbabilityMeasure μ] {z : X → ℂ} (hz : Measurable z)
    (hQ : Integrable (fun x => moment (z x)) μ) (b : ℂ) {d t : ℝ} (hd : 0 < d)
    (ht : 0 < t) (ht' : t < 1) :
    Integrable moment (smooth μ z hz b d t) ∧
    (∫ y, moment y ∂smooth μ z hz b d t) ≤ (1-t)*(∫ x, moment (z x) ∂μ)+t*(‖b‖+d)^2 := by
  let κ := shrink z hz b d t
  have hfin (x : X) : Integrable moment (κ x) := cloud_moment (mul_pos ht hd) _
  have hnn (y : ℂ) : 0 ≤ moment y := sq_nonneg _
  have hf (x : X) : (∫ y, moment y ∂κ x) ≤ (1-t)*moment (z x)+t*(‖b‖+d)^2 :=
    fiber_moment_bound hd ht ht'
  have hI : Integrable (fun x => ∫ y, moment y ∂κ x) μ := by
    apply ((hQ.const_mul (1-t)).add (integrable_const (t*(‖b‖+d)^2))).mono'
      (moment_meas.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simpa [Real.norm_of_nonneg (integral_nonneg hnn)] using hf x
  have hν : Integrable moment (κ ∘ₘ μ) := by
    apply (Measure.integrable_comp_iff moment_meas.aestronglyMeasurable).2
    exact ⟨ae_of_all _ hfin, by simpa only [Real.norm_of_nonneg (hnn _)] using hI⟩
  refine ⟨hν, ?_⟩
  rw [integral_mixture hν]
  calc
    _ ≤ ∫ x, (1-t)*moment (z x)+t*(‖b‖+d)^2 ∂μ :=
      integral_mono_ae hI ((hQ.const_mul _).add (integrable_const _)) (ae_of_all _ hf)
    _ = _ := by rw [integral_add (hQ.const_mul _) (integrable_const _), integral_const_mul]; simp

/-- Disintegrate the signed pair interaction of the smoothed measure over two independent centers. -/
theorem smooth_pair {μ : Measure X} [IsProbabilityMeasure μ] {z : X → ℂ} (hz : Measurable z)
    (b : ℂ) {d t : ℝ} (hr : 0 < t*d) (hQ : Integrable moment (smooth μ z hz b d t)) :
    let ν := smooth μ z hz b d t
    (∀ᵐ p ∂ν.prod ν, p.1 ≠ p.2) ∧ Integrable logDist (ν.prod ν) ∧
    Integrable (fun p : X × X => pairCost (t*d) (center t b (z p.1)) (center t b (z p.2))) (μ.prod μ) ∧
    -(∫ p, logDist p ∂ν.prod ν) = ∫ p : X × X, pairCost (t*d) (center t b (z p.1)) (center t b (z p.2)) ∂μ.prod μ := by
  let κ := shrink z hz b d t
  obtain ⟨hD,hL⟩ := density_log ENNReal.ofReal_ne_top (mix_le hr _ _ μ) hQ hQ
  refine ⟨hD,hL,?_⟩
  have hP := prod_mixture μ κ
  have hI : Integrable (fun p => -logDist p) ((κ ∥ₖ κ) ∘ₘ (μ.prod μ)) := hP ▸ hL.neg
  have he (p : X × X) : (∫ q, -logDist q ∂(κ ∥ₖ κ) p) =
      pairCost (t*d) (center t b (z p.1)) (center t b (z p.2)) := by rw [Kernel.parallelComp_apply]; rfl
  constructor
  · simp_rw [← he]
    apply (Measure.integrable_integral_norm_of_integrable_comp hI).mono'
      (logDist_meas.neg.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    exact ae_of_all _ fun p => norm_integral_le_integral_norm _
  · change -(∫ p, logDist p ∂(κ ∘ₘ μ).prod (κ ∘ₘ μ)) = _
    rw [← integral_neg, hP, integral_mixture hI]; simp_rw [he]

end Stage10F
end
