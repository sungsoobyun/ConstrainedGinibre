module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.DifferenceQuotient
public import ConstrainedGinibre.Stage3.Proofs.Wall
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Laplacian

open WeakCalculus Wall Density DifferenceQuotient

theorem weak_lipschitz {f g : ℂ → ℂ} {K : ℝ≥0} (hl : LipschitzWith K f)
    (hd : ∀ᵐ z ∂normalisedArea, DifferentiableAt ℝ f z) (hg : LocallyIntegrableOn g univ normalisedArea)
    (he : ∀ᵐ z ∂normalisedArea, dbar f z = g z) : HasWeakDbarOn f g univ := by
  refine ⟨hl.continuous.continuousOn.locallyIntegrableOn MeasurableSet.univ,hg,?_⟩
  intro φ hφ hc _
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ (by simp)
  have hsm := hφ.differentiable (by simp)
  have hA (v : ℂ) : Integrable (fun z => f z * fderiv ℝ φ z v) normalisedArea :=
    (hl.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have hB (v : ℂ) : Integrable (fun z => fderiv ℝ f z v * φ z) normalisedArea := by
    apply ((hφ.continuous.integrable_of_hasCompactSupport (μ := normalisedArea) hc).norm.const_mul ((K:ℝ)*‖v‖)).mono'
    · exact ((measurable_fderiv_apply_const ℝ f v).mul hφ.continuous.measurable).aestronglyMeasurable
    · apply ae_of_all
      intro z
      rw [norm_mul]
      gcongr
      exact ((fderiv ℝ f z).le_opNorm v).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hl) (norm_nonneg v))
  have hparts (v : ℂ) : (∫ z, f z * fderiv ℝ φ z v ∂normalisedArea) = -(∫ z, fderiv ℝ f z v * φ z ∂normalisedArea) := by
    have h := directional_parts hd hl hsm hL hc v
    have h' : (∫ z, fderiv ℝ f z v * φ z ∂normalisedArea) = -(∫ z, f z * fderiv ℝ φ z v ∂normalisedArea) := by
      simpa only [map_neg,neg_mul,mul_neg,integral_neg,mul_comm] using h
    rw [h',neg_neg]
  simp only [Measure.restrict_univ]
  have hs : (fun z => g z * φ z) =ᵐ[normalisedArea] (fun z => dbar f z * φ z) := he.mono (fun z hz => congrArg (fun c => c * φ z) hz.symm)
  rw [integral_congr_ae hs]
  have ha (z : ℂ) : f z * dbar φ z = (f z * fderiv ℝ φ z 1 + Complex.I * (f z * fderiv ℝ φ z Complex.I))/2 := by unfold dbar; ring
  have hb (z : ℂ) : dbar f z * φ z = (fderiv ℝ f z 1 * φ z + Complex.I * (fderiv ℝ f z Complex.I * φ z))/2 := by unfold dbar; ring
  simp only [ha,hb,integral_div,integral_add (hA 1) ((hA Complex.I).const_mul _),
    integral_add (hB 1) ((hB Complex.I).const_mul _), integral_const_mul,hparts]
  ring


theorem regularisedQ_dz_laplacian (t : Ici (0 : ℝ)) (a : ℝ) :
    wirtingerReal (regularisedQ t a) = wallDz t a ∧
    (∀ z : ℂ, z.re ≠ a → DifferentiableAt ℝ (wallDz t a) z ∧
      dbar (wallDz t a) z = (wallLaplacian t a z : ℂ)) ∧
    HasWeakDbarOn (wallDz t a) (fun z => (wallLaplacian t a z : ℂ)) univ ∧
    ∀ᵐ z ∂normalisedArea, wallLaplacian t a z =
      (if a < z.re then 1 else 0) + (if z.re < a then (1 - (regStrength t : ℝ))⁻¹ else 0) := by
  have ht : 0 ≤ (t:ℝ) := t.property
  have hwall : ∀ᵐ z ∂normalisedArea, z.re ≠ a := by rw [ae_iff]; simpa using wall_null a
  have ha (z : ℂ) (hz : z.re ≠ a) := affine_wall t a z hz
  refine ⟨wall_wirtinger t a, fun z hz => ⟨(ha z hz).1.differentiableAt one_ne_zero,(ha z hz).2⟩, ?_, ?_⟩
  · have hLip : LipschitzWith (Real.toNNReal (1+(t:ℝ))) (wallDz t a) := by
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro z w
      simpa [Real.coe_toNNReal _ (by linarith : 0 ≤ 1+(t:ℝ))] using Field.wall_lip t a z w
    apply weak_lipschitz hLip (hwall.mono fun z hz => (ha z hz).1.differentiableAt one_ne_zero) _
      (hwall.mono fun z hz => (ha z hz).2)
    apply (locallyIntegrableOn_const (μ := normalisedArea) (1+(t:ℝ)/2)).mono
    · unfold wallLaplacian
      exact (Complex.continuous_ofReal.measurable.comp (Measurable.ite (measurableSet_lt measurable_const Complex.continuous_re.measurable) measurable_const (Measurable.ite (measurableSet_lt Complex.continuous_re.measurable measurable_const) measurable_const measurable_const))).aestronglyMeasurable
    · apply ae_of_all
      intro z
      rw [Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      unfold wallLaplacian
      split_ifs <;> simp [abs_of_nonneg (by linarith : 0 ≤ 1+(t:ℝ)/2)] <;> linarith
  · have hne : 0 < (t:ℝ)+2 := by linarith
    have hInv : (1-(regStrength t:ℝ))⁻¹ = 1+(t:ℝ)/2 := by
      change (1-(t:ℝ)/((t:ℝ)+2))⁻¹ = _
      rw [show 1-(t:ℝ)/((t:ℝ)+2) = 2/((t:ℝ)+2) by field_simp; ring]
      rw [inv_div]; ring
    filter_upwards [hwall] with z hz
    rcases lt_or_gt_of_ne hz with h | h <;> simp [wallLaplacian,h,h.asymm,hInv]

end ConstrainedGinibre.Stage3.Proofs.Laplacian
end
