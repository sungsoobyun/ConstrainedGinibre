module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage8.Proofs.Geometry
public import ConstrainedGinibre.Stage8.Proofs.Disk

/-! Stage 8. Area. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Area

open Geometry Metric
open Stage6.Proofs

def chart (c u v : ℝ) (z : ℂ) := Complex.mk (c + u*z.re) (v*z.im)

theorem chart_cont (c u v : ℝ) : Continuous (chart c u v) :=
  Stage4.Proofs.Fubini.continuous_mk (continuous_const.add (continuous_const.mul Complex.continuous_re))
    (continuous_const.mul Complex.continuous_im)

theorem preimage (c : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    chart c u v ⁻¹' closedAxisEllipse c u v = closedBall (0:ℂ) 1 := by
  rw [← disk_set]
  ext z
  change ((c+u*z.re-c)/u)^2 + (v*z.im/v)^2 ≤ 1 ↔ _
  simp [closedAxisEllipse, hu.ne', hv.ne', mul_div_cancel_left₀]

theorem chart_image (c : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    chart c u v '' closedBall (0:ℂ) 1 = closedAxisEllipse c u v := by
  rw [← preimage c hu hv]
  apply Set.image_preimage_eq
  intro z
  refine ⟨Complex.mk ((z.re-c)/u) (z.im/v), ?_⟩
  apply Complex.ext <;> simp [chart] <;> field_simp [hu.ne',hv.ne'] <;> ring

theorem compact (c : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : IsCompact (closedAxisEllipse c u v) := by
  rw [← chart_image c hu hv]
  exact (isCompact_closedBall _ _).image (chart_cont _ _ _)

theorem chart_volume (c : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Measure.map (chart c u v) volume = ENNReal.ofReal ((u*v)⁻¹) • volume := by
  let e := Complex.measurableEquivRealProd
  let f := fun x : ℝ => c+u*x
  let g := fun x : ℝ => v*x
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g]; fun_prop
  have h1 : Measure.map f volume = ENNReal.ofReal u⁻¹ • volume := by
    change Measure.map ((c+·) ∘ (u*·)) volume = _
    rw [← Measure.map_map (measurable_const_add c) (measurable_const_mul u),
      Real.map_volume_mul_left hu.ne', abs_of_pos (inv_pos.mpr hu), Measure.map_smul _ (measurable_const_add c).aemeasurable,
      (measurePreserving_add_left volume c).map_eq]
  have h2 : Measure.map g volume = ENNReal.ofReal v⁻¹ • volume := by
    simpa [g, abs_of_pos (inv_pos.mpr hv)] using (Real.map_volume_mul_left hv.ne')
  have hfg : Measure.map (Prod.map f g) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal ((u*v)⁻¹) • volume := by
    rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ hf hg, h1, h2, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hu.le)]
    simp [mul_comm]
  have he : Measure.map e volume = volume := Complex.volume_preserving_equiv_real_prod.map_eq
  have he' : Measure.map e.symm volume = volume := Complex.volume_preserving_equiv_real_prod.symm.map_eq
  change Measure.map (e.symm ∘ (Prod.map f g) ∘ e) volume = _
  rw [← Measure.map_map e.symm.measurable ((hf.prodMap hg).comp e.measurable),
    ← Measure.map_map (hf.prodMap hg) e.measurable, he, hfg, Measure.map_smul _ e.symm.measurable.aemeasurable, he']

theorem candidate_map (t : Time) (a : ℝ) :
    Measure.map (chart (C t a) (A t) (B t)) circularLaw = regEllipseMeasure t a := by
  obtain ⟨hu,hv,_,hab⟩ := axes t
  have hc := chart_cont (C t a) (A t) (B t)
  have hm := (compact (C t a) hu hv).measurableSet
  rw [circularLaw, ← preimage (C t a) hu hv, ← Measure.restrict_map hc.measurable hm,
    normalisedArea, Measure.map_smul _ hc.measurable.aemeasurable, chart_volume _ hu hv, hab, regEllipseMeasure, normalisedArea]
  simp only [Measure.restrict_smul]
  exact smul_comm _ _ _

theorem probability (t : Time) (a : ℝ) : IsProbabilityMeasure (regEllipseMeasure t a) := by
  rw [← candidate_map]
  exact (Measure.isProbabilityMeasure_map_iff (chart_cont _ _ _).measurable.aemeasurable).2 DiskMeasure.probability

theorem area (t : Time) (a : ℝ) : normalisedArea (K t a) = ENNReal.ofReal (A t * B t) := by
  have h := (probability t a).measure_univ
  rw [regEllipseMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ← (axes t).2.2.2] at h
  have hp := mul_pos (axes t).1 (axes t).2.1
  calc
    _ = ENNReal.ofReal (A t * B t) * (ENNReal.ofReal ((A t * B t)⁻¹) * normalisedArea (K t a)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hp.le, mul_inv_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [h,mul_one]

theorem support (t : Time) (a : ℝ) : (regEllipseMeasure t a).support = K t a := by
  obtain ⟨hu,hv,_,_⟩ := axes t
  have hK := (compact (C t a) hu hv).isClosed
  have hf := chart_cont (C t a) (A t) (B t)
  rw [← candidate_map]
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hK
    apply (ae_map_iff hf.measurable.aemeasurable hK.measurableSet).mpr
    filter_upwards [Measure.support_mem_ae (μ := circularLaw)] with z hz
    change z ∈ chart (C t a) (A t) (B t) ⁻¹' closedAxisEllipse (C t a) (A t) (B t)
    rw [preimage _ hu hv]
    exact DiskMeasure.supported hz
  · unfold K
    rw [← chart_image (C t a) hu hv]
    rintro _ ⟨z,hz,rfl⟩
    rw [← Disk.support_disk] at hz
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨V,hVU,hVo,hzV⟩ := _root_.mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hVU)
    rw [Measure.map_apply hf.measurable hVo.measurableSet]
    exact (Measure.mem_support_iff_forall _).mp hz _ (hf.continuousAt.preimage_mem_nhds (hVo.mem_nhds hzV))

end ConstrainedGinibre.Stage8.Proofs.Area
end
