module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Density

open Basic

theorem compact_region (p : MixedWall) : IsCompact (filledRegion p) := (boundary_geometry p).2.2.1

def densityBound (p : MixedWall) : ℝ≥0 := Real.toNNReal (1 + (p.time : ℝ)/2)

theorem bound_coe (p : MixedWall) : (densityBound p : ℝ) = 1 + (p.time : ℝ)/2 := by
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  exact Real.coe_toNNReal _ (by linarith)

theorem density_data (p : MixedWall) : BoundedCompactDensity (regularisedDensity p) := by
  have hc := compact_region p
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  refine ⟨?_, HasCompactSupport.intro hc (fun z hz => by simp [regularisedDensity, hz]), densityBound p, ?_⟩
  · unfold regularisedDensity wallLaplacian
    exact Measurable.ite hc.measurableSet (continuous_real_toNNReal.measurable.comp
      (Measurable.ite (measurableSet_lt measurable_const Complex.continuous_re.measurable)
        measurable_const (Measurable.ite (measurableSet_lt Complex.continuous_re.measurable measurable_const)
        measurable_const measurable_const))) measurable_const
  · intro z
    unfold regularisedDensity wallLaplacian densityBound
    split_ifs <;> first | positivity | apply Real.toNNReal_mono <;> linarith | exact bot_le

theorem density_le (p : MixedWall) (z : ℂ) : regularisedDensity p z ≤ densityBound p := by
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  unfold regularisedDensity wallLaplacian densityBound
  split_ifs <;> first | positivity | apply Real.toNNReal_mono <;> linarith | exact bot_le

theorem wall_null (a : ℝ) : normalisedArea {z : ℂ | z.re = a} = 0 := by
  have hv : (volume : Measure ℂ) {z | z.re = a} = 0 := by
    let S : Set (ℝ × ℝ) := {a} ×ˢ univ
    have he : {z : ℂ | z.re = a} = Complex.measurableEquivRealProd ⁻¹' S := by ext z; simp [S]
    rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    simp [S, Measure.volume_eq_prod, Measure.prod_prod]
  simp [normalisedArea, Measure.smul_apply, hv]

theorem density_sandwich (p : MixedWall) :
    normalisedArea.restrict (filledRegion p) ≤ regularisedMeasure p ∧
    regularisedMeasure p ≤ (densityBound p : ℝ≥0∞) • normalisedArea.restrict (filledRegion p) := by
  have hs := (compact_region p).measurableSet
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  constructor
  · rw [← withDensity_indicator_one hs]
    apply withDensity_mono
    have ha : ∀ᵐ z ∂normalisedArea, z.re ≠ (p.wall : ℝ) := by
      rw [ae_iff]; simpa using wall_null (p.wall : ℝ)
    filter_upwards [ha] with z hz
    by_cases hi : z ∈ filledRegion p
    · simp only [hi, indicator_of_mem, Pi.one_apply, regularisedDensity, ite_true]
      rcases lt_or_gt_of_ne hz with h | h
      · simp [wallLaplacian, h, h.asymm, ← ENNReal.coe_one, ENNReal.coe_le_coe,
          ← Real.toNNReal_one, Real.toNNReal_le_toNNReal (by linarith : (1:ℝ) ≤ 1+(p.time:ℝ)/2)]
      · simp [wallLaplacian, h]
    · simp [hi]
  · rw [← withDensity_const, ← withDensity_indicator hs]
    apply withDensity_mono
    apply ae_of_all
    intro z
    by_cases hi : z ∈ filledRegion p
    · simpa [hi] using ENNReal.coe_le_coe.mpr (density_le p z)
    · simp [hi, regularisedDensity]

instance area_openPos : normalisedArea.IsOpenPosMeasure :=
  Measure.isOpenPosMeasure_smul _ (by positivity)

theorem area_lt_top (p : MixedWall) : normalisedArea (filledRegion p) < ⊤ := by
  rw [normalisedArea, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (compact_region p).measure_lt_top


theorem regularisedMeasure_density_support (p : MixedWall) :
    BoundedCompactDensity (regularisedDensity p) ∧
    IsFiniteMeasure (regularisedMeasure p) ∧ (regularisedMeasure p).support = filledRegion p ∧
    regularisedMeasure p ≪ normalisedArea ∧
    ∀ z : ℂ, (regularisedDensity p z : ℝ) =
      if z ∈ filledRegion p then
        (if (p.wall : ℝ) < z.re then 1 else 0) +
        (if z.re < p.wall then (1 - (p.strength : ℝ))⁻¹ else 0)
      else 0 := by
  obtain ⟨hl, hu⟩ := density_sandwich p
  have hs := compact_region p
  have hr : (normalisedArea.restrict (filledRegion p)).support ⊆ filledRegion p := by
    exact (Measure.support_restrict_subset.trans inter_subset_left).trans_eq hs.isClosed.closure_eq
  have hμ : (regularisedMeasure p).support ⊆ filledRegion p :=
    (Measure.support_mono hu).trans (Measure.smul_absolutelyContinuous.support_mono.trans hr)
  refine ⟨density_data p, ⟨?_,⟩, hμ.antisymm ?_, withDensity_absolutelyContinuous _ _, ?_⟩
  · exact (hu univ).trans_lt (by
      rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (area_lt_top p))
  · rw [(boundary_geometry p).2.2.2.1]
    apply closure_minimal _ Measure.isClosed_support
    intro z hz
    apply Measure.support_mono hl
    apply Measure.interior_inter_support
    exact ⟨hz, by rw [Measure.support_eq_univ]; trivial⟩
  · intro z
    have ht : 0 ≤ (p.time : ℝ) := p.time.property
    have hInv : (1-(p.strength:ℝ))⁻¹ = 1 + (p.time:ℝ)/2 := by
      have hne := (sub_pos.mpr (strength_lt_one p)).ne'
      field_simp [hne]
      linear_combination -(strength_identity p)
    simp only [regularisedDensity, wallLaplacian, hInv]
    split_ifs <;> simp_all [Real.coe_toNNReal, show 0 ≤ 1 + (p.time:ℝ)/2 by linarith] <;> linarith

theorem regularisedDensity_memLp (p : MixedWall) (q : ℝ≥0∞) :
    MemLp (fun z => ((regularisedDensity p z : ℝ) : ℂ)) q (volume : Measure ℂ) := by
  let S := filledRegion p
  let f := fun z : ℂ => ((regularisedDensity p z : ℝ) : ℂ)
  have hs : IsCompact S := compact_region p
  have h : S.indicator f = f := by
    funext z
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz, f, regularisedDensity, show z ∉ filledRegion p from hz]
  change MemLp f q volume
  rw [← h, memLp_indicator_iff_restrict hs.measurableSet.nullMeasurableSet]
  haveI : IsFiniteMeasure ((volume : Measure ℂ).restrict S) :=
    ⟨by simpa using hs.measure_lt_top (μ := (volume : Measure ℂ))⟩
  refine MemLp.of_bound ?_ (densityBound p : ℝ) ?_
  · exact (Complex.continuous_ofReal.measurable.comp
      (NNReal.continuous_coe.measurable.comp (density_data p).1)).aestronglyMeasurable
  · exact ae_of_all _ fun z => by simpa [f, abs_of_nonneg] using (show (regularisedDensity p z : ℝ) ≤ _ from density_le p z)

end ConstrainedGinibre.Stage3.Proofs.Density
end
