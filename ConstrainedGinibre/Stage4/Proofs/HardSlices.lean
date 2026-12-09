module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Levels
public import ConstrainedGinibre.Stage4.Proofs.Fubini

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.HardSlices

def chart (q : QParam) (v : ℝ × ℝ) : ℂ := Complex.mk (hardSliceX q v.1) v.2

theorem x_cont (q : QParam) : Continuous (hardSliceX q) := by unfold hardSliceX; fun_prop

theorem chart_cont (q : QParam) : Continuous (chart q) := by
  exact Fubini.continuous_mk ((x_cont q).comp continuous_fst) continuous_snd

theorem strip_meas (q : QParam) {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (hardSliceSet q s) :=
  (measurable_fst hs).inter (isOpen_lt (continuous_abs.comp continuous_snd)
    ((Levels.height_cont q).comp continuous_fst)).measurableSet

theorem strip_compact_bound (q : QParam) (s : Set ℝ) (hs : s ⊆ Icc (-1) 1) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ hardSliceSet q s ⊆ K := by
  obtain ⟨H,hH⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image (Levels.height_cont q).continuousOn
  refine ⟨Icc (-1) 1 ×ˢ Icc (-H) H,isCompact_Icc.prod isCompact_Icc,?_⟩
  rintro v ⟨hu,hy⟩
  exact ⟨hs hu, abs_le.mp (hy.le.trans (hH (mem_image_of_mem _ (hs hu))))⟩

theorem strip_finite (q : QParam) {s : Set ℝ} (hs : s ⊆ Icc (-1) 1) :
    IsFiniteMeasure (((volume : Measure ℝ).prod volume).restrict (hardSliceSet q s)) := by
  obtain ⟨K,hK,h⟩ := strip_compact_bound q s hs
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, ← Measure.volume_eq_prod]
  exact (measure_mono h).trans_lt hK.measure_lt_top

theorem slice_support (q : QParam) {s : Set ℝ} (hs : MeasurableSet s)
    (K : Set ℂ) (hK : IsClosed K) (h : MapsTo (chart q) (hardSliceSet q s) K) :
    (hardSliceMeasure q s).support ⊆ K := by
  apply Measure.support_subset_of_isClosed hK
  apply Measure.ae_smul_measure
  apply (ae_map_iff (chart_cont q).measurable.aemeasurable hK.measurableSet).mpr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume) (strip_meas q hs)] with v hv
  exact h hv

theorem y_nonneg (p : MixedWall) {θ : ℝ} (hθ : θ ∈ Icc 0 Real.pi) : 0 ≤ boundaryY p θ := by
  obtain h | h := eq_or_lt_of_le hθ.1
  · rw [← h,(boundary_endpoints_contact p).2.2.1]
  obtain h' | h' := eq_or_lt_of_le hθ.2
  · rw [h',(boundary_endpoints_contact p).2.2.2.1]
  exact ((boundary_shape p).2 θ ⟨h,h'⟩).1.le.trans (((boundary_shape p).2 θ ⟨h,h'⟩).2)

theorem height_cos (q : QParam) (v : ℝ) : hardHeight q (Real.cos v) = height q (cosHeightArg v) :=
  IccExtend_of_mem _ _ (cosHeightArg v).property

theorem height_nonneg (q : QParam) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : 0 ≤ hardHeight q u := by
  by_contra! hn
  obtain ⟨t,ht⟩ := (regularisedBoundary_tendsto q (-hardHeight q u) (neg_pos.mpr hn)).exists
  obtain ⟨hm,h⟩ := ht
  have hθ : Real.arccos u ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hY := (abs_lt.mp (h _ hθ).2).2
  rw [← height_cos, Real.cos_arccos hu.1 hu.2] at hY
  linarith [y_nonneg (⟨t,⟨qWall q,hm⟩⟩ : MixedWall) hθ]

theorem slice_integral_on (q : QParam) {s : Set ℝ} (hs : MeasurableSet s)
    (hsb : s ⊆ Icc (-1) 1) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂hardSliceMeasure q s) = qRadius q / Real.pi *
      ∫ u in s, verticalIntegral φ (hardSliceX q u) (hardHeight q u) := by
  let S := hardSliceSet q s
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hS : MeasurableSet S := strip_meas q hs
  letI : IsFiniteMeasure (μ.restrict S) := strip_finite q hsb
  have hi : Integrable (fun v => φ (chart q v)) (μ.restrict S) :=
    ((integrable_map_measure (φ.continuous.aestronglyMeasurable)
      (chart_cont q).measurable.aemeasurable).mp (φ.integrable (Measure.map (chart q) (μ.restrict S))))
  change (∫ z, φ z ∂(ENNReal.ofReal _ • Measure.map (chart q) (μ.restrict S))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg
    (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).le Real.pi_pos.le), smul_eq_mul,
    integral_map (chart_cont q).measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    ← integral_indicator hS, ← integral_indicator hs]
  congr 1
  rw [integral_prod _ ((integrable_indicator_iff hS).2 hi)]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  by_cases hu : u ∈ s
  · rw [indicator_of_mem hu, verticalIntegral, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [S,hardSliceSet,indicator_apply,mem_setOf_eq,hu,true_and,mem_Ioo,abs_lt,chart]
  · simp [S,hardSliceSet,indicator_apply,hu]

theorem hardSlice_regular (q : QParam) :
    Continuous (hardHeight q) ∧ Continuous (hardSliceX q) ∧
    (∀ u ∈ Icc (-1 : ℝ) 1, 0 ≤ hardHeight q u) ∧
    (∀ s : Set ℝ, MeasurableSet s → MeasurableSet (hardSliceSet q s)) ∧
    IsFiniteMeasure (sliceLimit q) ∧ IsCompact (sliceLimit q).support ∧
    (sliceLimit q).support ⊆ hardHalfPlane (qWall q) := by
  let s := Ioo (-1:ℝ) 1
  have hs : s ⊆ Icc (-1) 1 := Ioo_subset_Icc_self
  letI := strip_finite q hs
  obtain ⟨K,hK,h⟩ := strip_compact_bound q s hs
  have hc := hK.image (chart_cont q)
  have hR := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
  refine ⟨Levels.height_cont q,x_cont q,fun _ hu => height_nonneg q hu,fun _ => strip_meas q,
    ?_,hc.of_isClosed_subset Measure.isClosed_support (slice_support q measurableSet_Ioo _ hc.isClosed
      (fun v hv => mem_image_of_mem _ (h hv))),?_⟩
  · unfold sliceLimit hardSliceMeasure
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    change Measure.map (chart q) ((volume.prod volume).restrict (hardSliceSet q s)) univ < ⊤
    exact measure_lt_top _ _
  · apply slice_support q measurableSet_Ioo _ (isClosed_le continuous_const Complex.continuous_re)
    intro v _
    change qWall q ≤ qWall q + qRadius q * max (v.1 - (q:ℝ)) 0
    exact le_add_of_nonneg_right (mul_nonneg hR.le (le_max_right _ _))

theorem fixedWall_common_compact (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ)
    (hm : TracksRegularised (qWall q) m) :
    ∃ K : Set ℂ, IsCompact K ∧ (sliceLimit q).support ⊆ K ∧
      ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K := by
  obtain ⟨K,hK,ht⟩ := filledRegion_eventually_isCompact_subset q
  have hcompact := (hardSlice_regular q).2.2.2.2.2.1
  refine ⟨(sliceLimit q).support ∪ K,hcompact.union hK,subset_union_left,?_⟩
  filter_upwards [hm,ht] with t h₁ h₂
  obtain ⟨h,he⟩ := h₁
  obtain ⟨_,hS⟩ := h₂
  rw [he,(regularisedMeasure_density_support _).2.2.1]
  exact hS.trans subset_union_right

theorem hardSlice_integral (q : QParam) (φ : BoundedContinuousFunction ℂ ℝ) :
    IntegrableOn (fun u => verticalIntegral φ (hardSliceX q u) (hardHeight q u))
      (Ioo (-1 : ℝ) 1) ∧
    (∫ z, φ z ∂sliceLimit q) = qRadius q / Real.pi *
      ∫ u in Ioo (-1 : ℝ) 1, verticalIntegral φ (hardSliceX q u) (hardHeight q u) := by
  refine ⟨?_,slice_integral_on q measurableSet_Ioo Ioo_subset_Icc_self φ⟩
  have hc := (Fubini.vertical_cont φ).comp ((x_cont q).prodMk (Levels.height_cont q))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

end ConstrainedGinibre.Stage4.Proofs.HardSlices
end
