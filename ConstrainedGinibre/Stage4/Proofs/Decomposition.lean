module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.HardSlices
public import ConstrainedGinibre.Stage4.Frozen.WallDensityRegular
public import ConstrainedGinibre.Stage4.Frozen.WallDensityEndpoints
public import ConstrainedGinibre.Stage4.Frozen.WallDensitySections

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Decomposition

open HardSlices

theorem affine_map (k d : ℝ) (hk : 0 < k) :
    Measure.map (fun v : ℝ × ℝ => Complex.mk (d + k*v.1) v.2) (volume.prod volume) =
      ENNReal.ofReal k⁻¹ • (volume : Measure ℂ) := by
  let g := fun x : ℝ => d + k*x
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hreal : Measure.map g (volume : Measure ℝ) = ENNReal.ofReal k⁻¹ • volume := by
    change Measure.map ((d + ·) ∘ (k * ·)) volume = _
    rw [← Measure.map_map (measurable_const_add d) (measurable_const_mul k),
      Real.map_volume_mul_left hk.ne',abs_of_pos (inv_pos.mpr hk),
      Measure.map_smul _ (measurable_const_add d).aemeasurable, (measurePreserving_add_left volume d).map_eq]
  let e := Complex.measurableEquivRealProd.symm
  change Measure.map (e ∘ (Prod.map g id)) (volume.prod volume) = _
  rw [← Measure.map_map e.measurable (hg.prodMap measurable_id), ← Measure.map_prod_map _ _ hg measurable_id,
    hreal,Measure.map_id,Measure.prod_smul_left,Measure.map_smul _ e.measurable.aemeasurable, ← Measure.volume_eq_prod]
  exact congrArg _ Complex.volume_preserving_equiv_real_prod.symm.map_eq

theorem bulk_open (q : QParam) : IsOpen (hardBulk q) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter <|
    (isOpen_lt Complex.continuous_re continuous_const).inter <|
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      ((Levels.height_cont q).comp (by fun_prop))

theorem wall_slice_eq (q : QParam) :
    hardSliceMeasure q (Ioo (-1) (q : ℝ)) = wallPart q := by
  let s := Ioo (-1) (q:ℝ)
  let S := hardSliceSet q s
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let f := Complex.mk (qWall q)
  let c := ENNReal.ofReal (qRadius q / Real.pi)
  have hf : Measurable f := (Fubini.continuous_mk (continuous_const (y := qWall q)) continuous_id).measurable
  have hS : MeasurableSet S := strip_meas q measurableSet_Ioo
  have he : chart q =ᵐ[μ.restrict S] f ∘ Prod.snd := by
    filter_upwards [ae_restrict_mem hS] with v hv
    have hu : v.1 < (q : ℝ) := hv.1.2
    simp [chart,hardSliceX,max_eq_right (sub_nonpos.mpr hu.le),f]
  change c • Measure.map (chart q) (μ.restrict S) = Measure.map f _
  rw [Measure.map_congr he, ← Measure.map_map hf measurable_snd, ← Measure.map_smul _ hf.aemeasurable]
  congr 1
  ext T hT
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT),
    MeasureTheory.withDensity_apply _ hT]
  rw [Measure.prod_apply_symm ((measurable_snd hT).inter hS), ← lintegral_indicator hT]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  by_cases hy : y ∈ T
  · have heq : (fun x : ℝ => (x,y)) ⁻¹' ((Prod.snd ⁻¹' T) ∩ S) = wallSuperlevel q y := by
      ext u; simp [S,s,hardSliceSet,wallSuperlevel,hy]
    rw [heq,indicator_of_mem hy,(wallDensity_sections q y).2,
      ENNReal.ofReal_mul (div_nonneg (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).le Real.pi_pos.le),
      ENNReal.ofReal_toReal]
    exact (measure_mono (show wallSuperlevel q y ⊆ Ioo (-1) (q:ℝ) from fun _ h => h.1)).trans_lt measure_Ioo_lt_top |>.ne
  · have heq : (fun x : ℝ => (x,y)) ⁻¹' ((Prod.snd ⁻¹' T) ∩ S) = ∅ := by ext; simp [hy]
    simp [heq,indicator_of_notMem hy]

theorem wall_conull (q : QParam) :
    {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ∈ ae (wallPart q) := by
  have hm : Measurable (Complex.mk (qWall q)) :=
    (Fubini.continuous_mk (continuous_const (y := qWall q)) continuous_id).measurable
  have hc : IsClosed {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} :=
    (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  unfold wallPart
  apply (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
  apply (ae_withDensity_iff (ENNReal.continuous_ofReal.measurable.comp (wallDensity_regular q).1)).mpr
  filter_upwards with y hy
  refine ⟨rfl,?_⟩
  by_contra! h
  simp [(wallDensity_endpoints q).2.2 y h.le] at hy

theorem hardBulk_slice (q : QParam) :
    IsOpen (hardBulk q) ∧
    hardSliceMeasure q (Ioo (q : ℝ) 1) = normalisedArea.restrict (hardBulk q) := by
  have ho := bulk_open q
  refine ⟨ho,?_⟩
  let R := qRadius q
  have hR : 0 < R := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
  let a := qWall q
  let s := Ioo (q:ℝ) 1
  let F := fun v : ℝ × ℝ => Complex.mk ((a - R*q) + R*v.1) v.2
  have hF : Measurable F := (Fubini.continuous_mk (by fun_prop) continuous_snd).measurable
  have pre : F ⁻¹' hardBulk q = hardSliceSet q s := by
    ext v
    change (a < a-R*q+R*v.1 ∧ a-R*q+R*v.1 < a+R*(1-(q:ℝ)) ∧
      |v.2| < hardHeight q ((q:ℝ) + ((a-R*q+R*v.1)-a)/R)) ↔
      ((q:ℝ) < v.1 ∧ v.1 < 1) ∧ |v.2| < hardHeight q v.1
    rw [show (q:ℝ) + ((a-R*q+R*v.1)-a)/R = v.1 by field_simp [hR.ne']; ring]
    constructor
    · rintro ⟨hl,hr,h⟩; exact ⟨⟨by nlinarith, by nlinarith⟩,h⟩
    · rintro ⟨⟨hl,hr⟩,h⟩; exact ⟨by nlinarith [mul_pos hR (sub_pos.mpr hl)],by nlinarith [mul_pos hR (sub_pos.mpr hr)],h⟩
  have he : chart q =ᵐ[(volume.prod volume).restrict (hardSliceSet q s)] F := by
    filter_upwards [ae_restrict_mem (strip_meas q (s := s) measurableSet_Ioo)] with v hv
    have hx : (q:ℝ) < v.1 := hv.1.1
    apply Complex.ext
    · change a + R * max (v.1-(q:ℝ)) 0 = _
      rw [max_eq_left (sub_nonneg.mpr hx.le)]
      change _ = a-R*q+R*v.1; ring
    · rfl
  change ENNReal.ofReal (R/Real.pi) • Measure.map (chart q) _ = _
  rw [Measure.map_congr he, ← pre, ← Measure.restrict_map hF ho.measurableSet,
    show Measure.map F (volume.prod volume) = _ from affine_map R (a-R*q) hR,
    normalisedArea,Measure.restrict_smul,Measure.restrict_smul,smul_smul,
    ← ENNReal.ofReal_mul (div_nonneg hR.le Real.pi_pos.le)]
  congr 2
  field_simp [hR.ne']

theorem hardWall_slice (q : QParam) :
    hardSliceMeasure q (Ioo (-1 : ℝ) (q : ℝ)) = wallPart q ∧
    (wallPart q).support ⊆ {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ∧
    (wallPart q).MutuallySingular normalisedArea ∧ 0 < wallPart q univ := by
  have hc : IsClosed {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} :=
    (isClosed_eq Complex.continuous_re continuous_const).inter (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hw := wall_conull q
  refine ⟨wall_slice_eq q,Measure.support_subset_of_isClosed hc hw,?_,?_⟩
  · refine ⟨{z : ℂ | z.re = qWall q}ᶜ,(isClosed_eq Complex.continuous_re continuous_const).measurableSet.compl,?_,?_⟩
    · exact MeasureTheory.measure_mono_null (compl_subset_compl.mpr (show {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ⊆ {z : ℂ | z.re = qWall q} from fun _ hz => hz.1)) (show wallPart q _ = 0 from hw)
    · simpa using Stage3.Proofs.Density.wall_null (qWall q)
  · have hb := (height_endpoints_contact q).2.2.trans (height_at_peak q).2.2.1
    have hm : Measurable (Complex.mk (qWall q)) :=
      (Fubini.continuous_mk (continuous_const (y := qWall q)) continuous_id).measurable
    rw [wallPart,Measure.map_apply hm MeasurableSet.univ,preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply (lintegral_pos_iff_support (μ := (volume : Measure ℝ)) (show Measurable (fun y => ENNReal.ofReal (wallDensity q y)) from ENNReal.continuous_ofReal.measurable.comp (wallDensity_regular q).1)).2
    have hs : Ioo (-(peakHeight q)) (peakHeight q) ⊆ Function.support (fun y => ENNReal.ofReal (wallDensity q y)) := by
      intro y hy; exact (ENNReal.ofReal_pos.mpr (((wallDensity_regular q).2.2.1 y).2 (abs_lt.mpr hy))).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Real.volume_Ioo,ENNReal.ofReal_pos]; linarith

theorem sliceLimit_decomposition (q : QParam) :
    sliceLimit q = explicitHardMeasure q := by
  let L := hardSliceSet q (Ioo (-1) (q:ℝ))
  let R := hardSliceSet q (Ioo (q:ℝ) 1)
  have dis : Disjoint R L := Set.disjoint_left.mpr fun _ hr hl => (not_lt_of_ge hr.1.1.le) hl.1.2
  have hn : ∀ᵐ u : ℝ, u ≠ (q:ℝ) := by simp [ae_iff]
  have he : hardSliceSet q (Ioo (-1) 1) =ᵐ[(volume : Measure ℝ).prod volume] R ∪ L := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn] with v hv
    change (_ ∧ _) ↔ ((_ ∧ _) ∨ (_ ∧ _))
    change v.1 ≠ (q:ℝ) at hv
    simp only [hardSliceSet,R,L,mem_setOf_eq,mem_Ioo]
    have hl := q.property.1
    have hr := q.property.2
    grind
  rw [explicitHardMeasure, ← (hardBulk_slice q).2, ← (hardWall_slice q).1]
  unfold sliceLimit hardSliceMeasure
  rw [Measure.restrict_congr_set he,Measure.restrict_union dis (strip_meas q measurableSet_Ioo),
    Measure.map_add _ _ (show Measurable (fun v : ℝ × ℝ => Complex.mk (hardSliceX q v.1) v.2) from (chart_cont q).measurable),smul_add]

end ConstrainedGinibre.Stage4.Proofs.Decomposition
end
