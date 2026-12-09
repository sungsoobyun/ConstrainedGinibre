module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.AngularMoment
public import ConstrainedGinibre.Stage9.Proofs.Cap
public import ConstrainedGinibre.Stage4.Proofs.WeakLimit
public import ConstrainedGinibre.Stage4.Proofs.HardSlices

open ConstrainedGinibre.Conditional

/-! Stage 9. Circular. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Circular

open Profiles Stage4.Proofs
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)
open Metric

theorem wall_left : Tendsto qWall atBot (𝓝 (-1)) := by
  have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub (q_left.pow 2)).sqrt
  have h := (q_left.div radius_left one_ne_zero).add ((radius_left.div_const Real.pi).mul (hs.pow 3))
  norm_num at h
  apply h.congr
  intro q
  rw [qWall,three_halves_pow (Real.sqrt_pos.mp (Cap.arc_pos q.property)).le]

theorem height_left {u : ℝ} (hu : u ∈ Ioo (-1:ℝ) 1) :
    Tendsto (fun q => hardHeight q u) atBot (𝓝 (Real.sqrt (1-u^2))) := by
  have hp : 0 < 1-(-1)*u := by linarith [hu.1]
  have h := height_limit (Ioo_subset_Icc_self hu) hu.1.ne' hp q_left radius_left
  convert h using 2
  rw [Real.arccos_neg_one,abs_of_pos (sub_pos.mpr hu.1),show 1-(-1)*u = u-(-1) by ring,
    div_self (sub_pos.mpr hu.1).ne',Real.log_one,mul_zero,sub_zero]
  field_simp [Real.pi_ne_zero] <;> ring

theorem bulk_height_le (q : QParam) {u : ℝ} (hu : u ∈ Ioo (q:ℝ) 1) : hardHeight q u ≤ 2 := by
  have hi := Ioo_subset_Icc_self (show u ∈ Ioo (-1:ℝ) 1 from ⟨q.property.1.trans hu.1,hu.2⟩)
  rw [hardHeight,IccExtend_of_mem _ _ hi,height,if_neg hu.1.ne']
  have hqu : 0 ≤ (1-u)*(1+(q:ℝ)) := mul_nonneg (sub_nonneg.mpr hu.2.le) (by linarith [q.property.1])
  have hlog : 0 ≤ Real.log ((1-(q:ℝ)*u+Real.sqrt ((1-(q:ℝ)^2)*(1-u^2)))/|u-(q:ℝ)|) := by
    apply Real.log_nonneg
    rw [abs_of_pos (sub_pos.mpr hu.1)]
    apply (one_le_div (sub_pos.mpr hu.1)).2
    nlinarith only [hqu,Real.sqrt_nonneg ((1-(q:ℝ)^2)*(1-u^2))]
  have hS : Real.sqrt (1-u^2) ≤ 1 := by
    rw [Real.sqrt_le_iff];constructor <;> nlinarith [sq_nonneg u]
  have ha : 0 ≤ 2*Real.pi-Real.arccos q := by linarith [Real.arccos_le_pi (q:ℝ),Real.pi_pos]
  change qRadius q/Real.pi*((2*Real.pi-Real.arccos q)*Real.sqrt (1-u^2) -
    (u-(q:ℝ))*Real.log _) ≤ 2
  have hb : (2*Real.pi-Real.arccos q)*Real.sqrt (1-u^2) - (u-(q:ℝ))*Real.log _ ≤ 2*Real.pi :=
    le_trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hu.1.le) hlog)) (by
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hS), Real.arccos_nonneg (q:ℝ)])
  calc
    _ ≤ qRadius q/Real.pi*(2*Real.pi) := mul_le_mul_of_nonneg_left hb (by positivity [qRadius_pos q])
    _ = 2*qRadius q := by field_simp
    _ ≤ 2 := by linarith [AngularMoment.radius_le q]

theorem disk_test (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂circularLaw) = 1/Real.pi * ∫ u in Ioo (-1:ℝ) 1, verticalIntegral φ u (Real.sqrt (1-u^2)) := by
  let D := closedBall (0:ℂ) 1
  let J := Icc (-1:ℝ) 1
  have hs : D ∩ Complex.re ⁻¹' J = D := inter_eq_left.mpr (by
    intro z hz
    exact abs_le.mp ((Complex.abs_re_le_norm z).trans (by simpa [D] using hz)))
  have h := Fubini.area_fubini_slice D isClosed_closedBall.measurableSet (measure_closedBall_lt_top.ne)
    J measurableSet_Icc φ
  rw [hs] at h
  rw [circularLaw,h]
  congr 1
  rw [show J=Icc (-1:ℝ) 1 from rfl,integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hs2 := Real.sq_sqrt (show 0 ≤ 1-u^2 by nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])])
  have hp := Real.sqrt_nonneg (1-u^2)
  have hsec : (Complex.mk u) ⁻¹' D = Icc (-Real.sqrt (1-u^2)) (Real.sqrt (1-u^2)) := by
    ext y
    change dist (Complex.mk u y) 0 ≤ 1 ↔ _
    rw [dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm]
    change u*u+y*y ≤ 1^2 ↔ -Real.sqrt (1-u^2) ≤ y ∧ y ≤ Real.sqrt (1-u^2)
    rw [← abs_le,← sq_le_sq₀ (abs_nonneg _) hp,sq_abs,hs2]
    constructor <;> intro hy <;> nlinarith
  rw [Fubini.sectionIntegral,hsec,integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
  rfl

theorem bulk_test (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun q => ∫ z in hardBulk q, φ z ∂normalisedArea) atBot
      (𝓝 (1/Real.pi * ∫ u in Ioo (-1:ℝ) 1, verticalIntegral φ u (Real.sqrt (1-u^2)))) := by
  let J := Ioo (-1:ℝ) 1
  let g (q : QParam) (u : ℝ) := (Ioo (q:ℝ) 1).indicator
    (fun v => verticalIntegral φ (hardSliceX q v) (hardHeight q v)) u
  have h := Fubini.vertical_cont φ
  have hlim : Tendsto (fun q => ∫ u in J, g q u) atBot (𝓝 (∫ u in J, verticalIntegral φ u (Real.sqrt (1-u^2)))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖*4)
    · exact .of_forall fun q => (h.comp ((HardSlices.x_cont q).prodMk (Levels.height_cont q))).measurable.indicator measurableSet_Ioo |>.aestronglyMeasurable
    · apply Eventually.of_forall;intro q
      apply ae_of_all;intro u
      by_cases hu : u ∈ Ioo (q:ℝ) 1
      · rw [show g q u = _ from indicator_of_mem hu _]
        exact (WeakLimit.bound_vertical φ _ _).trans (mul_le_mul_of_nonneg_left
          (max_le (by linarith [bulk_height_le q hu]) (by norm_num)) (norm_nonneg _))
      · simp [g,indicator_of_notMem hu,norm_nonneg]
    · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := J) measurableSet_Ioo] with u hu
      change u ∈ Ioo (-1:ℝ) 1 at hu
      have hx := wall_left.add (radius_left.mul ((tendsto_const_nhds (x:=u)).sub q_left))
      have hx' : Tendsto (fun q : QParam => qWall q+qRadius q*(u-(q:ℝ))) atBot (𝓝 u) := by
        simpa [sub_neg_eq_add] using hx
      apply ((h.tendsto _).comp (hx'.prodMk_nhds (height_left hu))).congr'
      filter_upwards [q_left.eventually (gt_mem_nhds hu.1)] with q hq
      simp [g,show u ∈ Ioo (q:ℝ) 1 from ⟨hq,hu.2⟩,hardSliceX,max_eq_left (sub_nonneg.mpr hq.le),Function.comp_def]
  apply ((radius_left.div_const Real.pi).mul hlim).congr
  intro q
  have hsub : Ioo (q:ℝ) 1 ⊆ J := fun u hu => ⟨q.property.1.trans hu.1,hu.2⟩
  have hh := HardSlices.slice_integral_on q measurableSet_Ioo (hsub.trans Ioo_subset_Icc_self) φ
  rw [(hardBulk_slice q).2] at hh
  rw [hh];congr 1
  change (∫ u in J, (Ioo (q:ℝ) 1).indicator _ u) = _
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hsub]

theorem leftTransition_circular (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun q : QParam => ∫ z, φ z ∂explicitHardMeasure q) atBot
      (𝓝 (∫ z, φ z ∂circularLaw)) := by
  let B (q : QParam) := normalisedArea.restrict (hardBulk q)
  have hf (q : QParam) : IsFiniteMeasure (B q) ∧ IsFiniteMeasure (wallPart q) := by
    letI := Stage5.Proofs.Candidate.finite q
    exact ⟨isFiniteMeasure_of_le (explicitHardMeasure q) (fun S => by change B q S ≤ B q S + wallPart q S; exact le_add_right le_rfl),
      isFiniteMeasure_of_le (explicitHardMeasure q) (fun S => by change wallPart q S ≤ B q S + wallPart q S; exact le_add_left le_rfl)⟩
  have hw : Tendsto (fun q => (wallPart q).real univ) atBot (𝓝 0) := by
    have he (q : QParam) := congrArg EReal.toReal (component_masses ap kernel weyl removal q).2.2
    simp only [EReal.toReal_coe_ennreal,EReal.toReal_coe] at he
    have hA := (Real.continuous_arccos.tendsto (-1)).comp q_left
    have hs := ((tendsto_const_nhds (x := (1:ℝ))).sub (q_left.pow 2)).sqrt
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hA.sub ((wall_left.mul radius_left).mul hs)).div_const Real.pi)
    simp [Real.pi_ne_zero] at ht
    apply ht.congr
    intro q;exact (he q).symm
  have hw' : Tendsto (fun q => ∫ z, φ z ∂wallPart q) atBot (𝓝 0) := by
    apply squeeze_zero_norm (fun q => ?_) (by simpa using hw.const_mul ‖φ‖)
    letI := (hf q).2
    exact norm_integral_le_of_norm_le_const (ae_of_all _ φ.norm_coe_le_norm)
  have h := (bulk_test φ).add hw'
  rw [add_zero,← disk_test φ] at h
  apply h.congr;intro q
  letI := (hf q).1
  letI := (hf q).2
  exact (integral_add_measure (φ.integrable (μ:=B q)) (φ.integrable (μ:=wallPart q))).symm

end ConstrainedGinibre.Stage9.Proofs.Circular
end
