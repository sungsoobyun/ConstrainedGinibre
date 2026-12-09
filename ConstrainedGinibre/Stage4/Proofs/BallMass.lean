module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Angular
public import ConstrainedGinibre.Stage4.Proofs.HardSlices
public import ConstrainedGinibre.Stage4.Frozen.RegularisedSplitMeasure

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.BallMass

def rectangle (l u b t : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc l u ×ˢ Icc b t)

theorem area_rectangle {l u b t : ℝ} (hx : l ≤ u) (hy : b ≤ t) :
    normalisedArea (rectangle l u b t) = ENNReal.ofReal ((u-l)*(t-b)/Real.pi) := by
  rw [normalisedArea,smul_apply,smul_eq_mul,rectangle,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hx), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/Real.pi)]
  congr 1
  ring

theorem ball_im {w z : ℂ} {r : ℝ} (hw : w ∈ Metric.ball z r) :
    w.im ∈ Icc (z.im-r) (z.im+r) := by
  have hh := (Complex.abs_im_le_norm (w-z)).trans_lt (show ‖w-z‖ < r by simpa only [Metric.mem_ball,dist_eq_norm] using hw)
  change |w.im-z.im| < r at hh
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  constructor <;> linarith

theorem regular_ball (p : MixedWall) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    regularisedMeasure p (Metric.ball z r) ≤ ENNReal.ofReal (4 * p.radius * r / Real.pi) := by
  let a : ℝ := p.wall
  let d := 1 - (p.strength:ℝ)
  let c := Real.cos p.angle
  have hd : 0 < d := sub_pos.mpr (Stage3.Proofs.Basic.strength_lt_one p)
  have hR := Stage3.Proofs.Basic.radius_pos p
  have hc := Real.cos_le_one (p.angle : ℝ)
  have hc' := Real.neg_one_le_cos (p.angle : ℝ)
  have h₁ : a ≤ a + p.radius*(1-c) := le_add_of_nonneg_right (mul_nonneg hR.le (sub_nonneg.mpr hc))
  have h₂ : a-d*p.radius*(1+c) ≤ a := sub_le_self _ (mul_nonneg (mul_nonneg hd.le hR.le) (by dsimp [c]; linarith))
  have hy : z.im-r ≤ z.im+r := by linarith
  let U := Metric.ball z r
  have hu : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have A : U ∩ (filledRegion p ∩ {w : ℂ | a < w.re}) ⊆ rectangle a (a+p.radius*(1-c)) (z.im-r) (z.im+r) := by
    rintro w ⟨hw,hS,hx⟩
    refine ⟨⟨hx.le,?_⟩,ball_im hw⟩
    exact (Angular.horizontal_bounds p hS).2.trans_eq (boundary_endpoints_contact p).1
  have B : U ∩ (filledRegion p ∩ {w : ℂ | w.re < a}) ⊆ rectangle (a-d*p.radius*(1+c)) a (z.im-r) (z.im+r) := by
    rintro w ⟨hw,hS,hx⟩
    exact ⟨⟨(boundary_endpoints_contact p).2.1 ▸ (Angular.horizontal_bounds p hS).1,hx.le⟩,ball_im hw⟩
  rw [regularised_split_measure,Measure.add_apply,smul_apply,smul_eq_mul,
    Measure.restrict_apply hu,Measure.restrict_apply hu]
  refine (add_le_add (measure_mono A) (mul_le_mul_right (measure_mono B) _)).trans ?_
  rw [area_rectangle h₁ hy,area_rectangle h₂ hy]
  change ENNReal.ofReal _ + ENNReal.ofReal (1/d) * ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/d), ← ENNReal.ofReal_add
    (div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hy)) Real.pi_pos.le)
    (mul_nonneg (by positivity) (div_nonneg (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hy)) Real.pi_pos.le))]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  field_simp [hd.ne',Real.pi_ne_zero]
  ring

theorem limit_ball (q : QParam) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    sliceLimit q (Metric.ball z r) ≤ ENNReal.ofReal (4 * qRadius q * r / Real.pi) := by
  let S := hardSliceSet q (Ioo (-1) 1)
  let T := Metric.ball z r
  have hT : MeasurableSet T := Metric.isOpen_ball.measurableSet
  have h : (HardSlices.chart q ⁻¹' T) ∩ S ⊆ Icc (-1:ℝ) 1 ×ˢ Icc (z.im-r) (z.im+r) := by
    rintro v ⟨hv,hu,hy⟩
    exact ⟨⟨hu.1.le,hu.2.le⟩,ball_im hv⟩
  change (ENNReal.ofReal _ • Measure.map (HardSlices.chart q) ((volume.prod volume).restrict S)) T ≤ _
  rw [smul_apply,smul_eq_mul,Measure.map_apply (HardSlices.chart_cont q).measurable hT,
    Measure.restrict_apply ((HardSlices.chart_cont q).measurable hT)]
  refine (mul_le_mul_right (measure_mono (μ := (volume : Measure ℝ).prod volume) h) _).trans ?_
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1 - -1),
    ← ENNReal.ofReal_mul (div_nonneg (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).le Real.pi_pos.le)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by ring)

theorem hardSlice_ball_bounds (q : QParam) (p : MixedWall) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    regularisedMeasure p (Metric.ball z r) ≤ ENNReal.ofReal (4 * p.radius * r / Real.pi) ∧
    sliceLimit q (Metric.ball z r) ≤ ENNReal.ofReal (4 * qRadius q * r / Real.pi) := by
  exact ⟨regular_ball p z r hr,limit_ball q z r hr⟩

end ConstrainedGinibre.Stage4.Proofs.BallMass
end
