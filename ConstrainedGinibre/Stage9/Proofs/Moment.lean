module

public import ConstrainedGinibre.Stage9.Definitions
public import ConstrainedGinibre.Results.Stage11C.MixedWallParameterSpec
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.ParamLimit
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage8.Proofs.Disk
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open ConstrainedGinibre.Conditional

/-! Stage 9. Moment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Moment

open Stage5.Proofs

theorem inverse_wall (q : QParam) : mixedWallParameter ⟨qWall q, qWall_strictMono_bijOn.2.mapsTo (mem_univ q)⟩ = q := by
  exact ((mixedWallParameter_spec ⟨qWall q, qWall_strictMono_bijOn.2.mapsTo (mem_univ q)⟩ q).mp rfl).symm

theorem mixed_value (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    fullFirstMoment (qWall q) = (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ)) := by
  letI := Candidate.finite q
  rw [fullFirstMoment,explicitWallFamily,dif_pos (qWall_strictMono_bijOn.2.mapsTo (mem_univ q)),inverse_wall]
  have hi : (∫ z : ℂ, z.re ∂explicitHardMeasure q) = (∫ z : ℂ, z ∂explicitHardMeasure q).re := integral_re (ParamLimit.id_integrable (Candidate.compactSupport q))
  rw [hi,hard_first_moment ap kernel weyl removal]
  rfl

abbrev lineMeasure : Measure ℝ := volume.withDensity (fun y : ℝ => ENNReal.ofReal (wallSemicircleDensity y))

theorem semicircle_integral : Integrable wallSemicircleDensity ∧ (∫ y, wallSemicircleDensity y) = 1 := by
  let r := Real.sqrt 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr2 : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let f (y : ℝ) := Real.sqrt (2-y^2)/Real.pi
  have hf : Continuous f := by unfold f; fun_prop
  have he : wallSemicircleDensity = (Icc (-r) r).indicator f := by
    funext y
    simp only [wallSemicircleDensity,Set.indicator,mem_Icc,← abs_le,r,f]
  rw [he]
  refine ⟨hf.integrableOn_Icc.integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (-1:ℝ)) (b := 1) f r
  simp only [mul_neg,mul_one,smul_eq_mul] at h
  rw [← h]
  have hs : (fun x => f (r*x)) = fun x => (r/Real.pi)*Real.sqrt (1-x^2) := by
    funext x
    change Real.sqrt (2-(r*x)^2)/Real.pi = _
    rw [show 2-(r*x)^2 = r^2*(1-x^2) by rw [mul_pow,hr2];ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    ring
  rw [hs,intervalIntegral.integral_const_mul,integral_sqrt_one_sub_sq]
  field_simp [Real.pi_ne_zero]
  nlinarith [hr2]

theorem line_probability : IsProbabilityMeasure lineMeasure := by
  constructor
  rw [lineMeasure, withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal semicircle_integral.1
      (ae_of_all _ (fun y => by unfold wallSemicircleDensity; split_ifs <;> positivity)),
    semicircle_integral.2,ENNReal.ofReal_one]

theorem mk_meas (a : ℝ) : Measurable (Complex.mk a) :=
  (Stage4.Proofs.Fubini.continuous_mk (continuous_const (y:=a)) continuous_id).measurable

theorem disk_first : (∫ z : ℂ, z.re ∂circularLaw) = 0 := by
  have hmap : Measure.map Neg.neg circularLaw = circularLaw := by
    have hpre : Neg.neg ⁻¹' Metric.closedBall (0:ℂ) 1 = Metric.closedBall 0 1 := by ext z; simp
    unfold circularLaw
    conv_lhs => rw [← hpre]
    rw [← Measure.restrict_map continuous_neg.measurable measurableSet_closedBall,normalisedArea,
      Measure.map_smul _ continuous_neg.measurable.aemeasurable, Measure.map_neg_eq_self]
  have h := integral_map (μ:=circularLaw) continuous_neg.measurable.aemeasurable Complex.continuous_re.aestronglyMeasurable
  rw [hmap] at h
  simp only [Complex.neg_re, integral_neg] at h
  linarith

theorem fullFirstMoment_branches (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) :
    (∀ a : ℝ, IsProbabilityMeasure (explicitWallFamily a) ∧
      Integrable (fun z : ℂ => z.re) (explicitWallFamily a)) ∧
    (∀ a ≤ (-1:ℝ), fullFirstMoment a = 0) ∧
      (∀ q : QParam, fullFirstMoment (qWall q) =
        (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ))) ∧
      ∀ a ≥ Real.sqrt 2, fullFirstMoment a = a := by
  have hm (q : QParam) : IsProbabilityMeasure (explicitHardMeasure q) :=
    sliceLimit_decomposition q ▸ sliceLimit_mass ap kernel weyl removal q
  have hR : ¬ Real.sqrt 2 ≤ (-1:ℝ) := by linarith [Real.sqrt_nonneg 2]
  refine ⟨?_,?_,fun q => mixed_value ap kernel weyl removal q,?_⟩
  · intro a
    by_cases h : a ∈ Ioo (-1:ℝ) (Real.sqrt 2)
    · rw [explicitWallFamily, dif_pos h]
      let q := mixedWallParameter ⟨a,h⟩
      letI := hm q
      exact ⟨hm q,(ParamLimit.id_integrable (Candidate.compactSupport q)).re⟩
    · rw [explicitWallFamily, dif_neg h]
      split_ifs with ha
      · letI := Stage6.Proofs.DiskMeasure.probability
        exact ⟨inferInstance,(ParamLimit.id_integrable (Stage8.Proofs.Disk.support_disk ▸
          isCompact_closedBall (0:ℂ) 1)).re⟩
      · exact ⟨(Measure.isProbabilityMeasure_map_iff (mk_meas a).aemeasurable).2 line_probability,
          ((integrable_map_measure Complex.continuous_re.aestronglyMeasurable (mk_meas a).aemeasurable).2
            (by letI := line_probability; exact integrable_const a))⟩
  · intro a ha
    simp only [fullFirstMoment,explicitWallFamily,dite_eq_right (fun (h : a ∈ Ioo (-1:ℝ) (Real.sqrt 2)) => ha.not_gt h.1),if_pos ha]
    exact disk_first
  · intro a ha
    have han : ¬ a ≤ -1 := by linarith [lt_of_not_ge hR]
    simp only [fullFirstMoment,explicitWallFamily,dite_eq_right (fun (h : a ∈ Ioo (-1:ℝ) (Real.sqrt 2)) => ha.not_gt h.2),if_neg han]
    rw [integral_map (mk_meas a).aemeasurable Complex.continuous_re.aestronglyMeasurable]
    letI := line_probability
    change (∫ _ : ℝ, a ∂lineMeasure) = a
    simp

end ConstrainedGinibre.Stage9.Proofs.Moment
end
