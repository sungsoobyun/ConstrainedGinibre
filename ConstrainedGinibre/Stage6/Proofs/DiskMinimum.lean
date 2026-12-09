module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.DiskMeasure
public import ConstrainedGinibre.Stage6.Proofs.DiskPolar
public import ConstrainedGinibre.Stage6.Proofs.DiskRadial

/-! Stage 6. DiskMinimum. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.DiskMinimum

open Stage5.Proofs Real
open scoped Interval

theorem point (z : ℂ) : (∫ w, Candidate.logReal (z,w) ∂circularLaw) = DiskRadial.profile ‖z‖ := by
  have hi := (DiskMeasure.point_integrable z).neg
  change Integrable (fun w => -Candidate.logReal (z,w)) circularLaw at hi
  simp only [DiskMeasure.log_real, neg_neg] at hi
  have hm : Measurable (fun w : ℂ => Real.log ‖w-z‖) := by fun_prop
  simp_rw [DiskMeasure.log_real]
  rw [integral_neg, DiskPolar.integral_disk _ hm hi]
  apply Eq.trans _ (DiskRadial.radial _ (norm_nonneg z))
  congr 2
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro r hr
  simp only [DiskRadial.angular z hr.1]

theorem moment_integrable : Integrable (fun z : ℂ => ‖z‖^2) circularLaw :=
  Stage4.Proofs.SignedEnergy.integrable_compact (by fun_prop) DiskMeasure.compactSupport Measure.support_mem_ae

theorem moment : (∫ z : ℂ, ‖z‖^2 ∂circularLaw) = 1/2 := by
  rw [DiskPolar.integral_disk _ (by fun_prop) moment_integrable]
  have he (r : ℝ) : circleAverage (fun z : ℂ => ‖z‖^2) 0 r = r^2 := by
    apply circleAverage_const_on_circle
    intro z hz
    have h : ‖z‖ = |r| := by simpa [Metric.mem_sphere] using hz
    simp [h]
  simp_rw [he, show ∀ r : ℝ, r*r^2 = r^3 by intro r; ring]
  rw [integral_pow]
  norm_num

theorem energy : (quadraticWeightedEnergy 0 circularLaw : EReal) = ((3/4 : ℝ) : EReal) := by
  let ν : ProbabilityMeasure ℂ := ⟨circularLaw, DiskMeasure.probability⟩
  obtain ⟨hd, hk⟩ := DiskMeasure.data
  have he := quadraticWeightedEnergy_split 0 measurable_const ν hd hk (by convert moment_integrable using 1 <;> first | rfl | (ext z; simp [quadraticField]))
  change (quadraticWeightedEnergy 0 circularLaw : EReal) = _
  rw [show (quadraticWeightedEnergy 0 circularLaw : EReal) =
    (((∫ v, Candidate.logReal v ∂circularLaw.prod circularLaw) + ∫ z, ‖z‖^2 ∂circularLaw : ℝ) : EReal) by simpa [Candidate.logReal,quadraticField,ν] using he]
  apply congrArg ((↑) : ℝ → EReal)
  rw [integral_prod _ hk]
  simp_rw [point]
  have heq : (fun z : ℂ => DiskRadial.profile ‖z‖) =ᵐ[circularLaw] (fun z => (1-‖z‖^2)/2) := by
    filter_upwards [Measure.support_mem_ae (μ := circularLaw)] with z hz
    have hh : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using DiskMeasure.supported hz
    simp [DiskRadial.profile, min_eq_left hh, max_eq_right hh]
  rw [integral_congr_ae heq, integral_div, integral_sub (integrable_const _) moment_integrable, moment]
  simp
  <;> ring

theorem gaussian_disk_minimum (frostman : QuadraticFrostmanPrinciple) :
    IsProbabilityMeasure circularLaw ∧ (quadraticWeightedEnergy 0 circularLaw : EReal) = ((3/4 : ℝ) : EReal) ∧
    (gaussianMinimum univ : EReal) = ((3/4 : ℝ) : EReal) ∧
    ∀ ν : ProbabilityMeasure ℂ, quadraticWeightedEnergy 0 circularLaw ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ) := by
  let u (z : ℂ) := DiskRadial.profile ‖z‖
  have hc : Continuous u := DiskRadial.profile_cont.comp continuous_norm
  have hf : ∀ z : ℂ, HasLogPotentialValue circularLaw z (u z : EReal) := by
    intro z
    obtain ⟨hp,hn,_⟩ := Stage5.Proofs.Clipped.clip_bound circularLaw DiskMeasure.compactSupport 1 zero_le_one
      DiskMeasure.ball_mass z zero_lt_one le_rfl
    refine ⟨Or.inl hp.ne, ?_⟩
    rw [show u z = Stage5.Proofs.Clipped.value circularLaw z from (DiskMeasure.integral_log z).symm ▸ (point z).symm,
      Stage5.Proofs.Clipped.value, EReal.coe_sub, EReal.coe_ennreal_toReal hp.ne, EReal.coe_ennreal_toReal hn.ne]
  have he := energy
  have hfin : quadraticWeightedEnergy 0 circularLaw < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    simp [h] at he
  have hin (z : ℂ) (hz : z ∈ circularLaw.support) : 2*u z+quadraticField 0 z = 1 := by
    have hh : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using DiskMeasure.supported hz
    simp [u, DiskRadial.profile, min_eq_left hh, max_eq_right hh, quadraticField]
    <;> ring
  have hall (z : ℂ) : 1 ≤ 2*u z+quadraticField 0 z := by
    by_cases h : ‖z‖ ≤ 1
    · simp [u, DiskRadial.profile, min_eq_left h, max_eq_right h, quadraticField] <;> linarith
    · have h' := (lt_of_not_ge h).le
      have hn : 0 < ‖z‖ := zero_lt_one.trans_le h'
      have hl := Real.log_le_sub_one_of_pos (pow_pos hn 2)
      rw [Real.log_pow] at hl
      norm_num at hl
      simp [u, DiskRadial.profile, min_eq_right h', max_eq_left h', quadraticField] <;> linarith
  have hmin (ν : ProbabilityMeasure ℂ) : quadraticWeightedEnergy 0 circularLaw ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ) := by
    by_cases h : (ν : Measure ℂ) = circularLaw
    · rw [h]
    · exact (frostman.sufficesForMinimum 0 circularLaw u 1 continuous_const (quadraticField_growth 0)
        DiskMeasure.probability DiskMeasure.compactSupport hfin hc hf hin hall ν h).le
  have hgm : gaussianMinimum univ = quadraticWeightedEnergy 0 circularLaw := by
    apply le_antisymm
    · exact (iInf_le _ (⟨circularLaw, DiskMeasure.probability⟩ : ProbabilityMeasure ℂ)).trans (le_of_eq (ite_eq_left (subset_univ _)))
    · apply le_iInf
      intro ν
      simpa using hmin ν
  exact ⟨DiskMeasure.probability, he, hgm ▸ he, hmin⟩

end ConstrainedGinibre.Stage6.Proofs.DiskMinimum
end
