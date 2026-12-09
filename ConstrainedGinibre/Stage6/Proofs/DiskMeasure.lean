module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.EnergyRobin
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Stage 6. DiskMeasure. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.DiskMeasure

open Stage5.Proofs Stage5.Proofs.Candidate Stage4.Proofs
open Metric

theorem pi_cancel : ENNReal.ofReal (1/Real.pi) * (NNReal.pi : ℝ≥0∞) = 1 := by
  have he : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [he, ← ENNReal.ofReal_mul (by positivity)]
  simp [Real.pi_ne_zero]

theorem area_ball (z : ℂ) (r : ℝ) : normalisedArea (ball z r) = ENNReal.ofReal r ^ 2 := by
  rw [normalisedArea, smul_apply, smul_eq_mul, Complex.volume_ball]
  rw [mul_left_comm, pi_cancel, mul_one]

instance probability : IsProbabilityMeasure circularLaw := by
  constructor
  rw [circularLaw, Measure.restrict_apply_univ, normalisedArea, smul_apply, smul_eq_mul, Complex.volume_closedBall]
  simpa using pi_cancel

theorem supported : circularLaw.support ⊆ closedBall (0:ℂ) 1 := by
  intro z hz
  simpa [isClosed_closedBall.closure_eq] using (Measure.support_restrict_subset (μ := normalisedArea) (s := closedBall (0:ℂ) 1) hz).1

theorem compactSupport : IsCompact circularLaw.support :=
  (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset Measure.isClosed_support supported

theorem ball_mass (z : ℂ) (r : ℝ) (hr : 0 < r) :
    circularLaw (ball z r) ≤ ENNReal.ofReal (1*r) := by
  rw [one_mul]
  by_cases h : r ≤ 1
  · apply (Measure.restrict_le_self (μ := normalisedArea) (s := closedBall (0:ℂ) 1) (ball z r)).trans
    rw [area_ball]
    rw [← ENNReal.ofReal_pow hr.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)])
  · exact (prob_le_one).trans (by simpa using ENNReal.ofReal_le_ofReal (le_of_not_ge h))

theorem fibre (z : ℂ) : logPositiveMass circularLaw z ≤ 1 := by
  simpa [logPositiveMass] using logarithmic_truncation_error circularLaw 1 zero_le_one ball_mass z 1 zero_lt_one

theorem pos_finite : (∫⁻ v, pos v ∂circularLaw.prod circularLaw) < ⊤ := by
  rw [lintegral_prod _ pos_cont.aemeasurable]
  exact lt_of_le_of_lt (lintegral_mono (g := fun _ => 1) fibre) (by simp)

theorem neg_finite : (∫⁻ v, neg v ∂circularLaw.prod circularLaw) < ⊤ :=
  (SignedEnergy.neg_lintegral _ compactSupport).trans_lt ENNReal.ofReal_lt_top

theorem data :
    (∀ᵐ v ∂circularLaw.prod circularLaw, v.1 ≠ v.2) ∧
    Integrable logReal (circularLaw.prod circularLaw) := by
  have hp := ae_lt_top pos_cont.measurable (pos_finite).ne
  have hn := ae_lt_top neg_cont.measurable (neg_finite).ne
  refine ⟨?_,?_⟩
  · filter_upwards [hp] with v hv
    intro he
    simpa [pos,he,planeLogKernel] using hv
  · simp_rw [show logReal = fun v => (pos v).toReal - (neg v).toReal from funext log_real_split]
    exact ((integrable_toReal_iff pos_cont.aemeasurable (hp.mono fun _ h => h.ne)).mpr (pos_finite).ne).sub
      ((integrable_toReal_iff neg_cont.aemeasurable (hn.mono fun _ h => h.ne)).mpr (neg_finite).ne)


theorem integral_log (z : ℂ) :
    (∫ w, Candidate.logReal (z,w) ∂circularLaw) = Clipped.value circularLaw z := by
  let μ := circularLaw
  have hp : Measurable (fun w => Candidate.pos (z,w)) := Candidate.pos_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (fun w => Candidate.neg (z,w)) := Candidate.neg_cont.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hP,hN,_⟩ := Clipped.clip_bound circularLaw compactSupport 1 zero_le_one ball_mass z zero_lt_one le_rfl
  have h₁ := ae_lt_top hp hP.ne
  have h₂ := ae_lt_top hn hN.ne
  simp_rw [Candidate.log_real_split]
  rw [integral_sub ((integrable_toReal_iff hp.aemeasurable (h₁.mono fun _ h => h.ne)).mpr hP.ne)
      ((integrable_toReal_iff hn.aemeasurable (h₂.mono fun _ h => h.ne)).mpr hN.ne),
    integral_toReal hp.aemeasurable h₁,integral_toReal hn.aemeasurable h₂]
  rfl


theorem log_real (z w : ℂ) : logReal (z,w) = -Real.log ‖w-z‖ := by
  by_cases h : z=w
  · subst w; simp [logReal, planeLogKernel]
  · rw [logReal, (weightedPairKernel_spec 0 z w).2.2 h, EReal.toReal_coe, norm_sub_rev]

theorem point_integrable (z : ℂ) : Integrable (fun w => logReal (z,w)) circularLaw := by
  obtain ⟨hP,hN,_⟩ := Clipped.clip_bound circularLaw compactSupport 1 zero_le_one ball_mass z zero_lt_one le_rfl
  have hp : Measurable (fun w : ℂ => pos (z,w)) := Candidate.pos_cont.measurable.comp (measurable_const.prodMk (measurable_id (α := ℂ)))
  have hn : Measurable (fun w : ℂ => neg (z,w)) := Candidate.neg_cont.measurable.comp (measurable_const.prodMk (measurable_id (α := ℂ)))
  simp_rw [log_real_split]
  exact ((integrable_toReal_iff hp.aemeasurable ((ae_lt_top hp hP.ne).mono fun _ h => h.ne)).mpr hP.ne).sub
    ((integrable_toReal_iff hn.aemeasurable ((ae_lt_top hn hN.ne).mono fun _ h => h.ne)).mpr hN.ne)

end ConstrainedGinibre.Stage6.Proofs.DiskMeasure
end
