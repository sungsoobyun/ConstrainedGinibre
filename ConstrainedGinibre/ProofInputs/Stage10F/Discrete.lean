module
public import ConstrainedGinibre.Stage6.Definitions
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Stage10F
open ConstrainedGinibre

def logDist (p : ℂ × ℂ) : ℝ := Real.log ‖p.1 - p.2‖
def moment (z : ℂ) : ℝ := ‖z‖ ^ 2
def logWeight {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), logDist (z i, z j)) -
    (n : ℝ) * ∑ i, moment (z i)

theorem logDist_meas : Measurable logDist := by unfold logDist; fun_prop
theorem moment_meas : Measurable moment := by unfold moment; fun_prop

theorem kernel_logDist (p : ℂ × ℂ) : (planeLogKernel p.1 p.2).toReal = -logDist p := by
  by_cases h : p.1 = p.2
  · simp [planeLogKernel, logDist, h]
  · rw [(weightedPairKernel_spec 0 _ _).2.2 h, EReal.toReal_coe]; rfl

/-- Recover the signed energy and almost-sure separation from the extended-valued kernel assumptions. -/
theorem wz_energy {K : Set ℂ} {μ : Measure ℂ} {e : ℝ} (h : GaussianWZHypotheses K μ)
    (hm : quadraticWeightedEnergy 0 μ = gaussianMinimum K)
    (he : (gaussianMinimum K : EReal) = (e : EReal)) :
    (∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) ∧ Integrable logDist (μ.prod μ) ∧
    e = (∫ x, moment x ∂μ) - ∫ p, logDist p ∂μ.prod μ := by
  obtain ⟨_, _, _, _, hp, _, hq, hpos, hneg⟩ := h
  letI := hp
  let ν : ProbabilityMeasure ℂ := ⟨μ, hp⟩
  open ConstrainedGinibre.Stage5.Proofs.Candidate in
  have data : (∀ᵐ p ∂μ.prod μ, p.1 ≠ p.2) ∧ Integrable (fun p : ℂ × ℂ => (planeLogKernel p.1 p.2).toReal) (μ.prod μ) := by
    have ha := ae_lt_top pos_cont.measurable hpos.ne
    have hb := ae_lt_top neg_cont.measurable hneg.ne
    constructor
    · filter_upwards [ha] with p hpd
      intro hx
      simpa [pos, hx, planeLogKernel] using hpd
    · change Integrable logReal _
      simp_rw [show logReal = fun v => (pos v).toReal - (neg v).toReal from funext log_real_split]
      exact ((integrable_toReal_iff pos_cont.aemeasurable (ha.mono fun _ t => t.ne)).mpr hpos.ne).sub
        ((integrable_toReal_iff neg_cont.aemeasurable (hb.mono fun _ t => t.ne)).mpr hneg.ne)
  have hz := quadraticWeightedEnergy_split 0 measurable_const ν data.1 data.2
    (by change Integrable (quadraticField 0) μ; convert hq using 1; ext z; simp [quadraticField])
  change (quadraticWeightedEnergy 0 μ : EReal) = _ at hz
  rw [hm, he] at hz
  have hreal := congrArg EReal.toReal hz
  simp only [EReal.toReal_coe] at hreal
  simp only [kernel_logDist, integral_neg, quadraticField, Pi.zero_apply, NNReal.coe_zero, zero_add, add_zero, ν] at hreal
  refine ⟨data.1, ?_, ?_⟩
  · have hh : Integrable (fun p : ℂ × ℂ => -(planeLogKernel p.1 p.2).toReal) (μ.prod μ) := data.2.neg
    simpa only [kernel_logDist, neg_neg] using hh
  · change e = -(∫ p, logDist p ∂μ.prod μ) + ∫ z, ‖z‖ ^ 2 ∂μ at hreal
    simpa [moment, sub_eq_add_neg, add_comm] using hreal

theorem exp_logWeight {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    Real.exp (logWeight z) = ginibreWeight n z := by
  unfold logWeight ginibreWeight
  rw [sub_eq_add_neg, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    have hne := hz.ne (Finset.mem_filter.mp hj).2.ne
    rw [two_mul, Real.exp_add, logDist, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), pow_two]
  · rw [← neg_mul, Finset.mul_sum, Real.exp_sum]
    rfl

theorem pairPreserving {n : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ] {i j : Fin n} (h : i ≠ j) :
    MeasurePreserving (fun z : Fin n → ℂ => (z i, z j)) (Measure.pi (fun _ => μ)) (μ.prod μ) := by
  let f : Fin n → (Fin n → ℂ) → ℂ := fun k z => z k
  have hi : iIndepFun f (Measure.pi (fun _ => μ)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi' := (hi.indepFun h).map_prod_eq_prod_map_map (by exact (measurable_pi_apply i).aemeasurable) (by exact (measurable_pi_apply j).aemeasurable)
  simpa [f, (measurePreserving_eval (fun _ : Fin n => μ) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => μ) j).map_eq] using
    (show MeasurePreserving _ _ _ from ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),hi'⟩)

end Stage10F
end
