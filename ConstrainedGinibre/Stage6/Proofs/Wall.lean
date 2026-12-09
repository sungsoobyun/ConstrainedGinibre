module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Candidate

open ConstrainedGinibre.Conditional

/-! Stage 6. Wall. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.Wall

theorem gaussianWZ_mixed_hypotheses (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    GaussianWZHypotheses (hardHalfPlane (qWall q)) (explicitHardMeasure q) := by
  let a := qWall q
  obtain ⟨hK, hB⟩ := hardHalfPlane_admissible a
  have hc : Convex ℝ (hardHalfPlane a) := by
    intro z hz w hw c d hc hd hcd
    change a ≤ z.re at hz
    change a ≤ w.re at hw
    change a ≤ (c • z + d • w).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hz), mul_nonneg hd (sub_nonneg.mpr hw),
      congrArg (· * a) hcd]
  have hI := Metric.isOpen_ball.subset_interior_iff.mpr hB
  refine ⟨hK, hc, ⟨_, hI (Metric.mem_ball_self (by norm_num))⟩, ?_, ?_,
    Stage5.Proofs.Candidate.supported q, Stage5.Proofs.Candidate.moment_integrable q,
    Stage5.Proofs.Candidate.pos_finite q, Stage5.Proofs.Candidate.neg_finite q⟩
  · have hg : ∀ᶠ z : ℂ in cocompact ℂ, 4 ≤ ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 4
    filter_upwards [hg.filter_mono inf_le_left] with z hz
    have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖z‖ by positivity)
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  · rw [← sliceLimit_decomposition]
    exact sliceLimit_mass ap kernel weyl removal q

end ConstrainedGinibre.Stage6.Proofs.Wall
end
