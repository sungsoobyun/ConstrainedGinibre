module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.RobinCircle
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import ConstrainedGinibre.Stage5.Proofs.BoundaryMean

open ConstrainedGinibre.Conditional

/-! Stage 5. RobinMean. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.RobinMean

theorem integral_log (newton : NewtonianDensityPrinciple) (p : MixedWall) (z : ℂ) :
    (∫ w, Candidate.logReal (z,w) ∂regularisedMeasure p) = regularisedLogPotential p z := by
  let μ := regularisedMeasure p
  have hp : Measurable (fun w => Candidate.pos (z,w)) := Candidate.pos_cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hn : Measurable (fun w => Candidate.neg (z,w)) := Candidate.neg_cont.measurable.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hP,hN,_⟩ := (regularisedLogPotential_spec newton p).2 z
  have h₁ := ae_lt_top hp hP.ne
  have h₂ := ae_lt_top hn hN.ne
  simp_rw [Candidate.log_real_split]
  rw [integral_sub ((integrable_toReal_iff hp.aemeasurable (h₁.mono fun _ h => h.ne)).mpr hP.ne)
      ((integrable_toReal_iff hn.aemeasurable (h₂.mono fun _ h => h.ne)).mpr hN.ne),
    integral_toReal hp.aemeasurable h₁,integral_toReal hn.aemeasurable h₂]
  rfl

theorem regularisedRobin_boundary_mean (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) :
    regularisedRobin p = -2 * Real.log p.radius +
      circularMean (fun θ => regularisedQ p.time p.wall (boundaryPoint p θ)) := by
  let μ := regularisedMeasure p
  letI : IsProbabilityMeasure μ := ⟨regularisedMeasure_mass ap kernel weyl removal p⟩
  let b := 2*Real.pi
  have hb : 0 < b := by dsimp [b]; positivity
  let θvol : Measure ℝ := volume.restrict (Ioc 0 b)
  let K := filledRegion p
  let Z := boundaryPoint p
  let g := fun z t => Real.log ‖Z t-z‖
  have hZ : Continuous Z := Stage4.Proofs.Fubini.continuous_mk (boundary_regularity p).1 (boundary_regularity p).2.1
  have hK := (boundary_geometry p).2.2.1
  have hmem (t : ℝ) : Z t ∈ K := hK.isClosed.frontier_subset (RobinCircle.boundary_mem p t)
  obtain ⟨D,hD,hB⟩ := hK.isBounded.exists_pos_norm_le
  have hi0 := RobinCircle.interior_ae p
  have hcontinuous (z : ℂ) (hz : z ∈ interior K) : Continuous (g z) := by
    apply (hZ.sub continuous_const).norm.log
    intro t
    apply norm_ne_zero_iff.mpr
    change Z t - z ≠ 0
    apply sub_ne_zero.mpr
    intro e
    have hzt : Z t ∈ interior K := e.symm ▸ hz
    exact (RobinCircle.boundary_mem p t).2 hzt
  have hi (z : ℂ) (hz : z ∈ interior K) : Integrable (g z) θvol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mp ((hcontinuous z hz).intervalIntegrable ..)
  have hv (z : ℂ) (hz : z ∈ interior K) : (∫ t, g z t ∂θvol) = b*Real.log p.radius := by
    have h := RobinCircle.log_mean ap p hz
    change b⁻¹ * (∫ t in (0:ℝ)..b, g z t) = _ at h
    rw [intervalIntegral.integral_of_le hb.le] at h
    change b⁻¹ * (∫ t, g z t ∂θvol) = _ at h
    field_simp [hb.ne'] at h; linarith
  have hmeas : Measurable g.uncurry := Real.measurable_log.comp
    (((hZ.comp continuous_snd).sub continuous_fst).norm.measurable)
  have hprod : Integrable g.uncurry (μ.prod θvol) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).2
    refine ⟨hi0.mono hi,?_⟩
    apply (integrable_const (μ := μ) (θvol.real univ * (4*D) - b*Real.log p.radius)).mono'
      (hmeas.norm.aestronglyMeasurable.integral_prod_right')
    filter_upwards [hi0] with z hz
    have hbound (t : ℝ) : g z t ≤ 2*D := (Real.log_le_self (norm_nonneg _)).trans
      ((norm_sub_le _ _).trans (by linarith [hB (Z t) (hmem t),hB z (interior_subset hz)]))
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc _ ≤ ∫ t, 4*D-g z t ∂θvol := by
           apply integral_mono (hi z hz).norm ((integrable_const _).sub (hi z hz))
           intro t; change ‖g z t‖ ≤ 4*D-g z t; rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith [hbound t]
         _ = _ := by rw [integral_sub (integrable_const _) (hi z hz),integral_const,hv z hz]; rfl
  have hlog (t : ℝ) : (∫ z, g z t ∂μ) = -regularisedLogPotential p (Z t) := by
    have he (z : ℂ) : g z t = -Candidate.logReal (Z t,z) := by
      rcases eq_or_ne (Z t) z with h|h
      · simp [g,h,Candidate.logReal,planeLogKernel]
      · simp [g,Candidate.logReal,Stage3.Proofs.Energy.pair_off 0 h]
    simp_rw [he]
    rw [integral_neg]
    exact congrArg Neg.neg (integral_log newton p (Z t))
  have hs := integral_integral_swap hprod
  have havg : circularMean (fun t => regularisedLogPotential p (Z t)) = -Real.log p.radius := by
    change (∫ z, ∫ t, g z t ∂θvol ∂μ) = ∫ t, ∫ z, g z t ∂μ ∂θvol at hs
    rw [integral_congr_ae (hi0.mono hv),integral_const] at hs
    simp_rw [hlog, integral_neg] at hs
    have hunit : μ.real univ = 1 := by simp [Measure.real]
    change μ.real univ • (b*Real.log p.radius) = _ at hs
    rw [hunit,one_smul] at hs
    change b⁻¹ * (∫ t in (0:ℝ)..b, regularisedLogPotential p (Z t)) = _
    rw [intervalIntegral.integral_of_le hb.le]
    change b⁻¹ * (∫ t, regularisedLogPotential p (Z t) ∂θvol) = _
    field_simp [hb.ne']; linarith
  have hel (t : ℝ) : regularisedQ p.time p.wall (Z t) = regularisedRobin p - 2*regularisedLogPotential p (Z t) := by
    have h := regularisedEffectivePotential_on_region ap kernel weyl removal newton p _ (hmem t)
    unfold regularisedEffectivePotential at h; linarith
  change _ = -2*Real.log p.radius+circularMean (fun t => regularisedQ p.time p.wall (Z t))
  simp_rw [hel]
  have hc : Continuous (fun t => 2*regularisedLogPotential p (Z t)) :=
    continuous_const.mul ((regularisedLogPotential_spec newton p).1.continuous.comp hZ)
  rw [BoundaryMean.mean_sub (f := fun _ => regularisedRobin p) continuous_const hc]
  have hconst (c : ℝ) : circularMean (fun _ => c) = c := by
    simp [circularMean]; field_simp [Real.pi_ne_zero]
  rw [hconst]
  have hmul : circularMean (fun t => 2*regularisedLogPotential p (Z t)) = 2*circularMean (fun t => regularisedLogPotential p (Z t)) := by
    unfold circularMean; rw [intervalIntegral.integral_const_mul]; ring
  rw [hmul,havg]; ring

end ConstrainedGinibre.Stage5.Proofs.RobinMean
end
