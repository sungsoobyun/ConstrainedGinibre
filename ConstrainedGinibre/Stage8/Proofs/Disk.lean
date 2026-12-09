module

public import ConstrainedGinibre.Stage8.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.DiskMinimum

/-! Stage 8. Disk. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage8.Proofs.Disk

open Stage6.Proofs Stage5.Proofs Metric

theorem strict_iff {μ : Measure ℂ} {V : ℂ → ℝ≥0} (hm : IsProbabilityMeasure μ)
    (h : ∀ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ) ≠ μ →
      quadraticWeightedEnergy V μ < quadraticWeightedEnergy V (ν : Measure ℂ)) (ν : Measure ℂ) :
    IsQuadraticEquilibrium V ν ↔ ν = μ := by
  constructor
  · rintro ⟨hn, hmin⟩
    by_contra hd
    exact (h ⟨ν, hn⟩ hd).not_ge (hmin ⟨μ, hm⟩)
  · intro heq
    subst ν
    exact ⟨hm, fun η => by
      by_cases he : (η : Measure ℂ) = μ
      · rw [he]
      · exact (h η he).le⟩

theorem support_disk : circularLaw.support = closedBall (0:ℂ) 1 := by
  refine Subset.antisymm DiskMeasure.supported ?_
  rw [← closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
  apply closure_minimal _ Measure.isClosed_support
  intro z hz
  apply Measure.interior_inter_support
  refine ⟨interior_maximal ball_subset_closedBall isOpen_ball hz, ?_⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [DiskMeasure.area_ball]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne' |> fun hn => pos_iff_ne_zero.mpr hn

theorem disk_minimum (frostman : QuadraticFrostmanPrinciple) (V : ℂ → ℝ≥0) (hcV : Continuous V)
    (hV : ∀ z ∈ circularLaw.support, V z = 0) :
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium V μ ↔ μ = circularLaw := by
  let u (z : ℂ) := DiskRadial.profile ‖z‖
  have hc : Continuous u := DiskRadial.profile_cont.comp continuous_norm
  have hf : ∀ z : ℂ, HasLogPotentialValue circularLaw z (u z : EReal) := by
    intro z
    obtain ⟨hp,hn,_⟩ := Stage5.Proofs.Clipped.clip_bound circularLaw DiskMeasure.compactSupport 1 zero_le_one
      DiskMeasure.ball_mass z zero_lt_one le_rfl
    refine ⟨Or.inl hp.ne, ?_⟩
    rw [show u z = Stage5.Proofs.Clipped.value circularLaw z from (DiskMeasure.integral_log z).symm ▸ (DiskMinimum.point z).symm,
      Stage5.Proofs.Clipped.value, EReal.coe_sub, EReal.coe_ennreal_toReal hp.ne, EReal.coe_ennreal_toReal hn.ne]
  have he := DiskMinimum.energy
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
    · simp [u, DiskRadial.profile, min_eq_left h, max_eq_right h, quadraticField]; linarith
    · have h' := (lt_of_not_ge h).le
      have hn : 0 < ‖z‖ := zero_lt_one.trans_le h'
      have hl := Real.log_le_sub_one_of_pos (pow_pos hn 2)
      rw [Real.log_pow] at hl
      norm_num at hl
      simp [u, DiskRadial.profile, min_eq_right h', max_eq_left h', quadraticField]; linarith
  have ha := Measure.support_mem_ae (μ := circularLaw)
  have heq : quadraticWeightedEnergy V circularLaw = quadraticWeightedEnergy 0 circularLaw := by
    apply lintegral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := circularLaw) (ν := circularLaw)).ae ha,
      (Measure.quasiMeasurePreserving_snd (μ := circularLaw) (ν := circularLaw)).ae ha] with p hp hq
    simp [weightedPairKernel, quadraticField, hV _ hp, hV _ hq]
  apply strict_iff DiskMeasure.probability
  apply frostman.sufficesForMinimum V circularLaw u 1 hcV (quadraticField_growth V)
    DiskMeasure.probability DiskMeasure.compactSupport (heq ▸ hfin) hc hf
  · intro z hz
    simpa [quadraticField, hV z hz] using hin z hz
  · intro z
    have hh := hall z
    simp [quadraticField] at hh ⊢
    linarith [(V z).coe_nonneg]

theorem regularisedEquilibrium_disc (frostman : QuadraticFrostmanPrinciple)
    (t : Ici (0 : ℝ)) (a : ℝ) (ha : a ≤ -1) :
    IsProbabilityMeasure circularLaw ∧ circularLaw.support = Metric.closedBall 0 1 ∧
      ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw := by
  refine ⟨DiskMeasure.probability, support_disk, disk_minimum frostman _ (regularisedQ_regular t a).1 ?_⟩
  intro z hz
  have hnorm : ‖z‖ ≤ 1 := by simpa using DiskMeasure.supported hz
  have hre := (abs_le.mp ((Complex.abs_re_le_norm z).trans hnorm)).1
  simp [wallPenalty, max_eq_right (by linarith : a - z.re ≤ 0)]

end ConstrainedGinibre.Stage8.Proofs.Disk
end
