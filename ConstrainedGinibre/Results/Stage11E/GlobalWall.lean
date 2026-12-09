module

public import ConstrainedGinibre.Results.Stage6.GaussianDiskMinimum
public import ConstrainedGinibre.Results.Stage6.HardMinimumMixed
public import ConstrainedGinibre.Results.Stage6.MatrixHalfPlaneLaw
public import ConstrainedGinibre.Results.Stage6.GaussianPartitionLimit
public import ConstrainedGinibre.Results.Stage6.GinibreLowerTail
public import ConstrainedGinibre.Results.Stage11C.HardWallEquilibriumIffExplicitWallFamily
public import ConstrainedGinibre.Results.Stage9.FullFirstMomentBranches
public import ConstrainedGinibre.Results.Stage9.FullRateHasDerivAt
public import ConstrainedGinibre.Stage9.Frozen.FullRateTransitionRegularity
import all ConstrainedGinibre.Results.Stage11C.RegularisedEquilibriumOuterLimit
import all ConstrainedGinibre.Results.Stage11C.HardWallEquilibriumIffExplicitWallFamily
public import ConstrainedGinibre.Results.Stage11E.EnergyTranslation
import Mathlib.Tactic

/-! The numerical minimum and the Gaussian matrix and configuration probabilities for every wall. -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace ConstrainedGinibre
noncomputable section

private def wallProb (a : ℝ) : ProbabilityMeasure ℂ :=
  ⟨explicitWallFamily a, (fullFirstMoment_branches.1 a).1⟩

private theorem minimum_le (a : ℝ) (ν : ProbabilityMeasure ℂ)
    (hs : (ν : Measure ℂ).support ⊆ hardHalfPlane a) :
    gaussianMinimum (hardHalfPlane a) ≤ quadraticWeightedEnergy 0 (ν : Measure ℂ) :=
  (iInf_le _ ν).trans (le_of_eq (ite_eq_left hs))

private theorem wallData (a : ℝ) :
    (explicitWallFamily a).support ⊆ hardHalfPlane a ∧
    quadraticWeightedEnergy 0 (explicitWallFamily a) = gaussianMinimum (hardHalfPlane a) ∧
    gaussianMinimum (hardHalfPlane a) < ⊤ := by
  have hm := (hardWallEquilibrium_iff_explicitWallFamily a _).2 rfl
  obtain ⟨η,hη⟩ := finiteHardCompetitor a
  have hf := (hm.2 η).trans_lt hη
  obtain ⟨hs,he⟩ := hardWallEnergy_eq a (wallProb a)
  change hardWallEnergy a (explicitWallFamily a) = _ at he
  have hz : (wallProb a : Measure ℂ) (hardHalfPlane a)ᶜ = 0 := by
    by_contra hn
    rw [he,ite_eq_right hn] at hf
    exact lt_irrefl _ hf
  rw [ite_eq_left hz] at he
  have hatt : quadraticWeightedEnergy 0 (explicitWallFamily a) =
      gaussianMinimum (hardHalfPlane a) := by
    apply le_antisymm _ (minimum_le a (wallProb a) (hs.mp hz))
    apply le_iInf
    intro ν
    split_ifs with hν
    · rw [← he,← (hardWallEnergy_eq a ν).2.trans (ite_eq_left ((hardWallEnergy_eq a ν).1.mpr hν))]
      exact hm.2 ν
    · exact le_top
  exact ⟨hs.mp hz,hatt,hatt ▸ he ▸ hf⟩

private theorem wallCompact (a : ℝ) : IsCompact (explicitWallFamily a).support := by
  by_cases hm : a ∈ Ioo (-1:ℝ) (Real.sqrt 2)
  · simpa only [explicitWallFamily,dite_eq_left hm] using
      Stage5.Proofs.Candidate.compactSupport (mixedWallParameter ⟨a,hm⟩)
  rw [explicitWallFamily,dite_eq_right hm]
  split_ifs with hi
  · rw [Stage8.Proofs.Disk.support_disk]
    exact isCompact_closedBall _ _
  · rw [← diskProjection a]
    let f := fun z : ℂ => Complex.mk a (Real.sqrt 2*z.im)
    have hf : Continuous f := Stage4.Proofs.Fubini.continuous_mk continuous_const
      (continuous_const.mul Complex.continuous_im)
    have hK : IsCompact circularLaw.support :=
      Stage8.Proofs.Disk.support_disk ▸ isCompact_closedBall _ _
    apply (hK.image hf).of_isClosed_subset Measure.isClosed_support
    apply Measure.support_subset_of_isClosed (hK.image hf).isClosed
    apply (ae_map_iff (p := fun z => z ∈ f '' circularLaw.support) hf.measurable.aemeasurable
      (hK.image hf).isClosed.measurableSet).2
    filter_upwards [Measure.support_mem_ae (μ := circularLaw)] with z hz
    exact mem_image_of_mem _ hz

private theorem minMono {a b : ℝ} (h : a ≤ b) :
    gaussianMinimum (hardHalfPlane a) ≤ gaussianMinimum (hardHalfPlane b) := by
  rw [← (wallData b).2.1]
  exact minimum_le a (wallProb b) (fun z hz => h.trans ((wallData b).1 hz))

private theorem mixedValue (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    (gaussianMinimum (hardHalfPlane a) : EReal) = ((3/4 + fullRate a : ℝ) : EReal) := by
  let q := mixedWallParameter ⟨a,ha⟩
  have hw := (mixedWallParameter_spec ⟨a,ha⟩ q).2 rfl
  simpa only [hw,fullRate,dite_eq_left ha,q] using (hardMinimum_mixed q).2

private theorem inactiveValue (a : ℝ) (ha : a ≤ -1) :
    (gaussianMinimum (hardHalfPlane a) : EReal) = ((3/4 + fullRate a : ℝ) : EReal) := by
  have hn : a ∉ Ioo (-1:ℝ) (Real.sqrt 2) := fun h => ha.not_gt h.1
  rw [← (wallData a).2.1,explicitWallFamily,dite_eq_right hn,ite_eq_left ha,
    fullRate,dite_eq_right hn,ite_eq_left ha,add_zero]
  exact gaussian_disk_minimum.2.1

private def wallEnergy (a : ℝ) : ℝ := (gaussianMinimum (hardHalfPlane a)).toReal

private theorem coe_wallEnergy (a : ℝ) :
    (wallEnergy a : EReal) = (gaussianMinimum (hardHalfPlane a) : EReal) :=
  EReal.coe_ennreal_toReal (wallData a).2.2.ne

private theorem energy_mixed (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    wallEnergy a = 3/4 + fullRate a := by
  exact EReal.coe_injective ((coe_wallEnergy a).trans (mixedValue a ha))

/-- Compare actual minima by translating the optimizer into the target half-plane. -/
private theorem translatedBound (a b : ℝ) :
    wallEnergy b ≤ wallEnergy a + (2*(b-a)*fullFirstMoment a + (b-a)^2) := by
  let f := fun z : ℂ => z + ((b-a : ℝ) : ℂ)
  have hf : Continuous f := continuous_id.add continuous_const
  let ν := (wallProb a).map f
  have hs : (ν : Measure ℂ).support ⊆ hardHalfPlane b := by
    apply Measure.support_subset_of_isClosed (hardHalfPlane_admissible b).1
    apply (ae_map_iff (p := fun z => z ∈ hardHalfPlane b) hf.measurable.aemeasurable
      (hardHalfPlane_admissible b).1.measurableSet).2
    filter_upwards [Measure.support_mem_ae (μ := explicitWallFamily a)] with z hz
    have hz' : a ≤ z.re := (wallData a).1 hz
    change b ≤ (z + ((b-a : ℝ) : ℂ)).re
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith
  have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (minimum_le b ν hs)
  change _ ≤ (quadraticWeightedEnergy 0 ((wallProb a : Measure ℂ).map f) : EReal) at h
  rw [quadraticWeightedEnergy_map_add_real (wallProb a) (wallCompact a) (b-a)] at h
  change _ ≤ (quadraticWeightedEnergy 0 (explicitWallFamily a) : EReal) +
    ((2*(b-a)*fullFirstMoment a + (b-a)^2 : ℝ) : EReal) at h
  rw [(wallData a).2.1,← coe_wallEnergy a,← coe_wallEnergy b,← EReal.coe_add] at h
  exact EReal.coe_le_coe_iff.mp h

private theorem momentContinuous : Continuous fullFirstMoment := by
  have hd : Continuous (deriv fullRate) :=
    fullRate_transition_regularity.1.continuous_deriv (by norm_num)
  have he : fullFirstMoment = fun a => deriv fullRate a / 2 := by
    funext a
    rw [(fullRate_hasDerivAt a).deriv]
    ring
  rw [he]
  exact hd.div_const _

/-- Approach the critical wall from inside the mixed interval, with the wall fixed
throughout the comparison of energies. -/
private theorem criticalValue : wallEnergy (Real.sqrt 2) = 3/4 + fullRate (Real.sqrt 2) := by
  let c := Real.sqrt 2
  have hleft : (-1:ℝ) < c := by dsimp [c]; linarith [Real.sqrt_nonneg 2]
  have mix : ∀ᶠ b in 𝓝[<] c, b ∈ Ioo (-1:ℝ) c :=
    (eventually_gt_nhds hleft).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  have hrate : Tendsto (fun b : ℝ => 3/4 + fullRate b) (𝓝[<] c) (𝓝 (3/4 + fullRate c)) :=
    (continuous_const.add fullRate_transition_regularity.1.continuous).continuousAt
      |>.continuousWithinAt
  have hgap : Tendsto (fun b : ℝ => c-b) (𝓝[<] c) (𝓝 0) := by
    have h : Tendsto (fun b : ℝ => c-b) (𝓝[<] c) (𝓝 (c-c)) :=
      (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
    simpa only [sub_self] using h
  have hm : Tendsto fullFirstMoment (𝓝[<] c) (𝓝 (fullFirstMoment c)) :=
    momentContinuous.continuousAt.continuousWithinAt
  have hupper := hrate.add (((hgap.const_mul 2).mul hm).add (hgap.pow 2))
  simp only [mul_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at hupper
  apply le_antisymm
  · apply ge_of_tendsto hupper
    filter_upwards [mix] with b hb
    simpa only [← energy_mixed b hb] using translatedBound b c
  · apply le_of_tendsto hrate
    filter_upwards [mix] with b hb
    rw [← energy_mixed b hb]
    apply EReal.coe_le_coe_iff.mp
    rw [coe_wallEnergy,coe_wallEnergy,EReal.coe_ennreal_le_coe_ennreal_iff]
    exact minMono hb.2.le

private theorem collapsedMap (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    explicitWallFamily a = (explicitWallFamily (Real.sqrt 2)).map
      (fun z => z + ((a - Real.sqrt 2 : ℝ) : ℂ)) := by
  let c := Real.sqrt 2
  have shape (b : ℝ) (h : c ≤ b) :
      explicitWallFamily b = Stage9.Proofs.Moment.lineMeasure.map (Complex.mk b) := by
    have hn : b ∉ Ioo (-1 : ℝ) (Real.sqrt 2) := fun k => h.not_gt k.2
    have hl : ¬ b ≤ -1 := by linarith [Real.sqrt_nonneg 2]
    simp only [explicitWallFamily,dite_eq_right hn,ite_eq_right hl,Stage9.Proofs.Moment.lineMeasure]
  rw [shape a ha,shape c le_rfl,Measure.map_map
    (show Measurable (fun z : ℂ => z + ((a-c : ℝ) : ℂ)) by fun_prop)
    (Stage9.Proofs.Moment.mk_meas c)]
  congr 1
  funext y
  apply Complex.ext <;> simp [c]

private theorem collapsedValue (a : ℝ) (ha : Real.sqrt 2 ≤ a) :
    wallEnergy a = 3/4 + fullRate a := by
  let c := Real.sqrt 2
  have hm := quadraticWeightedEnergy_map_add_real (wallProb c) (wallCompact c) (a-c)
  change (quadraticWeightedEnergy 0 ((explicitWallFamily c).map _) : EReal) =
    (quadraticWeightedEnergy 0 (explicitWallFamily c) : EReal) +
    ((2*(a-c)*fullFirstMoment c + (a-c)^2 : ℝ) : EReal) at hm
  rw [← collapsedMap a ha,(wallData a).2.1,(wallData c).2.1,
    ← coe_wallEnergy a,← coe_wallEnergy c,← EReal.coe_add] at hm
  have he := EReal.coe_injective hm
  rw [fullFirstMoment_branches.2.2.2 c le_rfl,criticalValue] at he
  have rate (b : ℝ) (h : c ≤ b) : fullRate b = b^2 + Real.log 2/2 := by
    have hn : b ∉ Ioo (-1 : ℝ) (Real.sqrt 2) := fun k => h.not_gt k.2
    have hl : ¬ b ≤ -1 := by dsimp [c] at h; linarith [Real.sqrt_nonneg 2]
    simp only [fullRate,dite_eq_right hn,ite_eq_right hl]
  rw [rate c le_rfl] at he
  rw [rate a ha,he]
  ring

/-- The numerical Gaussian minimum in the closed hard half-plane, for every real wall. -/
public theorem gaussianMinimum_hardHalfPlane (a : ℝ) :
    (gaussianMinimum (hardHalfPlane a) : EReal) = ((3/4 + fullRate a : ℝ) : EReal) := by
  rcases le_or_gt a (-1) with h | h
  · exact inactiveValue a h
  rcases lt_or_ge a (Real.sqrt 2) with k | k
  · exact mixedValue a ⟨h,k⟩
  · rw [← coe_wallEnergy,collapsedValue a k]

private theorem wallWZ (a : ℝ) : GaussianWZHypotheses (hardHalfPlane a) (explicitWallFamily a) := by
  obtain ⟨hK,hB⟩ := hardHalfPlane_admissible a
  have hc : Convex ℝ (hardHalfPlane a) := by
    intro z hz w hw c d hc hd hcd
    change a ≤ z.re at hz
    change a ≤ w.re at hw
    change a ≤ (c • z + d • w).re
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hz),mul_nonneg hd (sub_nonneg.mpr hw),
      congrArg (· * a) hcd]
  have hI := Metric.isOpen_ball.subset_interior_iff.mpr hB
  have hμ := wallData a
  obtain ⟨hn,he⟩ := compactLogEnergy_split (wallProb a) (wallCompact a)
  let μ := explicitWallFamily a
  change (quadraticWeightedEnergy 0 μ : EReal) = compactLogEnergy μ + _ at he
  refine ⟨hK,hc,⟨_,hI (Metric.mem_ball_self (by norm_num))⟩,?_,(wallProb a).property,
    hμ.1,?_,?_,hn⟩
  · have hg : ∀ᶠ z : ℂ in cocompact ℂ, 4 ≤ ‖z‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 4
    filter_upwards [hg.filter_mono inf_le_left] with z hz
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + ‖z‖ by positivity)
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  · let : IsProbabilityMeasure μ := (wallProb a).property
    exact Stage4.Proofs.SignedEnergy.integrable_compact (μ := μ) (by fun_prop)
      (wallCompact a) Measure.support_mem_ae
  · apply lt_top_iff_ne_top.mpr
    intro ht
    unfold compactLogEnergy at he
    change (∫⁻ v : ℂ × ℂ, (planeLogKernel v.1 v.2).toENNReal ∂μ.prod μ) = ⊤ at ht
    change (∫⁻ v : ℂ × ℂ, (-(planeLogKernel v.1 v.2)).toENNReal ∂μ.prod μ) < ⊤ at hn
    rw [ht, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hn.ne,
      EReal.top_sub_coe,EReal.top_add_coe] at he
    exact hμ.2.2.ne (hμ.2.1 ▸ EReal.coe_ennreal_eq_top_iff.mp he)

private theorem wallPartition (a : ℝ) :
    Tendsto (fun n => scaledLog n (ginibrePartition n (hardHalfPlane a)))
      atTop (𝓝 (-(3 / 4 + fullRate a))) := by
  let e : ℝ := 3/4 + fullRate a
  have hw := Stage10F.gaussianFreeEnergy (wallWZ a) (wallData a).2.1
    (gaussianMinimum_hardHalfPlane a)
  have hn : Tendsto (fun n : ℕ => Real.log Real.pi / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hw.const_mul 2).sub hn
  have hc : 2 * -(e/2) - 0 = -e := by ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨_,_,hpos,hfin,_⟩ := ginibreNormalization n hn a
  have hz : (ginibrePartition n (hardHalfPlane a)).toReal ≠ 0 :=
    (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  simp only [scaledLog,
    partition_area_scaling n (hardHalfPlane a) (hardHalfPlane_admissible a).1.measurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.log_mul (pow_ne_zero n Real.pi_ne_zero) hz,Real.log_pow]
  field_simp
  ring

/-- The scaled log probability of the configuration half-plane event, for every real wall. -/
public theorem ginibreEigenvalueLaw_lowerTail_all (a : ℝ) :
    Tendsto (fun n : ℕ => scaledLog n (ginibreEigenvalueLaw n (allIn n (hardHalfPlane a))))
      atTop (𝓝 (-fullRate a)) := by
  have ht := (wallPartition a).sub gaussianPartition_limit
  rw [show -(3/4 + fullRate a) - -(3/4 : ℝ) = -fullRate a by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨hp,hf,hP,hF,_⟩ := ginibreNormalization n hn a
  rw [(halfPlane_partition_ratio n hn a).2]
  simp only [scaledLog,ENNReal.toReal_div,
    Real.log_div (ENNReal.toReal_pos hP.ne' hF.ne).ne'
      (ENNReal.toReal_pos hp.ne' hf.ne).ne',sub_div]

/-- The scaled log probability for the spectrum of the actual Gaussian matrix,
including the two transition walls. -/
public theorem ginibreMatrixLaw_lowerTail_all (a : ℝ) :
    Tendsto (fun n : ℕ => scaledLog n (ginibreMatrixLaw n (matrixHalfPlane n a)))
      atTop (𝓝 (-fullRate a)) := by
  apply (ginibreEigenvalueLaw_lowerTail_all a).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [(matrixHalfPlane_law n hn a).2]

end
end ConstrainedGinibre
