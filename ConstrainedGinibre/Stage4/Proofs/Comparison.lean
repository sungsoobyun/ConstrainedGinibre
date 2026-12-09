module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Comparison

def hardIntegrand (a : ℝ) (v : ℂ × ℂ) : ℝ≥0∞ :=
  (planeLogKernel v.1 v.2 + ((1 / 2 : ℝ) : EReal) *
    (hardWallPotential a v.1 + hardWallPotential a v.2)).toENNReal

theorem inside_eq {a : ℝ} {z w : ℂ} (hz : z ∈ hardHalfPlane a) (hw : w ∈ hardHalfPlane a) :
    hardIntegrand a (z,w) = (weightedPairKernel 0 z w).toENNReal := by
  unfold hardIntegrand weightedPairKernel hardWallPotential quadraticField
  simp only [hz, hw, ite_true, Pi.zero_apply, NNReal.coe_zero, add_zero, ← EReal.coe_add, ← EReal.coe_mul]
  congr 3 <;> ring

theorem outside_eq {a : ℝ} {z w : ℂ} (hz : z ∉ hardHalfPlane a) :
    hardIntegrand a (z,w) = ⊤ := by
  have hk : planeLogKernel z w ≠ ⊥ := by simp [planeLogKernel]
  unfold hardIntegrand hardWallPotential
  by_cases hw : w ∈ hardHalfPlane a <;>
    simp only [hz,hw,ite_true,ite_false,EReal.top_add_coe,EReal.top_add_top,EReal.toENNReal_top,EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 1/2),EReal.add_top_of_ne_bot hk]

theorem hardHalfPlane_admissible (a : ℝ) :
    IsClosed (hardHalfPlane a) ∧ Metric.ball (Complex.mk (a + 2) 0) 1 ⊆ hardHalfPlane a := by
  refine ⟨isClosed_le continuous_const Complex.continuous_re,?_⟩
  intro z hz
  have hd : ‖Complex.mk (a+2) 0 - z‖ < 1 := by simpa only [Metric.mem_ball,dist_comm z,dist_eq_norm] using hz
  have he := (Complex.re_le_norm (Complex.mk (a+2) 0 - z)).trans_lt hd
  change a ≤ z.re
  change (a+2)-z.re < 1 at he
  linarith

theorem hardWallEnergy_eq (a : ℝ) (ν : ProbabilityMeasure ℂ) :
    ((ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0 ↔ (ν : Measure ℂ).support ⊆ hardHalfPlane a) ∧
    hardWallEnergy a (ν : Measure ℂ) = if (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0
      then quadraticWeightedEnergy 0 (ν : Measure ℂ) else ⊤ := by
  have hc := (hardHalfPlane_admissible a).1
  have hmem : (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0 ↔ hardHalfPlane a ∈ ae (ν : Measure ℂ) := Iff.rfl
  refine ⟨⟨fun h => Measure.support_subset_of_isClosed hc (hmem.mp h),
    fun h => measure_mono_null (compl_subset_compl.mpr h) Measure.measure_compl_support⟩,?_⟩
  by_cases h : (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0
  · rw [ite_eq_left h]
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (hmem.mp h),
      Measure.quasiMeasurePreserving_snd.tendsto_ae (hmem.mp h)] with v hz hw
    exact inside_eq hz hw
  · rw [ite_eq_right h]
    let U := (hardHalfPlane a)ᶜ ×ˢ (univ : Set ℂ)
    have hU : MeasurableSet U := hc.measurableSet.compl.prod MeasurableSet.univ
    change (∫⁻ v, hardIntegrand a v ∂((ν : Measure ℂ).prod (ν : Measure ℂ))) = ⊤
    apply top_unique
    calc ⊤ = ∫⁻ v, U.indicator (fun _ => (⊤ : ℝ≥0∞)) v ∂((ν : Measure ℂ).prod (ν : Measure ℂ)) := by
          rw [lintegral_indicator hU, setLIntegral_const, Measure.prod_prod]
          simp [h]
         _ ≤ _ := lintegral_mono fun v => by
          by_cases hv : v ∈ U
          · rw [indicator_of_mem hv, outside_eq hv.1]
          · simp [indicator_of_notMem hv]

theorem gaussian_regularised_comparison (p : MixedWall) (μ ν : ProbabilityMeasure ℂ)
    (hν : (ν : Measure ℂ) (hardHalfPlane (p.wall : ℝ))ᶜ = 0) :
    quadraticWeightedEnergy 0 (μ : Measure ℂ) ≤
      quadraticWeightedEnergy (wallPenalty p.time p.wall) (μ : Measure ℂ) ∧
    quadraticWeightedEnergy (wallPenalty p.time p.wall) (ν : Measure ℂ) =
      hardWallEnergy p.wall (ν : Measure ℂ) := by
  constructor
  · apply lintegral_mono
    intro v
    apply EReal.toENNReal_le_toENNReal
    unfold weightedPairKernel
    apply add_le_add le_rfl
    apply EReal.coe_le_coe_iff.mpr
    simp only [quadraticField, Pi.zero_apply, NNReal.coe_zero, add_zero]
    linarith [(wallPenalty p.time p.wall v.1).coe_nonneg,(wallPenalty p.time p.wall v.2).coe_nonneg]
  · rw [(hardWallEnergy_eq _ ν).2, ite_eq_left hν]
    have hmem : hardHalfPlane (p.wall:ℝ) ∈ ae (ν : Measure ℂ) := hν
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hmem,Measure.quasiMeasurePreserving_snd.tendsto_ae hmem] with v hz hw
    change (p.wall:ℝ) ≤ v.1.re at hz
    change (p.wall:ℝ) ≤ v.2.re at hw
    simp [weightedPairKernel,quadraticField,wallPenalty,max_eq_right (sub_nonpos.mpr hz),
      max_eq_right (sub_nonpos.mpr hw)]

theorem regularised_energy_le_hard (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (p : MixedWall) (ν : ProbabilityMeasure ℂ) :
    quadraticWeightedEnergy 0 (regularisedMeasure p) ≤ hardWallEnergy p.wall (ν : Measure ℂ) := by
  obtain ⟨hprob,_,heq⟩ := regularisedEquilibrium_mixed ap kernel weyl removal newton frostman p
  let μ : ProbabilityMeasure ℂ := ⟨regularisedMeasure p,hprob⟩
  by_cases h : (ν : Measure ℂ) (hardHalfPlane (p.wall:ℝ))ᶜ = 0
  · obtain ⟨hl,hr⟩ := gaussian_regularised_comparison p μ ν h
    exact hl.trans (((heq _).mpr rfl).2 ν |>.trans_eq hr)
  · rw [(hardWallEnergy_eq _ ν).2, ite_eq_right h]
    exact le_top

theorem hardWall_minimiser_iff_gaussian (a : ℝ) (μ : ProbabilityMeasure ℂ)
    (hf : ∃ η : ProbabilityMeasure ℂ, hardWallEnergy a (η : Measure ℂ) < ⊤) :
    IsHardWallEquilibrium a (μ : Measure ℂ) ↔ MinimisesGaussianOn (hardHalfPlane a) μ := by
  obtain ⟨η,hη⟩ := hf
  constructor
  · intro hm
    have hμ : (μ : Measure ℂ) (hardHalfPlane a)ᶜ = 0 := by
      by_contra hn
      have he := (hm.2 η).trans_lt hη
      rw [(hardWallEnergy_eq _ μ).2,ite_eq_right hn] at he
      exact (lt_irrefl _ he)
    refine ⟨hμ,fun ν hν => ?_⟩
    simpa only [(hardWallEnergy_eq a μ).2,(hardWallEnergy_eq a ν).2,ite_eq_left hμ,ite_eq_left hν] using hm.2 ν
  · rintro ⟨hμ,hm⟩
    refine ⟨inferInstance,fun ν => ?_⟩
    rw [(hardWallEnergy_eq a μ).2,ite_eq_left hμ,(hardWallEnergy_eq a ν).2]
    split_ifs with hν
    · exact hm ν hν
    · exact le_top

theorem hardWall_minimiser_unique (uniq : ClosedGaussianUniquenessPrinciple) (a : ℝ)
    (hf : ∃ η : ProbabilityMeasure ℂ, hardWallEnergy a (η : Measure ℂ) < ⊤)
    (μ ν : ProbabilityMeasure ℂ) (hμ : IsHardWallEquilibrium a (μ : Measure ℂ))
    (hν : IsHardWallEquilibrium a (ν : Measure ℂ)) :
    μ = ν := by
  exact uniq.unique _ (hardHalfPlane_admissible a).1
    ⟨Complex.mk (a+2) 0,1,zero_lt_one,(hardHalfPlane_admissible a).2⟩ μ ν
    ((hardWall_minimiser_iff_gaussian a μ hf).mp hμ)
    ((hardWall_minimiser_iff_gaussian a ν hf).mp hν)

end ConstrainedGinibre.Stage4.Proofs.Comparison
end
