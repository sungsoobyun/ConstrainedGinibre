module

public import ConstrainedGinibre.Results.Stage11C.RegularisedEquilibriumOuterLimit
public import ConstrainedGinibre.Results.Stage11C.MixedWallParameterSpec
public import ConstrainedGinibre.Results.Stage4.ConstrainedEquilibriumMixed
public import ConstrainedGinibre.Results.Stage4.HardWallMinimiserUnique
import ConstrainedGinibre.ProofInputs.Providers
import ConstrainedGinibre.Stage4.Proofs.LowerSemicontinuity
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Classical Topology ENNReal NNReal
namespace ConstrainedGinibre
noncomputable section

private theorem energyOfLimit (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hw : Tendsto m atTop (𝓝 ν)) (b : ℝ≥0∞)
    (bound : ∀ t, quadraticWeightedEnergy 0 (m t : Measure ℂ) ≤ b) :
    quadraticWeightedEnergy 0 (ν : Measure ℂ) ≤ b := by
  let k (x : ℂ × ℂ) := (weightedPairKernel 0 x.1 x.2).toENNReal
  have hk : Continuous k := by
    apply EReal.continuous_toENNReal.comp
    apply continuous_iff_continuousAt.mpr
    intro x
    let q (v : ℂ × ℂ) := (quadraticField 0 v.1 + quadraticField 0 v.2) / 2
    have hq : Continuous q := by
      simp only [q,quadraticField, Pi.zero_apply, NNReal.coe_zero, add_zero]
      fun_prop
    have hpair := (Stage4.Proofs.SignedEnergy.log_cont.tendsto x).prodMk_nhds
      ((continuous_coe_real_ereal.comp hq).tendsto x)
    have hsum := Filter.Tendsto.comp (EReal.continuousAt_add (p := (planeLogKernel x.1 x.2,(q x : EReal)))
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))) hpair
    exact hsum
  let g (n : ℕ) (x : ℂ × ℂ) := min (k x) (n : ℝ≥0∞)
  have hg (n : ℕ) : Continuous (g n) := hk.min continuous_const
  have hf (n : ℕ) (x : ℂ × ℂ) : g n x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
  have hp : Tendsto (fun t => (m t).prod (m t)) atTop (𝓝 (ν.prod ν)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (hw.prodMk_nhds hw)
  have hsup (x : ℂ × ℂ) : (⨆ n, g n x) = k x := by
    change (⨆ n : ℕ, k x ⊓ (n : ℝ≥0∞)) = k x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast,inf_top_eq]
  change (∫⁻ x, k x ∂((ν : Measure ℂ).prod ν)) ≤ b
  simp_rw [← hsup]
  rw [lintegral_iSup (fun n => (hg n).measurable) (fun i j h x => min_le_min_left _ (Nat.cast_le.mpr h))]
  apply iSup_le
  intro n
  let f : C(ℂ × ℂ, ℝ≥0) := ⟨fun x => (g n x).toNNReal, continuous_iff_continuousAt.mpr
    (fun x => (ENNReal.tendsto_toNNReal (hf n x)).comp ((hg n).tendsto x))⟩
  have hbd (x : ℂ × ℂ) : (f x : ℝ) ≤ n := by
    have h := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top n) (min_le_right (k x) (n : ℝ≥0∞))
    simpa [f,g] using (show ((g n x).toNNReal : ℝ) ≤ ((n : ℝ≥0∞).toNNReal : ℝ) from h)
  let φ := BoundedContinuousFunction.mkOfBound f (n:ℝ) (fun x y => by
    change |(f x : ℝ) - (f y : ℝ)| ≤ _
    rw [abs_le]
    constructor <;> linarith [hbd x,hbd y,(f x).coe_nonneg,(f y).coe_nonneg])
  have he (x : ℂ × ℂ) : (φ x : ℝ≥0∞) = g n x := ENNReal.coe_toNNReal (hf n x)
  have ht := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hp φ
  simp_rw [he] at ht
  apply le_of_tendsto ht
  exact .of_forall fun t => (lintegral_mono fun x => min_le_left (k x) _).trans (bound t)

private theorem finiteHardCompetitor (a : ℝ) :
    ∃ ν : ProbabilityMeasure ℂ, hardWallEnergy a (ν : Measure ℂ) < ⊤ := by
  obtain ⟨hc,hb⟩ := hardHalfPlane_admissible a
  obtain ⟨ω,hω,hcon,hfin⟩ := Stage10B.finiteCompetitor _ hc.measurableSet _ _ zero_lt_one hb
  let := hω
  let ν : ProbabilityMeasure ℂ := ⟨ω.map Stage10B.coords.symm,inferInstance⟩
  have hs : (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0 := by
    exact (Measure.map_apply Stage10B.coords.symm.measurable hc.measurableSet.compl).trans hcon
  have he := Stage10B.energy_coords 0 (ν : Measure ℂ)
  change Papers.arxiv_2608_11813.rieszEnergy 0 (Stage10B.field 0) ((ω.map Stage10B.coords.symm).map Stage10B.coords) = _ at he
  rw [MeasurableEquiv.map_map_symm] at he
  refine ⟨ν,?_⟩
  rw [(hardWallEnergy_eq a ν).2,ite_eq_left hs]
  apply lt_top_iff_ne_top.mpr
  intro ht
  apply hfin
  rw [he,ht]
  rfl

private theorem regularisedBound (a : ℝ) (t : Ici (0:ℝ)) (μ ν : ProbabilityMeasure ℂ)
    (hμ : IsQuadraticEquilibrium (wallPenalty t a) (μ : Measure ℂ)) :
    quadraticWeightedEnergy 0 (μ : Measure ℂ) ≤ hardWallEnergy a (ν : Measure ℂ) := by
  by_cases h : (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0
  · have hl : quadraticWeightedEnergy 0 (μ : Measure ℂ) ≤ quadraticWeightedEnergy (wallPenalty t a) (μ : Measure ℂ) := by
      apply lintegral_mono
      intro v
      apply EReal.toENNReal_le_toENNReal
      unfold weightedPairKernel
      apply add_le_add le_rfl
      apply EReal.coe_le_coe_iff.mpr
      simp only [quadraticField, Pi.zero_apply, NNReal.coe_zero, add_zero]
      linarith [(wallPenalty t a v.1).coe_nonneg,(wallPenalty t a v.2).coe_nonneg]
    apply hl.trans ((hμ.2 ν).trans_eq ?_)
    rw [(hardWallEnergy_eq a ν).2,ite_eq_left h]
    have hs : hardHalfPlane a ∈ ae (ν : Measure ℂ) := h
    apply lintegral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hs,
      Measure.quasiMeasurePreserving_snd.tendsto_ae hs] with v hz hw
    change a ≤ v.1.re at hz
    change a ≤ v.2.re at hw
    simp [weightedPairKernel,quadraticField,wallPenalty,max_eq_right (sub_nonpos.mpr hz),max_eq_right (sub_nonpos.mpr hw)]
  · rw [(hardWallEnergy_eq a ν).2,ite_eq_right h]
    exact le_top

/-- The explicit wall family is the unique hard-wall equilibrium throughout all three regimes. -/
public theorem hardWallEquilibrium_iff_explicitWallFamily (a : ℝ) (μ : Measure ℂ) :
    IsHardWallEquilibrium a μ ↔ μ = explicitWallFamily a := by
  by_cases hi : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)
  · obtain ⟨q,hq,_,_,_,_,he,_⟩ := constrainedEquilibrium_mixed a hi
    simpa [explicitWallFamily,hi,← (mixedWallParameter_spec ⟨a,hi⟩ q).mp hq] using he μ
  have ho : a ≤ -1 ∨ Real.sqrt 2 ≤ a := by
    change ¬ (-1 < a ∧ a < Real.sqrt 2) at hi
    push Not at hi
    exact le_or_gt a (-1) |>.imp_right hi
  obtain ⟨ν,hν,m,hm,hw⟩ := regularisedEquilibrium_outer_limit a ho
  have hs : (ν : Measure ℂ) (hardHalfPlane a)ᶜ = 0 := by
    rw [hν,explicitWallFamily,dite_eq_right hi]
    split_ifs with ha
    · apply measure_mono_null _ Measure.measure_compl_support
      apply compl_subset_compl.mpr
      rw [Stage8.Proofs.Disk.support_disk]
      intro z hz
      have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
      change a ≤ z.re
      have hh : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hz
      linarith
    · have hmk : Measurable (Complex.mk a) := (Stage4.Proofs.Fubini.continuous_mk (continuous_const (y := a)) continuous_id).measurable
      rw [Measure.map_apply hmk (hardHalfPlane_admissible a).1.measurableSet.compl]
      simp [hardHalfPlane,Set.preimage,Set.compl_def]
  have hmin : IsHardWallEquilibrium a (ν : Measure ℂ) := by
    refine ⟨ν.property,fun η => ?_⟩
    rw [(hardWallEnergy_eq a ν).2,ite_eq_left hs]
    exact energyOfLimit m ν hw _ (fun t => regularisedBound a t (m t) η ((hm t _).2 rfl))
  rw [← hν]
  refine ⟨fun hμ => ?_,fun h => h ▸ hmin⟩
  let η : ProbabilityMeasure ℂ := ⟨μ,hμ.1⟩
  exact congrArg (fun p : ProbabilityMeasure ℂ => (p : Measure ℂ))
    (hardWall_minimiser_unique a (finiteHardCompetitor a) η ν hμ hmin)

end
end ConstrainedGinibre
