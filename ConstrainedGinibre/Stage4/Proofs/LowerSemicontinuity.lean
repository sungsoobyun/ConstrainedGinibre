module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.SignedEnergy
public import ConstrainedGinibre.Stage4.Frozen.CompactLogEnergySplit
public import ConstrainedGinibre.Stage4.Frozen.BoundedLogKernelApproximation
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.LowerSemicontinuity

theorem continuous_test_compact {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α]
    {m : Ici (0:ℝ) → ProbabilityMeasure α} {ν : ProbabilityMeasure α} (hw : Tendsto m atTop (𝓝 ν))
    {K : Set α} (hK : IsCompact K) (hv : K ∈ ae (ν : Measure α))
    (hm : ∀ᶠ t in atTop, K ∈ ae (m t : Measure α)) {f : α → ℝ} (hf : Continuous f) :
    Tendsto (fun t => ∫ x, f x ∂(m t : Measure α)) atTop (𝓝 (∫ x, f x ∂(ν : Measure α))) := by
  obtain ⟨C,hC,hb⟩ := (hK.image hf).isBounded.exists_pos_norm_le
  let g := fun x => max (-C) (min C (f x))
  have hg : Continuous g := continuous_const.max (continuous_const.min hf)
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup g hg C (fun x => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩)
  have he (μ : Measure α) (h : K ∈ ae μ) : (∫ x, φ x ∂μ) = ∫ x, f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with x hx
    have hu := hb _ (mem_image_of_mem f hx)
    rw [Real.norm_eq_abs,abs_le] at hu
    change max (-C) (min C (f x)) = f x
    rw [min_eq_right hu.2,max_eq_right hu.1]
  have hwφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ
  rw [he _ hv] at hwφ
  exact hwφ.congr' (hm.mono fun t ht => he _ ht)

theorem cast_liminf (a : Ici (0:ℝ) → ℝ≥0∞) :
    ((liminf a atTop : ℝ≥0∞) : EReal) = liminf (fun t => (a t : EReal)) atTop :=
  Monotone.map_liminf_of_continuousAt (f := ((↑) : ℝ≥0∞ → EReal))
    (fun _ _ h => EReal.coe_ennreal_le_coe_ennreal_iff.mpr h) a continuous_coe_ennreal_ereal.continuousAt

theorem pos_lsc (K : Set ℂ) (hK : IsCompact K)
    {p : Ici (0:ℝ) → ProbabilityMeasure (ℂ × ℂ)} {v : ProbabilityMeasure (ℂ × ℂ)}
    (hw : Tendsto p atTop (𝓝 v)) (hv : K ×ˢ K ∈ ae (v : Measure (ℂ × ℂ)))
    (hp : ∀ᶠ t in atTop, K ×ˢ K ∈ ae (p t : Measure (ℂ × ℂ))) :
    (∫⁻ x : ℂ × ℂ, (planeLogKernel x.1 x.2).toENNReal ∂(v : Measure _)) ≤
      liminf (fun t => ∫⁻ x : ℂ × ℂ, (planeLogKernel x.1 x.2).toENNReal ∂(p t : Measure _)) atTop := by
  obtain ⟨B,hB,hbounds,hmono,hsup⟩ := boundedLogKernel_approximation K hK
  let g := fun n x => ENNReal.ofReal (boundedLogKernel B n x)
  have hg (n : ℕ) : Continuous (g n) := ENNReal.continuous_ofReal.comp (hbounds n).1
  have hmono' : Monotone g := fun i j hij x => ENNReal.ofReal_le_ofReal (hmono x hij)
  have he (x : ℂ × ℂ) (hx : x ∈ K ×ˢ K) : (⨆ n, g n x) = (planeLogKernel x.1 x.2).toENNReal := by
    have ht := tendsto_atTop_iSup (show Monotone (fun n => ((boundedLogKernel B n x : ℝ) : EReal))
      from fun i j hij => EReal.coe_le_coe_iff.mpr (hmono x hij))
    rw [hsup x.1 hx.1 x.2 hx.2] at ht
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => hmono' hij x)
      ((EReal.continuous_toENNReal.tendsto _).comp ht)
  rw [lintegral_congr_ae (show ∀ᵐ x ∂(v : Measure _), (planeLogKernel x.1 x.2).toENNReal = ⨆ n, g n x from Filter.mem_of_superset hv fun x hx => (he x hx).symm),lintegral_iSup (fun n => (hg n).measurable) hmono']
  apply iSup_le
  intro n
  let f := fun x => max 0 (boundedLogKernel B n x)
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup f (continuous_const.max (hbounds n).1) (n:ℝ) (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
    exact max_le (Nat.cast_nonneg _) ((hbounds n).2 x).2)
  have hgφ (μ : ProbabilityMeasure (ℂ × ℂ)) :
      ENNReal.ofReal (∫ x, φ x ∂(μ : Measure _)) = ∫⁻ x, g n x ∂(μ : Measure _) := by
    rw [ofReal_integral_eq_lintegral_ofReal (φ.integrable _) (.of_forall fun x => le_max_left _ _)]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (max 0 _) = _
    simp [g,ENNReal.ofReal_max]
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw φ)
  have ht' : Tendsto (fun t => ∫⁻ x, g n x ∂(p t : Measure _)) atTop (𝓝 (∫⁻ x, g n x ∂(v : Measure _))) := by
    rw [← hgφ]
    exact ht.congr' (.of_forall fun t => hgφ (p t))
  rw [← ht'.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hp] with t ht
  apply lintegral_mono_ae
  filter_upwards [ht] with x hx
  rw [← he x hx]
  exact le_iSup (fun j : ℕ => g j x) n

theorem compactEnergy_limits (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ) (ν : ProbabilityMeasure ℂ)
    (hw : Tendsto m atTop (𝓝 ν)) (K : Set ℂ) (hK : IsCompact K)
    (hν : (ν : Measure ℂ).support ⊆ K) (hm : ∀ᶠ t in atTop, (m t : Measure ℂ).support ⊆ K) :
    Tendsto (fun t => (m t).prod (m t)) atTop (𝓝 (ν.prod ν)) ∧
    compactLogEnergy (ν : Measure ℂ) ≤ Filter.liminf (fun t => compactLogEnergy (m t : Measure ℂ)) atTop ∧
    Tendsto (fun t => ∫ z, ‖z‖ ^ 2 ∂(m t : Measure ℂ)) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂(ν : Measure ℂ))) ∧
    quadraticWeightedEnergy 0 (ν : Measure ℂ) ≤
      Filter.liminf (fun t => quadraticWeightedEnergy 0 (m t : Measure ℂ)) atTop := by
  let p := fun t => (m t).prod (m t)
  let v := ν.prod ν
  have hw' : Tendsto p atTop (𝓝 v) := (ProbabilityMeasure.continuous_prod.tendsto _).comp (hw.prodMk_nhds hw)
  have hνm : K ∈ ae (ν : Measure ℂ) := Filter.mem_of_superset Measure.support_mem_ae hν
  have hmm : ∀ᶠ t in atTop, K ∈ ae (m t : Measure ℂ) :=
    hm.mono fun t ht => Filter.mem_of_superset Measure.support_mem_ae ht
  have hv : K ×ˢ K ∈ ae (v : Measure (ℂ × ℂ)) := SignedEnergy.prod_mem hνm
  have hp : ∀ᶠ t in atTop, K ×ˢ K ∈ ae (p t : Measure (ℂ × ℂ)) := hmm.mono fun _ ht => SignedEnergy.prod_mem ht
  have hmoment := continuous_test_compact hw hK hνm hmm (f := fun z : ℂ => ‖z‖^2) (by fun_prop)
  have hneg := continuous_test_compact hw' (hK.prod hK) hv hp SignedEnergy.neg_cont
  have hcν := hK.of_isClosed_subset Measure.isClosed_support hν
  have hcm := hm.mono fun t ht => hK.of_isClosed_subset Measure.isClosed_support ht
  let pos := fun μ : ProbabilityMeasure ℂ => (∫⁻ x : ℂ × ℂ, (planeLogKernel x.1 x.2).toENNReal ∂((μ : Measure ℂ).prod μ))
  let neg := fun μ : ProbabilityMeasure ℂ => (∫⁻ x : ℂ × ℂ, (-(planeLogKernel x.1 x.2)).toENNReal ∂((μ : Measure ℂ).prod μ))
  have hn : Tendsto (fun t => -(neg (m t) : EReal)) atTop (𝓝 (-(neg ν : EReal))) := by
    have h := (continuous_coe_ennreal_ereal.tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp hneg)
    apply Tendsto.neg
    rw [show neg ν = _ from SignedEnergy.neg_lintegral _ hcν]
    exact h.congr' (hcm.mono fun t ht => congrArg ((↑) : ℝ≥0∞ → EReal) (SignedEnergy.neg_lintegral _ ht).symm)
  have hpos : pos ν ≤ liminf (fun t => pos (m t)) atTop := pos_lsc K hK hw' hv hp
  have hl : compactLogEnergy (ν : Measure ℂ) ≤ liminf (fun t => compactLogEnergy (m t : Measure ℂ)) atTop := by
    change (pos ν : EReal) + -(neg ν : EReal) ≤ _
    have h := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos
    rw [cast_liminf] at h
    exact (add_le_add h hn.liminf_eq.ge).trans EReal.le_liminf_add
  refine ⟨hw',hl,hmoment,?_⟩
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
  rw [cast_liminf,(compactLogEnergy_split ν hcν).2]
  have hlast := (add_le_add hl (EReal.tendsto_coe.mpr hmoment).liminf_eq.ge).trans EReal.le_liminf_add
  apply hlast.trans_eq
  apply liminf_congr
  filter_upwards [hcm] with t ht
  exact (compactLogEnergy_split (m t) ht).2.symm

end ConstrainedGinibre.Stage4.Proofs.LowerSemicontinuity
end
