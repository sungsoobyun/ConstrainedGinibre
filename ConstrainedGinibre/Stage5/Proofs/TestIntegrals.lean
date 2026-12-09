module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.Geometry
public import ConstrainedGinibre.Stage4.Proofs.WeakLimit
public import ConstrainedGinibre.Stage4.Proofs.SignedEnergy

/-! Stage 5. TestIntegrals. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.TestIntegrals

open Stage4.Proofs Stage4.Proofs.WeakLimit

theorem test_tendsto (q : QParam) (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun p => ∫ z, φ z ∂regularisedMeasure p) (fixedWallFilter q)
      (𝓝 (∫ z, φ z ∂explicitHardMeasure q)) := by
  let s := Ioo (-1:ℝ) 1
  let g := fun v : ℝ × ℝ => verticalIntegral φ v.1 v.2
  have hg : Continuous g := Fubini.vertical_cont φ
  obtain ⟨H,hH⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image (Levels.height_cont q).continuousOn
  let C := ‖φ‖ * max (2*(H+1)) 0
  have hi : Tendsto (fun t => ∫ u in s, g (coordinates q t u)) atTop
      (𝓝 (∫ u in s, verticalIntegral φ (hardSliceX q u) (hardHeight q u))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact .of_forall fun t => (hg.comp (coordinates_cont q t)).aestronglyMeasurable
    · filter_upwards [coordinates_close q zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := s) measurableSet_Ioo] with u hu
      have hu' := Ioo_subset_Icc_self hu
      have he := (max_lt_iff.mp (show max _ _ < (1:ℝ) from ht u hu')).2
      rw [Real.dist_eq] at he
      have huH := hH (mem_image_of_mem (hardHeight q) hu')
      change ‖verticalIntegral φ (coordinates q t u).1 (coordinates q t u).2‖ ≤ ‖φ‖ * max (2*(H+1)) 0
      change |(coordinates q t u).2 - hardHeight q u| < 1 at he
      have hab : 2 * (coordinates q t u).2 ≤ 2*(H+1) := by linarith [(abs_lt.mp he).2]
      exact (bound_vertical φ _ _).trans (mul_le_mul_of_nonneg_left (max_le_max hab le_rfl) (norm_nonneg _))
    · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := s) measurableSet_Ioo] with u hu
      change Tendsto (g ∘ (fun t => coordinates q t u)) atTop (𝓝 (g (hardSliceX q u,hardHeight q u)))
      apply (hg.tendsto _).comp
      exact Metric.tendsto_nhds.mpr fun ε hε => (coordinates_close q hε).mono fun _ h => h u (Ioo_subset_Icc_self hu)
  rw [← sliceLimit_decomposition,(hardSlice_integral q φ).2]
  apply ((((radius_limit q).div_const Real.pi).mul hi).comp (Path.time_tendsto q)).congr'
  filter_upwards [Path.wall_eventually q] with p hp
  obtain ⟨hm,he⟩ := Geometry.atWall_eq q p hp
  exact (u_formula q hm φ).symm.trans (by rw [he])

theorem common_compact (q : QParam) :
    ∃ K : Set ℂ, IsCompact K ∧ K ∈ ae (explicitHardMeasure q) ∧
      ∀ᶠ p in fixedWallFilter q, K ∈ ae (regularisedMeasure p) := by
  obtain ⟨S,hS,hp⟩ := filledRegion_eventually_isCompact_subset q
  let T := (sliceLimit q).support
  refine ⟨T ∪ S,(hardSlice_regular q).2.2.2.2.2.1.union hS,?_,?_⟩
  · rw [← sliceLimit_decomposition]
    exact Filter.mem_of_superset Measure.support_mem_ae subset_union_left
  · filter_upwards [(Path.time_tendsto q).eventually hp,Path.wall_eventually q] with p h hw
    obtain ⟨h₁,hs⟩ := h
    obtain ⟨h₂,he⟩ := Geometry.atWall_eq q p hw
    apply Filter.mem_of_superset Measure.support_mem_ae
    rw [(regularisedMeasure_density_support p).2.2.1,← he]
    exact hs.trans subset_union_right

theorem moving_integral {ι : Type*} {L : Filter ι} {m : ι → Measure ℂ} [∀ i, IsFiniteMeasure (m i)]
    {ν : Measure ℂ} [IsFiniteMeasure ν] {K : Set ℂ} (hK : IsCompact K) (hν : K ∈ ae ν)
    (hm : ∀ᶠ i in L, K ∈ ae (m i))
    (hw : ∀ φ : BoundedContinuousFunction ℂ ℝ,
      Tendsto (fun i => ∫ w, φ w ∂m i) L (𝓝 (∫ w, φ w ∂ν)))
    {x : ι → ℂ} {z : ℂ} (hx : Tendsto x L (𝓝 z)) {k : ℂ × ℂ → ℝ} (hk : Continuous k) :
    Tendsto (fun i => ∫ w, k (x i,w) ∂m i) L (𝓝 (∫ w, k (z,w) ∂ν)) := by
  have hf (v : ℂ) : Continuous (fun w => k (v,w)) := hk.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM,hb⟩ := (hK.image (hf z)).isBounded.exists_pos_norm_le
  let g := fun w => max (-M) (min M (k (z,w)))
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup g (continuous_const.max (continuous_const.min (hf z))) M (fun w => by
    rw [Real.norm_eq_abs,abs_le]; exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩)
  have he (μ : Measure ℂ) (h : K ∈ ae μ) : (∫ w, φ w ∂μ) = ∫ w, k (z,w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with w hw
    have hbw := hb _ (mem_image_of_mem _ hw)
    rw [Real.norm_eq_abs,abs_le] at hbw
    change max (-M) (min M _) = _
    rw [min_eq_right hbw.2,max_eq_right hbw.1]
  have fixed := hw φ
  rw [he ν hν] at fixed
  have fixed' := fixed.congr' (hm.mono fun i hi => he _ hi)
  have mass : Tendsto (fun i => (m i).real univ) L (𝓝 (ν.real univ)) := by simpa using hw 1
  have difference : Tendsto (fun i => (∫ w, k (x i,w) ∂m i) - ∫ w, k (z,w) ∂m i) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_pos_mul_lt hε (ν.real univ+1)
    have hu : ∀ᶠ v in 𝓝 z, ∀ w ∈ K, |k (v,w)-k (z,w)| < δ := by
      apply hK.eventually_forall_of_forall_eventually
      intro w _
      have hcont : Continuous (fun y : ℂ × ℂ => |k y-k (z,y.2)|) :=
        (hk.sub (hk.comp (continuous_const.prodMk continuous_snd))).abs
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
    filter_upwards [hx.eventually hu,hm,mass.eventually (gt_mem_nhds (by linarith : ν.real univ < ν.real univ+1))] with i hi hmem hmass
    rw [Real.dist_eq,sub_zero,← integral_sub (SignedEnergy.integrable_compact (hf _) hK hmem)
      (SignedEnergy.integrable_compact (hf _) hK hmem)]
    have hle := norm_integral_le_of_norm_le_const (μ := m i) (C := δ) (f := fun w => k (x i,w)-k (z,w))
      (Filter.mem_of_superset hmem fun w hw => (hi w hw).le)
    exact hle.trans_lt (by nlinarith)
  simpa only [zero_add,sub_add_cancel] using difference.add fixed'

end ConstrainedGinibre.Stage5.Proofs.TestIntegrals
end
