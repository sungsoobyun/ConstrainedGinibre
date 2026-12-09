module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Proofs.TestIntegrals
public import ConstrainedGinibre.Stage5.Proofs.Clipped
public import ConstrainedGinibre.Stage4.Proofs.BallMass

/-! Stage 5. Potential. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Potential

theorem hard_ball (q : QParam) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    explicitHardMeasure q (Metric.ball z r) ≤ ENNReal.ofReal ((4*qRadius q/Real.pi)*r) := by
  rw [← sliceLimit_decomposition,div_mul_eq_mul_div]
  exact Stage4.Proofs.BallMass.limit_ball q z r hr

theorem value_tendsto {ι : Type*} {L : Filter ι} {m : ι → Measure ℂ} [∀ i, IsFiniteMeasure (m i)]
    {ν : Measure ℂ} [IsFiniteMeasure ν] {K : Set ℂ} (hK : IsCompact K) (hν : K ∈ ae ν)
    (hm : ∀ᶠ i in L, K ∈ ae (m i))
    (hw : ∀ φ : BoundedContinuousFunction ℂ ℝ, Tendsto (fun i => ∫ w, φ w ∂m i) L (𝓝 (∫ w, φ w ∂ν)))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z r, 0 < r → ν (Metric.ball z r) ≤ ENNReal.ofReal (C*r))
    (hb' : ∀ᶠ i in L, ∀ z r, 0 < r → m i (Metric.ball z r) ≤ ENNReal.ofReal (C*r))
    {x : ι → ℂ} {z : ℂ} (hx : Tendsto x L (𝓝 z)) :
    Tendsto (fun i => Clipped.value (m i) (x i)) L (𝓝 (Clipped.value ν z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hs,hs'⟩ := exists_pos_mul_lt (by linarith : 0 < ε/3) C
  let r := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  have hrr : r ≤ 1 := min_le_right _ _
  have hδ := (mul_le_mul_of_nonneg_left (min_le_left s 1) hC).trans_lt hs'
  have compact (μ : Measure ℂ) (h : K ∈ ae μ) : IsCompact μ.support :=
    hK.of_isClosed_subset Measure.isClosed_support (Measure.support_subset_of_isClosed hK.isClosed h)
  have hlim := TestIntegrals.moving_integral hK hν hm hw hx (Clipped.clip_cont hr)
  have hν' := (Clipped.clip_bound ν (compact ν hν) C hC hb z hr hrr).2.2
  filter_upwards [hm,hb',Metric.tendsto_nhds.mp hlim (ε/3) (by linarith)] with i hmi hbi hi
  have hmi' := (Clipped.clip_bound (m i) (compact _ hmi) C hC hbi (x i) hr hrr).2.2
  rw [Real.dist_eq] at hi ⊢
  apply abs_lt.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hmi'
  obtain ⟨h₃,h₄⟩ := abs_le.mp hν'
  obtain ⟨h₅,h₆⟩ := abs_lt.mp hi
  constructor <;> linarith

theorem hardLogPotential_spec (q : QParam) :
    Continuous (hardLogPotential q) ∧ ∀ z : ℂ,
      logPositiveMass (explicitHardMeasure q) z < ⊤ ∧ logNegativeMass (explicitHardMeasure q) z < ⊤ ∧
      HasLogPotentialValue (explicitHardMeasure q) z ((hardLogPotential q z : ℝ) : EReal) := by
  let μ := explicitHardMeasure q
  haveI : IsFiniteMeasure (explicitHardMeasure q) := sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.1
  have hK : IsCompact (explicitHardMeasure q).support := sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.2.1
  have hR := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
  let C := 4*qRadius q/Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb := hard_ball q
  refine ⟨continuous_iff_continuousAt.mpr (fun z => ?_),fun z => ?_⟩
  · exact value_tendsto (m := fun _ : ℂ => μ) hK Measure.support_mem_ae (.of_forall fun _ => Measure.support_mem_ae)
      (fun _ => tendsto_const_nhds) hC hb (.of_forall fun _ => hb) (tendsto_id (x := 𝓝 z))
  · have h := Clipped.clip_bound μ hK C hC hb z zero_lt_one le_rfl
    refine ⟨h.1,h.2.1,Or.inl h.1.ne,?_⟩
    rw [hardLogPotential,EReal.coe_sub,EReal.coe_ennreal_toReal h.1.ne,EReal.coe_ennreal_toReal h.2.1.ne]

theorem regularisedLogPotential_tendsto_moving (q : QParam) (x : MixedWall → ℂ) (z : ℂ)
    (hx : Tendsto x (fixedWallFilter q) (𝓝 z)) :
    Tendsto (fun p => regularisedLogPotential p (x p)) (fixedWallFilter q) (𝓝 (hardLogPotential q z)) := by
  let μ := explicitHardMeasure q
  haveI : IsFiniteMeasure (explicitHardMeasure q) := sliceLimit_decomposition q ▸ (hardSlice_regular q).2.2.2.2.1
  letI (p : MixedWall) : IsFiniteMeasure (regularisedMeasure p) := (regularisedMeasure_density_support p).2.1
  obtain ⟨K,hK,hν,hm⟩ := TestIntegrals.common_compact q
  let C := 4*(qRadius q+1)/Real.pi
  have hR := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply value_tendsto hK hν hm (TestIntegrals.test_tendsto q) hC _ _ hx
  · intro z r hr
    exact (hard_ball q z r hr).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) hr.le))
  · filter_upwards [(Geometry.radius_tendsto q).eventually (gt_mem_nhds (lt_add_one (qRadius q)))] with p hp
    intro z r hr
    refine ((hardSlice_ball_bounds q p z r hr).1).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    exact mul_le_mul_of_nonneg_right (by linarith) hr.le

end ConstrainedGinibre.Stage5.Proofs.Potential
end
