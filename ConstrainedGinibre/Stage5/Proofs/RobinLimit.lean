module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage5.Frozen.FixedWallFilterNeBot
public import ConstrainedGinibre.Stage5.Frozen.RegularisedPenaltyBound
public import ConstrainedGinibre.Stage5.Frozen.RegularisedLogPotentialTendstoMoving
public import ConstrainedGinibre.Stage5.Frozen.HardSupportApproximation
public import ConstrainedGinibre.Stage5.Proofs.Geometry

open ConstrainedGinibre.Conditional

/-! Stage 5. RobinLimit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.RobinLimit

theorem timeReal (q : QParam) : Tendsto (fun p : MixedWall => (p.time : ℝ)) (fixedWallFilter q) atTop := by
  have ht : Tendsto (fun t : Ici (0:ℝ) => (t:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨⟨max b 0, le_max_right b 0⟩, fun _ h => (le_max_left _ _).trans h⟩
  exact ht.comp (Path.time_tendsto q)

theorem field_on_support (q : QParam) (x : MixedWall → ℂ) (z : ℂ)
    (hx : Tendsto x (fixedWallFilter q) (𝓝 z))
    (hs : ∀ᶠ p in fixedWallFilter q, x p ∈ (regularisedMeasure p).support) :
    Tendsto (fun p => regularisedQ p.time p.wall (x p)) (fixedWallFilter q) (𝓝 (‖z‖^2)) := by
  have hd : Tendsto (fun p : MixedWall => (p.time:ℝ)+2) (fixedWallFilter q) atTop :=
    tendsto_atTop_mono (fun p => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) (timeReal q)
  have up := ((tendsto_const_nhds (x := (16:ℝ))).mul ((Geometry.radius_tendsto q).pow 2)).div_atTop hd
  have hpen : Tendsto (fun p => regularisedQ p.time p.wall (x p)-‖x p‖^2) (fixedWallFilter q) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    · exact hs.mono fun p hp => (regularised_penalty_bound p (x p) hp).1
    · filter_upwards [hs] with p hp
      apply (regularised_penalty_bound p (x p) hp).2.trans
      have ht : 0 ≤ (p.time:ℝ) := p.time.property
      have hd' : 0 < (p.time:ℝ)+2 := by linarith
      change 16 * (p.time:ℝ) * p.radius ^ 2 / ((p.time:ℝ)+2)^2 ≤ 16*p.radius^2 / ((p.time:ℝ)+2)
      field_simp [hd'.ne']; nlinarith [sq_nonneg p.radius]
  simpa only [zero_add,sub_add_cancel] using hpen.add (hx.norm.pow 2)

theorem hardEulerLagrange_robin_limit (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (q : QParam) :
    ∃ ℓ : ℝ, IsHardRobin q ℓ ∧ Tendsto regularisedRobin (fixedWallFilter q) (𝓝 ℓ) ∧
      ∀ c : ℝ, IsHardRobin q c → c = ℓ := by
  let L := fixedWallFilter q
  haveI : L.NeBot := fixedWallFilter_neBot q
  haveI hprob : IsProbabilityMeasure (explicitHardMeasure q) :=
    sliceLimit_decomposition q ▸ sliceLimit_mass ap kernel weyl removal q
  have hne : (explicitHardMeasure q).support.Nonempty := by
    rw [nonempty_iff_ne_empty,ne_eq,Measure.support_eq_empty_iff]
    exact IsProbabilityMeasure.ne_zero _
  obtain ⟨z₀,h₀⟩ := hne
  let ℓ := hardEffectivePotential q z₀
  have at_support (z : ℂ) (hz : z ∈ (explicitHardMeasure q).support) :
      Tendsto regularisedRobin L (𝓝 (hardEffectivePotential q z)) := by
    obtain ⟨x,hx,hs⟩ := hard_support_approximation q z hz
    have hv := regularisedLogPotential_tendsto_moving q x z hx
    have hf := ((tendsto_const_nhds (x := (2:ℝ))).mul hv).add (field_on_support q x z hx hs)
    apply hf.congr'
    filter_upwards [hs] with p hp
    exact (regularisedEulerLagrange ap kernel weyl removal newton p).1 (x p) hp
  have ht := at_support z₀ h₀
  refine ⟨ℓ,⟨fun z hz => tendsto_nhds_unique (at_support z hz) ht,?_⟩,ht,?_⟩
  · intro z hz
    have hv := regularisedLogPotential_tendsto_moving q (fun _ => z) z tendsto_const_nhds
    have fixed : Tendsto (fun p => regularisedEffectivePotential p z) L (𝓝 (hardEffectivePotential q z)) := by
      apply (((tendsto_const_nhds (x := (2:ℝ))).mul hv).add (tendsto_const_nhds (x := ‖z‖^2))).congr'
      filter_upwards [Path.wall_eventually q] with p hp
      have hle : (p.wall:ℝ) ≤ z.re := hp ▸ hz
      simp [regularisedEffectivePotential,regularisedQ,quadraticField,wallPenalty,max_eq_right (sub_nonpos.mpr hle)]
    exact le_of_tendsto_of_tendsto ht fixed (.of_forall fun p => (regularisedEulerLagrange ap kernel weyl removal newton p).2 z)
  · intro c hc
    exact (hc.1 z₀ h₀).symm

end ConstrainedGinibre.Stage5.Proofs.RobinLimit
end
