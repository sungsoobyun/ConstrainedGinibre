module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.HeightCosEq
public import ConstrainedGinibre.Stage2.Frozen.ContinuousJunctionTerm
public import Mathlib.Tactic

/-! Proofs for the BoundaryLimit results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.BoundaryLimit

private abbrev Params := ℝ × OpenAngle × ℝ

private def xcoord (a : ℝ) (u : Params) (v : ℝ) :=
  a + u.2.2 * ((1-u.1)*(Real.cos v - Real.cos u.2.1) + u.1 * max (Real.cos v - Real.cos u.2.1) 0)

private def ycoord (u : Params) (v : ℝ) := u.2.2 * ((1 + u.1 - u.1 * u.2.1 / Real.pi) *
  Real.sin v - u.1 / Real.pi * junctionTerm u.2.1 v)

private theorem uniform_coords (a : ℝ) (u : Params) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u' in 𝓝 u, ∀ v ∈ Icc 0 Real.pi,
      |xcoord a u' v - xcoord a u v| < ε ∧ |ycoord u' v - ycoord u v| < ε := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y _
  have hc : Continuous (fun z : Params × ℝ => xcoord a z.1 z.2) := by unfold xcoord; fun_prop
  have hj : Continuous (fun z : Params × ℝ => junctionTerm z.1.2.1 z.2) :=
    continuous_junctionTerm.comp (by fun_prop : Continuous (fun z : Params × ℝ => (z.1.2.1,z.2)))
  have hd : Continuous (fun z : Params × ℝ => ycoord z.1 z.2) := by unfold ycoord; fun_prop
  have hx := (hc.sub (hc.comp ((continuous_const (y := u)).prodMk continuous_snd))).abs
  have hy := (hd.sub (hd.comp ((continuous_const (y := u)).prodMk continuous_snd))).abs
  exact (hx.continuousAt.eventually (gt_mem_nhds (by simpa using hε))).and
    (hy.continuousAt.eventually (gt_mem_nhds (by simpa using hε)))

private theorem strength_limit : Tendsto (fun t : Ici (0:ℝ) => (regStrength t : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun t : Ici (0:ℝ) => (t:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨⟨max b 0, le_max_right _ _⟩, fun _ h => (le_max_left _ _).trans h⟩
  have hd : Tendsto (fun t : Ici (0:ℝ) => (t:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) ht
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := (2:ℝ))).div_atTop hd)
  rw [sub_zero] at H
  apply H.congr
  intro t
  change 1 - 2/((t:ℝ)+2) = (t:ℝ)/(t+2)
  have ht₀ : 0 ≤ (t:ℝ) := t.property
  field_simp [show (t:ℝ)+2 ≠ 0 by linarith]
  ring

theorem regularisedBoundary_tendsto (q : QParam) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : qWall q ∈ mixedWalls (regStrength t),
        let p : MixedWall := ⟨t, ⟨qWall q, h⟩⟩
        ∀ v ∈ Icc 0 Real.pi,
          |boundaryX p v - (qWall q + qRadius q * max (Real.cos v - q) 0)| < ε ∧
          |boundaryY p v - height q (cosHeightArg v)| < ε := by
  classical
  let α : OpenAngle := ⟨(qAngle q:ℝ), (qAngle_spec q).1⟩
  have hm : qWall q ∈ mixedWalls hardStrength := by
    have h := qWall_strictMono_bijOn.2.mapsTo (mem_univ q)
    norm_num [mixedWalls, hardStrength] at ⊢
    exact h
  let a : mixedWalls hardStrength := ⟨qWall q,hm⟩
  have hθ : α = angleAtWall hardStrength a := (angleAtWall_spec _ _ _).mp (qParam_eq_angular q).2.symm
  let P (t : Ici (0:ℝ)) : OpenAngle × ℝ :=
    if h : qWall q ∈ mixedWalls (regStrength t) then
      let p : MixedWall := ⟨t,⟨qWall q,h⟩⟩
      (p.angle,p.radius)
    else (α,qRadius q)
  have H (U : Set (ℝ × ℝ)) (hU : U ∈ 𝓝 ((α:ℝ),qRadius q)) :=
    regularised_parameters_tendsto a U (by
      rw [← hθ]
      exact (qParam_eq_angular q).1 ▸ hU)
  have H' : Tendsto (fun t => ((P t).1.val,(P t).2)) atTop (𝓝 ((α:ℝ),qRadius q)) := by
    apply tendsto_def.mpr
    intro U hU
    filter_upwards [H U hU] with t ht
    obtain ⟨h,hv⟩ := ht
    change ((P t).1.val,(P t).2) ∈ U
    have ht : qWall q ∈ mixedWalls (regStrength t) := h
    simp only [P, dite_eq_left ht]
    exact hv
  have htθ : Tendsto (fun t => (P t).1.val) atTop (𝓝 (α:ℝ)) := (continuous_fst.tendsto ((α:ℝ),qRadius q)).comp H'
  have htR : Tendsto (fun t => (P t).2) atTop (𝓝 (qRadius q)) := (continuous_snd.tendsto ((α:ℝ),qRadius q)).comp H'
  have hP : Tendsto P atTop (𝓝 (α,qRadius q)) := (tendsto_subtype_rng.mpr htθ).prodMk_nhds htR
  intro ε hε
  filter_upwards [(strength_limit.prodMk_nhds hP).eventually (uniform_coords (qWall q) (1,α,qRadius q) hε),
    H univ univ_mem] with t hC hM
  obtain ⟨hm',_⟩ := hM
  refine ⟨hm', ?_⟩
  dsimp only
  intro v hv
  have hh := hC v hv
  change qWall q ∈ mixedWalls (regStrength t) at hm'
  let p : MixedWall := ⟨t,⟨qWall q,hm'⟩⟩
  have hPt : P t = (p.angle,p.radius) := by simp [P,hm',p]
  change |xcoord (qWall q) ((regStrength t:ℝ),P t) v - _| < ε ∧
    |ycoord ((regStrength t:ℝ),P t) v - _| < ε at hh
  rw [hPt] at hh
  have hy := height_cos_eq q (⟨v,hv⟩ : Angle)
  have hcos : Real.cos α = q := (qAngle_spec q).2
  constructor
  · simpa [xcoord, hcos, boundaryX, MixedWall.strength] using hh.1
  · have hY : ycoord (1,α,qRadius q) v = height q (cosHeightArg v) := by
      rw [hy]
      dsimp [ycoord, α, qAngle]
      field_simp
      ring
    rw [← hY]
    exact hh.2

theorem filledRegion_eventually_isCompact_subset (q : QParam) :
    ∃ K : Set ℂ, IsCompact K ∧ ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : qWall q ∈ mixedWalls (regStrength t), filledRegion ⟨t, ⟨qWall q, h⟩⟩ ⊆ K := by
  let X (v : ℝ) := qWall q + qRadius q * max (Real.cos v - q) 0
  let Y (v : ℝ) := height q (cosHeightArg v)
  have hc : Continuous X := by unfold X; fun_prop
  have hd : Continuous Y := (continuous_height q).comp (by unfold cosHeightArg; fun_prop)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨Metric.closedBall 0 (C+D+2), isCompact_closedBall _ _, ?_⟩
  filter_upwards [regularisedBoundary_tendsto q 1 zero_lt_one] with t ht
  obtain ⟨h,ht⟩ := ht
  refine ⟨h, ?_⟩
  rintro z ⟨v,hv,hx,hy⟩
  obtain ⟨h₁,h₂⟩ := ht v hv
  change |boundaryX _ v - X v| < 1 at h₁
  change |boundaryY _ v - Y v| < 1 at h₂
  have h₃ := hC v hv
  have h₄ := hD v hv
  rw [Real.norm_eq_abs] at h₃ h₄
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [hx]
  have h₅ := abs_sub_abs_le_abs_sub (boundaryX ⟨t,⟨_,h⟩⟩ v) (X v)
  linarith only [h₃,h₄,h₁,h₅,hy,(le_abs_self (Y v)),(lt_of_le_of_lt (le_abs_self _) h₂)]

end ConstrainedGinibre.Stage2.Proofs.BoundaryLimit
end
