module

public import ConstrainedGinibre.Stage3.Definitions
public import Mathlib.Tactic

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Basic

theorem strength_identity (p : MixedWall) :
    (2 + (p.time : ℝ)) * (1 - p.strength) = 2 := by
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  change (2 + (p.time : ℝ)) * (1 - (p.time : ℝ) / (p.time + 2)) = 2
  field_simp [show (p.time : ℝ) + 2 ≠ 0 by linarith]
  ring

theorem radius_pos (p : MixedWall) : 0 < p.radius := angularRadius_pos _ _

theorem strength_lt_one (p : MixedWall) : p.strength < 1 := by
  change (p.time : ℝ) / (p.time + 2) < 1
  have ht : 0 ≤ (p.time : ℝ) := p.time.property
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem boundary_first (p : MixedWall) (v : ℝ) :
    wallG p (boundaryX p v) = 2 * (p.wall : ℝ) +
      2 * p.radius * (Real.cos v - Real.cos p.angle) := by
  let d := Real.cos v - Real.cos p.angle
  change 2 * ((p.wall : ℝ) + p.radius * ((1-p.strength)*d + p.strength*max d 0)) +
    (p.time : ℝ) * min (((p.wall : ℝ) + p.radius*((1-p.strength)*d+p.strength*max d 0))-p.wall) 0 = _
  rw [add_sub_cancel_left]
  by_cases h : 0 ≤ d
  · rw [max_eq_left h, show (1-p.strength)*d+p.strength*d = d by ring,
      min_eq_right (mul_nonneg (radius_pos p).le h)]
    dsimp [d]
    ring
  · rw [max_eq_right (le_of_not_ge h), mul_zero, add_zero,
      min_eq_left (mul_nonpos_of_nonneg_of_nonpos (radius_pos p).le
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (strength_lt_one p).le) (le_of_not_ge h)))]
    change _ = 2 * (p.wall : ℝ) + 2 * p.radius * d
    linear_combination p.radius * d * strength_identity p

theorem regularisedQ_formula (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) :
    regularisedQ t a z = z.re ^ 2 + z.im ^ 2 +
      (if z.re < a then (t : ℝ) * (a - z.re) ^ 2 else 0) := by
  have ht := t.property
  unfold regularisedQ quadraticField wallPenalty
  rw [Real.coe_toNNReal _ (mul_nonneg ht (sq_nonneg _)), Complex.sq_norm, Complex.normSq_apply]
  by_cases h : z.re < a
  · rw [if_pos h, max_eq_left (sub_nonneg.mpr h.le)]
    ring
  · rw [if_neg h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    ring

theorem mixedExteriorInverse_spec (ap : AnnularArgumentPrinciple) (p : MixedWall)
    (z : ↥((filledRegion p)ᶜ)) (w : openExterior) :
    exteriorMap p w = (z : ℂ) ↔ w = mixedExteriorInverse ap p z := by
  let H := (exteriorMap_preimages ap p (z : ℂ)).1 z.property
  have hs : exteriorMap p (mixedExteriorInverse ap p z) = (z : ℂ) :=
    Classical.choose_spec H.exists
  exact ⟨fun h => H.unique h hs, fun h => h ▸ hs⟩

theorem wallG_boundaryX (p : MixedWall) (v : ℝ) :
    wallG p (boundaryX p v) = 2 * (p.wall : ℝ) + 2 * p.radius * (Real.cos v - Real.cos p.angle) ∧
    wallG p (boundaryX p v) = p.constantTerm + 2 * p.radius * Real.cos v := by
  constructor
  · exact boundary_first p v
  rw [boundary_first]
  have h := (angleAtWall_spec (regStrength p.time) p.wall p.angle).mpr rfl
  change p.radius * ((1 + p.strength - p.strength * p.angle / Real.pi) * Real.cos p.angle +
    p.strength / Real.pi * Real.sin p.angle) = (p.wall : ℝ) at h
  rw [← h]
  unfold MixedWall.constantTerm
  ring

theorem quadraticField_growth (V : ℂ → ℝ≥0) :
    Tendsto (fun z => quadraticField V z - 2 * Real.log ‖z‖) (cocompact ℂ) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (max 3 (|b|+3))] with z hz
  have h := (le_max_right 3 (|b|+3)).trans hz
  have h' := (le_max_left 3 (|b|+3)).trans hz
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ by linarith)
  unfold quadraticField
  nlinarith [le_abs_self b, (V z).property, mul_nonneg (show 0 ≤ ‖z‖-3 by linarith)
    (show 0 ≤ ‖z‖ by positivity)]

end ConstrainedGinibre.Stage3.Proofs.Basic
end
