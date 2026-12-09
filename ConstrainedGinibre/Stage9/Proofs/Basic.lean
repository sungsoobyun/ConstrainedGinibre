module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import ConstrainedGinibre.Stage3.Proofs.Axis
public import ConstrainedGinibre.Stage8.Proofs.Disk

/-! Stage 9. Basic. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Basic

theorem regularisedQ_completed_square (t : Ici (0 : ℝ)) (a : ℝ) (z : ℂ) :
    regularisedQ t a z = if z.re < a then
      (1+(t:ℝ))*(z.re-a*(t:ℝ)/(1+(t:ℝ)))^2 + z.im^2 + a^2*(t:ℝ)/(1+(t:ℝ))
      else z.re^2+z.im^2 := by
  rw [regularisedQ_formula]
  have ht : 0 ≤ (t:ℝ) := t.property
  have h : (1 + (t:ℝ)) ≠ 0 := by linarith
  split_ifs
  · field_simp [h]
    ring
  · ring

theorem regularisedDisc_threshold (a : ℝ) :
    Metric.closedBall (0:ℂ) 1 ⊆ hardHalfPlane a ↔ a ≤ -1 := by
  constructor
  · intro h
    exact h (a := (-1:ℂ)) (by simp)
  · intro h z hz
    have hn : ‖z‖ ≤ 1 := by simpa using hz
    change a ≤ z.re
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm z)]

theorem regularisedMixed_both_sides (p : MixedWall) (ht : 0 < (p.time : ℝ)) :
    0 < regularisedMeasure p {z : ℂ | z.re < (p.wall : ℝ)} ∧
      0 < regularisedMeasure p {z : ℂ | (p.wall : ℝ) < z.re} := by
  have hend := (boundary_endpoints_contact p).2.2.2.2.1
  have hanti := (boundary_shape p).1
  have hl : Stage2.Proofs.Region.left p < (p.wall:ℝ) := by
    rw [← hend]
    exact hanti (Ioo_subset_Icc_self p.angle.property) (right_mem_Icc.mpr Real.pi_pos.le) p.angle.property.2
  have hr : (p.wall:ℝ) < Stage2.Proofs.Region.right p := by
    rw [← hend]
    exact hanti (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self p.angle.property) p.angle.property.1
  have hmass {U : Set ℂ} (ho : IsOpen U) {x : ℝ}
      (hx : x ∈ Icc (Stage2.Proofs.Region.left p) (Stage2.Proofs.Region.right p)) (hm : (x:ℂ) ∈ U) :
      0 < regularisedMeasure p U := by
    have hs := Stage3.Proofs.Axis.middle_mem p hx
    rw [← (regularisedMeasure_density_support p).2.2.1] at hs
    exact (Measure.mem_support_iff_forall _).mp hs _ (ho.mem_nhds hm)
  exact ⟨hmass (isOpen_lt Complex.continuous_re continuous_const)
      (left_mem_Icc.mpr (Stage2.Proofs.Region.width p).le) hl,
    hmass (isOpen_lt continuous_const Complex.continuous_re)
      (right_mem_Icc.mpr (Stage2.Proofs.Region.width p).le) hr⟩

theorem regularisedZero_all_walls (frostman : QuadraticFrostmanPrinciple) (a : ℝ) :
    let t : Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
    ∀ μ : Measure ℂ, IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = circularLaw := by
  dsimp only
  rw [(regularisedEllipse_zero a).1]
  exact Stage8.Proofs.Disk.disk_minimum frostman 0 continuous_const (by simp)

theorem sine_tail_identity (v : ℝ) (hv : v ∈ Ioo 0 Real.pi) :
    Real.pi-v+Real.sin v*Real.cos v = 2*∫ s in v..Real.pi, Real.sin s^2 ∧
      0 < Real.pi-v+Real.sin v*Real.cos v := by
  have he : Real.pi-v+Real.sin v*Real.cos v = 2*∫ s in v..Real.pi, Real.sin s^2 := by
    rw [integral_sin_sq, Real.sin_pi]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  have hp := intervalIntegral.integral_pos (f := fun s : ℝ => Real.sin s^2) hv.2
    (Real.continuous_sin.pow 2).continuousOn (fun x _ => sq_nonneg _)
    ⟨v,left_mem_Icc.mpr hv.2.le,sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2)⟩
  linarith

end ConstrainedGinibre.Stage9.Proofs.Basic
end
