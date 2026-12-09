module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

/-! Proofs for the Boundary results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Boundary

private theorem junction_eq (α : OpenAngle) (v : ℝ) :
    let a := Real.sin ((v + α) / 2)
    let b := Real.sin ((v - α) / 2)
    junctionTerm α v = -2 * ((a * Real.log a) * b - a * (b * Real.log b)) := by
  dsimp only
  have hc := Real.cos_sub_cos v (α : ℝ)
  unfold junctionTerm
  split_ifs with h
  · rw [h, sub_self] at hc
    rcases mul_eq_zero.mp hc.symm with ha | hb
    · rcases mul_eq_zero.mp ha with htwo | ha
      · norm_num at htwo
      · simp [ha]
    · simp [hb]
  · have hn : -2 * Real.sin ((v + α) / 2) * Real.sin ((v - α) / 2) ≠ 0 :=
      hc ▸ sub_ne_zero.mpr h
    have ha : Real.sin ((v + α) / 2) ≠ 0 := by intro h0; simp [h0] at hn
    have hb : Real.sin ((v - α) / 2) ≠ 0 := by intro h0; simp [h0] at hn
    rw [Real.log_abs, Real.log_div ha hb, hc]
    ring

theorem continuous_junctionTerm :
    Continuous (fun x : OpenAngle × ℝ => junctionTerm x.1 x.2) := by
  let a := fun x : OpenAngle × ℝ => Real.sin ((x.2 + x.1) / 2)
  let b := fun x : OpenAngle × ℝ => Real.sin ((x.2 - x.1) / 2)
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  simp_rw [junction_eq]
  exact continuous_const.mul (((Real.continuous_mul_log.comp ha).mul hb).sub
    (ha.mul (Real.continuous_mul_log.comp hb)))

private theorem junction_neg (α : OpenAngle) (v : ℝ) : junctionTerm α (-v) = -junctionTerm α v := by
  simp only [junction_eq, show (-v + α) / 2 = -((v - α) / 2) by ring,
    show (-v - α) / 2 = -((v + α) / 2) by ring, Real.sin_neg, Real.log_neg_eq_log]
  ring

private theorem junction_periodic (α : OpenAngle) :
    Function.Periodic (junctionTerm α) (2 * Real.pi) := by
  intro v
  simp only [junction_eq, show (v + 2 * Real.pi + α) / 2 = (v + α) / 2 + Real.pi by ring,
    show (v + 2 * Real.pi - α) / 2 = (v - α) / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.log_neg_eq_log]
  ring

theorem boundary_regularity (p : MixedWall) :
    Continuous (boundaryX p) ∧ Continuous (boundaryY p) ∧
    Function.Periodic (boundaryPoint p) (2 * Real.pi) ∧
    ∀ v : ℝ, boundaryPoint p (-v) = star (boundaryPoint p v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold boundaryX
    fun_prop
  · have hj : Continuous (junctionTerm p.angle) :=
      continuous_junctionTerm.comp (f := fun v : ℝ => (p.angle, v)) (continuous_const.prodMk continuous_id)
    unfold boundaryY
    fun_prop
  · intro v
    simp [boundaryPoint, boundaryX, boundaryY, junction_periodic p.angle v]
  · intro v
    apply Complex.ext
    · simp [boundaryPoint, boundaryX]
    · simp [boundaryPoint, boundaryY, junction_neg]
      ring

theorem boundary_endpoints_contact (p : MixedWall) :
    boundaryX p 0 = (p.wall : ℝ) + p.radius * (1 - Real.cos p.angle) ∧
    boundaryX p Real.pi = (p.wall : ℝ) - (1 - p.strength) * p.radius *
      (1 + Real.cos p.angle) ∧ boundaryY p 0 = 0 ∧ boundaryY p Real.pi = 0 ∧
    boundaryX p p.angle = (p.wall : ℝ) ∧ boundaryY p p.angle =
      p.radius * (1 + p.strength - p.strength * p.angle / Real.pi) * Real.sin p.angle := by
  have h₀ : junctionTerm p.angle 0 = 0 := by
    have h := junction_neg p.angle 0
    rw [neg_zero] at h
    linarith
  have hπ : junctionTerm p.angle Real.pi = 0 := by
    have h := junction_periodic p.angle (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, junction_neg] at h
    linarith
  have hp : 0 ≤ 1 - Real.cos p.angle := sub_nonneg.mpr (Real.cos_le_one _)
  have hn : -1 - Real.cos p.angle ≤ 0 := sub_nonpos.mpr (Real.neg_one_le_cos _)
  have haa : junctionTerm p.angle p.angle = 0 := by simp [junctionTerm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [boundaryX, boundaryY, h₀, hπ, haa, max_eq_left hp, max_eq_right hn] <;> ring_nf <;> simp

theorem boundaryX_hasDerivAt (p : MixedWall) :
    (∀ v ∈ Ioo (0 : ℝ) (p.angle : ℝ), HasDerivAt (boundaryX p) (-p.radius * Real.sin v) v) ∧
    ∀ v ∈ Ioo (p.angle : ℝ) Real.pi,
      HasDerivAt (boundaryX p) (-(1 - p.strength) * p.radius * Real.sin v) v := by
  have hd (v : ℝ) := (Real.hasDerivAt_cos v).sub_const (Real.cos p.angle)
  have hc : Continuous (fun v : ℝ => Real.cos v - Real.cos p.angle) := by fun_prop
  constructor
  · intro v hv
    have hpos : 0 < Real.cos v - Real.cos p.angle := sub_pos.mpr
      (Real.strictAntiOn_cos ⟨hv.1.le, (hv.2.trans p.angle.property.2).le⟩
        (Ioo_subset_Icc_self p.angle.property) hv.2)
    have H := (((hd v).const_mul p.radius).const_add (p.wall : ℝ))
    refine (H.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
    dsimp [boundaryX]
    rw [max_eq_left hy.le]
    ring
  · intro v hv
    have hneg : Real.cos v - Real.cos p.angle < 0 := sub_neg.mpr
      (Real.strictAntiOn_cos (Ioo_subset_Icc_self p.angle.property)
        ⟨(p.angle.property.1.trans hv.1).le, hv.2.le⟩ hv.1)
    have H := (((hd v).const_mul (p.radius * (1 - p.strength))).const_add (p.wall : ℝ))
    refine (H.congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
    dsimp [boundaryX]
    rw [max_eq_right hy.le]
    ring

end ConstrainedGinibre.Stage2.Proofs.Boundary
end
