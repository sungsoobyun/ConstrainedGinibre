module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Proofs for the Shape results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Shape

private theorem junction_upper (α : OpenAngle) {v : ℝ} (hv : v ∈ Ioo 0 Real.pi) :
    junctionTerm α v ≤ Real.sin v * Real.sin α := by
  have hv₀ := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have hα₀ := Real.sin_pos_of_pos_of_lt_pi α.property.1 α.property.2
  unfold junctionTerm
  split_ifs with he
  · positivity
  let a := Real.sin ((v+α)/2)
  let b := |Real.sin ((v-α)/2)|
  have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by linarith [hv.1, α.property.1])
    (by linarith [hv.2, α.property.2])
  have hd := Real.cos_sub_cos v (α:ℝ)
  have hb : 0 < b := abs_pos.mpr (by
    intro h
    rw [h, mul_zero] at hd
    exact he (sub_eq_zero.mp hd))
  have heq : a^2 - b^2 = Real.sin v * Real.sin α := by
    have h₁ := Real.cos_two_mul_eq_one_sub ((v+(α:ℝ))/2)
    have h₂ := Real.cos_two_mul_eq_one_sub ((v-(α:ℝ))/2)
    rw [show 2*((v+(α:ℝ))/2) = v+α by ring, Real.cos_add] at h₁
    rw [show 2*((v-(α:ℝ))/2) = v-α by ring, Real.cos_sub] at h₂
    dsimp [a,b]
    rw [sq_abs]
    linarith only [h₁,h₂]
  have hba : b ≤ a := by nlinarith [mul_pos hv₀ hα₀]
  have hlog := Real.log_nonneg ((one_le_div hb).2 hba)
  have hle := Real.self_le_sinh_iff.mpr hlog
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (div_pos ha hb)] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*a*b by positivity)
  have hr : 2*a*b*((a/b-(a/b)⁻¹)/2) = a^2 - b^2 := by field_simp
  rw [hr] at hmul
  rw [show |Real.sin ((v+α)/2) / Real.sin ((v-α)/2)| = a/b by
    rw [abs_div, abs_of_pos ha]]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) hlog).trans ?_
  rw [hd, abs_mul, abs_mul, abs_of_pos ha]
  norm_num
  exact heq ▸ hmul

theorem boundary_shape (p : MixedWall) :
    StrictAntiOn (boundaryX p) (Icc 0 Real.pi) ∧
    ∀ v ∈ Ioo 0 Real.pi, 0 < p.radius * Real.sin v ∧ p.radius * Real.sin v ≤ boundaryY p v := by
  have hR : 0 < p.radius := angularRadius_pos _ _
  have hs : 0 ≤ p.strength := (regStrength p.time).property.1
  have hlt : p.strength < 1 := by
    change (p.time:ℝ) / ((p.time:ℝ)+2) < 1
    have ht : 0 ≤ (p.time:ℝ) := p.time.property
    apply (div_lt_one (by linarith)).mpr
    linarith
  constructor
  · intro x hx y hy hxy
    have h := Real.strictAntiOn_cos hx hy hxy
    dsimp [boundaryX]
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ hR
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (sub_pos.mpr hlt))
      (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right h.le _) le_rfl) hs)
  · intro v hv
    have hv₀ := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
    refine ⟨mul_pos hR hv₀, mul_le_mul_of_nonneg_left ?_ hR.le⟩
    have h := junction_upper p.angle hv
    have hα : Real.sin p.angle ≤ Real.pi - p.angle := by
      simpa using Real.sin_le (sub_nonneg.mpr p.angle.property.2.le)
    have hj := h.trans (mul_le_mul_of_nonneg_left hα hv₀.le)
    have H := mul_le_mul_of_nonneg_left hj (div_nonneg hs Real.pi_pos.le)
    have hπ := Real.pi_ne_zero
    field_simp at H ⊢
    linarith only [H]

end ConstrainedGinibre.Stage2.Proofs.Shape
end
