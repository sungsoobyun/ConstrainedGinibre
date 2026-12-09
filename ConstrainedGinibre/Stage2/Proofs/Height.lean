module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic

/-! Proofs for the Height results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Height

private theorem sqrt_cos (v : Angle) :
    Real.sqrt (1 - Real.cos v ^ 2) = Real.sin v := by
  rw [show 1 - Real.cos v ^ 2 = Real.sin v ^ 2 by linarith only [Real.sin_sq_add_cos_sq (v:ℝ)]]
  exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi v.property.1 v.property.2)

theorem height_cos_eq (q : QParam) (v : Angle) :
    height q (cosHeightArg v) = qRadius q / Real.pi *
      ((2 * Real.pi - Real.arccos q) * Real.sin v -
        junctionTerm ⟨(qAngle q : ℝ), (qAngle_spec q).1⟩ v) := by
  let α := qAngle q
  have hq : Real.cos α = q := (qAngle_spec q).2
  have hα : (α:ℝ) = Real.arccos q := rfl
  have hs : Real.sqrt (1 - (q:ℝ)^2) = Real.sin α := hq ▸ sqrt_cos α
  change (if Real.cos v = (q:ℝ) then _ else _) = _
  split_ifs with he
  · have hc : Real.cos v = Real.cos α := he.trans hq.symm
    have hj : junctionTerm ⟨(qAngle q : ℝ), (qAngle_spec q).1⟩ v = 0 := by
      unfold junctionTerm
      exact ite_eq_left hc
    rw [hj, sub_zero]
    unfold contactHeight
    rw [← he, sqrt_cos]
    ring
  · let a := Real.sin (((v:ℝ)+α)/2)
    let b := Real.sin (((v:ℝ)-α)/2)
    have hc : Real.cos v - q = -2*a*b := by simpa [a,b,hq] using Real.cos_sub_cos (v:ℝ) (α:ℝ)
    have hne : a ≠ 0 ∧ b ≠ 0 := by
      constructor <;> intro h <;> simp [h] at hc <;> exact he (sub_eq_zero.mp hc)
    have hnum : 1 - q * Real.cos v + Real.sin α * Real.sin v = 2*a^2 := by
      have h := Real.cos_two_mul (((v:ℝ)+α)/2)
      rw [show 2*(((v:ℝ)+α)/2) = v+α by ring, Real.cos_add] at h
      dsimp [a]
      rw [← hq]
      linarith only [h, Real.sin_sq_add_cos_sq (((v:ℝ)+α)/2)]
    have hratio : 2*a^2 / |-2*a*b| = |a/b| := by
      rw [abs_div, abs_mul, abs_mul]
      norm_num
      rw [← sq_abs a]
      field_simp [hne.1, hne.2]
    have hj : junctionTerm ⟨(qAngle q : ℝ), (qAngle_spec q).1⟩ v =
        (Real.cos v - q)*Real.log |a/b| := by
      unfold junctionTerm
      change (if Real.cos v = Real.cos α then 0 else (Real.cos v - Real.cos α)*Real.log |a/b|) = _
      simp only [hq, ite_eq_right he]
    rw [hj]
    change qRadius q / Real.pi * ((2*Real.pi - Real.arccos q) *
      Real.sqrt (1 - Real.cos v ^ 2) - (Real.cos v - q) * Real.log
      ((1-q*Real.cos v+Real.sqrt ((1-(q:ℝ)^2)*(1-Real.cos v^2))) / |Real.cos v-q|)) = _
    rw [Real.sqrt_mul (by rw [← hq]; nlinarith [Real.sin_sq_add_cos_sq (α:ℝ)]),
      sqrt_cos, hs, hnum, hc, hratio]

end ConstrainedGinibre.Stage2.Proofs.Height
end
