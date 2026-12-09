module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Stage 5. Square. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Square

theorem hard_boundary_square_mean (q : QParam) :
    (2 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, (hardSliceX q (Real.cos θ)) ^ 2) =
      (2 * (qWall q - qRadius q * (q : ℝ))) ^ 2 +
        qWall q * (2 * (qWall q - qRadius q * (q : ℝ))) + 2 * qRadius q ^ 2 - 1 := by
  let α : ℝ := qAngle q
  let a := qWall q
  let R := qRadius q
  let u : ℝ := q
  let b := a-R*u
  have hα : 0 ≤ α := (qAngle_spec q).1.1.le
  have hπ : α ≤ Real.pi := (qAngle_spec q).1.2.le
  have hc : Real.cos α = u := (qAngle_spec q).2
  let f := fun θ => (hardSliceX q (Real.cos θ)) ^ 2
  have hf : Continuous f := by unfold f hardSliceX; fun_prop
  have hI : (∫ θ in (0:ℝ)..α, f θ) =
      b^2 * α + 2*b*R*Real.sin α + R^2 * (Real.cos α*Real.sin α+α)/2 := by
    have h : (∫ θ in (0:ℝ)..α, f θ) = ∫ θ in (0:ℝ)..α,
        (b^2 + (2*b*R)*Real.cos θ) + R^2 * (Real.cos θ)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hα]
      intro θ hθ
      have hcθ := Real.strictAntiOn_cos.antitoneOn ⟨hθ.1,hθ.2.trans hπ⟩ ⟨hα,hπ⟩ hθ.2
      rw [hc] at hcθ
      dsimp [f,hardSliceX,b,a,R,u] at *
      rw [max_eq_left (sub_nonneg.mpr hcθ)]; ring
    rw [h,intervalIntegral.integral_add ((by fun_prop : Continuous (fun θ : ℝ => b^2+(2*b*R)*Real.cos θ)).intervalIntegrable ..)
      ((by fun_prop : Continuous (fun θ : ℝ => R^2*(Real.cos θ)^2)).intervalIntegrable ..),
      intervalIntegral.integral_add (f := fun _ : ℝ => b^2) (g := fun θ : ℝ => (2*b*R)*Real.cos θ) (continuous_const.intervalIntegrable ..) ((continuous_const.mul Real.continuous_cos).intervalIntegrable ..)]
    simp [intervalIntegral.integral_const_mul,integral_cos_sq]; ring
  have hJ : (∫ θ in α..Real.pi, f θ) = (Real.pi-α)*a^2 := by
    have h : (∫ θ in α..Real.pi, f θ) = ∫ _ : ℝ in α..Real.pi, a^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hπ]
      intro θ hθ
      have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hα,hπ⟩ ⟨hα.trans hθ.1,hθ.2⟩ hθ.1
      rw [hc] at hcos
      change (a+R*max (Real.cos θ-u) 0)^2 = a^2
      rw [max_eq_right (sub_nonpos.mpr hcos),mul_zero,add_zero]
    rw [h,intervalIntegral.integral_const,smul_eq_mul]
  have h1 : a*Real.pi = R*((2*Real.pi-α)*u+Real.sin α) := by
    have h := (qParam_eq_angular q).2
    rw [angularWall,← (qParam_eq_angular q).1,(qAngle_spec q).2] at h
    change a = R*((1+1-1*α/Real.pi)*u+1/Real.pi*Real.sin α) at h
    field_simp at h
    linarith
  have h2 : R^2*(α-u*Real.sin α) = (2*R^2-1)*Real.pi := by
    have h := (qParam_identities q).2
    change (R^2)⁻¹ = 2-(α-u*Real.sin α)/Real.pi at h
    have hR : R ≠ 0 := (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).ne'
    field_simp [hR] at h
    linarith
  change 2/Real.pi * (∫ θ in (0:ℝ)..Real.pi, f θ) = (2*b)^2+a*(2*b)+2*R^2-1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := α) (hf.intervalIntegrable ..) (hf.intervalIntegrable ..),hI,hJ,hc]
  dsimp only [b]
  field_simp
  linear_combination (-4*a+2*R*u)*h1 + h2

end ConstrainedGinibre.Stage5.Proofs.Square
end
