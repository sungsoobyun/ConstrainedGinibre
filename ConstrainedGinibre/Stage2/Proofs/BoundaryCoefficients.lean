module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Proofs.Poisson
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffValues
public import Mathlib.Tactic

/-! Proofs for the BoundaryCoefficients results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.BoundaryCoefficients

private theorem integral_mode (k : ℤ) :
    (∫ v in (0:ℝ)..Real.pi, Real.cos ((k:ℝ)*v)) = if k=0 then Real.pi else 0 := by
  by_cases hk : k=0
  · subst k
    simp
  · have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    have h (v : ℝ) : HasDerivAt (fun y : ℝ => Real.sin ((k:ℝ)*y)/(k:ℝ)) (Real.cos ((k:ℝ)*v)) v := by
      apply (((Real.hasDerivAt_sin _).comp v ((hasDerivAt_id v).const_mul (k:ℝ))).div_const _).congr_deriv
      simp [hn]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
      ((by fun_prop : Continuous (fun v : ℝ => Real.cos ((k:ℝ)*v))).intervalIntegrable ..)]
    simp [hk,Real.sin_int_mul_pi]

private theorem integral_cos_mode (n : ℕ) :
    (∫ v in (0:ℝ)..Real.pi, Real.cos v * Real.cos ((n:ℝ)*v)) = if n=1 then Real.pi/2 else 0 := by
  have he (v : ℝ) : Real.cos v * Real.cos ((n:ℝ)*v) =
      (Real.cos ((((n:ℤ)-1:ℤ):ℝ)*v) + Real.cos ((((n:ℤ)+1:ℤ):ℝ)*v))/2 := by
    push_cast
    rw [sub_mul,add_mul,one_mul]
    linarith only [Real.two_mul_cos_mul_cos ((n:ℝ)*v) v]
  simp_rw [he]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun v : ℝ => Real.cos ((((n:ℤ)-1:ℤ):ℝ)*v))).intervalIntegrable ..)
    ((by fun_prop : Continuous (fun v : ℝ => Real.cos ((((n:ℤ)+1:ℤ):ℝ)*v))).intervalIntegrable ..),
    integral_mode, integral_mode]
  by_cases hn : n=1 <;> simp [hn, show (n:ℤ)+1 ≠ 0 by omega, show (n:ℤ)-1 = 0 ↔ n=1 by omega]

theorem positive_mode (α : OpenAngle) (n : ℕ) :
    (∫ v in (0:ℝ)..Real.pi, max (Real.cos v-Real.cos α) 0 * Real.cos ((n:ℝ)*v)) =
      Real.pi/2 * cosineCoeff α n := by
  let f := fun v : ℝ => max (Real.cos v-Real.cos α) 0 * Real.cos ((n:ℝ)*v)
  have hc : Continuous f := by unfold f; fun_prop
  change (∫ v in (0:ℝ)..Real.pi, f v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (α:ℝ))
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  have h₂ : (∫ v in (α:ℝ)..Real.pi, f v) = 0 := by
    rw [show (0:ℝ) = ∫ _ in (α:ℝ)..Real.pi, (0:ℝ) by simp]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le α.property.2.le]
    intro v hv
    have h := Real.strictAntiOn_cos.antitoneOn (Ioo_subset_Icc_self α.property)
      ⟨α.property.1.le.trans hv.1,hv.2⟩ hv.1
    simp [f, max_eq_right (sub_nonpos.mpr h)]
  rw [h₂, add_zero]
  unfold cosineCoeff
  rw [← mul_assoc, show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp, one_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le α.property.1.le]
  intro v hv
  have h := Real.strictAntiOn_cos.antitoneOn ⟨hv.1,hv.2.trans α.property.2.le⟩
    (Ioo_subset_Icc_self α.property) hv.2
  simp [f, max_eq_left (sub_nonneg.mpr h)]

private theorem xmom (p : MixedWall) (n : ℕ) :
    (∫ v in -Real.pi..Real.pi, boundaryX p v * Real.cos ((n:ℝ)*v)) =
      2 * (((p.wall:ℝ) - p.radius*(1-p.strength)*Real.cos p.angle)*(if n=0 then Real.pi else 0) +
        p.radius*(1-p.strength)*(if n=1 then Real.pi/2 else 0) +
        p.radius*p.strength*(Real.pi/2*cosineCoeff p.angle n)) := by
  let e := fun v : ℝ => Real.cos ((n:ℝ)*v)
  let f := fun v : ℝ => boundaryX p v * e v
  have he : Continuous e := by unfold e; fun_prop
  have hf : Continuous f := (boundary_regularity p).1.mul he
  have hfneg (v : ℝ) : f (-v) = f v := by simp [f,e,boundaryX]
  change (∫ v in -Real.pi..Real.pi, f v) = _
  rw [Poisson.reflect_integral hf]
  simp_rw [hfneg, ← two_mul]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  let A := (p.wall:ℝ) - p.radius*(1-p.strength)*Real.cos p.angle
  let B := p.radius*(1-p.strength)
  let C := p.radius*p.strength
  have hf' (v : ℝ) : f v = A*e v + B*(Real.cos v * e v) +
      C*(max (Real.cos v-Real.cos p.angle) 0 * e v) := by dsimp [f,A,B,C,boundaryX]; ring
  simp_rw [hf']
  have h₁ : Continuous (fun v => A*e v) := continuous_const.mul he
  have h₂ : Continuous (fun v => B*(Real.cos v * e v)) := continuous_const.mul (Real.continuous_cos.mul he)
  have h₃ : Continuous (fun v => C*(max (Real.cos v - Real.cos p.angle) 0 * e v)) := by fun_prop
  have h₁₂ : Continuous (fun v => A*e v + B*(Real.cos v * e v)) := h₁.add h₂
  rw [intervalIntegral.integral_add (h₁₂.intervalIntegrable ..) (h₃.intervalIntegrable ..),
    intervalIntegral.integral_add (h₁.intervalIntegrable ..) (h₂.intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul, e, integral_cos_mode, positive_mode]
  have H := integral_mode (n:ℤ)
  simpa [A,B,C] using congrArg (fun t => A*t + B*(if n=1 then Real.pi/2 else 0) + C*(Real.pi/2*cosineCoeff p.angle n)) H

theorem boundaryX_coefficients (p : MixedWall) :
    1 / (2 * Real.pi) * (∫ v in -Real.pi..Real.pi, boundaryX p v) = p.constantTerm ∧
    ∀ n : ℕ, 0 < n →
      1 / Real.pi * (∫ v in -Real.pi..Real.pi, boundaryX p v * Real.cos ((n : ℝ) * v)) =
        (if n = 1 then (1 - p.strength) * p.radius else 0) +
        p.strength * p.radius * cosineCoeff p.angle n := by
  constructor
  · have H := xmom p 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, ite_true, Nat.zero_ne_one, ite_false,
      mul_zero, add_zero, (cosineCoeff_values p.angle).1] at H
    have hw := (angleAtWall_spec (regStrength p.time) p.wall p.angle).mpr rfl
    change p.radius * ((1 + p.strength - p.strength*p.angle/Real.pi)*Real.cos p.angle +
      p.strength/Real.pi*Real.sin p.angle) = (p.wall:ℝ) at hw
    rw [H, ← hw]
    unfold MixedWall.constantTerm
    field_simp
    ring
  · intro n hn
    rw [xmom]
    simp only [ite_eq_right (Nat.ne_of_gt hn), mul_zero, zero_add]
    split_ifs <;> field_simp <;> ring

end ConstrainedGinibre.Stage2.Proofs.BoundaryCoefficients
end
