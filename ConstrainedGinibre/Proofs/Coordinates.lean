module

public import ConstrainedGinibre.Proofs.Angular
public import ConstrainedGinibre.Frozen.OpenAngle
public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.ClosedPoint
public import ConstrainedGinibre.Frozen.HardStrength
public import ConstrainedGinibre.Frozen.MixedWalls
public import ConstrainedGinibre.Frozen.AngularRadius
public import ConstrainedGinibre.Frozen.AngularWall
public import ConstrainedGinibre.Frozen.AngularDenomPos
public import ConstrainedGinibre.Frozen.AngularRadiusPos
public import ConstrainedGinibre.Frozen.StrictAntiAngularWall
public import ConstrainedGinibre.Frozen.BijOnAngularWall
public import ConstrainedGinibre.Frozen.QAngle
public import ConstrainedGinibre.Frozen.QRadius
public import ConstrainedGinibre.Frozen.QWall

/-! Proofs for the Coordinates part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.Coordinates

open ConstrainedGinibre.Proofs.Angular (radicand coeff radius_eq radicand_eq)

theorem qAngle_spec (q : QParam) :
    (qAngle q : ℝ) ∈ Ioo 0 Real.pi ∧ Real.cos (qAngle q) = (q : ℝ) := by
  exact ⟨⟨Real.arccos_pos.2 q.property.2, Real.arccos_lt_pi.2 q.property.1⟩,
    Real.cos_arccos q.property.1.le q.property.2.le⟩

theorem three_halves_pow {v : ℝ} (hv : 0 ≤ v) :
    v ^ (3 / 2 : ℝ) = Real.sqrt v ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hv]
  norm_num

private theorem sin_qAngle (q : QParam) :
    Real.sin (qAngle q) = Real.sqrt (1 - (q : ℝ) ^ 2) :=
  Real.sin_arccos _

private theorem radicand_q (q : QParam) :
    radicand hardStrength (qAngle q) =
      3 / 2 + (Real.arcsin q + q * Real.sqrt (1 - (q : ℝ) ^ 2)) / Real.pi := by
  unfold radicand coeff Angular.slope
  rw [(qAngle_spec q).2, sin_qAngle]
  change 1 + (1 : ℝ) - 1 / Real.pi * Real.arccos q + _ = _
  rw [Real.arccos]
  dsimp [hardStrength]
  field_simp
  ring

private theorem qRadius_eq (q : QParam) : qRadius q = angularRadius hardStrength (qAngle q) := by
  rw [radius_eq, radicand_q, qRadius, one_div]

private theorem qRadius_sq (q : QParam) :
    qRadius q ^ 2 * radicand hardStrength (qAngle q) = 1 := by
  have h := div_pos (angularDenom_pos hardStrength (qAngle q)) Real.pi_pos
  rw [← radicand_eq] at h
  rw [qRadius_eq, radius_eq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem qRadius_pos (q : QParam) : 0 < qRadius q := qRadius_eq q ▸ angularRadius_pos _ _

theorem qParam_eq_angular (q : QParam) :
    qRadius q = angularRadius hardStrength (qAngle q) ∧
    qWall q = angularWall hardStrength (qAngle q) := by
  refine ⟨qRadius_eq q, ?_⟩
  have hs := Real.sin_sq_add_cos_sq (qAngle q)
  rw [(qAngle_spec q).2] at hs
  have hv : 0 ≤ 1 - (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (Real.sin (qAngle q))]
  have hinv : (qRadius q)⁻¹ = qRadius q * radicand hardStrength (qAngle q) := by
    apply (mul_right_cancel₀ (qRadius_pos q).ne')
    rw [inv_mul_cancel₀ (qRadius_pos q).ne']
    linear_combination -(qRadius_sq q)
  unfold qWall angularWall
  rw [← qRadius_eq, three_halves_pow hv, ← sin_qAngle, (qAngle_spec q).2,
    div_eq_mul_inv (q : ℝ), hinv]
  unfold radicand coeff Angular.slope
  rw [(qAngle_spec q).2]
  change _ = qRadius q * ((1 + (1 : ℝ) - _ ) * _ + _)
  dsimp [hardStrength]
  field_simp
  linear_combination qRadius q * Real.sin (qAngle q) * hs

theorem qWall_strictMono_bijOn :
    StrictMono qWall ∧ BijOn qWall univ (Ioo (-1) (Real.sqrt 2)) := by
  have hm : StrictMono qWall := by
    intro x y hxy
    rw [(qParam_eq_angular x).2, (qParam_eq_angular y).2]
    apply strictAnti_angularWall
    exact Real.strictAntiOn_arccos (Ioo_subset_Icc_self x.property)
      (Ioo_subset_Icc_self y.property) hxy
  refine ⟨hm, ?_, hm.injective.injOn, ?_⟩
  · intro q _
    rw [(qParam_eq_angular q).2]
    let θ : OpenAngle := ⟨qAngle q, (qAngle_spec q).1⟩
    have hθ : closedPoint θ = qAngle q := Subtype.ext rfl
    simpa [hθ, mixedWalls, hardStrength, one_add_one_eq_two] using
      (bijOn_angularWall hardStrength).mapsTo (x := θ) trivial
  · intro a ha
    have ha' : a ∈ mixedWalls hardStrength := by
      simpa [mixedWalls, hardStrength, one_add_one_eq_two] using ha
    obtain ⟨θ, _, he⟩ := (bijOn_angularWall hardStrength).surjOn ha'
    have hc : Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
      constructor
      · simpa using Real.strictAntiOn_cos (Ioo_subset_Icc_self θ.property)
          (right_mem_Icc.2 Real.pi_nonneg) θ.property.2
      · simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_nonneg)
          (Ioo_subset_Icc_self θ.property) θ.property.1
    let q : QParam := ⟨Real.cos θ, hc⟩
    have heq : qAngle q = closedPoint θ :=
      Subtype.ext (Real.arccos_cos θ.property.1.le θ.property.2.le)
    exact ⟨q, trivial, (qParam_eq_angular q).2.trans (heq ▸ he)⟩

theorem qParam_identities (q : QParam) :
    qWall q * qRadius q - q = qRadius q ^ 2 * Real.sin (qAngle q) ^ 3 / Real.pi ∧
    (qRadius q ^ 2)⁻¹ = 2 - (qAngle q - q * Real.sin (qAngle q)) / Real.pi := by
  have hs := Real.sin_sq_add_cos_sq (qAngle q)
  rw [(qAngle_spec q).2] at hs
  have hv : 0 ≤ 1 - (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (Real.sin (qAngle q))]
  constructor
  · rw [qWall, three_halves_pow hv, ← sin_qAngle]
    field_simp [(qRadius_pos q).ne']
    ring
  · have he : (qRadius q ^ 2)⁻¹ = radicand hardStrength (qAngle q) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (qRadius_pos q).ne')
      rw [mul_inv_cancel₀ (pow_ne_zero 2 (qRadius_pos q).ne'), qRadius_sq]
    rw [he]
    unfold radicand coeff Angular.slope
    rw [(qAngle_spec q).2]
    dsimp [hardStrength]
    ring

end ConstrainedGinibre.Proofs.Coordinates
end
