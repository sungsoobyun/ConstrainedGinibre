module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.Angle
public import ConstrainedGinibre.Frozen.OpenAngle
public import ConstrainedGinibre.Frozen.ClosedPoint
public import ConstrainedGinibre.Frozen.MixedWalls
public import ConstrainedGinibre.Frozen.AngularDenom
public import ConstrainedGinibre.Frozen.AngularRadius
public import ConstrainedGinibre.Frozen.AngularWall

/-! Proofs for the Angular part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.Angular

theorem angularDenom_pos (s : Strength) (θ : Angle) : 0 < angularDenom s θ := by
  have hsin := Real.sin_nonneg_of_mem_Icc θ.property
  have hcos : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos (θ : ℝ)]
  have hsc : 0 ≤ Real.sin θ * Real.cos θ + 1 := by
    nlinarith only [mul_nonneg hsin hcos, Real.sin_le_one (θ : ℝ)]
  unfold angularDenom
  nlinarith only [mul_nonneg s.property.1 (sub_nonneg.mpr θ.property.2),
    mul_nonneg s.property.1 hsc, s.property.2, Real.pi_gt_three]

theorem angularRadius_pos (s : Strength) (θ : Angle) : 0 < angularRadius s θ := by
  exact Real.sqrt_pos.2 (div_pos Real.pi_pos (angularDenom_pos s θ))

def slope (s : Strength) : ℝ := s / Real.pi
def coeff (s : Strength) (x : ℝ) : ℝ := 1 + s - slope s * x
def radicand (s : Strength) (x : ℝ) : ℝ :=
  coeff s x + slope s * Real.sin x * Real.cos x
private def numerator (s : Strength) (x : ℝ) : ℝ :=
  coeff s x * Real.cos x + slope s * Real.sin x

theorem radicand_eq (s : Strength) (x : Angle) :
    radicand s x = angularDenom s x / Real.pi := by
  unfold radicand coeff slope angularDenom
  field_simp

theorem radius_eq (s : Strength) (x : Angle) :
    angularRadius s x = (Real.sqrt (radicand s x))⁻¹ := by
  rw [radicand_eq, ← Real.sqrt_inv, inv_div]
  rfl

private theorem wall_eq (s : Strength) (x : Angle) :
    angularWall s x = (Real.sqrt (radicand s x))⁻¹ * numerator s x := by
  unfold angularWall
  rw [radius_eq]
  unfold numerator coeff slope
  ring

theorem angularWall_hasDerivAt_neg (s : Strength) (θ : OpenAngle) :
    let R := angularRadius s (closedPoint θ)
    let d := -(R ^ 3) * Real.sin θ *
      ((1 + s * (Real.pi - θ) / Real.pi) ^ 2 -
        (s : ℝ) ^ 2 * Real.sin θ ^ 2 / Real.pi ^ 2)
    HasDerivAt (IccExtend Real.pi_nonneg (angularWall s)) d (θ : ℝ) ∧ d < 0 := by
  let x : ℝ := θ
  let k := slope s
  let B := coeff s
  let A := radicand s
  let N := numerator s
  let R := (Real.sqrt (A x))⁻¹
  have hA : 0 < A x := by
    change 0 < radicand s (closedPoint θ)
    rw [radicand_eq]
    exact div_pos (angularDenom_pos _ _) Real.pi_pos
  have hsqrt := Real.sqrt_pos.2 hA
  have hB : HasDerivAt B (-k) x := by
    apply ((hasDerivAt_const x (1 + (s : ℝ))).sub ((hasDerivAt_id x).const_mul k)).congr_deriv
    simp
  have hAd : HasDerivAt A (-2 * k * Real.sin x ^ 2) x := by
    apply (hB.add (((Real.hasDerivAt_sin x).const_mul k).mul (Real.hasDerivAt_cos x))).congr_deriv
    linear_combination k * Real.sin_sq_add_cos_sq x
  have hNd : HasDerivAt N (-B x * Real.sin x) x := by
    apply ((hB.mul (Real.hasDerivAt_cos x)).add ((Real.hasDerivAt_sin x).const_mul k)).congr_deriv
    ring
  have hRd : HasDerivAt (fun y => (Real.sqrt (A y))⁻¹) (R ^ 3 * k * Real.sin x ^ 2) x := by
    apply ((hAd.sqrt hA.ne').inv hsqrt.ne').congr_deriv
    dsimp [R]
    field_simp
  have hR : R ^ 2 * A x = 1 := by
    dsimp [R]
    rw [inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
  have hscale : R = R ^ 3 * A x := by linear_combination -R * hR
  have hder : HasDerivAt (fun y => (Real.sqrt (A y))⁻¹ * N y)
      (-(R ^ 3) * Real.sin x * (B x ^ 2 - k ^ 2 * Real.sin x ^ 2)) x := by
    apply (hRd.mul hNd).congr_deriv
    change _ + R * _ = _
    nth_rw 2 [hscale]
    dsimp [A, radicand, N, numerator, B, k]
    ring
  have hwall := hder.congr_of_eventuallyEq (f₁ := IccExtend Real.pi_nonneg (angularWall s)) (by
    filter_upwards [Ioo_mem_nhds θ.property.1 θ.property.2] with y hy
    rw [IccExtend_of_mem Real.pi_nonneg _ (Ioo_subset_Icc_self hy), wall_eq])
  have hcoef : 1 + (s : ℝ) * (Real.pi - θ) / Real.pi = B x := by
    dsimp [B, coeff, slope, x]
    field_simp
    ring
  have hk : (s : ℝ) ^ 2 * Real.sin θ ^ 2 / Real.pi ^ 2 = k ^ 2 * Real.sin x ^ 2 := by
    dsimp [k, slope, x]
    ring
  dsimp only
  rw [hcoef, hk, radius_eq]
  refine ⟨hwall, ?_⟩
  have hb : 1 ≤ B x := by
    rw [← hcoef]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg s.property.1
      (sub_nonneg.mpr θ.property.2.le)) Real.pi_nonneg)
  have hks : 0 ≤ k * Real.sin x :=
    mul_nonneg (div_nonneg s.property.1 Real.pi_nonneg)
      (Real.sin_pos_of_pos_of_lt_pi θ.property.1 θ.property.2).le
  have hk1 : k * Real.sin x < 1 := by
    calc
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left (Real.sin_le_one _)
        (div_nonneg s.property.1 Real.pi_nonneg)
      _ < 1 := by
        rw [mul_one]
        exact (div_lt_one Real.pi_pos).2 (by linarith [s.property.2, Real.pi_gt_three])
  have hbr : 0 < B x ^ 2 - k ^ 2 * Real.sin x ^ 2 := by
    nlinarith only [mul_pos (show 0 < B x - k * Real.sin x by linarith)
      (show 0 < B x + k * Real.sin x by linarith)]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (inv_pos.2 hsqrt) _))
    (Real.sin_pos_of_pos_of_lt_pi θ.property.1 θ.property.2)) hbr

theorem continuous_radius_pair :
    Continuous (fun p : Strength × Angle => angularRadius p.1 p.2) := by
  unfold angularRadius
  have hD : Continuous (fun p : Strength × Angle => angularDenom p.1 p.2) := by
    unfold angularDenom
    fun_prop
  exact Real.continuous_sqrt.comp (continuous_const.div hD (fun p => (angularDenom_pos _ _).ne'))

theorem continuous_wall_pair :
    Continuous (fun p : Strength × Angle => angularWall p.1 p.2) := by
  unfold angularWall
  apply continuous_radius_pair.mul
  fun_prop

private theorem continuous_wall_ext (s : Strength) :
    Continuous (IccExtend Real.pi_nonneg (angularWall s)) := by
  apply continuous_IccExtend_iff.2
  exact continuous_wall_pair.comp (f := fun x : Angle => (s, x))
    (continuous_const.prodMk continuous_id)

theorem strictAnti_angularWall (s : Strength) : StrictAnti (angularWall s) := by
  have hanti := strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
    (continuous_wall_ext s).continuousOn (by
      intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hd, hn⟩ := angularWall_hasDerivAt_neg s ⟨x, hx⟩
      exact hd.deriv.symm ▸ hn)
  intro x y hxy
  simpa only [IccExtend_val] using hanti x.property y.property hxy

theorem angularWall_endpoints (s : Strength) :
    angularWall s ⟨0, le_rfl, Real.pi_nonneg⟩ = Real.sqrt (1 + (s : ℝ)) ∧
    angularWall s ⟨Real.pi, Real.pi_nonneg, le_rfl⟩ = -1 := by
  constructor
  · simp only [angularWall, angularRadius, angularDenom, Real.sin_zero, Real.cos_zero,
      mul_zero, zero_div, sub_zero, add_zero, mul_one]
    have hs : 0 < 1 + (s : ℝ) := by linarith [s.property.1]
    rw [show Real.pi / (Real.pi * (1 + (s : ℝ))) = (1 + (s : ℝ))⁻¹ by field_simp,
      Real.sqrt_inv]
    apply (inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 hs).ne').2
    nlinarith [Real.sq_sqrt hs.le]
  · simp [angularWall, angularRadius, angularDenom, Real.pi_ne_zero,
      show Real.pi * (1 + (s : ℝ)) - s * Real.pi = Real.pi by ring]

theorem bijOn_angularWall (s : Strength) :
    BijOn (fun θ : OpenAngle => angularWall s (closedPoint θ)) univ (mixedWalls s) := by
  obtain ⟨hz, hp⟩ := angularWall_endpoints s
  have ha := strictAnti_angularWall s
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    exact ⟨hp ▸ ha (show closedPoint x < ⟨Real.pi, Real.pi_nonneg, le_rfl⟩ from x.property.2),
      hz ▸ ha (show (⟨0, le_rfl, Real.pi_nonneg⟩ : Angle) < closedPoint x from x.property.1)⟩
  · intro x _ y _ h
    exact Subtype.ext (congrArg (fun z : Angle => (z : ℝ)) (ha.injective h))
  · intro y hy
    have hm : y ∈ Ioo (IccExtend Real.pi_nonneg (angularWall s) Real.pi)
        (IccExtend Real.pi_nonneg (angularWall s) 0) := by
      simpa only [IccExtend_left, IccExtend_right, hp, hz, mixedWalls] using hy
    obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' Real.pi_nonneg
      (continuous_wall_ext s).continuousOn hm
    exact ⟨⟨x, hx⟩, trivial,
      (IccExtend_of_mem Real.pi_nonneg _ (Ioo_subset_Icc_self hx)).symm.trans he⟩

theorem existsUnique_angle (s : Strength) (a : mixedWalls s) :
    ∃! θ : OpenAngle, angularWall s (closedPoint θ) = (a : ℝ) := by
  obtain ⟨x, _, hx⟩ := (bijOn_angularWall s).surjOn a.property
  exact ⟨x, hx, fun y hy => (bijOn_angularWall s).injOn trivial trivial (hy.trans hx.symm)⟩

end ConstrainedGinibre.Proofs.Angular
end
