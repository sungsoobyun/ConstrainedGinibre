module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.PositivePartCosineSeries
public import ConstrainedGinibre.Stage2.Frozen.SineBoundarySeries
public import ConstrainedGinibre.Stage2.Frozen.BoundaryRegularity
public import Mathlib.Tactic

/-! Proofs for the Trace results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Trace

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

private theorem ur_inv (v : ℝ) : (unitAt v)⁻¹ = unitAt (-v) := by simp [circleMap,Complex.exp_neg,neg_mul]

private theorem ur_pow (v : ℝ) (k : ℕ) : (unitAt v)^k = unitAt ((k:ℝ)*v) := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  congr 1
  ring

theorem point_exp (p : MixedWall) (v : ℝ) :
    boundaryPoint p (Complex.arg (Circle.exp v)) = boundaryPoint p v := by
  change boundaryPoint p (Complex.arg (Complex.exp ((v:ℂ)*Complex.I))) = _
  rw [Complex.arg_exp_mul_I, toIocMod]
  exact (boundary_regularity p).2.2.1.sub_zsmul_eq _

private theorem trace_half (p : MixedWall) (v : Angle) :
    closedExteriorMap p (unitExteriorPoint v) = boundaryPoint p v := by
  let w := unitExteriorPoint v
  have H := (Summable.of_norm ((exteriorSeries_uniform p.angle).1 w)).hasSum
  have e (n : ℕ) : modeAt p.angle n (w:ℂ) =
      (cosineCoeff p.angle (n+1):ℂ) * unitAt (-(((n+1:ℕ):ℝ)*v)) := by
    dsimp only [w,unitExteriorPoint]
    rw [div_eq_mul_inv,ur_pow,ur_inv]
  have hR : (tsum (fun n : ℕ => modeAt p.angle n (w:ℂ))).re = max (Real.cos v - Real.cos p.angle) 0 -
      (Real.sin p.angle - p.angle * Real.cos p.angle)/Real.pi := by
    apply (Complex.hasSum_re H).unique
    apply (positivePart_cosine_series p.angle v).congr_fun
    intro n
    rw [e]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      circleMap_zero_re,one_mul,Real.cos_neg]
  have hI : -(tsum (fun n : ℕ => modeAt p.angle n (w:ℂ))).im =
      ((p.angle:ℝ)*Real.sin v + junctionTerm p.angle v)/Real.pi := by
    apply (Complex.hasSum_im H).neg.unique
    apply (sine_boundary_series p.angle v).congr_fun
    intro n
    rw [e]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      circleMap_zero_im,one_mul,Real.sin_neg,mul_neg,neg_neg]
  have hw := (angleAtWall_spec (regStrength p.time) p.wall p.angle).mpr rfl
  change p.radius * ((1 + p.strength - p.strength*p.angle/Real.pi)*Real.cos p.angle +
    p.strength/Real.pi*Real.sin p.angle) = (p.wall:ℝ) at hw
  change closedExteriorMap p w = _
  unfold closedExteriorMap closedSchwarz
  change (p.radius:ℂ)*(unitAt v-(unitAt v)⁻¹) + ((p.constantTerm:ℂ) +
    (((1-p.strength)*p.radius:ℝ):ℂ)/unitAt v +
    ((p.strength*p.radius:ℝ):ℂ)*(tsum (fun n : ℕ => modeAt p.angle n (w:ℂ)))) = _
  rw [div_eq_mul_inv,ur_inv]
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,circleMap_zero_re,circleMap_zero_im,Real.cos_neg,Real.sin_neg,
      mul_zero,zero_mul,one_mul,zero_add,sub_zero,add_zero,hR,boundaryPoint]
  · unfold boundaryX MixedWall.constantTerm
    rw [← hw]
    dsimp only
    ring
  · unfold boundaryY
    rw [neg_eq_iff_eq_neg.mp hI]
    ring

private theorem trace_neg (p : MixedWall) (v : ℝ) :
    closedExteriorMap p (unitExteriorPoint (-v)) = star (closedExteriorMap p (unitExteriorPoint v)) := by
  unfold closedExteriorMap closedSchwarz
  simp only [unitExteriorPoint,Complex.star_def,map_add,map_mul,map_sub,map_inv₀,map_div₀,Complex.conj_ofReal]
  rw [← conj_circleMap_zero]
  have e : (starRingEnd ℂ) (tsum (fun n : ℕ => modeAt p.angle n (unitAt v))) =
      tsum (fun n : ℕ => modeAt p.angle n ((starRingEnd ℂ) (unitAt v))) := by
    rw [Complex.conj_tsum]
    simp only [map_div₀,map_pow,Complex.conj_ofReal]
  rw [e]

theorem exteriorMap_trace (p : MixedWall) (v : ℝ) :
    closedExteriorMap p (unitExteriorPoint v) = boundaryPoint p v := by
  let a := Complex.arg (Circle.exp v)
  have ha : -Real.pi < a := Complex.neg_pi_lt_arg _
  have hb : a ≤ Real.pi := Complex.arg_le_pi _
  have hunit : unitExteriorPoint a = unitExteriorPoint v := by
    apply Subtype.ext
    simpa [unitExteriorPoint, circleMap, a, Circle.coe_exp] using
      congrArg (fun z : Circle => (z:ℂ)) (Circle.exp_arg (Circle.exp v))
  rw [← hunit, ← point_exp p v]
  change closedExteriorMap p (unitExteriorPoint a) = boundaryPoint p a
  by_cases h : 0 ≤ a
  · exact trace_half p ⟨a,h,hb⟩
  · have H := trace_half p ⟨-a,by linarith,by linarith⟩
    have hn := trace_neg p (-a)
    rw [neg_neg] at hn
    rw [hn,H, ← (boundary_regularity p).2.2.2,neg_neg]

end ConstrainedGinibre.Stage2.Proofs.Trace
end
