module

public import ConstrainedGinibre.Stage7.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage2.Proofs.Boundary
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Stage 7. Integration. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage7.Proofs.Integration

open Real
open scoped Interval

def logSine (α θ : ℝ) : ℝ :=
  Real.log |Real.sin ((θ + α)/2) / Real.sin ((θ - α)/2)|

theorem junction_eq (α : OpenAngle) (θ : ℝ) :
    junctionTerm α θ = (Real.cos θ - Real.cos α) * logSine α θ := by
  unfold junctionTerm logSine
  split_ifs with h
  · simp [h]
  · rfl

theorem deriv_logSine (α : OpenAngle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (α:ℝ)) :
    HasDerivAt (logSine α) (Real.sin α / (Real.cos θ - Real.cos α)) θ := by
  let u := (θ+(α:ℝ))/2
  let v := (θ-(α:ℝ))/2
  have hu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi (by dsimp [u]; linarith [hθ.1,α.property.1])
    (by dsimp [u]; linarith [hθ.2,α.property.2])
  have hv : Real.sin v < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by dsimp [v]; linarith [hθ.2])
    (by dsimp [v]; linarith [hθ.1,α.property.2,Real.pi_pos])
  have hD : Real.cos θ - Real.cos α = -2 * Real.sin u * Real.sin v := Real.cos_sub_cos _ _
  have hS : Real.sin α = Real.sin u * Real.cos v - Real.cos u * Real.sin v := by
    rw [← Real.sin_sub]; congr 1; dsimp [u,v]; ring
  have h1 := (((hasDerivAt_id θ).add_const (α:ℝ)).div_const 2).sin
  have h2 := (((hasDerivAt_id θ).sub_const (α:ℝ)).div_const 2).sin
  have hh := ((h1.div h2 hv.ne).log (div_ne_zero hu.ne' hv.ne))
  rw [show logSine α = fun y => Real.log (Real.sin ((y+α)/2) / Real.sin ((y-α)/2)) by funext y; exact Real.log_abs _]
  apply hh.congr_deriv
  change (Real.cos u * (1/2) * Real.sin v - Real.sin u * (Real.cos v * (1/2))) /
    Real.sin v ^ 2 / (Real.sin u / Real.sin v) = _
  rw [hD,hS]
  field_simp [hu.ne',hv.ne]
  <;> ring

/-- Continuous extension of the boundary term in the logarithmic integration by parts. -/
def boundaryTerm (α : OpenAngle) (θ : ℝ) := (Real.cos θ - Real.cos α) * junctionTerm α θ / 2

theorem junction_cont (α : OpenAngle) : Continuous (junctionTerm α) :=
  Stage2.Proofs.Boundary.continuous_junctionTerm.comp
    (f := fun x : ℝ => (α,x)) (continuous_const.prodMk continuous_id)

theorem boundary_cont (α : OpenAngle) : Continuous (boundaryTerm α) :=
  ((Real.continuous_cos.sub continuous_const).mul (junction_cont α)).div_const 2

theorem endpoints (α : OpenAngle) : boundaryTerm α 0 = 0 ∧ boundaryTerm α α = 0 := by
  constructor
  · have h : Real.sin ((α:ℝ)/2) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith [α.property.1]) (by linarith [α.property.2,Real.pi_pos])).ne'
    simp [boundaryTerm,junction_eq,logSine,neg_div,Real.sin_neg,h]
  · simp [boundaryTerm]

theorem endpoint_limits (α : OpenAngle) :
    Tendsto (boundaryTerm α) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (boundaryTerm α) (𝓝[<] (α:ℝ)) (𝓝 0) := by
  constructor
  · simpa only [(endpoints α).1] using ((boundary_cont α).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · simpa only [(endpoints α).2] using ((boundary_cont α).continuousAt (x := (α:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (α:ℝ)))

theorem junction_integral (α : OpenAngle) :
    (∫ θ in (0:ℝ)..(α:ℝ), junctionTerm α θ * Real.sin θ) =
      Real.sin α / 2 * (Real.sin α - α * Real.cos α) := by
  let P (x : ℝ) := Real.sin α / 2 * (Real.sin x - x * Real.cos α) - boundaryTerm α x
  have hc : Continuous P := (continuous_const.mul (Real.continuous_sin.sub (continuous_id.mul continuous_const))).sub (boundary_cont α)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (α:ℝ)) :
      HasDerivAt P (junctionTerm α x * Real.sin x) x := by
    have hC := (Real.hasDerivAt_cos x).sub_const (Real.cos α)
    have hb := ((hC.mul (hC.mul (deriv_logSine α hx))).div_const 2)
    have he : Real.cos x - Real.cos α ≠ 0 := sub_ne_zero.mpr ((Real.strictAntiOn_cos
      (show x ∈ Icc 0 Real.pi from ⟨hx.1.le,(hx.2.trans α.property.2).le⟩) (Ioo_subset_Icc_self α.property) hx.2).ne')
    have hp := ((((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul_const (Real.cos α))).const_mul (Real.sin α/2)).sub hb)
    simp only [P,boundaryTerm,junction_eq]
    apply hp.congr_deriv
    dsimp
    field_simp [he] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le α.property.1.le hc.continuousOn hd
    (((junction_cont α).mul Real.continuous_sin).intervalIntegrable _ _)
  simpa [P,(endpoints α).1,(endpoints α).2] using h

end ConstrainedGinibre.Stage7.Proofs.Integration
end
