module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapLogFormula
public import ConstrainedGinibre.Stage2.Frozen.LogRatioBranch
public import Mathlib.Tactic

/-! Proofs for the Analytic results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Analytic

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w
local notation "Lform" => fun (α : OpenAngle) (w : ℂ) =>
  Complex.log (1 - unitAt (-(α : ℝ)) / w) - Complex.log (1 - unitAt (α : ℝ) / w)

theorem exterior_open : IsOpen openExterior := isOpen_lt continuous_const continuous_norm

theorem exterior_ne {z : ℂ} (h : z ∈ openExterior) : z ≠ 0 := by
  intro hz
  have h' : 1 < ‖z‖ := h
  norm_num [hz] at h'

private theorem schwarz_star (p : MixedWall) (w : ℂ) :
    Hform p (star w) = star (Hform p w) := by
  have e (v : ℝ) : boundaryX p (-v) = boundaryX p v := by simp [boundaryX]
  let f := fun v : ℝ => kernelAt w v * (boundaryX p v : ℂ)
  have h (v : ℝ) : kernelAt (star w) v * (boundaryX p v : ℂ) = (starRingEnd ℂ) (f (-v)) := by
    simp only [f, e, Complex.star_def, map_mul, map_div₀, map_add, map_sub, Complex.conj_ofReal,
      conj_circleMap_zero, neg_neg]
  dsimp only
  simp_rw [h]
  rw [intervalIntegral.intervalIntegral_conj, intervalIntegral.integral_comp_neg, neg_neg]
  simp only [Complex.star_def, map_mul, map_div₀, map_one, map_ofNat, Complex.conj_ofReal]
  rfl

theorem analytic_schwarz_map (p : MixedWall) :
    AnalyticOnNhd ℂ (Hform p) openExterior ∧ AnalyticOnNhd ℂ (Fform p) openExterior ∧
    ∀ w ∈ openExterior, Hform p (star w) = star (Hform p w) ∧
      Fform p (star w) = star (Fform p w) := by
  have hf : AnalyticOnNhd ℂ (Fform p) openExterior := by
    intro w hw
    let f := fun z : ℂ => (p.radius:ℂ)*z + (p.constantTerm:ℂ) +
      ((p.strength*p.radius:ℝ):ℂ)*(((p.angle/Real.pi-1:ℝ):ℂ)/z - (Real.sin p.angle / Real.pi:ℝ)) +
      ((p.strength*p.radius:ℝ):ℂ)/(2*(Real.pi:ℂ)*Complex.I) *
        (z + z⁻¹ - 2*(Real.cos p.angle:ℂ)) * Lform p.angle z
    have hl := (logRatio_branch p.angle).1 w hw
    have ha : AnalyticAt ℂ f w := by
      dsimp only [f]
      fun_prop (disch := exact exterior_ne hw)
    apply ha.congr
    filter_upwards [exterior_open.mem_nhds hw] with z hz
    exact (exteriorMap_log_formula p ⟨z,hz⟩).symm
  refine ⟨?_, hf, ?_⟩
  · intro w hw
    have hlin : AnalyticAt ℂ (fun z : ℂ => (p.radius:ℂ)*(z-z⁻¹)) w := by
      fun_prop (disch := exact exterior_ne hw)
    apply ((hf w hw).sub hlin).congr
    filter_upwards with z
    change (p.radius:ℂ)*(z-z⁻¹) + Hform p z - (p.radius:ℂ)*(z-z⁻¹) = Hform p z
    ring
  · intro w _
    refine ⟨schwarz_star p w, ?_⟩
    change (p.radius:ℂ)*(star w-(star w)⁻¹) + Hform p (star w) = _
    rw [schwarz_star p w]
    change _ = star ((p.radius:ℂ)*(w-w⁻¹) + Hform p w)
    simp only [Complex.star_def, map_mul, map_add, map_sub, map_inv₀, Complex.conj_ofReal]

end ConstrainedGinibre.Stage2.Proofs.Analytic
end
