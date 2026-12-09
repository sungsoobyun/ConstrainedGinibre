module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Trace

open Basic

def incl (w : openExterior) : closedExterior := ⟨w, (show 1 < ‖(w : ℂ)‖ from w.property).le⟩

theorem continuous_wall (p : MixedWall) : Continuous (wallDz p.time p.wall) := by
  unfold wallDz
  fun_prop

theorem unit_sum (v : ℝ) : circleMap (0 : ℂ) 1 v + (circleMap (0 : ℂ) 1 v)⁻¹ =
    ((2 * Real.cos v : ℝ) : ℂ) := by
  rw [show (circleMap (0 : ℂ) 1 v)⁻¹ = circleMap 0 1 (-v) by simp [circleMap, Complex.exp_neg, neg_mul]]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, circleMap_zero_re, circleMap_zero_im, one_mul, Real.cos_neg, Real.sin_neg, add_neg_cancel, two_mul]

theorem boundary_match (p : MixedWall) (v : ℝ) : exteriorCauchyValue p (unitExteriorPoint v) (boundaryPoint p v) =
    wallDz p.time p.wall (boundaryPoint p v) := by
  have h := (wallG_boundaryX p v).2
  unfold wallG at h
  unfold exteriorCauchyValue
  change _ + _ * (circleMap (0 : ℂ) 1 v + (circleMap (0 : ℂ) 1 v)⁻¹) - _ = _
  rw [unit_sum]
  apply Complex.ext <;> simp [wallDz, boundaryPoint, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_cos] <;> linarith


theorem exteriorCauchy_trace (p : MixedWall) (v : ℝ) :
    let η := circleMap (0 : ℂ) 1 v
    let b := boundaryPoint p v
    exteriorCauchyValue p η b = wallDz p.time p.wall b ∧
    Tendsto (fun w : openExterior => exteriorCauchyValue p w (exteriorMap p w))
      (comap (fun w : openExterior => (w : ℂ)) (𝓝 η)) (𝓝 (wallDz p.time p.wall b)) := by
  refine ⟨boundary_match p v, ?_⟩
  let L := comap (fun w : openExterior => (w : ℂ)) (𝓝 (circleMap (0 : ℂ) 1 v))
  have hw : Tendsto (fun w : openExterior => (w : ℂ)) L (𝓝 (circleMap (0 : ℂ) 1 v)) := tendsto_comap
  have hc : Tendsto incl L (𝓝 (unitExteriorPoint v)) := tendsto_subtype_rng.mpr hw
  have hf := ((schwarz_extension p).2.1.tendsto (unitExteriorPoint v)).comp hc
  have hF : Tendsto (exteriorMap p) L (𝓝 (boundaryPoint p v)) := by
    simpa only [Function.comp_def, incl, (schwarz_extension p).2.2, exteriorMap_trace] using hf
  have hn : circleMap (0 : ℂ) 1 v ≠ 0 := by simp [circleMap]
  rw [← boundary_match p v]
  exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (hw.add (hw.inv₀ hn)))).sub hF

end ConstrainedGinibre.Stage3.Proofs.Trace
end
