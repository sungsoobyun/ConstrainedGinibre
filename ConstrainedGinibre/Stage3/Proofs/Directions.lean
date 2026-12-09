module

public import ConstrainedGinibre.Stage3.Definitions
public import ConstrainedGinibre.Stage3.Proofs.Identification
public import ConstrainedGinibre.Stage3.Proofs.Orientation
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage3.Proofs.Directions

open Identification Orientation Potential

theorem map_derivative (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (p : MixedWall) (w : openExterior) (h : ℂ) :
    let z := exteriorMap p w
    fderiv ℝ (regularisedEffectivePotential p) z h =
      2*((wallDz p.time p.wall z + z - ((p.constantTerm:ℂ) + (p.radius:ℂ)*((w:ℂ)+(w:ℂ)⁻¹)))*h).re := by
  let z := exteriorMap p w
  have hc := (regularisedCauchy_identification ap kernel weyl removal p).2.2 w
  have he : regularisedCauchy p z = (p.constantTerm:ℂ) + (p.radius:ℂ)*((w:ℂ)+(w:ℂ)⁻¹)-z := by
    change z + _ = _ at hc
    linear_combination hc
  dsimp only
  rw [effective_derivative newton,he]
  dsimp only [z]
  ring_nf

theorem horizontal (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (p : MixedWall) (w : openExterior) (hw : (w:ℂ).im = 0) :
    fderiv ℝ (regularisedEffectivePotential p) (exteriorMap p w) 1 =
      2 * (wallG p (exteriorMap p w).re - p.constantTerm - p.radius*((w:ℂ).re+(w:ℂ).re⁻¹)) := by
  rw [map_derivative ap kernel weyl removal newton p w 1]
  have hre : ((w:ℂ).re:ℂ) = w := Complex.ext (by simp) (by simpa using hw.symm)
  have hi : ((w:ℂ)⁻¹).re = (w:ℂ).re⁻¹ := by conv_lhs => rw [← hre, ← Complex.ofReal_inv,Complex.ofReal_re]
  simp [wallG,wallDz,Complex.mul_re,hi]
  <;> ring


theorem regularisedEffectivePotential_vertical (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (p : MixedWall) (w : openExterior) :
    let z := exteriorMap p w
    fderiv ℝ (regularisedEffectivePotential p) z Complex.I =
      2 * p.radius * (w : ℂ).im * (1 - (‖(w : ℂ)‖ ^ 2)⁻¹) ∧
    (0 < z.im → 0 < fderiv ℝ (regularisedEffectivePotential p) z Complex.I) := by
  dsimp only
  have he : fderiv ℝ (regularisedEffectivePotential p) (exteriorMap p w) Complex.I =
      2*p.radius*(w:ℂ).im*(1-(‖(w:ℂ)‖^2)⁻¹) := by
    rw [map_derivative ap kernel weyl removal newton p w Complex.I]
    simp [wallDz,Complex.mul_re,Complex.mul_im,Complex.inv_im,Complex.normSq_eq_norm_sq]
    <;> ring
  refine ⟨he,fun hz => ?_⟩
  rw [he]
  have hw := (exteriorMap_halfPlane ap p w).2.mp hz
  have hn : 1 < ‖(w:ℂ)‖ := w.property
  have hr := Basic.radius_pos p
  have hs : 1 < ‖(w:ℂ)‖^2 := by nlinarith [sq_nonneg (‖(w:ℂ)‖-1)]
  exact mul_pos (mul_pos (by linarith) hw) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs))

end ConstrainedGinibre.Stage3.Proofs.Directions
end
