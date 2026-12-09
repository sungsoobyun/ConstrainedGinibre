module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.SchwarzFourierIntegral
public import ConstrainedGinibre.Stage2.Frozen.BoundaryXCoefficients
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffResummed
public import ConstrainedGinibre.Stage2.Frozen.ExteriorSeriesUniform
public import Mathlib.Tactic

/-! Proofs for the Expansion results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Expansion

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

theorem schwarz_series (p : MixedWall) (w : openExterior) :
    exteriorSchwarz p w = (p.constantTerm:ℂ) + (((1-p.strength)*p.radius:ℝ):ℂ) / (w:ℂ) +
      ((p.strength*p.radius:ℝ):ℂ) * tsum (fun n : ℕ => modeAt p.angle n (w:ℂ)) := by
  have h := (schwarz_fourier_integral p w).2
  have hX := boundaryX_coefficients p
  rw [hX.1] at h
  simp_rw [hX.2 _ (Nat.zero_lt_succ _)] at h
  have hsum := (exteriorSeries_uniform p.angle).1 ⟨(w:ℂ),(show 1 < ‖(w:ℂ)‖ from w.property).le⟩
  have hu := (Summable.of_norm hsum).hasSum.mul_left ((p.strength*p.radius:ℝ):ℂ)
  have H := (hasSum_ite_eq (0:ℕ) ((((1-p.strength)*p.radius:ℝ):ℂ)/(w:ℂ))).add hu
  have hval := h.unique (H.congr_fun (fun n => by
    dsimp only
    by_cases h0 : n=0
    · subst n
      simp
      ring
    · have hn : n.succ ≠ 1 := by omega
      simp only [ite_eq_right hn, ite_eq_right h0, zero_add, Complex.ofReal_mul, Nat.succ_eq_add_one]
      ring))
  linear_combination hval

theorem schwarz_extension (p : MixedWall) :
    Continuous (closedSchwarz p) ∧ Continuous (closedExteriorMap p) ∧
    ∀ w : openExterior, let v : closedExterior := ⟨w, (show 1 < ‖(w : ℂ)‖ from w.property).le⟩
      closedSchwarz p v = exteriorSchwarz p w ∧ closedExteriorMap p v = exteriorMap p w := by
  have hn (w : closedExterior) : (w:ℂ) ≠ 0 := by
    intro h
    have hw : 1 ≤ ‖(w:ℂ)‖ := w.property
    norm_num [h] at hw
  have hc : Continuous (fun w : closedExterior => tsum (fun n : ℕ => modeAt p.angle n (w:ℂ))) := by
    apply continuousOn_univ.mp
    have H' : ContinuousOn (fun w : ℂ => tsum (fun n : ℕ => modeAt p.angle n w)) closedExterior := by
      apply (exteriorSeries_uniform p.angle).2.continuousOn
      apply Frequently.of_forall
      intro n
      apply continuousOn_finsetSum
      intro k _
      exact continuousOn_const.div (continuous_id.pow _).continuousOn (fun w hw => pow_ne_zero _ (hn ⟨w,hw⟩))
    exact H'.comp continuous_subtypeVal.continuousOn (fun w _ => w.property)
  have hS : Continuous (closedSchwarz p) := by unfold closedSchwarz; fun_prop (disch := exact hn _)
  refine ⟨hS, ?_, ?_⟩
  · unfold closedExteriorMap
    fun_prop (disch := exact hn _)
  · intro w
    have h := schwarz_series p w
    constructor
    · exact h.symm
    · unfold closedExteriorMap exteriorMap
      rw [h]
      rfl

theorem exteriorMap_log_formula (p : MixedWall) (w : openExterior) :
    exteriorMap p w = (p.radius : ℂ) * w + (p.constantTerm : ℂ) +
      ((p.strength * p.radius : ℝ) : ℂ) *
        (((p.angle / Real.pi - 1 : ℝ) : ℂ) / w - (Real.sin p.angle / Real.pi : ℝ)) +
      ((p.strength * p.radius : ℝ) : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
        ((w : ℂ) + (w : ℂ)⁻¹ - 2 * (Real.cos p.angle : ℂ)) * exteriorLogRatio p.angle w := by
  rw [exteriorMap, schwarz_series, (cosineCoeff_resummed p.angle w).tsum_eq]
  push_cast
  ring

end ConstrainedGinibre.Stage2.Proofs.Expansion
end
