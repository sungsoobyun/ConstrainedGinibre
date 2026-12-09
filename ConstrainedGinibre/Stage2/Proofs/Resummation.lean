module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.LogRatioSineSeries
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffValues
public import Mathlib.Tactic

/-! Proofs for the Resummation results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Resummation

local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

private def sineCoeff (α : OpenAngle) (k : ℕ) : ℝ := Real.sin ((k:ℝ)*α) / (k:ℝ)

private theorem recurrence (α : OpenAngle) (n : ℕ) :
    cosineCoeff α (n+1) = ((if n=0 then (α:ℝ) else 0) + sineCoeff α n +
      sineCoeff α (n+2) - 2 * Real.cos α * sineCoeff α (n+1)) / Real.pi := by
  rcases n with _ | n
  · rw [(cosineCoeff_values α).2.1]
    simp [sineCoeff]
  · rw [(cosineCoeff_values α).2.2.2 _ (by omega)]
    simp only [sineCoeff, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.succ_ne_zero, ite_false,
      zero_add, Nat.cast_succ]
    congr 1
    ring_nf

theorem cosineCoeff_resummed (α : OpenAngle) (w : openExterior) :
    HasSum (fun n : ℕ => modeAt α n w)
      (((α : ℝ) : ℂ) / ((Real.pi : ℂ) * w) - (Real.sin α / Real.pi : ℝ) +
        ((w : ℂ) + (w : ℂ)⁻¹ - 2 * (Real.cos α : ℂ)) /
        (2 * (Real.pi : ℂ) * Complex.I) * exteriorLogRatio α w) := by
  let A := fun n : ℕ => (sineCoeff α n : ℂ) / (w:ℂ)^n
  let S := exteriorLogRatio α w / (2*Complex.I)
  have hw : (w:ℂ) ≠ 0 := by
    have H : 1 < ‖(w:ℂ)‖ := w.property
    intro h
    norm_num [h] at H
  have H : HasSum (fun n : ℕ => A (n+1)) S := by
    simpa only [A, sineCoeff, Complex.ofReal_div, Complex.ofReal_natCast, div_div] using
      logRatio_sine_series α w
  have H₀ : HasSum A S := by
    simpa [A, sineCoeff] using (hasSum_nat_add_iff 1 (f := A)).mp H
  have H₂ : HasSum (fun n : ℕ => A (n+2)) (S - A 1) := by
    apply (hasSum_nat_add_iff 1 (f := fun n => A (n+1))).mpr
    simpa using H
  have hδ := hasSum_ite_eq (0:ℕ) (((α:ℝ):ℂ)/(w:ℂ))
  have ht := (((hδ.add (H₀.mul_left (w:ℂ)⁻¹)).add (H₂.mul_left (w:ℂ))).sub
    (H.mul_left (2*(Real.cos α:ℂ)))).div_const (Real.pi:ℂ)
  convert ht using 1
  · funext n
    change (↑(cosineCoeff α (n+1)) : ℂ) / (w:ℂ)^(n+1) = _
    rw [recurrence]
    push_cast
    dsimp only [A]
    split_ifs with h <;> try subst n
    all_goals simp only [Nat.zero_add, pow_zero, pow_one, Complex.ofReal_zero]
    all_goals simp only [pow_succ, pow_add, pow_two, div_eq_mul_inv, mul_inv_rev]
    all_goals field_simp
    all_goals ring
  · dsimp [S,A,sineCoeff]
    push_cast
    field_simp
    ring

end ConstrainedGinibre.Stage2.Proofs.Resummation
end
