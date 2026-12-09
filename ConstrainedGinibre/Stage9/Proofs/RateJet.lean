module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateFunctions

/-! Stage 9. RateJet. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.RateJet

open RateFunctions RateChart

def F₁ (a : ℝ) := 2*M (I a)
def F₂ (a : ℝ) := 4*(1-R (I a)^2)
def F₃ (a : ℝ) := 8*R (I a)^4*Cap.arc (I a)/(Real.pi*V (I a))

theorem d₁ (a : ℝ) : HasDerivAt fullRate (F₁ a) a := rate_deriv a
theorem d₂ (a : ℝ) : HasDerivAt F₁ (F₂ a) a := by
  apply ((moment_deriv a).const_mul 2).congr_deriv
  unfold F₂;ring
theorem d₃ (a : ℝ) : HasDerivAt F₂ (F₃ a) a := by
  have h := ((((hasDerivAt_const a (1:ℝ)).sub (((dR (I a)).comp a (dI a)).pow 2))).const_mul 4)
  apply h.congr_deriv
  unfold F₃ K;simp only [Function.comp_apply];ring
theorem cont_V : Continuous V := by
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun x => (dR x).continuousAt
  have hK : Continuous K := arc_cont.div_const _
  have hA := arc_cont
  have hn : ∀ x, R x ≠ 0 := fun x => (posR x).ne'
  unfold V;fun_prop (disch := assumption)
theorem cont₃ : Continuous F₃ := by
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun x => (dR x).continuousAt
  unfold F₃
  exact (((continuous_const.mul ((hR.comp inv_cont).pow 4)).mul (arc_cont.comp inv_cont)).div
    (continuous_const.mul (cont_V.comp inv_cont)) (fun _ => mul_ne_zero Real.pi_ne_zero (speed_pos _).ne'))
theorem three_smooth : ContDiff ℝ 3 fullRate := by
  have h2 : ContDiff ℝ 1 F₂ := contDiff_one_iff_deriv.mpr ⟨fun a => (d₃ a).differentiableAt,
    (funext fun a => (d₃ a).deriv) ▸ cont₃⟩
  have h1 : ContDiff ℝ (1+1) F₁ := contDiff_succ_iff_deriv.mpr ⟨fun a => (d₂ a).differentiableAt,
    by simp, (funext fun a => (d₂ a).deriv) ▸ h2⟩
  exact contDiff_succ_iff_deriv.mpr ⟨fun a => (d₁ a).differentiableAt, by simp,
    (funext fun a => (d₁ a).deriv) ▸ h1⟩
theorem third_eq : iteratedDeriv 3 fullRate = F₃ := by
  rw [show 3=2+1 by rfl,iteratedDeriv_succ,show 2=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,
    funext fun a => (d₁ a).deriv,funext fun a => (d₂ a).deriv,funext fun a => (d₃ a).deriv]

end ConstrainedGinibre.Stage9.Proofs.RateJet
end
