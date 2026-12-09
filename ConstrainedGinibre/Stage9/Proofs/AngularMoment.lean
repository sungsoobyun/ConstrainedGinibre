module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Basic
public import ConstrainedGinibre.Stage9.Proofs.Moment

/-! Stage 9. AngularMoment. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.AngularMoment

open Basic
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos)

theorem radius_le (q : QParam) : qRadius q ≤ 1 := by
  let α := (qAngle q : ℝ)
  have h := (sine_tail_identity α (qAngle_spec q).1).2
  have hq := (qAngle_spec q).2
  change Real.cos α = (q:ℝ) at hq
  rw [hq] at h
  obtain ⟨-,hi⟩ := hard_parameter_identities q
  change (qRadius q^2)⁻¹ = 2-(α-(q:ℝ)*Real.sin α)/Real.pi at hi
  have hr := qRadius_pos q
  have hden : 1 ≤ 2-(α-(q:ℝ)*Real.sin α)/Real.pi := by
    have : (α - (q:ℝ)*Real.sin α)/Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (by linarith)
    linarith
  rw [← hi, ← one_div] at hden
  have hb := (le_div_iff₀ (sq_pos_of_pos hr)).mp hden
  nlinarith only [hb,sq_nonneg (qRadius q-1)]

theorem angular_integral (α : ℝ) :
    Real.sin α+(Real.pi-α)*Real.cos α-(Real.sin α)^3/3 =
      (∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) := by
  let F (v:ℝ) := -(Real.sin v+(Real.pi-v)*Real.cos v-(Real.sin v)^3/3)
  have hd (v:ℝ) : HasDerivAt F (Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) v := by
    apply ((((Real.hasDerivAt_sin v).add (((hasDerivAt_const v Real.pi).sub (hasDerivAt_id v)).mul
      (Real.hasDerivAt_cos v))).sub (((Real.hasDerivAt_sin v).pow 3).div_const 3)).neg).congr_deriv
    simp only [Pi.sub_apply,id_eq]
    ring
  have hc : Continuous (fun v => Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable ..)]
  simp [F]

theorem tail_pos {α : ℝ} (ha : α ∈ Ioo 0 Real.pi) :
    0 < ∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v) := by
  apply intervalIntegral.integral_pos ha.2 (by fun_prop)
  · intro v hv
    rcases lt_or_eq_of_le hv.2 with hv' | rfl
    · have ht := ha.1.trans hv.1
      exact mul_nonneg (Real.sin_pos_of_pos_of_lt_pi ht hv').le (sine_tail_identity v ⟨ht,hv'⟩).2.le
    · simp
  · exact ⟨α,left_mem_Icc.mpr ha.2.le,mul_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) (sine_tail_identity α ha).2⟩

theorem angular_value (q : QParam) :
    (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ)) =
    2*qRadius q/Real.pi*(Real.sin (Real.arccos q)+(Real.pi-Real.arccos q)*Real.cos (Real.arccos q)-
    qRadius q^2*Real.sin (Real.arccos q)^3/3) := by
  let R := qRadius q
  let α := (qAngle q : ℝ)
  have h := (hard_parameter_identities q).1
  change qWall q*R-(q:ℝ) = R^2*(Real.sin α)^3/Real.pi at h
  have hw : qWall q = R*((2-α/Real.pi)*Real.cos α+Real.sin α/Real.pi) := by
    rw [(qParam_eq_angular q).2]; dsimp [R,α]
    rw [(qParam_eq_angular q).1]; simp [angularWall,hardStrength] <;> first | left; ring | ring
  have hc : Real.cos α = (q:ℝ) := (qAngle_spec q).2
  change (2/3:ℝ)*((3-R^2)*qWall q-2*R*(q:ℝ)) = 2*R/Real.pi*(Real.sin α+(Real.pi-α)*Real.cos α-R^2*Real.sin α^3/3)
  rw [hc] at hw ⊢
  field_simp [Real.pi_ne_zero] at h hw ⊢
  linear_combination 3*hw - R*h

theorem mixedMoment_angular (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    let α := Real.arccos (q:ℝ)
    let R := qRadius q
    fullFirstMoment (qWall q) = 2*R/Real.pi*
      (Real.sin α+(Real.pi-α)*Real.cos α-R^2*(Real.sin α)^3/3) ∧
    Real.sin α+(Real.pi-α)*Real.cos α-(Real.sin α)^3/3 =
      (∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) ∧
    (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v))
        ≤ fullFirstMoment (qWall q) ∧
    0 < (2*R/Real.pi)*(∫ v in α..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v)) := by
  dsimp only
  rw [Moment.mixed_value ap kernel weyl removal]
  let α := Real.arccos (q:ℝ)
  have ha : α ∈ Ioo 0 Real.pi := (qAngle_spec q).1
  have hc : Real.cos α = (q:ℝ) := (qAngle_spec q).2
  have hR := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
  have hsin := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hid := angular_value q
  have hint := angular_integral α
  have hpos := tail_pos ha
  refine ⟨hid,hint,?_,mul_pos (by positivity) hpos⟩
  rw [hid,← hint]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := radius_le q
  nlinarith only [mul_nonneg (show 0 ≤ 1-qRadius q^2 by nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+qRadius q)]) (pow_nonneg hsin.le 3)]

end ConstrainedGinibre.Stage9.Proofs.AngularMoment
end
