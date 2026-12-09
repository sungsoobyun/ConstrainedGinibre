module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.EndpointLift
public import ConstrainedGinibre.Stage9.Proofs.GapJet

/-! Stage 9. Regularity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Regularity

open RateChart RateFunctions RateJet EndpointLift
theorem fail (e : ℝ) (he : e = -1 ∨ e=1) : ¬ ContDiffAt ℝ 4 fullRate (W e) := by
  intro h
  have h1 : ContDiffAt ℝ 3 (deriv fullRate) (W e) := h.derivWithin (by norm_num)
  have h2 : ContDiffAt ℝ 2 (deriv (deriv fullRate)) (W e) := h1.derivWithin (by norm_num)
  have h3 : ContDiffAt ℝ 1 (deriv (deriv (deriv fullRate))) (W e) := h2.derivWithin (by norm_num)
  rw [funext fun a => (d₁ a).deriv,funext fun a => (d₂ a).deriv,funext fun a => (d₃ a).deriv] at h3
  have hdiff : DifferentiableAt ℝ (fun x => F₃ (W e-e*x)) 0 := by
    have harg : DifferentiableAt ℝ (fun x : ℝ => W e-e*x) 0 := by fun_prop
    have ho : DifferentiableAt ℝ F₃ (W e-e*0) := by simpa using h3.differentiableAt (by norm_num)
    exact ho.comp 0 harg
  have hz : F₃ (W e)=0 := by
    have ha : Cap.arc e=0 := he.elim (fun hh => arc_left hh.le) (fun hh => arc_right hh.ge)
    simp [F₃,inv_W,ha]
  have hi := hdiff.isBigO_sub.mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [mul_zero,sub_zero,hz] at hi
  have hres := hi.sub (third_order e he)
  have hc : H e 0≠0 := by rw [Hzero];positivity [posR e]
  have hbad : (fun x : ℝ => Real.sqrt x) =O[𝓝[>] 0] (fun x : ℝ => x) := by
    apply (Asymptotics.isBigO_const_mul_left_iff hc).mp
    exact hres.congr_left (fun x => by change _-(_-_)=_; ring)
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0<x := self_mem_nhdsWithin
  have hsmall : (fun x : ℝ => x) =o[𝓝[>] 0] (fun x : ℝ => Real.sqrt x) := by
    apply (Asymptotics.isLittleO_iff_tendsto' (hpos.mono (fun x (hx : 0<x) hh => ((Real.sqrt_pos.mpr hx).ne' hh).elim))).mpr
    have ht := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rw [Real.sqrt_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    apply (eq_div_iff (Real.sqrt_pos.mpr hx).ne').mpr
    simpa [pow_two] using Real.sq_sqrt (le_of_lt hx)
  exact hsmall.not_isBigO ((hpos.mono fun x (hx : 0<x) => hx.ne').frequently) hbad

theorem fullRate_transition_regularity :
    ContDiff ℝ 3 fullRate ∧ ¬ ContDiffAt ℝ 4 fullRate (-1) ∧
      ¬ ContDiffAt ℝ 4 fullRate (Real.sqrt 2) := by
  refine ⟨three_smooth,?_,?_⟩
  · simpa only [GapJet.WL] using fail (-1) (Or.inl rfl)
  · simpa only [GapJet.WR,GapJet.b] using fail 1 (Or.inr rfl)

end ConstrainedGinibre.Stage9.Proofs.Regularity
end
