module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateFunctions

/-! Stage 9. Variations. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Variations

open RateChart RateFunctions

theorem tangent (a b : ℝ) :
    fullRate b - b^2 - (fullRate a - a^2) ≤ 2*(M (I a)-a)*(b-a) := by
  let F (x : ℝ) := fullRate x-x^2
  let g (x : ℝ) := 2*(M (I x)-x)
  have hf (x : ℝ) : HasDerivAt F (g x) x := by
    apply ((rate_deriv x).sub ((hasDerivAt_id x).pow 2)).congr_deriv
    change _ = 2*(M (I x)-x);simp;ring
  have hg (x : ℝ) : HasDerivAt g (2*(2*(1-R (I x)^2)-1)) x :=
    ((moment_deriv x).sub (hasDerivAt_id x)).const_mul _
  have hm : Antitone g := antitone_of_deriv_nonpos (fun x => (hg x).differentiableAt) (fun x => by
    rw [(hg x).deriv];linarith [(boundsR (I x)).1])
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have point {x y : ℝ} (h : x < y) : ∃ c ∈ Ioo x y, g c*(y-x) = F y-F x := by
    obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope F g h hc.continuousOn (fun z _ => hf z)
    exact ⟨c,hc',(eq_div_iff (sub_pos.mpr h).ne').mp he⟩
  change F b-F a ≤ g a*(b-a)
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c,hc',he⟩ := point h
    rw [← he];exact mul_le_mul_of_nonneg_right (hm hc'.1.le) (sub_nonneg.mpr h.le)
  · simp
  · obtain ⟨c,hc',he⟩ := point h
    have := mul_le_mul_of_nonneg_right (hm hc'.2.le) (sub_nonneg.mpr h.le)
    linarith

theorem fullRate_translation_bounds (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (a h : ℝ) :
    2*h*fullFirstMoment (a+h)-h^2 ≤ fullRate (a+h)-fullRate a ∧
      fullRate (a+h)-fullRate a ≤ 2*h*fullFirstMoment a+h^2 := by
  have hu := tangent a (a+h)
  have hl := tangent (a+h) a
  rw [moment_eq ap kernel weyl removal] at hu hl
  constructor <;> nlinarith only [hu,hl]

end ConstrainedGinibre.Stage9.Proofs.Variations
end
