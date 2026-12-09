module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Cap
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Stage 9. RateChart. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.RateChart

open Real
open Cap (arc cap)
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)

def D (x : ℝ) := 2-cap x/Real.pi
def R (x : ℝ) := 1/Real.sqrt (D x)
def K (x : ℝ) := arc x/Real.pi
def W (x : ℝ) := x/R x + R x*(arc x)^3/Real.pi
def V (x : ℝ) := 1/R x - 2*x*R x*K x - R x^3*(K x)^2*(arc x)^2
def M (x : ℝ) := (2/3:ℝ)*((3-R x^2)*W x-2*R x*x)
def E (x : ℝ) := -Real.log (R x)+W x/3*((6-R x^2)*W x-5*R x*x)

theorem arc_left {x : ℝ} (hx : x ≤ -1) : arc x = 0 := Real.sqrt_eq_zero_of_nonpos
  (by nlinarith [mul_nonneg (by linarith : 0 ≤ -x-1) (by linarith : 0 ≤ -x+1)])
theorem arc_right {x : ℝ} (hx : 1 ≤ x) : arc x = 0 := Real.sqrt_eq_zero_of_nonpos
  (by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : 0 ≤ x+1)])
theorem D_left {x : ℝ} (hx : x ≤ -1) : D x = 1 := by
  change 2-(Real.arccos x-x*arc x)/Real.pi = 1
  rw [arc_left hx,Real.arccos_of_le_neg_one hx];field_simp [Real.pi_ne_zero];ring
theorem D_right {x : ℝ} (hx : 1 ≤ x) : D x = 2 := by
  change 2-(Real.arccos x-x*arc x)/Real.pi = 2
  simp [arc_right hx,Real.arccos_of_one_le hx]

theorem patch {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ x : ℝ, x ≠ -1 → x ≠ 1 → HasDerivAt f (g x) x) (a : ℝ) : HasDerivAt f (g a) a := by
  have he (c : ℝ) : ∀ᶠ x in 𝓝[≠] a, x ≠ c := by
    by_cases ha : a = c
    · subst c;exact self_mem_nhdsWithin
    · exact mem_nhdsWithin_of_mem_nhds (eventually_ne_nhds ha)
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (fun x => slope f a x) _ _
  simp only [slope_def_field]
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun _ => (1:ℝ))
  · filter_upwards [he (-1),he 1] with x hx hx'
    exact (hd x hx hx').sub_const _
  · exact .of_forall fun x => (hasDerivAt_id x).sub_const a
  · exact .of_forall fun _ => one_ne_zero
  · simpa using ((hf.tendsto a).sub_const (f a)).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · simpa using ((tendsto_id (x:=𝓝 a)).sub_const a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
  · simpa using (hg.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))

theorem arc_cont : Continuous arc := by unfold arc;fun_prop
theorem D_cont : Continuous D := by unfold D cap; fun_prop
theorem dD (x : ℝ) : HasDerivAt D (2*K x) x := by
  apply patch D_cont (continuous_const.mul (arc_cont.div_const _)) _ x
  intro z hl hr
  rcases lt_or_gt_of_ne hl with h | h
  · have he : D =ᶠ[𝓝 z] (fun _ => 1) := (gt_mem_nhds h).mono fun _ hz => D_left hz.le
    simpa [K,arc_left h.le] using (hasDerivAt_const z (1:ℝ)).congr_of_eventuallyEq he
  rcases lt_or_gt_of_ne hr with h' | h'
  · apply (((Cap.cap_deriv ⟨h,h'⟩).div_const Real.pi).const_sub (2:ℝ)).congr_deriv
    change -(-2*arc z/Real.pi) = 2*(arc z/Real.pi)
    ring
  · have he : D =ᶠ[𝓝 z] (fun _ => 2) := (lt_mem_nhds h').mono fun _ hz => D_right hz.le
    simpa [K,arc_right h'.le] using (hasDerivAt_const z (2:ℝ)).congr_of_eventuallyEq he

theorem dcube (x : ℝ) : HasDerivAt (fun z => arc z^3) (-3*x*arc x) x := by
  apply patch (f := fun z => arc z^3) (g := fun z => -3*z*arc z) (arc_cont.pow 3) ((continuous_const.mul continuous_id).mul arc_cont) _ x
  intro z hl hr
  rcases lt_or_gt_of_ne hl with h | h
  · have he : (fun z => arc z^3) =ᶠ[𝓝 z] (fun _ => 0) := (gt_mem_nhds h).mono fun _ hz => by simp [arc_left hz.le]
    simpa [arc_left h.le] using (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq he
  rcases lt_or_gt_of_ne hr with h' | h'
  · have hpos := Real.sqrt_pos.mp (Cap.arc_pos ⟨h,h'⟩)
    have hD := (((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).pow 2)).sqrt hpos.ne').pow 3
    apply hD.congr_deriv
    change 3*arc z^(3-1)*((0-2*z^(2-1)*1)/(2*arc z)) = _
    field_simp [(Cap.arc_pos ⟨h,h'⟩).ne'] <;> ring
  · have he : (fun z => arc z^3) =ᶠ[𝓝 z] (fun _ => 0) := (lt_mem_nhds h').mono fun _ hz => by simp [arc_right hz.le]
    simpa [arc_right h'.le] using (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq he

theorem D_bounds (x : ℝ) : 1 ≤ D x ∧ D x ≤ 2 := by
  have hm : Monotone D := monotone_of_deriv_nonneg (fun z => (dD z).differentiableAt) (fun z => by
    rw [(dD z).deriv]; exact mul_nonneg (by norm_num) (div_nonneg (Real.sqrt_nonneg _) Real.pi_pos.le))
  constructor
  · by_cases hl : x ≤ -1
    · exact (D_left hl).ge
    · simpa only [D_left (le_refl (-1:ℝ))] using hm (le_of_not_ge hl)
  · by_cases hr : 1 ≤ x
    · exact (D_right hr).le
    · simpa only [D_right (le_refl (1:ℝ))] using hm (le_of_not_ge hr)

theorem posR (x : ℝ) : 0 < R x := one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [(D_bounds x).1]))
theorem sqR (x : ℝ) : R x^2*D x=1 := by
  have hp : 0 < D x := by linarith [(D_bounds x).1]
  simp [R,div_pow,Real.sq_sqrt hp.le,hp.ne']
theorem boundsR (x : ℝ) : 1/2 ≤ R x^2 ∧ R x^2 ≤ 1 := by
  have h := D_bounds x
  have he := sqR x
  have hn := sq_nonneg (R x)
  constructor <;> nlinarith only [mul_nonneg hn (sub_nonneg.mpr h.1),mul_nonneg hn (sub_nonneg.mpr h.2),he]

theorem dR (x : ℝ) : HasDerivAt R (-(R x^3)*K x) x := by
  have hp : 0 < D x := by linarith [(D_bounds x).1]
  unfold R
  simp only [one_div]
  apply (((dD x).sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').congr_deriv
  field_simp [(Real.sqrt_pos.mpr hp).ne'] <;> ring

theorem dW (x : ℝ) : HasDerivAt W (V x) x := by
  apply (((hasDerivAt_id x).div (dR x) (posR x).ne').add (((dR x).mul (dcube x)).div_const Real.pi)).congr_deriv
  unfold V K
  simp only [id_eq,Pi.pow_apply]
  field_simp [(posR x).ne',Real.pi_ne_zero] <;> ring

theorem dM (x : ℝ) : HasDerivAt M (2*(1-R x^2)*V x) x := by
  apply (((((dR x).pow 2).const_sub 3).mul (dW x)).sub (((dR x).const_mul 2).mul (hasDerivAt_id x))).const_mul (2/3:ℝ) |>.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,id_eq]
  unfold V W K
  field_simp [(posR x).ne',Real.pi_ne_zero] <;> ring

theorem dE (x : ℝ) : HasDerivAt E (2*M x*V x) x := by
  have hh := (((dR x).log (posR x).ne').neg).add <| ((dW x).div_const 3).mul
    (((((dR x).pow 2).const_sub 6).mul (dW x)).sub (((dR x).const_mul 5).mul (hasDerivAt_id x)))
  apply hh.congr_deriv
  simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.div_apply,id_eq]
  unfold M V W K
  by_cases hx : x ∈ Ioo (-1:ℝ) 1
  · have hs : arc x^2=1-x^2 := Real.sq_sqrt (Real.sqrt_pos.mp (Cap.arc_pos hx)).le
    field_simp [(posR x).ne',Real.pi_ne_zero]
    linear_combination -3*R x^4*Real.pi^2*arc x*hs
  · have he : arc x = 0 := by
      by_cases hl : x ≤ -1
      · exact arc_left hl
      · exact arc_right (le_of_not_gt (fun hr => hx ⟨lt_of_not_ge hl,hr⟩))
    rw [he];field_simp [(posR x).ne',Real.pi_ne_zero] <;> ring

end ConstrainedGinibre.Stage9.Proofs.RateChart
end
