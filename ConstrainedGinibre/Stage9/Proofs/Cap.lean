module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Profiles
public import ConstrainedGinibre.Stage7.Proofs.Mass
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Stage 9. Cap. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Cap

open Real Profiles
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)

def cap (x : ℝ) := Real.arccos x - x*Real.sqrt (1-x^2)
def root (x : ℝ) := Real.sqrt (1-x)
def arc (x : ℝ) := Real.sqrt (1-x^2)

theorem arc_factor {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    arc x = root x * Real.sqrt (1+x) := by
  unfold arc root
  rw [← Real.sqrt_mul (sub_nonneg.mpr hx.2.le)];congr 1;ring

theorem arc_pos {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < arc x := by
  rw [arc_factor hx]; exact mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr hx.2)) (Real.sqrt_pos.mpr (by linarith [hx.1]))

theorem cap_deriv {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt cap (-2*arc x) x := by
  have hpos : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < 1+x by linarith [hx.1])]
  have ha := Real.hasDerivAt_arccos hx.1.ne' hx.2.ne
  have hs := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).sqrt hpos.ne')
  apply (ha.sub ((hasDerivAt_id x).mul hs)).congr_deriv
  change -(1/Real.sqrt (1-x^2)) - (1*Real.sqrt (1-x^2)+x*((0-2*x^(2-1)*1)/(2*Real.sqrt (1-x^2)))) = _
  unfold arc
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  norm_num [Real.sq_sqrt hpos.le]
  <;> ring

theorem cap_limit : Tendsto (fun x => cap x/root x^3) (𝓝[<] 1) (𝓝 (4*Real.sqrt 2/3)) := by
  have he : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hr {x : ℝ} (hx : x < 1) : 0 < root x := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  apply HasDerivAt.lhopital_zero_nhdsLT (f' := fun x => -2*arc x) (g' := fun x => -(3/2)*root x)
  · exact he.mono fun _ hx => cap_deriv hx
  · filter_upwards [he] with x hx
    have hd := ((((hasDerivAt_id x).const_sub (1:ℝ)).sqrt (sub_pos.mpr hx.2).ne').pow 3)
    apply hd.congr_deriv
    change 3*root x^(3-1)*(-1/(2*root x)) = _
    field_simp [(hr hx.2).ne'] <;> ring
  · exact he.mono fun x hx => mul_ne_zero (by norm_num) (hr hx.2).ne'
  · have hf : Continuous cap := by unfold cap;fun_prop
    simpa [cap] using (hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · have hf : Continuous (fun x => root x^3) := by unfold root;fun_prop
    simpa [root] using (hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
  · have hf : Continuous (fun x:ℝ => 4*Real.sqrt (1+x)/3) := by fun_prop
    have hh := (hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    change Tendsto _ _ (𝓝 (4*Real.sqrt (1+1)/3)) at hh
    rw [one_add_one_eq_two] at hh
    apply hh.congr'
    filter_upwards [he] with x hx
    rw [arc_factor hx];field_simp [(hr hx.2).ne'] <;> ring

theorem right_filter : Tendsto (fun q:QParam => (q:ℝ)) atTop (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.mpr ⟨q_right,Eventually.of_forall fun q => q.property.2⟩

theorem left_filter : Tendsto (fun q:QParam => -(q:ℝ)) atBot (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun q => ?_⟩
  · simpa only [neg_neg] using q_left.neg
  · change -(q:ℝ) < 1;linarith [q.property.1]

theorem error_limit {ι : Type*} {l : Filter ι} {x R : ι → ℝ} {R₀ : ℝ}
    (hx : ∀ i, x i ∈ Ioo (-1:ℝ) 1) (hl : Tendsto x l (𝓝 1)) (hR : Tendsto R l (𝓝 R₀)) :
    Tendsto (fun i => R i^2*arc (x i)^4/Real.pi/root (x i)^3) l (𝓝 0) := by
  have hroot := ((tendsto_const_nhds (x:=(1:ℝ))).sub hl).sqrt
  have hplus := ((tendsto_const_nhds (x:=(1:ℝ))).add hl).sqrt
  have ht := ((((hR.pow 2).mul hroot).mul (hplus.pow 4))).div_const Real.pi
  simp only [sub_self,Real.sqrt_zero,mul_zero,zero_mul,zero_div] at ht
  apply ht.congr; intro i
  rw [arc_factor (hx i)]
  change R i^2*root (x i)*Real.sqrt (1+x i)^4/Real.pi = _
  have hr : 0 < root (x i) := Real.sqrt_pos.mpr (sub_pos.mpr (hx i).2)
  field_simp [hr.ne',Real.pi_ne_zero] <;> ring

theorem wall_product (q : QParam) :
    qWall q*qRadius q*arc q = (q:ℝ)*arc q + qRadius q^2*arc q^4/Real.pi := by
  have h := (hard_parameter_identities q).1
  change qWall q*qRadius q-(q:ℝ) = qRadius q^2*Real.sin (Real.arccos q)^3/Real.pi at h
  rw [Real.sin_arccos] at h
  unfold arc
  linear_combination Real.sqrt (1-(q:ℝ)^2)*h

theorem bulk_mass (q : QParam) :
    (normalisedArea (hardBulk q)).toReal = (cap q-qRadius q^2*arc q^4/Real.pi)/Real.pi := by
  rw [Stage7.Proofs.Mass.bulk_value]
  change (Real.arccos q - qWall q*qRadius q*arc q)/Real.pi = _
  rw [wall_product];unfold cap arc;ring

end ConstrainedGinibre.Stage9.Proofs.Cap
end
