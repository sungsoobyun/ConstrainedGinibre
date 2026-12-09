module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Reflection
public import Mathlib.Analysis.Calculus.LHopital

/-! Stage 9. Tip. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Tip

open Stage4.Proofs.Levels

theorem peak_quot (q : QParam) :
    let p := (peakPoint q : ℝ)
    Tendsto (fun x => (peakHeight q - hardHeight q x)/(x-p)^2) (𝓝[≠] p)
      (𝓝 (-deriv (deriv (hardHeight q)) p / 2)) := by
  let p := (peakPoint q : ℝ)
  let H := hardHeight q
  have h0 : deriv H p = 0 := (peakPoint_spec q _).2 rfl
  obtain ⟨hD,-⟩ := height_hasDerivAt_deriv_neg q (peakPoint q).property
  have hder : HasDerivAt (deriv H) (deriv (deriv H) p) p := hD.differentiableAt.hasDerivAt
  have hdiff : ∀ᶠ x in 𝓝[≠] p, DifferentiableAt ℝ H x := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (peakPoint q).property.1 (peakPoint q).property.2)] with x hx
    exact (height_hasDerivAt q ⟨hx.1,hx.2.trans q.property.2⟩ hx.2.ne).differentiableAt
  have h := hasDerivAt_iff_tendsto_slope.mp hder
  change Tendsto (fun x => slope (deriv H) p x) (𝓝[≠] p) _ at h
  simp only [slope_def_field,h0,sub_zero] at h
  have hn : Tendsto (fun x => -deriv H x/(2*(x-p))) (𝓝[≠] p) (𝓝 (-deriv (deriv H) p/2)) := by
    apply (h.neg.div_const 2).congr
    intro x
    simp only [Pi.neg_apply,Pi.div_apply,div_eq_mul_inv,mul_inv_rev]
    ring
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => -deriv H x) (g' := fun x => 2*(x-p))
  · filter_upwards [hdiff] with x hx
    simpa only [Pi.sub_def,H,zero_sub] using (hasDerivAt_const x (peakHeight q)).sub hx.hasDerivAt
  · apply Eventually.of_forall; intro x
    convert (((hasDerivAt_id x).sub_const p).pow 2) using 1 <;> simp [Pi.pow_def,p]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)
  · have ht := (tendsto_const_nhds (x := peakHeight q)).sub ((height_cont q).tendsto p)
    simpa only [peak_value,sub_self,p] using ht.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
  · have hh := ((tendsto_id (x := 𝓝 p)).sub_const p).pow 2
    simpa using hh.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
  · exact hn

theorem wallDensity_upper_tip (q : QParam) :
    let b := peakHeight q
    let d := deriv (deriv (hardHeight q)) (peakPoint q : ℝ)
    d < 0 ∧ (wallDensity q ~[𝓝[<] b]
      (fun y : ℝ => 2*qRadius q/Real.pi * Real.sqrt (2*(b-y)/(-d)))) := by
  let b := peakHeight q
  let p := (peakPoint q : ℝ)
  let d := deriv (deriv (hardHeight q)) p
  have hd : d < 0 := by
    obtain ⟨h,hn⟩ := height_hasDerivAt_deriv_neg q (peakPoint q).property
    exact lt_of_eq_of_lt h.deriv hn
  refine ⟨hd,?_⟩
  have hc := (height_endpoints_contact q).2.2
  have hb := (height_at_peak q).2.2.1
  let lo (y : ℝ) := (uMinus q (projIcc 0 b (hc.trans hb).le y) : ℝ)
  let hi (y : ℝ) := (uPlus q (projIcc (contactHeight q) b hb.le y) : ℝ)
  have hL : Continuous lo := continuous_subtypeVal.comp ((Reflection.minus_cont q).comp continuous_projIcc)
  have hU : Continuous hi := continuous_subtypeVal.comp ((Reflection.plus_cont q).comp continuous_projIcc)
  have hLb : lo b = p := by
    dsimp [lo];rw [projIcc_of_right_le _ le_rfl]
    exact congrArg Subtype.val (((uMinus_spec q _ ⟨p,right_mem_Icc.mpr (peakPoint q).property.1.le⟩).mp rfl).symm)
  have hUb : hi b = p := by
    dsimp [hi];rw [projIcc_of_right_le _ le_rfl]
    exact congrArg Subtype.val (((uPlus_spec q _ ⟨p,left_mem_Icc.mpr (peakPoint q).property.2.le⟩).mp rfl).symm)
  have hI : ∀ᶠ y in 𝓝[<] b, lo y < p ∧ p < hi y ∧ hardHeight q (lo y) = y ∧
      hardHeight q (hi y) = y ∧ wallDensity q y = qRadius q/Real.pi*(hi y-lo y) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with y hy
    have h0 := hc.trans hy.1
    dsimp only [lo,hi]
    rw [projIcc_of_mem _ ⟨h0.le,hy.2.le⟩,projIcc_of_mem _ ⟨hy.1.le,hy.2.le⟩]
    refine ⟨lower_lt_peak q _ hy.2,peak_lt_upper q _ hy.2,lower_value q _,upper_value q _,?_⟩
    simp [wallDensity,abs_of_pos h0,show y ≤ peakHeight q from hy.2.le,not_le.mpr hy.1]
  let s (y : ℝ) := Real.sqrt (2*(b-y)/(-d))
  have hbranch (x : ℝ → ℝ) (hx : Continuous x) (hxb : x b = p)
      (hn : ∀ᶠ y in 𝓝[<] b, x y ≠ p) (he : ∀ᶠ y in 𝓝[<] b, hardHeight q (x y) = y) :
      Tendsto (fun y => |x y-p|/s y) (𝓝[<] b) (𝓝 1) := by
    have hxp : Tendsto x (𝓝[<] b) (𝓝[≠] p) := tendsto_nhdsWithin_iff.mpr
      ⟨hxb ▸ hx.continuousAt.continuousWithinAt,hn⟩
    have hh := (peak_quot q).comp hxp
    change Tendsto (fun y => (b - hardHeight q (x y))/(x y-p)^2) _ (𝓝 (-d/2)) at hh
    have hk := ((tendsto_const_nhds (x := -d/2)).div hh (by linarith : -d/2 ≠ 0)).sqrt
    rw [div_self (by linarith : -d/2 ≠ 0),Real.sqrt_one] at hk
    apply hk.congr'
    filter_upwards [self_mem_nhdsWithin,he,hn] with y hy hey hny
    change y < b at hy
    change Real.sqrt ((-d/2)/((b-hardHeight q (x y))/(x y-p)^2)) = _
    rw [hey]
    have heq : (-d/2) / ((b-y)/(x y-p)^2) = (x y-p)^2 / (2*(b-y)/(-d)) := by
      field_simp [sub_ne_zero.mpr hny,(sub_pos.mpr hy).ne',hd.ne]
    rw [heq,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs]
  have hl := hbranch lo hL hLb (hI.mono fun _ h => h.1.ne) (hI.mono fun _ h => h.2.2.1)
  have hu := hbranch hi hU hUb (hI.mono fun _ h => h.2.1.ne') (hI.mono fun _ h => h.2.2.2.1)
  have hpos := div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos
  apply (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr
  · have ht := (hl.add hu).div_const 2
    rw [show ((1:ℝ)+1)/2=1 by norm_num] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin,hI] with y hy h
    change y < b at hy
    change (|lo y-p|/s y+|hi y-p|/s y)/2 = wallDensity q y/(2*qRadius q/Real.pi*s y)
    rw [h.2.2.2.2,abs_of_neg (sub_neg.mpr h.1),abs_of_pos (sub_pos.mpr h.2.1)]
    have hsy : 0 < s y := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (sub_pos.mpr hy)) (neg_pos.mpr hd))
    field_simp [hsy.ne',Real.pi_ne_zero,(ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).ne']
    <;> ring
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change y < b at hy
    change 2*qRadius q/Real.pi*s y ≠ 0
    exact (mul_pos (div_pos (mul_pos (by norm_num) (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q)) Real.pi_pos)
      (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (sub_pos.mpr hy)) (neg_pos.mpr hd)))).ne'

end ConstrainedGinibre.Stage9.Proofs.Tip
end
