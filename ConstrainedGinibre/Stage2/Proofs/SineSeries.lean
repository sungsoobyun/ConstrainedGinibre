module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.CosineCoeffResummed
public import ConstrainedGinibre.Stage2.Frozen.ExteriorSeriesUniform
public import ConstrainedGinibre.Stage2.Frozen.ContinuousJunctionTerm
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Tactic

/-! Proofs for the SineSeries results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.SineSeries

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "Lform" => fun (α : OpenAngle) (w : ℂ) =>
  Complex.log (1 - unitAt (-(α : ℝ)) / w) - Complex.log (1 - unitAt (α : ℝ) / w)
local notation "modeAt" => fun (α : OpenAngle) (n : ℕ) (w : ℂ) =>
  (cosineCoeff α (n+1) : ℂ) / w ^ (n+1)

private def sumModes (α : OpenAngle) (w : ℂ) := ∑' n : ℕ, modeAt α n w

private theorem modes_cont (α : OpenAngle) : ContinuousOn (sumModes α) closedExterior := by
  apply (exteriorSeries_uniform α).2.continuousOn
  apply Frequently.of_forall
  intro N
  apply continuousOn_finsetSum
  intro n _
  apply continuousOn_const.div (continuous_id.pow _).continuousOn
  intro w hw
  apply pow_ne_zero
  intro h
  change w = 0 at h
  have h' : 1 ≤ ‖w‖ := hw
  norm_num [h] at h'

private theorem ur_norm (v : ℝ) : ‖unitAt v‖ = 1 := by simp [norm_circleMap_zero]

private theorem ur_inv (v : ℝ) : (unitAt v)⁻¹ = unitAt (-v) := by
  simp [circleMap,Complex.exp_neg,neg_mul]

private theorem ur_pow (v : ℝ) (k : ℕ) : (unitAt v)^k = unitAt ((k:ℝ)*v) := by
  simp only [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← Complex.exp_natCast_mul]
  congr 1
  ring

private theorem chord (v t : ℝ) : ‖1-unitAt t / unitAt v‖ = 2*|Real.sin ((v-t)/2)| := by
  have hn := norm_ne_zero_iff.mp ((ur_norm v).trans_ne one_ne_zero)
  rw [← div_self hn, ← sub_div, norm_div, ur_norm, div_one]
  have h := norm_circleMap_sub_circleMap_sq 0 1 1 v t
  have h' := Real.cos_two_mul_eq_one_sub ((v-t)/2)
  rw [show 2*((v-t)/2) = v-t by ring] at h'
  nlinarith only [h,h',sq_abs (Real.sin ((v-t)/2)), norm_nonneg (unitAt v-unitAt t),
    abs_nonneg (Real.sin ((v-t)/2))]

private theorem slit {v t : ℝ} (h : Real.cos v ≠ Real.cos t) :
    1-unitAt t / unitAt v ∈ Complex.slitPlane := by
  have hz : unitAt v ≠ 0 := norm_ne_zero_iff.mp ((ur_norm v).trans_ne one_ne_zero)
  have hn : ‖unitAt t / unitAt v‖ = 1 := by rw [norm_div, ur_norm, ur_norm, div_one]
  have hne : 1 - unitAt t / unitAt v ≠ 0 := by
    intro ha
    have he := (div_eq_one_iff_eq hz).mp (sub_eq_zero.mp ha).symm
    exact h (by simpa [circleMap_zero_re] using congrArg Complex.re he.symm)
  rw [Complex.mem_slitPlane_iff]
  by_contra! hh
  apply hne
  apply Complex.ext
  · have hb := Complex.re_le_norm (unitAt t / unitAt v)
    rw [hn] at hb
    simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at *
    linarith
  · exact hh.2

private def explicitSum (α : OpenAngle) (w : ℂ) :=
  ((α:ℝ):ℂ)/((Real.pi:ℂ)*w) - (Real.sin α / Real.pi:ℝ) +
    (w + w⁻¹ - 2*(Real.cos α:ℂ)) / (2*(Real.pi:ℂ)*Complex.I) * Lform α w

private theorem unit_value (α : OpenAngle) (v : ℝ) (h : Real.cos v ≠ Real.cos α) :
    sumModes α (unitAt v) = explicitSum α (unitAt v) := by
  let f := fun r : ℝ => (r:ℂ)*unitAt v
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ : f 1 = unitAt v := by simp [f]
  have hh : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 (unitAt v)) := h₁ ▸ hf.continuousAt.continuousWithinAt
  have hN : Tendsto f (𝓝[>] (1:ℝ)) (𝓝[closedExterior] (unitAt v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hh, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 1 ≤ ‖(r:ℂ)*unitAt v‖
    have hr' : 1 < r := hr
    simpa [norm_mul,ur_norm,abs_of_pos (by linarith : 0<r)] using hr'.le
  have hz : unitAt v ≠ 0 := norm_ne_zero_iff.mp ((ur_norm v).trans_ne one_ne_zero)
  have hlog (t : ℝ) (ht : Real.cos v ≠ Real.cos t) :
      ContinuousAt (fun w : ℂ => Complex.log (1-unitAt t/w)) (unitAt v) := by
    have hC : ContinuousAt (fun w : ℂ => 1-unitAt t/w) (unitAt v) := by fun_prop (disch := exact hz)
    exact hC.clog (slit ht)
  have hL : ContinuousAt (Lform α) (unitAt v) :=
    (hlog _ (by simpa using h)).sub (hlog _ h)
  have hR : ContinuousAt (explicitSum α) (unitAt v) := by
    unfold explicitSum
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    fun_prop (disch := norm_num [hz,hπ,Complex.I_ne_zero])
  apply tendsto_nhds_unique_of_eventuallyEq (((modes_cont α) (unitAt v) (by change 1 ≤ ‖unitAt v‖; rw [ur_norm])).tendsto.comp hN)
    (hR.tendsto.comp hh)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 1 < r := hr
  have hw : f r ∈ openExterior := by
    change 1 < ‖(r:ℂ)*unitAt v‖
    simpa [norm_mul,ur_norm,abs_of_pos (by linarith : 0<r)] using hr'
  exact (cosineCoeff_resummed α ⟨f r,hw⟩).tsum_eq

private theorem im_value (α : OpenAngle) (v : ℝ) (h : Real.cos v ≠ Real.cos α) :
    -(sumModes α (unitAt v)).im = ((α:ℝ)*Real.sin v + junctionTerm α v)/Real.pi := by
  rw [unit_value α v h]
  have hu : unitAt v + (unitAt v)⁻¹ = ((2*Real.cos v:ℝ):ℂ) := by
    rw [ur_inv]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      circleMap_zero_re,circleMap_zero_im,Real.cos_neg,Real.sin_neg,one_mul] <;> ring
  have hsub (t : ℝ) (ht : Real.cos v ≠ Real.cos t) :
      Real.sin ((v-t)/2) ≠ 0 := by
    intro hs
    have hn := chord v t
    simp only [hs,abs_zero,mul_zero,norm_eq_zero] at hn
    exact Complex.slitPlane_ne_zero (slit ht) hn
  have ha := hsub (-(α:ℝ)) (by simpa using h)
  simp only [sub_neg_eq_add] at ha
  have hb := hsub (α:ℝ) h
  have hRe : (Lform α (unitAt v)).re =
      Real.log |Real.sin ((v+α)/2) / Real.sin ((v-α)/2)| := by
    simp only [Complex.sub_re,Complex.log_re,chord,sub_neg_eq_add,abs_div]
    rw [Real.log_mul (by norm_num) (abs_ne_zero.mpr ha), Real.log_mul (by norm_num) (abs_ne_zero.mpr hb),
      Real.log_div (abs_ne_zero.mpr ha) (abs_ne_zero.mpr hb)]
    ring
  unfold explicitSum junctionTerm
  rw [ite_eq_right h,hu]
  rw [show ((α:ℝ):ℂ)/((Real.pi:ℂ)*unitAt v) = (((α:ℝ)/Real.pi:ℝ):ℂ)*(unitAt (-v)) by
    rw [← ur_inv]; push_cast; ring]
  have hm : (((2*Real.cos v:ℝ):ℂ) - 2*(Real.cos α:ℂ))/(2*(Real.pi:ℂ)*Complex.I) =
      -(((Real.cos v - Real.cos α)/Real.pi:ℝ):ℂ)*Complex.I := by
    push_cast
    field_simp
    ring_nf
    simp [sub_eq_add_neg]
  rw [hm]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    circleMap_zero_re,circleMap_zero_im,Real.sin_neg,hRe]
  ring

theorem sine_boundary_series (α : OpenAngle) (v : Angle) :
    HasSum (fun n : ℕ => cosineCoeff α (n+1) * Real.sin (((n+1 : ℕ) : ℝ) * v))
      (((α : ℝ) * Real.sin v + junctionTerm α v) / Real.pi) := by
  let f := fun v : ℝ => -(sumModes α (unitAt v)).im
  let g := fun v : ℝ => ((α:ℝ)*Real.sin v + junctionTerm α v)/Real.pi
  have hc : Continuous (fun v : ℝ => sumModes α (unitAt v)) := by
    apply continuousOn_univ.mp
    apply (modes_cont α).comp (by fun_prop)
    intro v _
    change 1 ≤ ‖unitAt v‖
    rw [ur_norm]
  have hf : Continuous f := (Complex.continuous_im.comp hc).neg
  have hj : Continuous (junctionTerm α) := continuous_junctionTerm.comp
    (f := fun v : ℝ => (α,v)) (continuous_const.prodMk continuous_id)
  have hg : Continuous g := by unfold g; fun_prop
  have hval : f v = g v := by
    by_cases hv : (v:ℝ) = α
    · have hEq : EqOn f g (Ioo 0 (α:ℝ)) := by
        intro y hy
        exact im_value α y (Real.strictAntiOn_cos ⟨hy.1.le,(hy.2.trans α.property.2).le⟩
          (Ioo_subset_Icc_self α.property) hy.2).ne'
      apply hEq.closure hf hg
      rw [closure_Ioo α.property.1.ne, hv]
      exact ⟨α.property.1.le,le_rfl⟩
    · apply im_value
      exact fun h => hv (Real.strictAntiOn_cos.injOn v.property (Ioo_subset_Icc_self α.property) h)
  have hw : unitAt v ∈ closedExterior := by change 1 ≤ ‖unitAt v‖; rw [ur_norm]
  have H := (Complex.hasSum_im (Summable.of_norm ((exteriorSeries_uniform α).1 ⟨_,hw⟩)).hasSum).neg
  change HasSum _ (g v)
  rw [← hval]
  apply H.congr_fun
  intro n
  change _ = -((cosineCoeff α (n+1):ℂ)/(unitAt v)^(n+1)).im
  rw [ur_pow,div_eq_mul_inv,ur_inv]
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,circleMap_zero_im,Real.sin_neg]
  ring

end ConstrainedGinibre.Stage2.Proofs.SineSeries
end
