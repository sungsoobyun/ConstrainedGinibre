module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import Mathlib.Topology.Order.AtTopBotIxx

/-! Stage 9. Profiles. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Profiles

open Real

theorem q_right : Tendsto (fun q : QParam => (q:ℝ)) atTop (𝓝 1) := by
  change map _ _ ≤ _
  rw [map_coe_Ioo_atTop (by norm_num : (-1:ℝ) < 1)]
  exact nhdsWithin_le_nhds

theorem q_left : Tendsto (fun q : QParam => (q:ℝ)) atBot (𝓝 (-1)) := by
  change map _ _ ≤ _
  rw [map_coe_Ioo_atBot (by norm_num : (-1:ℝ) < 1)]
  exact nhdsWithin_le_nhds

theorem radius_limit {l : Filter QParam} {b : ℝ} (hq : Tendsto (fun q : QParam => (q:ℝ)) l (𝓝 b))
    (hd : Real.sqrt (3/2 + (Real.arcsin b+b*Real.sqrt (1-b^2))/Real.pi) ≠ 0) :
    Tendsto qRadius l (𝓝 (1 / Real.sqrt (3/2+(Real.arcsin b+b*Real.sqrt (1-b^2))/Real.pi))) :=
  by
    unfold qRadius
    apply tendsto_const_nhds.div _ hd
    apply Tendsto.sqrt
    apply tendsto_const_nhds.add
    apply Tendsto.div_const
    exact ((Real.continuous_arcsin.tendsto b).comp hq).add
      (hq.mul ((tendsto_const_nhds (x := (1:ℝ))).sub (hq.pow 2)).sqrt)

theorem radius_right : Tendsto qRadius atTop (𝓝 (1/Real.sqrt 2)) := by
  have hd : (3/2:ℝ)+(Real.arcsin 1+1*Real.sqrt (1-1^2))/Real.pi=2 := by
    rw [Real.arcsin_one]; field_simp [Real.pi_ne_zero] <;> norm_num <;> ring
  simpa only [hd] using radius_limit q_right (by rw [hd]; positivity)

theorem radius_left : Tendsto qRadius atBot (𝓝 1) := by
  have hd : (3/2:ℝ)+(Real.arcsin (-1)+(-1)*Real.sqrt (1-(-1)^2))/Real.pi=1 := by
    rw [Real.arcsin_neg,Real.arcsin_one]; field_simp [Real.pi_ne_zero] <;> norm_num <;> ring
  simpa only [hd,Real.sqrt_one,div_one] using radius_limit q_left (by rw [hd];norm_num)

theorem height_one (q : QParam) : hardHeight q 1 = 0 := by
  rw [hardHeight,IccExtend_of_mem _ _ (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num <;> ring)]
  simp [height,ne_of_gt q.property.2,abs_of_pos (sub_pos.mpr q.property.2), (sub_pos.mpr q.property.2).ne']

theorem height_limit {l : Filter QParam} {b R u : ℝ} (hu : u ∈ Icc (-1:ℝ) 1) (hne : u ≠ b)
    (hp : 0 < 1-b*u) (hq : Tendsto (fun q : QParam => (q:ℝ)) l (𝓝 b)) (hR : Tendsto qRadius l (𝓝 R))
    (hb : b^2=1 := by norm_num) :
    Tendsto (fun q => hardHeight q u) l
      (𝓝 (R/Real.pi*((2*Real.pi-Real.arccos b)*Real.sqrt (1-u^2) -
        (u-b)*Real.log ((1-b*u)/|u-b|)))) := by
  have hden := ((tendsto_const_nhds (x := u)).sub hq).abs
  have hnum := ((tendsto_const_nhds (x := (1:ℝ))).sub (hq.mul_const u)).add
    ((((tendsto_const_nhds (x := (1:ℝ))).sub (hq.pow 2)).mul_const (1-u^2)).sqrt)
  have hc := hnum.div hden (abs_ne_zero.mpr (sub_ne_zero.mpr hne))
  simp only [hb,sub_self,zero_mul,Real.sqrt_zero,add_zero] at hc
  have hl := hc.log (div_ne_zero hp.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hne)))
  apply Tendsto.congr' _ ((hR.div_const Real.pi).mul
    (((tendsto_const_nhds.sub ((Real.continuous_arccos.tendsto b).comp hq)).mul_const (Real.sqrt (1-u^2))).sub
      ((tendsto_const_nhds.sub hq).mul hl)))
  filter_upwards [hq.eventually_ne hne.symm] with q hq'
  rw [hardHeight,IccExtend_of_mem _ _ hu]
  simp [height,hq'.symm]

theorem rightTransition_profiles :
    Tendsto qRadius atTop (𝓝 (1 / Real.sqrt 2)) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, Tendsto (fun q : QParam => hardHeight q u) atTop
        (𝓝 (Real.sqrt 2 * Real.sqrt (1-u^2))) := by
  refine ⟨radius_right,?_⟩
  intro u hu
  by_cases he : u = 1
  · subst u
    simpa only [height_one,one_pow,sub_self,Real.sqrt_zero,mul_zero] using
      (tendsto_const_nhds (f := (atTop : Filter QParam)) (x := (0:ℝ)))
  · have h := height_limit hu he (by linarith [lt_of_le_of_ne hu.2 he] : 0 < 1-1*u) q_right radius_right
    have hp : 0 < 1-u := sub_pos.mpr (lt_of_le_of_ne hu.2 he)
    have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
    convert h using 2
    rw [Real.arccos_one,sub_zero,one_mul,abs_of_nonpos (by linarith : u-1 ≤ 0), neg_sub,
      div_self hp.ne', Real.log_one, mul_zero,sub_zero]
    field_simp [Real.pi_ne_zero,show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith only [show Real.sqrt 2^2 * Real.sqrt (1-u^2) = 2*Real.sqrt (1-u^2) by rw [hs] ]

end ConstrainedGinibre.Stage9.Proofs.Profiles
end
