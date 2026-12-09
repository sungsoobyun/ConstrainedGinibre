module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Inverse

/-! Stage 9. RightDensity. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.RightDensity

open Profiles Inverse

theorem interior_density {y : ℝ} (hy : y ∈ Ioo 0 (Real.sqrt 2)) :
    Tendsto (fun q : QParam => wallDensity q y) atTop (𝓝 (Real.sqrt (2-y^2)/Real.pi)) := by
  let r := Real.sqrt (1-y^2/2)
  let f (q : QParam) := wallDensity q y / (qRadius q / Real.pi)
  have hlim : Tendsto f atTop (𝓝 (2*r)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [rightTransition_inverse_branches y hy (ε/2) (half_pos hε),contact_right.eventually
      (gt_mem_nhds hy.1)] with q hb hc
    obtain ⟨hl,hu,hn,hp⟩ := hb
    have hne := (div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos).ne'
    change dist (wallDensity q y / (qRadius q / Real.pi)) (2*r) < ε
    rw [Real.dist_eq]
    simp only [wallDensity,abs_of_pos hy.1,dite_eq_left hl.2,dite_eq_right (not_le.mpr hc),
      mul_div_cancel_left₀ _ hne]
    change |(uPlus q ⟨y,hu⟩ : ℝ) - (uMinus q ⟨y,hl⟩ : ℝ) - 2*r| < ε
    have h₁ := abs_lt.mp hn
    have h₂ := abs_lt.mp hp
    dsimp [r]
    exact abs_lt.mpr ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩
  have h := (radius_right.div_const Real.pi).mul hlim
  have he (q : QParam) : (qRadius q/Real.pi)*f q = wallDensity q y := by
    unfold f; field_simp [Real.pi_ne_zero,(ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q).ne']
  convert h.congr he using 2
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hy2 : y^2 < 2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (show 0 < Real.sqrt 2+y by linarith [Real.sqrt_nonneg 2,hy.1])]
  rw [show 2-y^2 = 2*(1-y^2/2) by ring,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold r
  field_simp [Real.pi_ne_zero,show Real.sqrt 2 ≠ 0 by positivity]
  nlinarith only [hs,show Real.sqrt 2^2 * Real.sqrt (1-y^2/2) = 2*Real.sqrt (1-y^2/2) by rw [hs] ]

theorem decreasing_abs (q : QParam) {x y : ℝ} (h : |x| ≤ |y|) : wallDensity q y ≤ wallDensity q x := by
  rw [(wallDensity_sections q y).2,(wallDensity_sections q x).2]
  apply mul_le_mul_of_nonneg_left _ (div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos).le
  have hsub : wallSuperlevel q y ⊆ wallSuperlevel q x := fun u hu => ⟨hu.1,h.trans_lt hu.2⟩
  apply ENNReal.toReal_mono _ (measure_mono hsub)
  exact ne_top_of_le_ne_top (by simp : volume (Ioo (-1:ℝ) (q:ℝ)) ≠ ⊤) (measure_mono (fun _ hu => hu.1))

theorem small_density {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Ioo (0:ℝ) (Real.sqrt 2), Real.sqrt (2-x^2)/Real.pi < ε := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have hc : Continuous (fun x:ℝ => Real.sqrt (2-x^2)/Real.pi) := by fun_prop
  have h := (hc.continuousAt (x := Real.sqrt 2)).tendsto
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sub_self,Real.sqrt_zero,zero_div] at h
  obtain ⟨x,hx,hx'⟩ := (((h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsLT hs)).exists
  exact ⟨x,hx',hx⟩

theorem rightTransition_density (y : ℝ) :
    Tendsto (fun q : QParam => wallDensity q y) atTop (𝓝 (wallSemicircleDensity y)) := by
  have he : ∀ q : QParam, wallDensity q y = wallDensity q |y| := fun q => by simp [wallDensity]
  simp_rw [he]
  by_cases hy : |y| = 0
  · rw [hy]
    have h := (Profiles.radius_right.div_const Real.pi).mul (Profiles.q_right.add_const 1)
    simp_rw [(wallDensity_endpoints _).1]
    have h0 := abs_eq_zero.mp hy
    subst y
    convert h using 2
    simp [wallSemicircleDensity,Real.sqrt_nonneg]
    field_simp [Real.pi_ne_zero,show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  by_cases hb : |y| < Real.sqrt 2
  · convert interior_density ⟨lt_of_le_of_ne (abs_nonneg y) (Ne.symm hy),hb⟩ using 2
    simp [wallSemicircleDensity,hb.le]
  have h0 : wallSemicircleDensity y = 0 := by
    by_cases h : |y| = Real.sqrt 2
    · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      rw [← h,sq_abs] at hs
      simp [wallSemicircleDensity,h,hs]
    · simp [wallSemicircleDensity,not_le.mpr (lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm h))]
  rw [h0]
  apply tendsto_order.mpr
  constructor
  · intro b hb'; exact Eventually.of_forall (fun q => hb'.trans_le ((wallDensity_regular q).2.1 _))
  · intro ε hε
    obtain ⟨x,hx,hsmall⟩ := small_density hε
    have h := (interior_density hx).eventually (gt_mem_nhds hsmall)
    filter_upwards [h] with q hq
    apply lt_of_le_of_lt _ hq
    apply decreasing_abs q
    rw [abs_abs,abs_of_pos hx.1]
    exact hx.2.le.trans (le_of_not_gt hb)

end ConstrainedGinibre.Stage9.Proofs.RightDensity
end
