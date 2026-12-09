module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Profiles
public import ConstrainedGinibre.Stage4.Proofs.Levels

/-! Stage 9. Inverse. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Inverse

open Profiles Stage4.Proofs.Levels

theorem contact_right : Tendsto contactHeight atTop (𝓝 0) := by
  have h := ((radius_right.div_const Real.pi).mul
    ((tendsto_const_nhds (x := 2*Real.pi)).sub ((Real.continuous_arccos.tendsto 1).comp q_right))).mul
    (((tendsto_const_nhds (x := (1:ℝ))).sub (q_right.pow 2)).sqrt)
  change Tendsto (fun q : QParam => qRadius q/Real.pi*(2*Real.pi-Real.arccos q)*Real.sqrt (1-(q:ℝ)^2)) atTop (𝓝 0)
  simpa only [Function.comp_def,one_pow,sub_self,Real.sqrt_zero,mul_zero] using h

theorem profile_sq (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) :
    (Real.sqrt 2 * Real.sqrt (1-u^2))^2 = 2*(1-u^2) := by
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt]
  nlinarith [mul_nonneg (by linarith [hu.1] : 0 ≤ u+1) (sub_nonneg.mpr hu.2)]

theorem profile_gt {y r u : ℝ} (hy : 0 < y) (hs : u^2 < r^2) (hr : r^2 = 1-y^2/2) :
    y < Real.sqrt 2 * Real.sqrt (1-u^2) := by
  have h := Real.sq_sqrt (show 0 ≤ 1-u^2 by nlinarith [sq_nonneg y])
  have hh : (Real.sqrt 2 * Real.sqrt (1-u^2))^2 = 2*(1-u^2) := by rw [mul_pow,h,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)

theorem profile_lt {y r u : ℝ} (hy : 0 < y) (hu : u ∈ Ioo (-1:ℝ) 1) (hs : r^2 < u^2) (hr : r^2 = 1-y^2/2) :
    Real.sqrt 2 * Real.sqrt (1-u^2) < y := by
  have hh := profile_sq u (Ioo_subset_Icc_self hu)
  exact lt_of_pow_lt_pow_left₀ 2 hy.le (by nlinarith)

theorem rightTransition_inverse_branches (y : ℝ) (hy : y ∈ Ioo 0 (Real.sqrt 2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q : QParam in atTop,
      ∃ (hl : y ∈ Icc 0 (peakHeight q)) (hu : y ∈ Icc (contactHeight q) (peakHeight q)),
        |(uMinus q ⟨y,hl⟩ : ℝ) + Real.sqrt (1-y^2/2)| < ε ∧
        |(uPlus q ⟨y,hu⟩ : ℝ) - Real.sqrt (1-y^2/2)| < ε := by
  let r := Real.sqrt (1-y^2/2)
  have h2 := Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))
  have hy2 : y^2 < 2 := by nlinarith [mul_pos (sub_pos.mpr hy.2) (add_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) hy.1)]
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r^2 = 1-y^2/2 := Real.sq_sqrt (by linarith)
  have hr1 : r < 1 := by nlinarith [sq_pos_of_pos hy.1]
  intro ε hε
  let δ := min (ε/2) (min (r/2) ((1-r)/2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (half_pos hr) (by linarith))
  have hδε : δ ≤ ε/2 := min_le_left _ _
  have hδr : δ ≤ r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδu : δ ≤ (1-r)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hi : 0 < r-δ := by linarith
  have ho : r+δ < 1 := by linarith
  have hsq : (r-δ)^2 < r^2 := by nlinarith [mul_pos hδ (show 0 < r+(r-δ) by linarith)]
  have hsq' : r^2 < (r+δ)^2 := by nlinarith [mul_pos hδ (show 0 < r+(r+δ) by linarith)]
  have hin (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) (hs : u^2 < r^2) :
      ∀ᶠ q : QParam in atTop, u ∈ wallSuperlevel q y := by
    have hgap := profile_gt hy.1 hs hr2
    filter_upwards [q_right.eventually (lt_mem_nhds hu.2),
      ((rightTransition_profiles.2 u (Ioo_subset_Icc_self hu))).eventually (lt_mem_nhds hgap)] with q hq hv
    exact ⟨⟨hu.1,hq⟩,by simpa [abs_of_pos hy.1] using hv⟩
  have hout (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) (hs : r^2 < u^2) :
      ∀ᶠ q : QParam in atTop, u ∉ wallSuperlevel q y := by
    have hgap := profile_lt hy.1 hu hs hr2
    filter_upwards [(rightTransition_profiles.2 u (Ioo_subset_Icc_self hu)).eventually (gt_mem_nhds hgap)] with q hv h
    exact hv.not_ge (by simpa [abs_of_pos hy.1] using h.2.le)
  filter_upwards [hin (r-δ) ⟨by linarith,by linarith⟩ hsq, hin (-(r-δ)) ⟨by linarith,by linarith⟩ (by rwa [neg_sq]),
    hout (r+δ) ⟨by linarith,ho⟩ hsq', hout (-(r+δ)) ⟨by linarith,by linarith⟩ (by rwa [neg_sq]),
    contact_right.eventually (gt_mem_nhds hy.1)] with q h1 h2' h3 h4 hc
  have hb : y < peakHeight q := by
    by_contra! h
    rw [wallSuperlevel_high q y (by simpa [abs_of_pos hy.1] using h)] at h1
    exact h1
  have hset := wallSuperlevel_middle q y (by simpa [abs_of_pos hy.1] using hc) (by simpa [abs_of_pos hy.1] using hb)
  simp only [abs_of_pos hy.1] at hset
  rw [hset] at h1 h2' h3 h4
  let lo := (uMinus q ⟨y,hy.1.le,hb.le⟩ : ℝ)
  let up := (uPlus q ⟨y,hc.le,hb.le⟩ : ℝ)
  change lo < r-δ ∧ r-δ < up at h1
  change lo < -(r-δ) ∧ -(r-δ) < up at h2'
  change ¬ (lo < r+δ ∧ r+δ < up) at h3
  change ¬ (lo < -(r+δ) ∧ -(r+δ) < up) at h4
  have hu : up ≤ r+δ := le_of_not_gt (fun h => h3 ⟨by linarith [h1.1],h⟩)
  have hl : -(r+δ) ≤ lo := le_of_not_gt (fun h => h4 ⟨h,by linarith [h1.2]⟩)
  exact ⟨⟨hy.1.le,hb.le⟩,⟨hc.le,hb.le⟩,abs_lt.mpr ⟨by change -ε < lo+r;linarith, by change lo+r < ε;linarith [h2'.1]⟩,
    abs_lt.mpr ⟨by change -ε < up-r;linarith [h1.2],by change up-r < ε;linarith⟩⟩

end ConstrainedGinibre.Stage9.Proofs.Inverse
end
