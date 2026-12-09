module

public import ConstrainedGinibre.Parameters
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Deriv
public import ConstrainedGinibre.Frozen.QParam
public import ConstrainedGinibre.Frozen.HeightDomain
public import ConstrainedGinibre.Frozen.QRadius
public import ConstrainedGinibre.Frozen.ContactHeight
public import ConstrainedGinibre.Frozen.Height

/-! Proofs for the HeightCalculus part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.HeightCalculus

local notation "Y" => fun q : QParam =>
  IccExtend (by norm_num : (-1 : ℝ) ≤ 1) (height q)

open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)

private def arc (v : ℝ) : ℝ := Real.sqrt (1 - v ^ 2)
private def logNum (q : QParam) (u : ℝ) : ℝ := 1 - q * u + arc q * arc u
private def logRatio (q : QParam) (u : ℝ) : ℝ := Real.log (logNum q u / |u - q|)
private def factor (q : QParam) : ℝ := qRadius q / Real.pi
private def angleFactor (q : QParam) : ℝ := 2 * Real.pi - Real.arccos q

private theorem arc_arg_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < 1 - u ^ 2 := by
  nlinarith only [mul_pos (sub_pos.2 hu.2) (show 0 < u + 1 by linarith [hu.1])]
private theorem arc_pos {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : 0 < arc u :=
  Real.sqrt_pos.2 (arc_arg_pos hu)
private theorem arc_sq {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    arc u ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (arc_arg_pos hu).le

private theorem logNum_pos (q : QParam) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    0 < logNum q u := by
  have hqu : (q : ℝ) * u < 1 := calc
    _ ≤ |(q : ℝ) * u| := le_abs_self _
    _ = |(q : ℝ)| * |u| := abs_mul _ _
    _ ≤ |(q : ℝ)| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 hu) (abs_nonneg _)
    _ < 1 := by rw [mul_one]; exact abs_lt.2 q.property
  exact add_pos_of_pos_of_nonneg (sub_pos.2 hqu)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private theorem factor_pos (q : QParam) : 0 < factor q := div_pos (qRadius_pos _) Real.pi_pos
private theorem angleFactor_gt_one (q : QParam) : 1 < angleFactor q := by
  unfold angleFactor
  linarith [Real.arccos_le_pi (q : ℝ), Real.pi_gt_three]

private theorem logRatio_eq (q : QParam) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (hn : u ≠ ↑q) :
    logRatio q u = Real.log (logNum q u) - Real.log (u - q) := by
  rw [logRatio, Real.log_div (logNum_pos q hu).ne' (abs_ne_zero.2 (sub_ne_zero.2 hn)), Real.log_abs]

private theorem height_formula (q : QParam) (u : HeightDomain) :
    height q u = factor q * (angleFactor q * arc u - (u - (q : ℝ)) * logRatio q u) := by
  unfold height
  split_ifs with he
  · rw [he]
    simp [contactHeight, factor, angleFactor, arc, mul_assoc]
  · rw [Real.sqrt_mul (arc_arg_pos q.property).le]
    rfl

theorem continuous_height (q : QParam) : Continuous (height q) := by
  have he : height q = fun u : HeightDomain =>
      factor q * (angleFactor q * arc u - (u - (q : ℝ)) * Real.log (logNum q u) +
        (u - (q : ℝ)) * Real.log (u - (q : ℝ))) := by
    funext u
    rw [height_formula]
    by_cases h : (u : ℝ) = q
    · simp [h]
    · rw [logRatio_eq q u.property h]
      ring
  rw [he]
  have hn : Continuous (fun u : HeightDomain => Real.log (logNum q u)) := by
    apply Continuous.log _ (fun u => (logNum_pos q u.property).ne')
    unfold logNum arc
    fun_prop
  have hd : Continuous (fun u : HeightDomain => (u : ℝ) - q) :=
    continuous_subtypeVal.sub continuous_const
  have hc : Continuous (fun u : HeightDomain => arc u) := by unfold arc; fun_prop
  exact continuous_const.mul
    (((continuous_const.mul hc).sub (hd.mul hn)).add (Real.continuous_mul_log.comp hd))

theorem height_endpoints_contact (q : QParam) :
    (Y q) (-1) = 0 ∧ (Y q) (q : ℝ) = contactHeight q ∧ 0 < contactHeight q := by
  have hb : -1 < (q : ℝ) := q.property.1
  have ha : arc (-1) = 0 := by norm_num [arc]
  dsimp only
  constructor
  · rw [IccExtend_left, height_formula]
    change factor q * (angleFactor q * arc (-1) - (-1 - (q : ℝ)) * logRatio q (-1)) = 0
    have hl : logRatio q (-1) = 0 := by
      unfold logRatio logNum
      rw [ha, abs_of_neg (by linarith : -1 - (q : ℝ) < 0)]
      simp [show 1 + (q : ℝ) = -(-1 - (q : ℝ)) by ring]
    simp [ha, hl]
  · refine ⟨?_, ?_⟩
    · rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self q.property)]
      simp [height]
    · exact mul_pos (mul_pos (factor_pos q)
        (by linarith [angleFactor_gt_one q] : 0 < angleFactor q))
        (arc_pos q.property)

private theorem deriv_arc {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt arc (-u / arc u) u := by
  apply (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).pow 2)).sqrt
    (arc_arg_pos hu).ne').congr_deriv
  change (0 - 2 * u ^ (2 - 1) * 1) / (2 * arc u) = _
  ring

private theorem deriv_logRatio (q : QParam) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hn : u ≠ q) :
    HasDerivAt (logRatio q) (-arc q / ((u - q) * arc u)) u := by
  have hN : HasDerivAt (logNum q) (-(q : ℝ) + arc q * (-u / arc u)) u := by
    apply (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (q : ℝ))).add
      ((deriv_arc hu).const_mul (arc q))).congr_deriv
    ring
  have hdelta := (hasDerivAt_id u).sub_const (q : ℝ)
  have h := (hN.log (logNum_pos q (Ioo_subset_Icc_self hu)).ne').sub
    (hdelta.log (sub_ne_zero.2 hn))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change (-(q : ℝ) + arc q * (-u / arc u)) / logNum q u - 1 / (u - q) = _
    field_simp [(arc_pos hu).ne', (logNum_pos q (Ioo_subset_Icc_self hu)).ne', sub_ne_zero.2 hn]
    unfold logNum
    linear_combination arc u * arc_sq q.property - arc q * arc_sq hu
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2, eventually_ne_nhds hn] with v hv hvn
    exact logRatio_eq q (Ioo_subset_Icc_self hv) hvn

private def heightSlope (q : QParam) (u : ℝ) : ℝ :=
  factor q * ((arc q - angleFactor q * u) / arc u - logRatio q u)

private theorem deriv_height_formula (q : QParam) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hn : u ≠ q) :
    HasDerivAt (Y q) (heightSlope q u) u := by
  have h := (((deriv_arc hu).const_mul (angleFactor q)).sub
    (((hasDerivAt_id u).sub_const (q : ℝ)).mul (deriv_logRatio q hu hn))).const_mul (factor q)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · change factor q * (angleFactor q * (-u / arc u) -
      (1 * logRatio q u + (u - q) * (-arc q / ((u - q) * arc u)))) = _
    unfold heightSlope
    field_simp [(arc_pos hu).ne', sub_ne_zero.2 hn]
    ring
  · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hv), height_formula]
    rfl

theorem height_hasDerivAt (q : QParam) {u : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hne : u ≠ (q : ℝ)) :
    HasDerivAt (Y q) (qRadius q / Real.pi *
      ((Real.sqrt (1 - (q : ℝ) ^ 2) - (2 * Real.pi - Real.arccos q) * u) /
        Real.sqrt (1 - u ^ 2) -
        Real.log ((1 - q * u + Real.sqrt ((1 - (q : ℝ) ^ 2) * (1 - u ^ 2))) /
          |u - (q : ℝ)|))) u := by
  convert (deriv_height_formula q hu hne) using 1
  unfold heightSlope factor angleFactor arc logRatio logNum
  rw [Real.sqrt_mul (arc_arg_pos q.property).le]
  rfl

theorem height_hasDerivAt_deriv_neg (q : QParam) {u : ℝ} (hu : u ∈ Ioo (-1) (q : ℝ)) :
    let d := qRadius q / Real.pi *
      ((u * Real.sqrt (1 - (q : ℝ) ^ 2) - (2 * Real.pi - Real.arccos q)) /
        (1 - u ^ 2) ^ (3 / 2 : ℝ) +
        Real.sqrt (1 - (q : ℝ) ^ 2) / ((u - q) * Real.sqrt (1 - u ^ 2)))
    HasDerivAt (deriv (Y q)) d u ∧ d < 0 := by
  have hi : u ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1, hu.2.trans q.property.2⟩
  have hsl : (deriv (Y q)) =ᶠ[𝓝 u] heightSlope q := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (deriv_height_formula q ⟨hv.1, hv.2.trans q.property.2⟩ hv.2.ne).deriv
  have hquot :=
    (((hasDerivAt_const u (arc q)).sub ((hasDerivAt_id u).const_mul (angleFactor q))).div
    (deriv_arc hi) (arc_pos hi).ne')
  have hd :=
    ((hquot.sub (deriv_logRatio q hi hu.2.ne)).const_mul (factor q)).congr_of_eventuallyEq hsl
  have hpow := three_halves_pow (arc_arg_pos hi).le
  dsimp only
  rw [hpow]
  change HasDerivAt _ (factor q * ((u * arc q - angleFactor q) / arc u ^ 3 +
    arc q / ((u - q) * arc u))) u ∧ _
  constructor
  · apply hd.congr_deriv
    change factor q * (((0 - angleFactor q * 1) * arc u -
      (arc q - angleFactor q * u) * (-u / arc u)) / arc u ^ 2 -
      -arc q / ((u - q) * arc u)) = _
    congr 1
    simp only [neg_div, sub_neg_eq_add]
    congr 1
    field_simp [(arc_pos hi).ne']
    linear_combination -angleFactor q * arc_sq hi
  · have hc : arc q ≤ 1 := by
      nlinarith [arc_sq q.property, sq_nonneg (q : ℝ), sq_nonneg (arc q - 1)]
    have huc : u * arc q < 1 := calc
      _ < 1 * arc q := mul_lt_mul_of_pos_right hi.2 (arc_pos q.property)
      _ ≤ 1 := by simpa using hc
    have hneg : u * arc q - angleFactor q < 0 := by linarith [angleFactor_gt_one q]
    exact mul_neg_of_pos_of_neg (factor_pos q) (add_neg
      (div_neg_of_neg_of_pos hneg (pow_pos (arc_pos hi) 3))
      (div_neg_of_pos_of_neg (arc_pos q.property)
        (mul_neg_of_neg_of_pos (sub_neg.2 hu.2) (arc_pos hi))))

theorem strictConcaveOn_height (q : QParam) : StrictConcaveOn ℝ (Ioo (-1) (q : ℝ)) (Y q) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioo _ _)
    (continuous_IccExtend_iff.2 (continuous_height q)).continuousOn
  intro u hu
  rw [isOpen_Ioo.interior_eq] at hu
  obtain ⟨hd, hn⟩ := height_hasDerivAt_deriv_neg q hu
  change deriv (deriv (Y q)) u < 0
  rw [hd.deriv]
  exact hn

private theorem continuous_arc : Continuous arc := by unfold arc; fun_prop

private theorem continuousAt_log_num (q : QParam) {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 1) :
    ContinuousAt (fun u => Real.log (logNum q u)) v := by
  apply ContinuousAt.log _ (logNum_pos q hv).ne'
  unfold logNum arc
  fun_prop

private theorem deriv_height_expanded (q : QParam) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) (q : ℝ)) :
    deriv (Y q) u = factor q * ((arc q - angleFactor q * u) / arc u -
      Real.log (logNum q u) + Real.log (u - q)) := by
  have hi : u ∈ Ioo (-1 : ℝ) 1 := ⟨hu.1, hu.2.trans q.property.2⟩
  rw [(deriv_height_formula q hi hu.2.ne).deriv, heightSlope,
    logRatio_eq q (Ioo_subset_Icc_self hi) hu.2.ne]
  ring

theorem deriv_height_limits (q : QParam) :
    Tendsto (deriv (Y q)) (𝓝[>] (-1 : ℝ)) atTop ∧
    Tendsto (deriv (Y q)) (𝓝[<] (q : ℝ)) atBot := by
  let n (u : ℝ) := arc q - angleFactor q * u
  have hn : Continuous n := by dsimp [n]; fun_prop
  have hm : -1 < (q : ℝ) := q.property.1
  have hml : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  constructor
  · have he : ∀ᶠ u in 𝓝[>] (-1 : ℝ), u ∈ Ioo (-1 : ℝ) (q : ℝ) := Ioo_mem_nhdsGT hm
    have ha : Tendsto arc (𝓝[>] (-1 : ℝ)) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_, he.mono fun u hu => arc_pos ⟨hu.1, hu.2.trans q.property.2⟩⟩
      have hz : arc (-1) = 0 := by norm_num [arc]
      exact hz ▸ continuous_arc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hp : 0 < n (-1) := by
      dsimp [n]
      linarith [angleFactor_gt_one q, arc_pos q.property]
    have hdiv := (hn.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop hp
      (tendsto_inv_nhdsGT_zero.comp ha)
    have hlog : ContinuousAt (fun u : ℝ => Real.log (u - q)) (-1) :=
      (continuous_id.continuousAt.sub continuousAt_const).log (sub_ne_zero.2 hm.ne)
    have hfinite := (continuousAt_log_num q hml).neg.add hlog
    have hsum := hdiv.atTop_add (hfinite.tendsto.mono_left nhdsWithin_le_nhds)
    apply (hsum.const_mul_atTop (factor_pos q)).congr'
    filter_upwards [he] with u hu
    rw [deriv_height_expanded q hu]
    change factor q * (n u * (arc u)⁻¹ + (-Real.log (logNum q u) + Real.log (u - q))) = _
    dsimp [n]
    ring
  · have he : ∀ᶠ u in 𝓝[<] (q : ℝ), u ∈ Ioo (-1 : ℝ) (q : ℝ) := Ioo_mem_nhdsLT hm
    have hdelta : Tendsto (fun u : ℝ => u - q) (𝓝[<] (q : ℝ)) (𝓝[<] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_, he.mono fun _ hu => sub_neg.2 hu.2⟩
      have hc : Continuous (fun u : ℝ => u - q) := by fun_prop
      simpa only [sub_self] using
        (hc.continuousAt (x := (q : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (q : ℝ)))
    have hfinite := (hn.continuousAt.div continuous_arc.continuousAt (arc_pos q.property).ne').sub
      (continuousAt_log_num q (Ioo_subset_Icc_self q.property))
    have hsum := (Real.tendsto_log_nhdsLT_zero.comp hdelta).atBot_add
      (hfinite.tendsto.mono_left nhdsWithin_le_nhds)
    apply (hsum.const_mul_atBot (factor_pos q)).congr'
    filter_upwards [he] with u hu
    rw [deriv_height_expanded q hu]
    change factor q * (Real.log (u - q) + (n u / arc u - Real.log (logNum q u))) = _
    dsimp [n]
    ring

private theorem continuousOn_deriv_height (q : QParam) :
    ContinuousOn (deriv (Y q)) (Ioo (-1) (q : ℝ)) :=
  fun _ hu => (height_hasDerivAt_deriv_neg q hu).1.continuousAt.continuousWithinAt

theorem strictAntiOn_deriv_height (q : QParam) :
    StrictAntiOn (deriv (Y q)) (Ioo (-1) (q : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_deriv_height q)
  intro u hu
  rw [isOpen_Ioo.interior_eq] at hu
  obtain ⟨hd, hn⟩ := height_hasDerivAt_deriv_neg q hu
  rw [hd.deriv]
  exact hn

theorem existsUnique_criticalPoint (q : QParam) :
    ∃! m : Ioo (-1 : ℝ) (q : ℝ), deriv (Y q) (m : ℝ) = 0 := by
  obtain ⟨hl, hr⟩ := deriv_height_limits q
  have hL : ∀ᶠ u in 𝓝[>] (-1 : ℝ), u ∈ Ioo (-1 : ℝ) (q : ℝ) := Ioo_mem_nhdsGT q.property.1
  have hR : ∀ᶠ u in 𝓝[<] (q : ℝ), u ∈ Ioo (-1 : ℝ) (q : ℝ) := Ioo_mem_nhdsLT q.property.1
  obtain ⟨l, hlm, hlv⟩ := (hL.and (hl.eventually_ge_atTop 0)).exists
  obtain ⟨r, hrm, hrv⟩ := (hR.and (hr.eventually_le_atBot 0)).exists
  obtain ⟨m, hm, hz⟩ := isPreconnected_Ioo.intermediate_value hrm hlm
    (continuousOn_deriv_height q) (show (0 : ℝ) ∈ Icc _ _ from ⟨hrv, hlv⟩)
  exact ⟨⟨m, hm⟩, hz, fun y hy =>
    Subtype.ext ((strictAntiOn_deriv_height q).injOn y.property hm (hy.trans hz.symm))⟩

end ConstrainedGinibre.Proofs.HeightCalculus
end
