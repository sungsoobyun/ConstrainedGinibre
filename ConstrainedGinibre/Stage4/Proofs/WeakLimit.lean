module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.HardSlices
public import ConstrainedGinibre.Stage4.Frozen.RegularisedSliceFormula
public import ConstrainedGinibre.Stage4.Frozen.HardSliceIntegral
public import ConstrainedGinibre.Stage4.Frozen.FixedWallRegularisedFamily

open ConstrainedGinibre.Conditional

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.WeakLimit

open HardSlices

def atWall (q : QParam) (t : Ici (0:ℝ)) (h : qWall q ∈ mixedWalls (regStrength t)) : MixedWall :=
  ⟨t,⟨qWall q,h⟩⟩

def radiusAt (q : QParam) (t : Ici (0:ℝ)) :=
  if h : qWall q ∈ mixedWalls (regStrength t) then (atWall q t h).radius else qRadius q

theorem radius_limit (q : QParam) : Tendsto (radiusAt q) atTop (𝓝 (qRadius q)) := by
  let α : OpenAngle := ⟨(qAngle q:ℝ), (qAngle_spec q).1⟩
  have hm : qWall q ∈ mixedWalls hardStrength := by
    have h := qWall_strictMono_bijOn.2.mapsTo (mem_univ q)
    norm_num [mixedWalls,hardStrength] at ⊢
    exact h
  let a : mixedWalls hardStrength := ⟨qWall q,hm⟩
  have he : α = angleAtWall hardStrength a := (angleAtWall_spec _ _ _).mp (qParam_eq_angular q).2.symm
  apply tendsto_def.mpr
  intro U hU
  have H := regularised_parameters_tendsto a (Prod.snd ⁻¹' U) (by
    rw [← he]; exact continuous_snd.continuousAt.preimage_mem_nhds ((qParam_eq_angular q).1 ▸ hU))
  filter_upwards [H] with t ht
  obtain ⟨h,hR⟩ := ht
  change qWall q ∈ mixedWalls (regStrength t) at h
  change radiusAt q t ∈ U
  rw [radiusAt,dite_eq_left h]
  exact hR

def coordinates (q : QParam) (t : Ici (0:ℝ)) (u : ℝ) : ℝ × ℝ :=
  if h : qWall q ∈ mixedWalls (regStrength t) then
    (boundaryX (atWall q t h) (Real.arccos u),boundaryY (atWall q t h) (Real.arccos u))
  else (hardSliceX q u, hardHeight q u)

theorem coordinates_cont (q : QParam) (t : Ici (0:ℝ)) : Continuous (coordinates q t) := by
  unfold coordinates
  split_ifs with h
  · exact ((boundary_regularity _).1.comp Real.continuous_arccos).prodMk
      ((boundary_regularity _).2.1.comp Real.continuous_arccos)
  · exact (x_cont q).prodMk (Levels.height_cont q)

theorem coordinates_close (q : QParam) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ u ∈ Icc (-1:ℝ) 1,
      dist (coordinates q t u) (hardSliceX q u, hardHeight q u) < ε := by
  filter_upwards [regularisedBoundary_tendsto q ε hε] with t ht
  obtain ⟨h,hxy⟩ := ht
  intro u hu
  have hh := hxy (Real.arccos u) ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  rw [← height_cos, Real.cos_arccos hu.1 hu.2] at hh
  simpa only [coordinates,dite_eq_left h,Prod.dist_eq,Real.dist_eq,max_lt_iff,hardSliceX,atWall] using hh

theorem cos_integral (g : ℝ → ℝ) :
    (∫ θ in Ioo 0 Real.pi, g (Real.cos θ) * Real.sin θ) = ∫ u in Ioo (-1:ℝ) 1, g u := by
  have hm := Real.strictAntiOn_cos
  have he := Real.continuous_cos.continuousOn.image_Ioo_of_strictAntiOn Real.pi_pos.le hm
  rw [Real.cos_pi,Real.cos_zero] at he
  rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun v _ => (Real.hasDerivAt_cos v).hasDerivWithinAt) (hm.injOn.mono Ioo_subset_Icc_self)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  simp only [abs_neg,abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2),smul_eq_mul,mul_comm]

theorem u_formula (q : QParam) {t : Ici (0:ℝ)} (h : qWall q ∈ mixedWalls (regStrength t))
    (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z, φ z ∂regularisedMeasure (atWall q t h)) = radiusAt q t / Real.pi *
      ∫ u in Ioo (-1:ℝ) 1, verticalIntegral φ (coordinates q t u).1 (coordinates q t u).2 := by
  rw [regularised_slice_formula, radiusAt,dite_eq_left h, ← cos_integral]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  simp [coordinates,h,Real.arccos_cos hθ.1.le hθ.2.le,angularSlice]

theorem bound_vertical (φ : BoundedContinuousFunction ℂ ℝ) (x y : ℝ) :
    ‖verticalIntegral φ x y‖ ≤ ‖φ‖ * max (2*y) 0 := by
  have hh := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ))
    (s := Ioo (-y) y) measure_Ioo_lt_top (fun t _ => φ.norm_coe_le_norm (Complex.mk x t))
  simpa only [verticalIntegral,Real.volume_real_Ioo,sub_neg_eq_add,two_mul] using hh

theorem fixedWall_slice_integral_tendsto (q : QParam) (m : Ici (0 : ℝ) → ProbabilityMeasure ℂ)
    (hm : TracksRegularised (qWall q) m) (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop
      (𝓝 (qRadius q / Real.pi *
        ∫ u in Ioo (-1 : ℝ) 1, verticalIntegral φ (hardSliceX q u) (hardHeight q u))) := by
  let s := Ioo (-1:ℝ) 1
  let g := fun v : ℝ × ℝ => verticalIntegral φ v.1 v.2
  have hg : Continuous g := Fubini.vertical_cont φ
  obtain ⟨H,hH⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image (Levels.height_cont q).continuousOn
  let C := ‖φ‖ * max (2*(H+1)) 0
  have hi : Tendsto (fun t => ∫ u in s, g (coordinates q t u)) atTop
      (𝓝 (∫ u in s, verticalIntegral φ (hardSliceX q u) (hardHeight q u))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    · exact .of_forall fun t => (hg.comp (coordinates_cont q t)).aestronglyMeasurable
    · filter_upwards [coordinates_close q zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := s) measurableSet_Ioo] with u hu
      have hu' := Ioo_subset_Icc_self hu
      have he := (max_lt_iff.mp (show max _ _ < (1:ℝ) from ht u hu')).2
      rw [Real.dist_eq] at he
      have huH := hH (mem_image_of_mem (hardHeight q) hu')
      change ‖verticalIntegral φ (coordinates q t u).1 (coordinates q t u).2‖ ≤ ‖φ‖ * max (2*(H+1)) 0
      change |(coordinates q t u).2 - hardHeight q u| < 1 at he
      have hab : 2 * (coordinates q t u).2 ≤ 2*(H+1) := by linarith [(abs_lt.mp he).2]
      exact (bound_vertical φ _ _).trans (mul_le_mul_of_nonneg_left (max_le_max hab le_rfl) (norm_nonneg _))
    · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := s) measurableSet_Ioo] with u hu
      change Tendsto (g ∘ (fun t => coordinates q t u)) atTop (𝓝 (g (hardSliceX q u,hardHeight q u)))
      apply (hg.tendsto _).comp
      exact Metric.tendsto_nhds.mpr fun ε hε => (coordinates_close q hε).mono fun _ h => h u (Ioo_subset_Icc_self hu)
  apply (((radius_limit q).div_const Real.pi).mul hi).congr'
  filter_upwards [hm] with t ht
  obtain ⟨h,he⟩ := ht
  rw [he]
  exact (u_formula q h φ).symm

theorem sliceLimit_mass (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (q : QParam) :
    IsProbabilityMeasure (sliceLimit q) := by
  obtain ⟨m,hm⟩ := fixedWall_regularised_family ap kernel weyl removal q
  let φ : BoundedContinuousFunction ℂ ℝ := 1
  have h := fixedWall_slice_integral_tendsto q m hm φ
  rw [← (hardSlice_integral q φ).2] at h
  have he : Tendsto (fun t => ∫ z, φ z ∂(m t : Measure ℂ)) atTop (𝓝 1) := by
    simpa [φ] using (tendsto_const_nhds (f := (atTop : Filter (Ici (0:ℝ)))) (x := (1:ℝ)))
  have hmass := tendsto_nhds_unique h he
  simp [φ,Measure.real] at hmass
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp hmass⟩

end ConstrainedGinibre.Stage4.Proofs.WeakLimit
end
