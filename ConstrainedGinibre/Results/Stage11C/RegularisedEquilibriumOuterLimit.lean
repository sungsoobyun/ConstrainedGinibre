module

public import ConstrainedGinibre.Results.Stage8.RegularisedEquilibriumDisc
public import ConstrainedGinibre.Results.Stage8.RegularisedEquilibriumEllipse
public import ConstrainedGinibre.Stage9.Frozen.ExplicitWallFamily
import ConstrainedGinibre.Stage8.Proofs.Area
import all ConstrainedGinibre.Stage2.Proofs.BoundaryLimit
import Mathlib.Tactic

/-! The outer regularised equilibria converge to the disk and wall semicircle, respectively. -/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal
namespace ConstrainedGinibre
noncomputable section
open Stage8.Proofs.Area

private theorem diskProjection (a : ℝ) :
    Measure.map (fun z : ℂ => Complex.mk a (Real.sqrt 2*z.im)) circularLaw =
      Measure.map (Complex.mk a) (volume.withDensity (fun y => ENNReal.ofReal (wallSemicircleDensity y))) := by
  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hsq : r^2 = 2 := Real.sq_sqrt (by norm_num)
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let S := {v : ℝ × ℝ | v.1^2 + v.2^2 ≤ 2}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  let e := Complex.measurableEquivRealProd.symm
  let F := chart 0 r⁻¹ r⁻¹ ∘ e
  have hF : Measurable F := (chart_cont ..).measurable.comp e.measurable
  have volumeF : Measure.map F μ = ENNReal.ofReal 2 • (volume : Measure ℂ) := by
    rw [show μ = volume by rw [Measure.volume_eq_prod], ← Measure.map_map (chart_cont ..).measurable e.measurable,
      Complex.volume_preserving_equiv_real_prod.symm.map_eq, chart_volume _ (inv_pos.mpr hr) (inv_pos.mpr hr)]
    congr 2
    rw [← mul_inv_rev, inv_inv, ← sq, hsq]
  have pre : F ⁻¹' Metric.closedBall 0 1 = S := by
    ext v
    change dist (Complex.mk (0+r⁻¹*v.1) (r⁻¹*v.2)) 0 ≤ 1 ↔ _
    rw [dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)),Complex.sq_norm]
    change (0+r⁻¹*v.1)*(0+r⁻¹*v.1)+(r⁻¹*v.2)*(r⁻¹*v.2) ≤ 1^2 ↔ v.1^2+v.2^2 ≤ 2
    rw [show (0+r⁻¹*v.1)*(0+r⁻¹*v.1)+(r⁻¹*v.2)*(r⁻¹*v.2) = (v.1^2+v.2^2)/r^2 by ring,
      one_pow, div_le_one (sq_pos_of_pos hr), hsq]
  let c := ENNReal.ofReal (1/(2*Real.pi))
  have mass : Measure.map F (c • μ.restrict S) = circularLaw := by
    rw [← pre, Measure.map_smul _ hF.aemeasurable,← Measure.restrict_map hF measurableSet_closedBall,
      volumeF,Measure.restrict_smul,smul_smul,circularLaw,normalisedArea,Measure.restrict_smul]
    congr 1
    rw [← ENNReal.ofReal_mul (show 0 ≤ 1/(2*Real.pi) by positivity)]
    congr 1
    ring
  have mkMeas : Measurable (Complex.mk a) := (Stage4.Proofs.Fubini.continuous_mk
    (continuous_const (y := a)) continuous_id).measurable
  have projMeas : Measurable (fun z : ℂ => Complex.mk a (r*z.im)) :=
    mkMeas.comp (measurable_const.mul Complex.continuous_im.measurable)
  rw [← mass,Measure.map_map projMeas hF]
  have he : (fun z : ℂ => Complex.mk a (Real.sqrt 2*z.im)) ∘ F = Complex.mk a ∘ Prod.snd := by
    ext v
    change Complex.mk a (r*(r⁻¹*v.2)) = Complex.mk a v.2
    rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  rw [he,← Measure.map_map mkMeas measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable]
  congr 1
  ext T hT
  rw [smul_apply,smul_eq_mul,Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT),
    withDensity_apply _ hT,Measure.prod_apply_symm ((measurable_snd hT).inter hS),← lintegral_indicator hT,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    by_cases h : |y| ≤ r
    · have h₂ : 0 ≤ 2-y^2 := by
        nlinarith [sq_abs y, sq_le_sq₀ (abs_nonneg y) hr.le |>.2 h]
      have hw := Real.sq_sqrt h₂
      have hset : (fun x : ℝ => (x,y)) ⁻¹' ((Prod.snd ⁻¹' T) ∩ S) =
          Icc (-Real.sqrt (2-y^2)) (Real.sqrt (2-y^2)) := by
        ext x
        change (y ∈ T ∧ x^2+y^2 ≤ 2) ↔ -_ ≤ x ∧ x ≤ _
        rw [← abs_le, ← sq_le_sq₀ (abs_nonneg x) (Real.sqrt_nonneg _),sq_abs,hw]
        constructor <;> intro v
        · linarith [v.2]
        · exact ⟨hy,by linarith⟩
      rw [hset,Real.volume_Icc,wallSemicircleDensity,ite_eq_left h]
      rw [← ENNReal.ofReal_mul (show 0 ≤ 1/(2*Real.pi) by positivity)]
      congr 1
      ring
    · have h₂ : 2 < y^2 := by
        have := sq_lt_sq₀ hr.le (abs_nonneg y) |>.2 (lt_of_not_ge h)
        nlinarith [sq_abs y]
      have hset : (fun x : ℝ => (x,y)) ⁻¹' ((Prod.snd ⁻¹' T) ∩ S) = ∅ := by
        ext x
        change (y ∈ T ∧ x^2+y^2 ≤ 2) ↔ False
        constructor
        · intro v; nlinarith [v.2, sq_nonneg x]
        · exact False.elim
      rw [wallSemicircleDensity,ite_eq_right h,hset]; simp
  · have hset : (fun x : ℝ => (x,y)) ⁻¹' ((Prod.snd ⁻¹' T) ∩ S) = ∅ := by
      ext x; simp [hy]
    simp [hset,indicator_of_notMem hy]


private theorem chartLimit (a : ℝ) (z : ℂ) :
    Tendsto (fun t : Ici (0:ℝ) => chart (regEllipseCentre t a) (regEllipseXRadius t)
      (regEllipseYRadius t) z) atTop (𝓝 (Complex.mk a (Real.sqrt 2*z.im))) := by
  have hs := Stage2.Proofs.BoundaryLimit.strength_limit
  have hb : Tendsto regEllipseYRadius atTop (𝓝 (Real.sqrt 2)) := by
    change Tendsto (fun t => Real.sqrt (1+(regStrength t:ℝ))) atTop _
    convert (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x := (1:ℝ))).add hs) using 1 <;> first | rfl | norm_num
  have hx : Tendsto regEllipseXRadius atTop (𝓝 0) := by
    change Tendsto ((fun t : Ici (0:ℝ) => 1-(regStrength t:ℝ)) / regEllipseYRadius) atTop _
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hs).div hb (by positivity))
  have hc : Tendsto (fun t => regEllipseCentre t a) atTop (𝓝 a) := by
    have h := (((tendsto_const_nhds (x := (2:ℝ))).mul hs).mul_const a).div
      ((tendsto_const_nhds (x := (1:ℝ))).add hs) (by norm_num)
    change Tendsto ((fun t : Ici (0:ℝ) => 2*(regStrength t:ℝ)*a) / fun t => 1+(regStrength t:ℝ)) atTop _
    convert h using 1
    congr 1
    ring
  have hh : Tendsto (fun t => regEllipseCentre t a + regEllipseXRadius t * z.re) atTop (𝓝 a) := by
    simpa using hc.add (hx.mul_const z.re)
  exact ((Stage4.Proofs.Fubini.continuous_mk (continuous_fst (X := ℝ) (Y := ℝ)) continuous_snd).tendsto
    (a,Real.sqrt 2 * z.im)).comp (hh.prodMk_nhds (hb.mul_const z.im))

private theorem ellipseLimit (a : ℝ) (φ : BoundedContinuousFunction ℂ ℝ) :
    Tendsto (fun t : Ici (0:ℝ) => ∫ z, φ z ∂regEllipseMeasure t a) atTop
      (𝓝 (∫ z, φ z ∂Measure.map (Complex.mk a)
        (volume.withDensity (fun y => ENNReal.ofReal (wallSemicircleDensity y))))) := by
  let _ := Stage6.Proofs.DiskMeasure.probability
  let P := fun z : ℂ => Complex.mk a (Real.sqrt 2*z.im)
  have hP : Continuous P := Stage4.Proofs.Fubini.continuous_mk continuous_const
    (continuous_const.mul Complex.continuous_im)
  rw [← diskProjection a, integral_map hP.measurable.aemeasurable φ.continuous.aestronglyMeasurable]
  simp_rw [← candidate_map,integral_map (chart_cont ..).measurable.aemeasurable φ.continuous.aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖φ‖)
  · exact .of_forall fun t => (φ.continuous.comp (chart_cont ..)).aestronglyMeasurable
  · exact .of_forall fun t => ae_of_all _ (fun _ => φ.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ fun z => (φ.continuous.tendsto _).comp (chartLimit a z)

/-- The unique finite-penalty equilibria recover the circular and wall semicircle laws
at every fixed wall in either closed outer regime. -/
public theorem regularisedEquilibrium_outer_limit (a : ℝ) (ha : a ≤ -1 ∨ Real.sqrt 2 ≤ a) :
    ∃ ν : ProbabilityMeasure ℂ, (ν : Measure ℂ) = explicitWallFamily a ∧
      ∃ m : Ici (0 : ℝ) → ProbabilityMeasure ℂ,
        (∀ t (μ : Measure ℂ), IsQuadraticEquilibrium (wallPenalty t a) μ ↔ μ = (m t : Measure ℂ)) ∧
          Tendsto m atTop (𝓝 ν) := by
  rcases ha with ha | ha
  · let ν : ProbabilityMeasure ℂ := ⟨circularLaw,Stage6.Proofs.DiskMeasure.probability⟩
    refine ⟨ν,?_,fun _ => ν,fun t => (regularisedEquilibrium_disc t a ha).2.2,tendsto_const_nhds⟩
    simp [ν,explicitWallFamily,ha]
  · have hleft : ¬ a ≤ -1 := by linarith [Real.sqrt_nonneg 2]
    have houter := fun t : Ici (0:ℝ) =>
      (Real.sqrt_le_sqrt (show 1 + (regStrength t : ℝ) ≤ 2 by
        linarith [(Stage8.Proofs.Geometry.lambda_bounds t).2])).trans ha
    let m : Ici (0:ℝ) → ProbabilityMeasure ℂ :=
      fun t => ⟨regEllipseMeasure t a,(regularisedEquilibrium_ellipse t a (houter t)).1⟩
    let P := fun z : ℂ => Complex.mk a (Real.sqrt 2*z.im)
    have hp : Continuous P := Stage4.Proofs.Fubini.continuous_mk continuous_const
      (continuous_const.mul Complex.continuous_im)
    let ν : ProbabilityMeasure ℂ := ⟨Measure.map P circularLaw,
      (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).2 Stage6.Proofs.DiskMeasure.probability⟩
    have hv : (ν : Measure ℂ) = Measure.map (Complex.mk a)
        (volume.withDensity (fun y => ENNReal.ofReal (wallSemicircleDensity y))) := diskProjection a
    refine ⟨ν,?_,m,fun t => (regularisedEquilibrium_ellipse t a (houter t)).2.2,?_⟩
    · rw [explicitWallFamily,dite_eq_right (fun h : a ∈ Ioo (-1:ℝ) (Real.sqrt 2) => ha.not_gt h.2),ite_eq_right hleft]
      exact hv
    · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro φ
      rw [hv]
      exact ellipseLimit a φ

end
end ConstrainedGinibre
