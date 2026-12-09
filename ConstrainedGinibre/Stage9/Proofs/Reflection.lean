module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Moment
public import ConstrainedGinibre.Stage4.Proofs.Levels
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Stage 9. Reflection. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Reflection

open Stage4.Proofs.Levels

theorem minus_cont (q : QParam) : Continuous (uMinus q) := by
  let p := (peakPoint q : ℝ)
  let f (x : Icc (-1:ℝ) p) : Icc (0:ℝ) (peakHeight q) :=
    ⟨hardHeight q x, by
      have h := (increasing q).monotoneOn (left_mem_Icc.mpr (peakPoint q).property.1.le) x.property x.property.1
      simpa only [(show hardHeight q (-1) = 0 from (height_endpoints_contact q).1)] using h,
      (increasing q).monotoneOn x.property (right_mem_Icc.mpr (peakPoint q).property.1.le) x.property.2⟩
  let e : Icc (-1:ℝ) p ≃ Icc (0:ℝ) (peakHeight q) :=
    ⟨f,uMinus q,(fun x => ((uMinus_spec q (f x) x).mp rfl).symm),
      fun y => Subtype.ext (lower_value q y)⟩
  have hc : Continuous e := ((height_cont q).comp continuous_subtypeVal).subtype_mk _
  exact hc.homeoOfEquivCompactToT2.symm.continuous

theorem plus_cont (q : QParam) : Continuous (uPlus q) := by
  let p := (peakPoint q : ℝ)
  let f (x : Icc p (q:ℝ)) : Icc (contactHeight q) (peakHeight q) :=
    ⟨hardHeight q x, by
      have h := (decreasing q).antitoneOn x.property (right_mem_Icc.mpr (peakPoint q).property.2.le) x.property.2
      simpa only [(show hardHeight q (q:ℝ) = contactHeight q from (height_endpoints_contact q).2.1)] using h,
      (decreasing q).antitoneOn (left_mem_Icc.mpr (peakPoint q).property.2.le) x.property x.property.1⟩
  let e : Icc p (q:ℝ) ≃ Icc (contactHeight q) (peakHeight q) :=
    ⟨f,uPlus q,(fun x => ((uPlus_spec q (f x) x).mp rfl).symm),
      fun y => Subtype.ext (upper_value q y)⟩
  have hc : Continuous e := ((height_cont q).comp continuous_subtypeVal).subtype_mk _
  exact hc.homeoOfEquivCompactToT2.symm.continuous

theorem continuous_density (q : QParam) : Continuous (wallDensity q) := by
  have hc := (height_endpoints_contact q).2.2
  have hb := (height_at_peak q).2.2.1
  let L := projIcc 0 (peakHeight q) (hc.trans hb).le
  let U := projIcc (contactHeight q) (peakHeight q) hb.le
  let f (y : ℝ) := qRadius q/Real.pi * ((uPlus q (U |y|) : ℝ)-(uMinus q (L |y|) : ℝ))
  have hf : Continuous f := continuous_const.mul
    ((continuous_subtypeVal.comp ((plus_cont q).comp (continuous_projIcc.comp continuous_abs))).sub
      (continuous_subtypeVal.comp ((minus_cont q).comp (continuous_projIcc.comp continuous_abs))))
  apply hf.congr
  intro y
  dsimp [f,L,U]
  let p := (peakPoint q : ℝ)
  have upc : ∀ h, (uPlus q ⟨contactHeight q,h⟩ : ℝ) = (q:ℝ) := by
    intro h
    exact congrArg Subtype.val (((uPlus_spec q _ ⟨q,right_mem_Icc.mpr (peakPoint q).property.2.le⟩).mp
      (height_endpoints_contact q).2.1).symm)
  have upb : ∀ h, (uPlus q ⟨peakHeight q,h⟩ : ℝ) = p := by
    intro h
    exact congrArg Subtype.val (((uPlus_spec q _ ⟨p,left_mem_Icc.mpr (peakPoint q).property.2.le⟩).mp rfl).symm)
  have lob : ∀ h, (uMinus q ⟨peakHeight q,h⟩ : ℝ) = p := by
    intro h
    exact congrArg Subtype.val (((uMinus_spec q _ ⟨p,right_mem_Icc.mpr (peakPoint q).property.1.le⟩).mp rfl).symm)
  by_cases hy : |y| ≤ contactHeight q
  · simp [wallDensity,hy,hy.trans hb.le,projIcc_of_le_left _ hy,projIcc_of_mem _ ⟨abs_nonneg y,hy.trans hb.le⟩,upc]
  by_cases hz : |y| ≤ peakHeight q
  · simp [wallDensity,hy,hz,projIcc_of_mem _ ⟨abs_nonneg y,hz⟩,projIcc_of_mem _ ⟨le_of_not_ge hy,hz⟩]
  · simp [wallDensity,hz,projIcc_of_right_le _ (le_of_not_ge hz),upb,lob]

theorem hardMeasure_reflection (q : QParam) :
    Measure.map (fun z : ℂ => star z) (explicitHardMeasure q) = explicitHardMeasure q ∧
      Function.Even (wallDensity q) ∧ Continuous (wallDensity q) := by
  have he (y : ℝ) : wallDensity q (-y) = wallDensity q y := by simp only [wallDensity,abs_neg]
  refine ⟨?_,he, continuous_density q⟩
  have hs : Measurable (fun z : ℂ => star z) := continuous_star.measurable
  have hA : Measure.map (fun z : ℂ => star z) normalisedArea = normalisedArea := by
    unfold normalisedArea
    rw [Measure.map_smul _ hs.aemeasurable]
    exact congrArg _ Complex.conjLIE.measurePreserving.map_eq
  have hpre : (fun z : ℂ => star z) ⁻¹' hardBulk q = hardBulk q := by
    ext z
    simp [hardBulk,Complex.star_def]
  have hB := Measure.restrict_map (μ := normalisedArea) hs (hardBulk_slice q).1.measurableSet
  rw [hA,hpre] at hB
  change Measure.map _ (_ + _) = _ + _
  rw [Measure.map_add _ _ hs,hB.symm]
  congr 1
  let ρ := fun y => ENNReal.ofReal (wallDensity q y)
  have hm : Measurable ρ := (wallDensity_regular q).1.ennreal_ofReal
  have hn : Measure.map Neg.neg (volume.withDensity ρ) = volume.withDensity ρ := by
    ext S hS
    rw [Measure.map_apply continuous_neg.measurable hS,withDensity_apply _ (continuous_neg.measurable hS),
      withDensity_apply _ hS]
    have hi := setLIntegral_map (μ := (volume:Measure ℝ)) hS hm continuous_neg.measurable
    rw [Measure.map_neg_eq_self] at hi
    simpa [ρ,he] using hi.symm
  have hm' := Moment.mk_meas (qWall q)
  unfold wallPart
  rw [Measure.map_map hs hm']
  have hcomp : (fun z : ℂ => star z) ∘ Complex.mk (qWall q) = Complex.mk (qWall q) ∘ Neg.neg := by
    funext y; rfl
  rw [hcomp,← Measure.map_map hm' continuous_neg.measurable,hn]

end ConstrainedGinibre.Stage9.Proofs.Reflection
end
