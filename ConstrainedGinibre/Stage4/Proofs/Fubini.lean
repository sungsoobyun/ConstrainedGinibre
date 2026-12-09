module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Fubini

@[fun_prop] theorem continuous_mk {T : Type*} [TopologicalSpace T] {f g : T → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun t => Complex.mk (f t) (g t)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

theorem vertical_cont (φ : BoundedContinuousFunction ℂ ℝ) :
    Continuous (fun p : ℝ × ℝ => verticalIntegral φ p.1 p.2) := by
  let f (p : ℝ × ℝ) (y : ℝ) := φ (Complex.mk p.1 y)
  have hf : Continuous f.uncurry := φ.continuous.comp (by fun_prop : Continuous
    (fun v : (ℝ × ℝ) × ℝ => Complex.mk v.1.1 v.2))
  let h (p : ℝ × ℝ) := max p.2 0
  have hh : Continuous h := continuous_snd.max continuous_const
  have A := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := 0) hf hh
  have B := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := (volume : Measure ℝ)) (a₀ := 0) hf hh.neg
  apply (A.sub B).congr
  intro p
  have hc : Continuous (f p) := φ.continuous.comp (by fun_prop : Continuous (Complex.mk p.1))
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := (volume : Measure ℝ)) 0 (-(h p))) (hc.intervalIntegrable (-(h p)) (h p))
  change (∫ t in (0:ℝ)..h p, f p t) - (∫ t in (0:ℝ).. -(h p), f p t) = _
  rw [← he,add_sub_cancel_left]
  by_cases hp : 0 ≤ p.2
  · simp only [h,max_eq_left hp,intervalIntegral.integral_of_le (by linarith : -p.2 ≤ p.2)]
    exact integral_Ioc_eq_integral_Ioo
  · have hneg := le_of_not_ge hp
    simp [h,max_eq_right hneg,verticalIntegral,Ioo_eq_empty (by linarith : ¬ -p.2 < p.2)]

def sectionIntegral (S : Set ℂ) (φ : BoundedContinuousFunction ℂ ℝ) (x : ℝ) :=
  ∫ y in (Complex.mk x) ⁻¹' S, φ (Complex.mk x y)

theorem area_fubini (S : Set ℂ) (hS : MeasurableSet S) (hfin : (volume : Measure ℂ) S ≠ ⊤)
    (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z in S, φ z ∂normalisedArea) = (1 / Real.pi) * ∫ x, sectionIntegral S φ x := by
  let f := S.indicator (fun z : ℂ => φ z)
  letI : IsFiniteMeasure ((volume : Measure ℂ).restrict S) := ⟨by simpa using hfin.lt_top⟩
  have hI : Integrable f volume :=
    (integrable_indicator_iff hS).2 (φ.integrable (μ := (volume : Measure ℂ).restrict S))
  let e := Complex.measurableEquivRealProd.symm
  have hp := Complex.volume_preserving_equiv_real_prod.symm
  have hg := hp.integrable_comp_emb e.measurableEmbedding |>.mpr hI
  rw [normalisedArea,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  congr 1
  rw [← integral_indicator hS, ← hp.integral_comp' f,Measure.volume_eq_prod]
  change (∫ v : ℝ × ℝ, f (e v) ∂volume.prod volume) = _
  rw [integral_prod _ (by simpa only [e,Function.comp_def,Measure.volume_eq_prod] using hg)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∫ y : ℝ, f (Complex.mk x y)) = _
  have hm : Measurable (Complex.mk x) := (continuous_mk (continuous_const (y := x)) continuous_id).measurable
  rw [sectionIntegral, ← integral_indicator (hm hS)]
  rfl

theorem area_fubini_slice (S : Set ℂ) (hS : MeasurableSet S) (hfin : (volume : Measure ℂ) S ≠ ⊤)
    (J : Set ℝ) (hJ : MeasurableSet J) (φ : BoundedContinuousFunction ℂ ℝ) :
    (∫ z in S ∩ Complex.re ⁻¹' J, φ z ∂normalisedArea) =
      (1 / Real.pi) * ∫ x in J, sectionIntegral S φ x := by
  rw [area_fubini _ (hS.inter (Complex.continuous_re.measurable hJ))
    ((measure_mono inter_subset_left).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne, ← integral_indicator hJ]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x ∈ J
  · simp [sectionIntegral,indicator_of_mem hx,preimage_inter,hx,preimage]
  · simp [sectionIntegral,indicator_of_notMem hx,preimage_inter,hx,preimage]

theorem regularised_slice_integrability (p : MixedWall) (φ : BoundedContinuousFunction ℂ ℝ) :
    MeasurableSet (filledRegion p) ∧ Measurable (angularSlice p φ) ∧
    IntegrableOn (angularSlice p φ) (Icc 0 Real.pi) ∧
    ∀ θ ∈ Icc 0 Real.pi, IntegrableOn (fun y => φ (Complex.mk (boundaryX p θ) y))
      (Icc (-boundaryY p θ) (boundaryY p θ)) := by
  have ha : Continuous (angularSlice p φ) := (vertical_cont φ |>.comp
    ((boundary_regularity p).1.prodMk (boundary_regularity p).2.1)).mul Real.continuous_sin
  exact ⟨(boundary_geometry p).2.2.1.measurableSet,ha.measurable,ha.integrableOn_Icc,
    fun θ _ => (φ.continuous.comp (by fun_prop : Continuous (Complex.mk (boundaryX p θ)))).integrableOn_Icc⟩

end ConstrainedGinibre.Stage4.Proofs.Fubini
end
