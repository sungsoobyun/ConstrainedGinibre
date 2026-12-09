module

public import ConstrainedGinibre.Stage7.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Fubini

/-! Stage 7. Support. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage7.Proofs.Support

theorem singularSupport_extension (q : QParam) :
    (wallPart q).support = {z : ℂ | z.re = qWall q ∧ |z.im| ≤ peakHeight q} ∧
    contactHeight q < peakHeight q := by
  refine ⟨Subset.antisymm (hardWall_slice q).2.1 ?_, (height_at_peak q).2.2.1⟩
  let f := Complex.mk (qWall q)
  have hf : Continuous f := Stage4.Proofs.Fubini.continuous_mk continuous_const continuous_id
  have hI : Ioo (-(peakHeight q)) (peakHeight q) ⊆ f ⁻¹' (wallPart q).support := by
    intro y hy
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    obtain ⟨V,hV,ho,hyV⟩ := mem_nhds_iff.mp hU
    apply lt_of_lt_of_le _ (measure_mono hV)
    rw [wallPart, Measure.map_apply hf.measurable ho.measurableSet,
      withDensity_apply _ (hf.measurable ho.measurableSet)]
    apply (setLIntegral_pos_iff (ENNReal.continuous_ofReal.measurable.comp (wallDensity_regular q).1)).mpr
    let W := Ioo (-peakHeight q) (peakHeight q) ∩ f ⁻¹' V
    have hW : IsOpen W := isOpen_Ioo.inter (ho.preimage hf)
    refine (hW.measure_pos volume ⟨y,hy,hyV⟩).trans_le (measure_mono ?_)
    intro x hx
    exact ⟨(ENNReal.ofReal_pos.mpr (((wallDensity_regular q).2.2.1 x).mpr (abs_lt.mpr hx.1))).ne',hx.2⟩
  have hb := (height_endpoints_contact q).2.2.trans (height_at_peak q).2.2.1
  have hc := closure_minimal hI (Measure.isClosed_support.preimage hf)
  rw [closure_Ioo (by linarith : -peakHeight q ≠ peakHeight q)] at hc
  intro z hz
  obtain ⟨hx,hy⟩ := hz
  have he : f z.im = z := Complex.ext hx.symm rfl
  rw [← he]
  exact hc (abs_le.mp hy)

end ConstrainedGinibre.Stage7.Proofs.Support
end
