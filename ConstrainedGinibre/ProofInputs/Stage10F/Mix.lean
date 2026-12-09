module
public import ConstrainedGinibre.ProofInputs.Stage10F.Cloud
public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
namespace Stage10F
variable {X : Type*} [MeasurableSpace X]

def cloudKernel (r : ℝ) (A : X → ℂ) (hA : Measurable A) : Kernel X ℂ where
  toFun x := cloud r (A x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hh (x : X) : cloud r (A x) s = disk ((fun u => A x+r • u) ⁻¹' s) := Measure.map_apply (by fun_prop) hs
    simp_rw [hh]
    exact measurable_measure_prodMk_left (ν := disk)
      ((show Measurable (fun p : X × ℂ => A p.1+r • p.2) by fun_prop) hs)
instance (r : ℝ) (A : X → ℂ) (hA : Measurable A) : IsMarkovKernel (cloudKernel r A hA) :=
  ⟨fun x => (inferInstance : IsProbabilityMeasure (cloud r (A x)))⟩

theorem integral_mixture {Y : Type*} [MeasurableSpace Y] {μ : Measure X} {κ : Kernel X Y}
    {f : Y → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact Kernel.integral_comp hf

theorem mix_le {r : ℝ} (hr : 0 < r) (A : X → ℂ) (hA : Measurable A)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    cloudKernel r A hA ∘ₘ μ ≤ ENNReal.ofReal (densityCap r) • volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  calc
    _ ≤ ∫⁻ _ : X, (ENNReal.ofReal (densityCap r) • (volume : Measure ℂ)) s ∂μ :=
      lintegral_mono (fun x => (cloud_le hr (A x)) s)
    _ = _ := by simp

theorem prod_mixture {Y : Type*} [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    (κ ∘ₘ μ).prod (κ ∘ₘ μ) = (κ ∥ₖ κ) ∘ₘ (μ.prod μ) := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.id_parallelComp_comp_parallelComp_id]

end Stage10F
end
