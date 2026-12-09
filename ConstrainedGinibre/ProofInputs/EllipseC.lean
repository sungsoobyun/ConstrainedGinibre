module
public import ConstrainedGinibre.ProofInputs.WeakC
public import ConstrainedGinibre.Stage8.Proofs.Area
@[expose] public noncomputable section
open Set MeasureTheory ConstrainedGinibre Complex
open scoped NNReal ENNReal ComplexConjugate
namespace Stage10C

theorem ellipse_density_values (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    let K := closedAxisEllipse 0 A B
    ∃ F : ℂ → ℂ, (∀ z, HasCauchyValue (normalisedArea.restrict K) z (F z)) ∧
      Continuous F ∧ HasWeakDbarOn F (K.indicator (fun _ => 1)) univ := by
  let K := closedAxisEllipse 0 A B
  let ρ := K.indicator (fun _ => (1 : ℝ≥0))
  have hc : IsCompact K := Stage8.Proofs.Area.compact 0 hA hB
  have hr : BoundedCompactDensity ρ := by
    refine ⟨measurable_const.indicator hc.measurableSet, HasCompactSupport.intro hc ?_, 1, ?_⟩
    · intro z hz; simp [ρ,hz]
    · intro z; by_cases hz : z ∈ K <;> simp [ρ,hz]
  have hm : densityMeasure ρ = normalisedArea.restrict K := by
    have h : (fun z => (ρ z : ℝ≥0∞)) = K.indicator (fun _ => (1:ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ K <;> simp [ρ,hz]
    rw [densityMeasure, h, withDensity_indicator hc.measurableSet, withDensity_const, one_smul]
  have hid : (fun z => ((ρ z : ℝ) : ℂ)) = K.indicator (fun _ => (1:ℂ)) := by
    funext z; by_cases hz : z ∈ K <;> simp [ρ,hz]
  exact ⟨C ρ, hm ▸ cauchy_value hr, continuous_C hr, hid ▸ weak_C hr⟩

theorem ellipse_boundary_match (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (w : ℂ) (hw : ‖w‖ = 1) :
    let z := (((A+B)/2 : ℝ) : ℂ)*w + (((A-B)/2 : ℝ) : ℂ)/w
    star z - (((A-B)/(A+B) : ℝ) : ℂ)*z = (((2*A*B)/(A+B) : ℝ) : ℂ)/w := by
  dsimp only
  change conj _ - _ = _
  simp only [div_eq_mul_inv, map_add, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.inv_eq_conj hw, inv_inv]
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hs : ((A:ℂ)+B) ≠ 0 := by exact_mod_cast (add_pos hA hB).ne'
  push_cast
  field_simp [hn, hs]
  ring

end Stage10C
end
