module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.FreeEnergy
public import ConstrainedGinibre.Stage6.Proofs.PartitionLimit

/-! Stage 6. LowerTail. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.LowerTail

theorem ginibre_lowerTail (law : GinibreEigenvalueLawPrinciple) (wz : GaussianWZPrinciple)
    (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple)
    (removal : ContinuousRemovalPrinciple) (newton : NewtonianDensityPrinciple)
    (frostman : QuadraticFrostmanPrinciple) (uniq : ClosedGaussianUniquenessPrinciple)
    (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃ q : QParam, qWall q = a ∧
      Tendsto (fun N => scaledLog N (ginibreEigenvalueLaw N (allIn N (hardHalfPlane a))))
        atTop (𝓝 (-mixedRate q)) ∧
      Tendsto (fun N => scaledLog N (ginibreMatrixLaw N (matrixHalfPlane N a)))
        atTop (𝓝 (-mixedRate q)) := by
  obtain ⟨q, _, hq⟩ := qWall_strictMono_bijOn.2.surjOn ha
  subst a
  have hn := FreeEnergy.constrained_partition_freeEnergy wz ap kernel weyl removal newton frostman uniq q
  have hd := PartitionLimit.gaussianPartition_limit law
  have ht := hn.sub hd
  have hc : -(3 / 4 + mixedRate q) - -(3/4 : ℝ) = -mixedRate q := by ring
  rw [hc] at ht
  have hE : Tendsto (fun n => scaledLog n (ginibreEigenvalueLaw n (allIn n (hardHalfPlane (qWall q)))))
      atTop (𝓝 (-mixedRate q)) := by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with n h
    obtain ⟨hp, hf, hP, hF, _⟩ := Normalize.ginibreNormalization n h (qWall q)
    rw [(Ratio.halfPlane_partition_ratio n h (qWall q)).2]
    simp only [scaledLog, ENNReal.toReal_div, Real.log_div (ENNReal.toReal_pos hP.ne' hF.ne).ne'
      (ENNReal.toReal_pos hp.ne' hf.ne).ne', sub_div]
  refine ⟨q, rfl, hE, hE.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n h
  rw [(Law.matrixHalfPlane_law law n h (qWall q)).2]

end ConstrainedGinibre.Stage6.Proofs.LowerTail
end
