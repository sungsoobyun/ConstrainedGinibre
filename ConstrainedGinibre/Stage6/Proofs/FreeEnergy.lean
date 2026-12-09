module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.Normalize
public import ConstrainedGinibre.Stage6.Proofs.Wall
public import ConstrainedGinibre.Stage6.Proofs.Area
public import ConstrainedGinibre.Stage6.Proofs.Minimum

/-! Stage 6. FreeEnergy. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.FreeEnergy

theorem constrained_partition_freeEnergy (wz : GaussianWZPrinciple) (ap : AnnularArgumentPrinciple)
    (kernel : CauchyDensityPrinciple) (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple)
    (newton : NewtonianDensityPrinciple) (frostman : QuadraticFrostmanPrinciple)
    (uniq : ClosedGaussianUniquenessPrinciple) (q : QParam) :
    Tendsto (fun N => scaledLog N (ginibrePartition N (hardHalfPlane (qWall q))))
      atTop (𝓝 (-(3 / 4 + mixedRate q))) := by
  let K := hardHalfPlane (qWall q)
  let e : ℝ := 3/4 + mixedRate q
  obtain ⟨hm, he⟩ := Minimum.hardMinimum_mixed ap kernel weyl removal newton frostman uniq q
  have hw := wz.freeEnergy K _ e (Wall.gaussianWZ_mixed_hypotheses ap kernel weyl removal q) hm he
  have hn : Tendsto (fun n : ℕ => Real.log Real.pi / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := (hw.const_mul 2).sub hn
  have hc : 2 * -(e/2) - 0 = -e := by ring
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨_, _, hpos, hfin, _⟩ := Normalize.ginibreNormalization n hn (qWall q)
  have hz : (ginibrePartition n K).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
  simp only [Pi.sub_apply, Pi.mul_apply, scaledLog, Area.partition_area_scaling n K (hardHalfPlane_admissible _).1.measurableSet,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.log_mul (pow_ne_zero n Real.pi_ne_zero) hz, Real.log_pow]
  field_simp
  ring

end ConstrainedGinibre.Stage6.Proofs.FreeEnergy
end
