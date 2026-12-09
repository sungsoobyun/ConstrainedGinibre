module

public import ConstrainedGinibre.Stage6.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage6.Proofs.Law
public import ConstrainedGinibre.Stage6.Proofs.StirlingLimit

/-! Stage 6. PartitionLimit. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
namespace ConstrainedGinibre.Stage6.Proofs.PartitionLimit

theorem gaussianPartition_limit (law : GinibreEigenvalueLawPrinciple) :
    Tendsto (fun N => scaledLog N (ginibrePartition N univ)) atTop (𝓝 (-(3/4 : ℝ))) := by
  apply StirlingLimit.logZ_limit.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : ((n*(n+1)/2 : ℕ) : ℝ) = (n:ℝ)*(n+1)/2 := by
    rw [Nat.cast_div (Nat.two_dvd_mul_add_one n) (by norm_num : (2:ℝ) ≠ 0)]
    push_cast
    rfl
  have hs : (∑ j ∈ Finset.range n, Real.log (((j+1).factorial : ℕ):ℝ)) =
      Real.log (n.factorial:ℝ) + ∑ j ∈ Finset.range n, Real.log (j.factorial : ℝ) := by
    clear hn hp he
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [ih]
      ring
  rw [scaledLog, Law.gaussianPartition_exact law n hn, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_prod (fun j _ => by positivity), Real.log_pow, he]
  rw [StirlingLimit.logZ, hs]

end ConstrainedGinibre.Stage6.Proofs.PartitionLimit
end
