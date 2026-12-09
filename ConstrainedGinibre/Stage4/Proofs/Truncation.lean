module

public import ConstrainedGinibre.Stage4.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage3.Proofs.Energy

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage4.Proofs.Truncation

theorem boundedLogKernel_approximation (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ n : ℕ, Continuous (boundedLogKernel B n) ∧
        ∀ zw, -B ≤ boundedLogKernel B n zw ∧ boundedLogKernel B n zw ≤ (n : ℝ)) ∧
      (∀ zw, Monotone (fun n => boundedLogKernel B n zw)) ∧
      ∀ z ∈ K, ∀ w ∈ K,
        (⨆ n : ℕ, ((boundedLogKernel B n (z,w) : ℝ) : EReal)) = planeLogKernel z w := by
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  let B := 2*R+1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_,?_,?_⟩
  · intro n
    refine ⟨?_, fun zw => ⟨le_max_left _ _, max_le (by have := Nat.cast_nonneg (α := ℝ) n; linarith) ?_⟩⟩
    · unfold boundedLogKernel
      fun_prop (disch := intro x; exact (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne')
    · have h := Real.log_le_log (Real.exp_pos (-(n:ℝ))) (le_max_left (Real.exp (-(n:ℝ))) ‖zw.1-zw.2‖)
      rw [Real.log_exp] at h
      linarith
  · intro zw i j hij
    apply max_le_max le_rfl
    apply neg_le_neg
    apply Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _))
    exact max_le_max (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hij))) le_rfl
  · intro z hz w hw
    by_cases he : z = w
    · subst w
      simp only [planeLogKernel, edist_self, ENNReal.log_zero, EReal.neg_bot]
      apply (EReal.eq_top_iff_forall_lt _).mpr
      intro y
      obtain ⟨n,hn⟩ := exists_nat_gt y
      apply lt_of_lt_of_le _ (le_iSup (fun i : ℕ => ((boundedLogKernel B i (z,z) : ℝ) : EReal)) n)
      apply EReal.coe_lt_coe_iff.mpr
      simpa [boundedLogKernel, max_eq_left (Real.exp_pos _).le] using
        (lt_of_lt_of_le hn (le_max_right (-B) (n:ℝ)))
    · have hd := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      rw [Stage3.Proofs.Energy.pair_off 0 he]
      have hlog : Real.log ‖z-w‖ ≤ B := by
        have := Real.log_le_sub_one_of_pos hd
        dsimp [B]
        linarith [norm_sub_le z w,hbound z hz,hbound w hw]
      apply le_antisymm
      · apply iSup_le
        intro n
        apply EReal.coe_le_coe_iff.mpr
        exact max_le (neg_le_neg hlog) (neg_le_neg (Real.log_le_log hd (le_max_right _ _)))
      · obtain ⟨n,hn⟩ := exists_nat_ge (-Real.log ‖z-w‖)
        apply le_iSup_of_le n
        apply EReal.coe_le_coe_iff.mpr
        have hn' : Real.exp (-(n:ℝ)) ≤ ‖z-w‖ := by
          rw [← Real.exp_log hd]
          exact Real.exp_le_exp.mpr (by linarith)
        simp [boundedLogKernel,max_eq_right hn',max_eq_right (neg_le_neg hlog)]

end ConstrainedGinibre.Stage4.Proofs.Truncation
end
