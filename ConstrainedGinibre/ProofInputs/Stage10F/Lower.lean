module
public import ConstrainedGinibre.ProofInputs.Stage10F.Smooth
public import ConstrainedGinibre.ProofInputs.Stage10F.Comparison
@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ConstrainedGinibre
open scoped ENNReal Topology
namespace Stage10F

theorem cap_pos {r : ℝ} (hr : 0 < r) : 0 < densityCap r := by unfold densityCap; positivity

/-- Smooth the minimizing law inside the constraint and compare with its independent product law. -/
theorem lower {K : Set ℂ} {μ : Measure ℂ} {e : ℝ} (h : GaussianWZHypotheses K μ)
    (hm : quadraticWeightedEnergy 0 μ = gaussianMinimum K)
    (he : (gaussianMinimum K : EReal) = (e : EReal))
    {b : ℂ} {d t : ℝ} (hd : 0 < d) (hb : closedBall b d ⊆ K) (ht : 0 < t) (ht' : t < 1) :
    ∃ B : ℝ, ∀ n : ℕ, 0 < n → 0 < (lebesguePartition n K).toReal ∧
      (-(e+t*(‖b‖+d)^2-Real.log (1-t)))*(n:ℝ)^2 + B*n ≤ Real.log (lebesguePartition n K).toReal := by
  obtain ⟨ha,hL,hE⟩ := wz_energy h hm he
  obtain ⟨hK,hconv,_,_,hprob,hS,hQ,_,_⟩ := h
  let _ := hprob
  let ν := smooth μ id measurable_id b d t
  have hr := mul_pos ht hd
  let c := densityCap (t*d)
  have hc : 0 < c := cap_pos hr
  obtain ⟨hQν, hmoment⟩ := smooth_moment (μ:=μ) measurable_id hQ b hd ht ht'
  obtain ⟨hdiag,hLν,hP,hI⟩ := smooth_pair (μ:=μ) measurable_id b hr hQν
  have hs : ∀ᵐ x ∂μ, x ∈ K := Filter.mem_of_superset Measure.support_mem_ae hS
  have hsν := smooth_mem (z:=id) measurable_id hK hconv hd hb ht ht' hs
  have hi : -(∫ p, logDist p ∂ν.prod ν) ≤ -(∫ p, logDist p ∂μ.prod μ)-Real.log (1-t) := by
    rw [hI]
    calc
      _ ≤ ∫ p, -logDist p-Real.log (1-t) ∂μ.prod μ := by
        apply integral_mono_ae hP (hL.neg.sub (integrable_const _))
        filter_upwards [ha] with p hp
        have hdif : center t b p.1 ≠ center t b p.2 := by
          intro hh
          have h0 := center_dist ht' b p.1 p.2
          rw [hh, sub_self, norm_zero] at h0
          exact (mul_pos (sub_pos.mpr ht') (norm_pos_iff.mpr (sub_ne_zero.mpr hp))).ne h0
        have hh := pairCost_center hr hdif
        rw [center_dist ht', Real.log_mul (sub_pos.mpr ht').ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp))] at hh
        dsimp [id,logDist] at *
        linarith
      _ = _ := by rw [integral_sub (f:=fun p => -logDist p) (g:=fun _ => Real.log (1-t)) hL.neg (integrable_const _), integral_neg]; simp
  let L := ∫ p, logDist p ∂ν.prod ν
  let Q := ∫ x, moment x ∂ν
  have hEQ : Q-L ≤ e+t*(‖b‖+d)^2-Real.log (1-t) := by
    change Q ≤ (1-t)*(∫ x, moment x ∂μ)+t*(‖b‖+d)^2 at hmoment
    change -L ≤ _ at hi
    have hm0 : 0 ≤ ∫ x, moment x ∂μ := integral_nonneg fun x => sq_nonneg _
    nlinarith [mul_nonneg ht.le hm0]
  refine ⟨-L-Real.log c, ?_⟩
  intro n hn
  have hh := trial_bound hn hK.measurableSet ν hsν hc (mix_le hr _ _ μ) hdiag hLν hQν
  change Real.exp ((n:ℝ)*(n-1:ℕ)*L-(n:ℝ)^2*Q) ≤ c^n*(lebesguePartition n K).toReal at hh
  have hz := pos_of_mul_pos_right ((Real.exp_pos _).trans_le hh) (pow_nonneg hc.le n)
  refine ⟨hz, ?_⟩
  have hlog := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp,Real.log_mul (pow_pos hc n).ne' hz.ne',Real.log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hlog
  nlinarith [mul_le_mul_of_nonneg_right hEQ (sq_nonneg (n:ℝ))]
end Stage10F
end
