module
public import ConstrainedGinibre.ProofInputs.Stage10F.Smooth
public import ConstrainedGinibre.ProofInputs.Stage10F.Variation
public import ConstrainedGinibre.ProofInputs.Stage10F.Trial
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric ConstrainedGinibre
open scoped Topology ENNReal BigOperators
namespace Stage10F

private theorem sum_pair_le {n : ℕ} (z : Fin n → ℂ) (hz : Function.Injective z) {b : ℂ} {d t : ℝ}
    (hr : 0 < t*d) (ht : 0 < t) (ht' : t < 1) :
    (∑ i, ∑ j, pairCost (t*d) (center t b (z i)) (center t b (z j))) ≤
    (n:ℝ)*(-Real.log (t*d)+1/2) - (∑ i, ∑ j ∈ Finset.univ.erase i, logDist (z i,z j)) -
      (n:ℝ)^2*Real.log (1-t) := by
  classical
  let D := -Real.log (t*d)+1/2
  let L := Real.log (1-t)
  have hL : L ≤ 0 := Real.log_nonpos (sub_nonneg.mpr ht'.le) (by linarith)
  have hh (i j : Fin n) : pairCost (t*d) (center t b (z i)) (center t b (z j)) ≤
      (if j = i then D else -logDist (z i,z j)) - L := by
    split_ifs with h
    · subst j; exact (pairCost_uniform hr _ _).trans (by linarith : D ≤ D-L)
    · have hne : z i ≠ z j := hz.ne (Ne.symm h)
      have hdif : center t b (z i) ≠ center t b (z j) := by
        intro h0
        have hd := center_dist ht' b (z i) (z j)
        rw [h0, sub_self, norm_zero] at hd
        exact (mul_pos (sub_pos.mpr ht') (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).ne hd
      have hC := pairCost_center hr hdif
      rw [center_dist ht', Real.log_mul (sub_pos.mpr ht').ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))] at hC
      dsimp [logDist,L]; linarith
  have row (i : Fin n) : (∑ j : Fin n, ((if j=i then D else -logDist (z i,z j)) - L)) =
      D - (∑ j ∈ Finset.univ.erase i, logDist (z i,z j)) - n*L := by
    rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [ite_eq_left,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : (∑ j ∈ Finset.univ.erase i, if j=i then D else -logDist (z i,z j)) =
      ∑ j ∈ Finset.univ.erase i, -logDist (z i,z j) :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [this, Finset.sum_neg_distrib]; simp; ring
  apply (Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hh i j)).trans_eq
  simp_rw [row]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,D,L]
  ring

/-- Apply the variational minimum to smoothed empirical mass. Keep one Gaussian factor per particle for the final integration. -/
theorem confine_weight {n : ℕ} (hn : 0 < n) {K : Set ℂ} {e : ℝ}
    (he : (gaussianMinimum K : EReal) = (e : EReal)) (hK : IsClosed K) (hc : Convex ℝ K)
    {b : ℂ} {d t : ℝ} (hd : 0 < d) (hb : closedBall b d ⊆ K) (ht : 0 < t) (ht' : t < 1)
    (hnt : 1 ≤ (n:ℝ)*t) (z : Fin n → ℂ) (hz : Function.Injective z) (hk : z ∈ allIn n K) :
    logWeight z ≤ (-e+t*(‖b‖+d)^2-Real.log (1-t))*(n:ℝ)^2 +
      n*(-Real.log (t*d)+1/2) - ∑ i, moment (z i) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hzm : Measurable z := measurable_of_countable _
  let μ := indexLaw n
  let ν := smooth μ z hzm b d t
  have hs := smooth_mem (μ:=μ) hzm hK hc hd hb ht ht' (ae_of_all _ (fun i => hk i))
  obtain ⟨hQ,hM⟩ := smooth_moment (μ:=μ) hzm (finite_int _ _) b hd ht ht'
  obtain ⟨hD,hL,_,hP⟩ := smooth_pair (μ:=μ) hzm b (mul_pos ht hd) hQ
  have hv := minimum_le he hK ν hs hD hL hQ
  change e ≤ (∫ y, moment y ∂ν) - ∫ p, logDist p ∂ν.prod ν at hv
  rw [sub_eq_add_neg,hP] at hv
  rw [index_pair_integral] at hv
  rw [index_integral] at hM
  have hsum := sum_pair_le (b:=b) z hz (mul_pos ht hd) ht ht'
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let Q := ∑ i, moment (z i)
  let S := ∑ i, ∑ j ∈ Finset.univ.erase i, logDist (z i,z j)
  let P := ∑ i, ∑ j, pairCost (t*d) (center t b (z i)) (center t b (z j))
  let C := (‖b‖+d)^2
  let D := -Real.log (t*d)+1/2
  let L := Real.log (1-t)
  change e ≤ (∫ y, moment y ∂ν)+(n:ℝ)⁻¹^2*P at hv
  change (∫ y, moment y ∂ν) ≤ (1-t)*((n:ℝ)⁻¹*Q)+t*C at hM
  change P ≤ n*D-S-(n:ℝ)^2*L at hsum
  have hh : e ≤ (1-t)*((n:ℝ)⁻¹*Q)+t*C+(n:ℝ)⁻¹^2*P := hv.trans (by linarith)
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (n:ℝ))
  field_simp [hnR.ne'] at hh'
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [logWeight_eq]
  change S - n*Q ≤ (-e+t*C-L)*(n:ℝ)^2+n*D-Q
  nlinarith [mul_le_mul_of_nonneg_right hnt hQ0]
end Stage10F
end
