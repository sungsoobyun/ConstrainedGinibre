module
public import ConstrainedGinibre.ProofInputs.EllipseC
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Inverse
@[expose] public noncomputable section
open Complex Set Filter Metric Function
open scoped Topology ComplexConjugate NNReal
namespace Stage10D
def fold (w : ℂ) : ℂ := if ‖w‖ ≤ 1 then conj w else w⁻¹

private theorem cross_bound {w u : ℂ} (hw : ‖w‖ ≤ 1) (hu : 1 < ‖u‖) :
    ‖conj w - u⁻¹‖ ≤ ‖w-u‖ := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by linarith)
  have h : ‖w-u‖^2 - ‖conj w*u-1‖^2 = (‖u‖^2-1)*(1-‖w‖^2) := by
    simp [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im]
    ring
  have hs : ‖conj w*u-1‖ ≤ ‖w-u‖ := by
    have hn := mul_nonneg (show 0 ≤ ‖u‖^2-1 by nlinarith) (show 0 ≤ 1-‖w‖^2 by nlinarith [norm_nonneg w])
    nlinarith [norm_nonneg (w-u), norm_nonneg (conj w*u-1)]
  rw [show conj w-u⁻¹ = (conj w*u-1)/u by field_simp, norm_div]
  exact (div_le_self (norm_nonneg _) hu.le).trans hs

theorem fold_lip : LipschitzWith 1 fold := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro w u
  simp only [NNReal.coe_one,one_mul]
  by_cases hw : ‖w‖ ≤ 1 <;> by_cases hu : ‖u‖ ≤ 1
  · simp [fold,hw,hu,← map_sub]
  · simpa [fold,hw,hu] using cross_bound hw (lt_of_not_ge hu)
  · simpa [fold,hw,hu,norm_sub_rev u w,norm_sub_rev (conj u) w⁻¹] using cross_bound hu (lt_of_not_ge hw)
  · have hw' : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hu' : u ≠ 0 := norm_pos_iff.mp (by linarith)
    simp only [fold, if_neg hw, if_neg hu]
    rw [show w⁻¹-u⁻¹ = (u-w)/(w*u) by field_simp [hw',hu'] <;> ring, norm_div, norm_mul, norm_sub_rev u w]
    apply div_le_self (norm_nonneg _)
    exact one_le_mul_of_one_le_of_one_le (le_of_lt (lt_of_not_ge hw)) (le_of_lt (lt_of_not_ge hu))

def T (a b : ℝ) (w : ℂ) := (a:ℂ)*w+(b:ℂ)*fold w

theorem lower_T {a b : ℝ} (ha : |b| < a) (w u : ℂ) :
    (a-|b|)*‖w-u‖ ≤ ‖T a b w-T a b u‖ := by
  have hp : 0 < a := (abs_nonneg b).trans_lt ha
  have h := norm_sub_le (T a b w-T a b u) ((b:ℂ)*(fold w-fold u))
  rw [show T a b w-T a b u-b*(fold w-fold u) = (a:ℂ)*(w-u) by unfold T; ring,
      norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at h
  have hl := (lipschitzWith_iff_norm_sub_le.mp fold_lip w u)
  simp only [NNReal.coe_one,one_mul] at hl
  nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg b)]

theorem bij_T {a b : ℝ} (ha : |b| < a) : Bijective (T a b) := by
  have hp := (abs_nonneg b).trans_lt ha
  constructor
  · intro w u he
    have h := lower_T ha w u
    rw [he,sub_self,norm_zero] at h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr ha) (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  · intro z
    let G := fun w : ℂ => (z-(b:ℂ)*fold w)/(a:ℂ)
    have hc : ContractingWith (Real.toNNReal (|b|/a)) G := by
      have hq := div_nonneg (abs_nonneg b) hp.le
      refine ⟨by exact_mod_cast (show (Real.toNNReal (|b|/a):ℝ) < (1:ℝ) by rw [Real.coe_toNNReal _ hq]; exact (div_lt_one hp).mpr ha), ?_⟩
      apply lipschitzWith_iff_norm_sub_le.mpr
      intro w u
      have hl := lipschitzWith_iff_norm_sub_le.mp fold_lip w u
      simp only [NNReal.coe_one,one_mul] at hl
      rw [show G w-G u = (b:ℂ)/(a:ℂ)*(fold u-fold w) by dsimp [G]; ring,norm_mul,norm_div,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
        Real.coe_toNNReal _ hq,norm_sub_rev (fold u) (fold w)]
      exact mul_le_mul_of_nonneg_left hl hq
    let w := hc.fixedPoint G
    have hw : (z-(b:ℂ)*fold w)/(a:ℂ)=w := hc.fixedPoint_isFixedPt
    have hn : (a:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    exact ⟨w, by unfold T; linear_combination -((div_eq_iff hn).mp hw)⟩

def coord (a b : ℝ) (h : |b| < a) := (Equiv.ofBijective (T a b) (bij_T h)).symm

theorem T_coord {a b : ℝ} (h : |b| < a) (z : ℂ) : T a b (coord a b h z) = z :=
  (Equiv.ofBijective (T a b) (bij_T h)).apply_symm_apply z

theorem coord_T {a b : ℝ} (h : |b| < a) (w : ℂ) : coord a b h (T a b w) = w :=
  (Equiv.ofBijective (T a b) (bij_T h)).symm_apply_apply w

theorem coord_lip {a b : ℝ} (h : |b| < a) :
    LipschitzWith (Real.toNNReal (a-|b|)⁻¹) (coord a b h) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro z y
  have hp := sub_pos.mpr h
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hp.le), ← div_eq_inv_mul, le_div_iff₀ hp,mul_comm]
  simpa only [T_coord] using lower_T h (coord a b h z) (coord a b h y)

end Stage10D
end
