module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateChart
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Stage 9. PeakScale. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.PeakScale

open Real Profiles

abbrev m (q : QParam) : ℝ := peakPoint q
def δ (q : QParam) := 1+(q:ℝ)
def r (q : QParam) := Real.sqrt (2*δ q)
def d (q : QParam) := (q:ℝ)-m q
def A (q : QParam) := 2*Real.pi-Real.arccos q
abbrev s (q : QParam) := Cap.arc (q:ℝ)
abbrev v (q : QParam) := Cap.arc (m q)
def N (q : QParam) := 1-(q:ℝ)*m q+s q*v q
def T (q : QParam) := (s q-A q*m q)/v q

theorem m_range (q : QParam) : m q ∈ Ioo (-1:ℝ) 1 := ⟨(peakPoint q).property.1,(peakPoint q).property.2.trans q.property.2⟩
theorem posδ (q : QParam) : 0 < δ q := by unfold δ;linarith [q.property.1]
theorem posr (q : QParam) : 0 < r q := Real.sqrt_pos.mpr (mul_pos (by norm_num) (posδ q))
theorem posd (q : QParam) : 0 < d q := sub_pos.mpr (peakPoint q).property.2
theorem poss (q : QParam) : 0 < s q := Cap.arc_pos q.property
theorem posv (q : QParam) : 0 < v q := Cap.arc_pos (m_range q)
theorem sqr (q : QParam) : r q^2=2*δ q := Real.sq_sqrt (mul_nonneg (by norm_num) (posδ q).le)
theorem sqs (q : QParam) : s q^2=1-(q:ℝ)^2 := Real.sq_sqrt (Real.sqrt_pos.mp (poss q)).le
theorem sqv (q : QParam) : v q^2=1-(m q)^2 := Real.sq_sqrt (Real.sqrt_pos.mp (posv q)).le
theorem posN (q : QParam) : 0 < N q := by
  have hq := abs_lt.mpr q.property
  have hm := abs_lt.mpr (m_range q)
  have hp : |(q:ℝ)*m q| < 1 := by rw [abs_mul];nlinarith only [mul_nonneg (abs_nonneg (q:ℝ)) (sub_nonneg.mpr hm.le),hq]
  dsimp [N]; linarith [le_abs_self ((q:ℝ)*m q),mul_pos (poss q) (posv q)]

theorem peak_log (q : QParam) : Real.log (N q/d q) = T q := by
  have hd := (height_hasDerivAt q (m_range q) (peakPoint q).property.2.ne).deriv
  have hz := (peakPoint_spec q _).2 rfl
  rw [hz] at hd
  have hs := Real.sqrt_pos.mp (poss q)
  rw [Real.sqrt_mul hs.le,abs_of_neg (sub_neg.mpr (peakPoint q).property.2),neg_sub] at hd
  change 0=qRadius q/Real.pi*(T q-Real.log (N q/d q)) at hd
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left
    (div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos).ne')).symm

theorem distance_eq (q : QParam) : d q=N q*Real.exp (-T q) := by
  rw [← peak_log,Real.exp_neg,Real.exp_log (div_pos (posN q) (posd q))]
  field_simp [(posN q).ne',(posd q).ne']

theorem m_limit : Tendsto m atBot (𝓝 (-1)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q_left (fun q => (peakPoint q).property.1.le)
    (fun q => (peakPoint q).property.2.le)
theorem s_limit : Tendsto s atBot (𝓝 0) := by
  convert (RateChart.arc_cont.tendsto (-1)).comp q_left using 2 <;> first | rfl | norm_num [Cap.arc]
theorem v_limit : Tendsto v atBot (𝓝 0) := by
  convert (RateChart.arc_cont.tendsto (-1)).comp m_limit using 2 <;> first | rfl | norm_num [Cap.arc]
theorem r_limit : Tendsto r atBot (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add q_left))).sqrt
  convert h using 2 <;> first | rfl | norm_num [r,δ]
theorem A_limit : Tendsto A atBot (𝓝 Real.pi) := by
  have h := (tendsto_const_nhds (x := 2*Real.pi)).sub ((Real.continuous_arccos.tendsto (-1)).comp q_left)
  rw [Real.arccos_neg_one,show 2*Real.pi-Real.pi = Real.pi by ring] at h;exact h
theorem N_limit : Tendsto N atBot (𝓝 0) := by
  convert (((tendsto_const_nhds (x:=(1:ℝ))).sub (q_left.mul m_limit)).add (s_limit.mul v_limit)) using 2 <;> first | rfl | norm_num [N]
theorem numer_limit : Tendsto (fun q => s q-A q*m q) atBot (𝓝 Real.pi) := by
  simpa using s_limit.sub (A_limit.mul m_limit)

theorem d_negligible (n : ℕ) : Tendsto (fun q => d q/r q^n) atBot (𝓝 0) := by
  let c := Real.pi/2
  have hc : 0<c := half_pos Real.pi_pos
  have hi : Tendsto (fun q => (r q)⁻¹) atBot atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨r_limit,Eventually.of_forall posr⟩)
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) c hc).comp hi
  simp only [Real.rpow_natCast] at he
  have ht := N_limit.mul he
  rw [zero_mul] at ht
  apply squeeze_zero' (.of_forall fun q => div_nonneg (posd q).le (pow_nonneg (posr q).le n)) _ ht
  filter_upwards [numer_limit.eventually (lt_mem_nhds (show c<Real.pi by dsimp [c];linarith [Real.pi_pos]))] with q hq
  have hvr : v q ≤ r q := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (posr q).le
    rw [sqv,sqr]
    dsimp [δ]; nlinarith only [sq_nonneg (m q+1),(peakPoint q).property.2.le]
  have hT : c/r q ≤ T q := by
    unfold T
    exact (div_le_div_of_nonneg_left hc.le (posv q) hvr).trans
      (div_le_div_of_nonneg_right hq.le (posv q).le)
  rw [distance_eq,div_eq_mul_inv]
  change N q * Real.exp (-T q) * (r q^n)⁻¹ ≤ N q*((r q)⁻¹^n*Real.exp (-c*(r q)⁻¹))
  rw [← inv_pow]
  calc
    _ = N q*((r q)⁻¹^n*Real.exp (-T q)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (posN q).le
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr (posr q).le) _)
      apply Real.exp_le_exp.mpr
      simpa only [div_eq_mul_inv,neg_mul] using neg_le_neg hT

end ConstrainedGinibre.Stage9.Proofs.PeakScale
end
