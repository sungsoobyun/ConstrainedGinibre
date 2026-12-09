module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.PeakScale

/-! Stage 9. PeakLimits. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.PeakLimits

open PeakScale Profiles

abbrev F := (atBot : Filter QParam)
def U (q : QParam) := s q/r q
def V (q : QParam) := v q/r q
def L (q : QParam) := (1+m q)/r q^2
def θ (q : QParam) := Real.arccos (-(q:ℝ))

theorem limL : Tendsto L F (𝓝 (1/2)) := by
  have h := (tendsto_const_nhds (x:=(1/2:ℝ))).sub (d_negligible 2)
  rw [sub_zero] at h
  apply h.congr
  intro q
  change 1/2-d q/r q^2 = (1+m q)/r q^2
  field_simp [(posr q).ne']
  have hh := sqr q;unfold δ at hh;unfold d;linarith

theorem limU : Tendsto U F (𝓝 1) := by
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub q_left).div_const 2).sqrt
  rw [show Real.sqrt ((1-(-1:ℝ))/2) = 1 by norm_num] at h
  apply h.congr;intro q
  change Real.sqrt ((1-(q:ℝ))/2) = s q/r q
  have hr := posr q
  rw [← Real.sqrt_sq (div_pos (poss q) hr).le,div_pow,sqs,sqr]
  congr 1
  unfold δ;field_simp [show 1+(q:ℝ) ≠ 0 from (posδ q).ne'] <;> ring

theorem sq_error (q : QParam) : (1-(V q)^2)/r q =
    2*(d q/r q^3) + L q^2*r q := by
  unfold V L
  field_simp [(posr q).ne']
  have h := sqr q
  unfold δ at h
  rw [sqv]
  unfold d
  linear_combination h

theorem limVerr : Tendsto (fun q => (1-(V q)^2)/r q) F (𝓝 0) := by
  simp_rw [sq_error]
  simpa using ((d_negligible 3).const_mul 2).add ((limL.pow 2).mul r_limit)

theorem limV : Tendsto V F (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (limVerr.mul r_limit)
  simp only [mul_zero,sub_zero] at h
  have hh := h.sqrt
  rw [Real.sqrt_one] at hh
  apply hh.congr;intro q
  change Real.sqrt (1-(1-V q^2)/r q*r q) = V q
  rw [div_mul_cancel₀ _ (posr q).ne',sub_sub_cancel,Real.sqrt_sq (show 0 ≤ V q from (div_pos (posv q) (posr q)).le)]

theorem limVdiff : Tendsto (fun q => (1-V q)/r q) F (𝓝 0) := by
  have h := limVerr.div (limV.const_add 1) (by norm_num : (1:ℝ)+1≠0)
  rw [zero_div] at h
  apply h.congr;intro q
  change (1-V q^2)/r q/(1+V q) = _
  have hv : 0 < V q := div_pos (posv q) (posr q)
  field_simp [(posr q).ne',show 1+V q≠0 by linarith] <;> ring

theorem limAngle : Tendsto (fun q => θ q/r q) F (𝓝 1) := by
  have hθ : Tendsto θ F (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hn : Tendsto (fun q : QParam => -(q:ℝ)) F (𝓝 1) := by simpa only [neg_neg] using q_left.neg
      change Tendsto (Real.arccos ∘ fun q : QParam => -(q:ℝ)) F (𝓝 0)
      simpa only [Real.arccos_one] using (Real.continuous_arccos.tendsto 1).comp hn
    · apply Eventually.of_forall
      intro q
      exact (Real.arccos_pos.mpr (by linarith [q.property.1] : -(q:ℝ)<1)).ne'
  have h := limU.div (Real.tendsto_sin_div_nhdsNE_zero.comp hθ) one_ne_zero
  rw [div_one] at h
  apply h.congr;intro q
  have he : Real.sin (θ q)=s q := by simp [θ,Real.sin_arccos,Cap.arc]
  have hn : θ q ≠ 0 := (Real.arccos_pos.mpr (by linarith [q.property.1] : -(q:ℝ)<1)).ne'
  change (s q/r q)/(Real.sin (θ q)/θ q) = _
  rw [he];field_simp [(poss q).ne',hn,(posr q).ne']

theorem limNscaled : Tendsto (fun q => N q/r q^2) F (𝓝 2) := by
  have h := (((tendsto_const_nhds (x := (1/2:ℝ))).sub (q_left.mul limL)).add (limU.mul limV))
  norm_num at h
  apply h.congr;intro q
  change 1/2-(q:ℝ)*((1+m q)/r q^2)+(s q/r q)*(v q/r q) = N q/r q^2
  unfold N;field_simp [(posr q).ne']
  have hh := sqr q; unfold δ at hh;linear_combination hh

theorem limT : Tendsto (fun q => T q-Real.pi/r q) F (𝓝 2) := by
  have ht := (limU.div limV one_ne_zero).sub (((limAngle.mul m_limit).div limV one_ne_zero))
  have hε := (((limL.mul r_limit).sub limVdiff).const_mul Real.pi).div limV one_ne_zero
  have h := ht.sub hε
  norm_num at h
  apply h.congr; intro q
  have he : A q = Real.pi + θ q := by unfold A θ;rw [Real.arccos_neg];ring
  change (U q/V q-(θ q/r q*m q)/V q) - Real.pi*(L q*r q-(1-V q)/r q)/V q = _
  unfold U V L T;rw [he];field_simp [(posv q).ne',(posr q).ne'] <;> ring

end ConstrainedGinibre.Stage9.Proofs.PeakLimits
end
