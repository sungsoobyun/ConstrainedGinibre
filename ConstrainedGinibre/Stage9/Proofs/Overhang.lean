module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.PeakLimits
public import ConstrainedGinibre.Stage9.Proofs.MassTransition

/-! Stage 9. Overhang. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.Overhang

open PeakScale PeakLimits

theorem diff_s (q : QParam) : v q-s q = d q*(m q+(q:ℝ))/(v q+s q) := by
  apply (eq_div_iff (add_pos (posv q) (poss q)).ne').mpr
  unfold d;linear_combination sqv q - sqs q

theorem gap_eq (q : QParam) : (peakHeight q-contactHeight q)/d q =
    qRadius q/Real.pi*(s q/v q + A q*((q:ℝ)*v q-m q*s q)/(v q*(v q+s q))) := by
  have hh : peakHeight q=qRadius q/Real.pi*(A q*v q+d q*T q) := by
    change IccExtend (by norm_num : (-1:ℝ) ≤ 1) (height q) (m q) = _
    rw [IccExtend_of_mem _ _ (show m q ∈ Icc (-1:ℝ) 1 from ⟨(m_range q).1.le,(m_range q).2.le⟩),height,
      if_neg (peakPoint q).property.2.ne,Real.sqrt_mul (Real.sqrt_pos.mp (poss q)).le,
      abs_of_neg (sub_neg.mpr (peakPoint q).property.2),neg_sub]
    change _*(_- (m q-(q:ℝ))*Real.log (N q/d q))=_
    rw [peak_log];unfold d A v Cap.arc;ring
  rw [hh];change (_*(A q*v q+d q*T q)-_*A q*s q)/d q=_
  rw [show qRadius q/Real.pi*(A q*v q+d q*T q)-qRadius q/Real.pi*A q*s q =
    qRadius q/Real.pi*(A q*(v q-s q)+d q*T q) by ring,diff_s,T]
  field_simp [(posv q).ne',(posd q).ne',(add_pos (posv q) (poss q)).ne'] <;> ring

theorem cross_limit : Tendsto (fun q : QParam => ((q:ℝ)*v q-m q*s q)/(v q*(v q+s q))) F (𝓝 0) := by
  have hh := (d_negligible 3).mul (((s_limit.mul r_limit).add
    ((Profiles.q_left.mul (m_limit.add Profiles.q_left)).div (limV.add limU) (by norm_num))).div
      (limV.mul (limV.add limU)) (by norm_num))
  rw [zero_mul] at hh
  apply hh.congr;intro q
  have he : (q:ℝ)*v q-m q*s q = d q*s q+(q:ℝ)*(d q*(m q+(q:ℝ))/(v q+s q)) := by
    rw [← diff_s];unfold d;ring
  change d q/r q^3*((s q*r q+(q:ℝ)*(m q+q)/(V q+U q))/(V q*(V q+U q)))=_
  rw [he]; unfold V U
  rw [← add_div]
  field_simp [(posv q).ne',(posr q).ne',(add_pos (posv q) (poss q)).ne'] <;> ring

theorem gap_ratio : Tendsto (fun q => (peakHeight q-contactHeight q)/d q) F (𝓝 (1/Real.pi)) := by
  have ht := (Profiles.radius_left.div_const Real.pi).mul ((limU.div limV one_ne_zero).add (A_limit.mul cross_limit))
  simp only [div_one,mul_zero,add_zero,mul_one] at ht
  apply ht.congr;intro q
  rw [gap_eq]
  change _*(U q/V q+_)=_
  unfold U V
  field_simp [(posr q).ne',(posv q).ne',(add_pos (posv q) (poss q)).ne'] <;> ring

theorem dist_ratio : Tendsto (fun q => d q/(δ q*Real.exp (-Real.pi/r q))) F (𝓝 (4*Real.exp (-2))) := by
  have h := (limNscaled.const_mul 2).mul ((Real.continuous_exp.tendsto _).comp limT.neg)
  rw [show (2:ℝ)*2=4 by norm_num] at h
  apply h.congr;intro q
  change 2*(N q/r q^2)*Real.exp (-(T q-Real.pi/r q))=_
  rw [show -(T q-Real.pi/r q) = -T q-(-Real.pi/r q) by ring,Real.exp_sub,distance_eq,sqr]
  field_simp [(posδ q).ne',Real.exp_ne_zero]

theorem leftTransition_overhang :
    ((fun q : QParam => peakHeight q - contactHeight q) ~[atBot]
      (fun q : QParam => (4*Real.exp (-2)/Real.pi)*(1+(q:ℝ))*
        Real.exp (-Real.pi / Real.sqrt (2*(1+(q:ℝ)))))) ∧
    ((fun q : QParam => peakHeight q - contactHeight q) =o[atBot] (fun q : QParam => contactHeight q)) := by
  have h₁ := gap_ratio.mul dist_ratio
  rw [show (1/Real.pi)*(4*Real.exp (-2))=4*Real.exp (-2)/Real.pi by ring] at h₁
  have hc : ∀ q, 0 < contactHeight q := fun q => by
    change 0 < qRadius q/Real.pi*A q*s q
    exact mul_pos (mul_pos (div_pos (ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q) Real.pi_pos)
      (by unfold A;linarith [Real.arccos_le_pi (q:ℝ),Real.pi_pos])) (poss q)
  constructor
  · have h := MassTransition.ratio_equiv (f:=fun q => peakHeight q-contactHeight q) (g:=fun q => δ q*Real.exp (-Real.pi/r q))
        (fun q => (mul_pos (posδ q) (Real.exp_pos _)).ne')
        (by positivity : 4*Real.exp (-2)/Real.pi ≠ 0) (h₁.congr (fun q => by
          change (_/d q)*(d q/_) = _
          rw [div_mul_div_cancel₀ (posd q).ne']))
    convert h using 2 <;> simp only [δ,r, mul_assoc]
  · apply (Asymptotics.isLittleO_iff_tendsto (fun q h => ((hc q).ne' h).elim)).mpr
    have hC := (((Profiles.radius_left.div_const Real.pi).mul A_limit).mul limU)
    rw [one_div,inv_mul_cancel₀ Real.pi_ne_zero,one_mul] at hC
    have hh := (gap_ratio.mul (d_negligible 1)).div hC one_ne_zero
    rw [mul_zero,zero_div] at hh
    apply hh.congr;intro q
    change (_/d q*(d q/r q^1))/(qRadius q/Real.pi*A q*(s q/r q)) = _
    change _ = _/(qRadius q/Real.pi*A q*s q)
    rw [pow_one]; field_simp [(posd q).ne',(posr q).ne']

end ConstrainedGinibre.Stage9.Proofs.Overhang
end
