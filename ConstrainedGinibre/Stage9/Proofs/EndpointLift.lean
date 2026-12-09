module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateJet
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Stage 9. EndpointLift. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.EndpointLift

open RateChart RateFunctions RateJet
def X (e t : ℝ) := e-e*t^2
def B (t : ℝ) := Real.sqrt (2-t^2)
def J (e t : ℝ) :=
  let x := X e t
  let z := t*B t
  1/R x-2*x*R x*(z/Real.pi)-R x^3*(z/Real.pi)^2*z^2
def H (e : ℝ) (p : ℝ × ℝ) :=
  8*R (X e p.1)^4*B p.1/(Real.pi*J e p.1*Real.sqrt (J e p.2))

theorem sq_sign {e : ℝ} (he : e = -1 ∨ e=1) : e^2=1 := by rcases he with rfl|rfl <;>norm_num
theorem Jzero (e : ℝ) : J e 0=1/R e := by simp [J,X]
theorem Jpos (e : ℝ) : 0 < J e 0 := by rw [Jzero];exact one_div_pos.mpr (posR e)
theorem Hzero (e : ℝ) : H e 0=8*R e^4*Real.sqrt 2/(Real.pi*(1/R e)*Real.sqrt (1/R e)) := by simp [H,X,B,Jzero]
theorem diffB : DifferentiableAt ℝ B 0 := by unfold B;fun_prop (disch := norm_num)
theorem diffJ (e : ℝ) : DifferentiableAt ℝ (J e) 0 := by
  have hr : Differentiable ℝ R := fun x => (dR x).differentiableAt
  have hn : R (X e 0) ≠ 0 := (posR _).ne'
  have hx : Differentiable ℝ (X e) := by unfold X;fun_prop
  have hb := diffB
  unfold J;fun_prop (disch := assumption)
theorem diffH (e : ℝ) : DifferentiableAt ℝ (H e) 0 := by
  have hr : Differentiable ℝ R := fun x => (dR x).differentiableAt
  have hx : Differentiable ℝ (X e) := by unfold X;fun_prop
  have hB := diffB
  have hj := diffJ e
  have hs : DifferentiableAt ℝ (fun u => Real.sqrt (J e u)) 0 := hj.sqrt (Jpos e).ne'
  have hn : Real.pi*J e 0*Real.sqrt (J e 0)≠0 := by positivity [Jpos e]
  unfold H; fun_prop (disch := first | exact hn | exact (Jpos e).ne')
theorem arc_lift {e t : ℝ} (he : e = -1 ∨ e=1) (ht : 0≤t) (ht' : t^2≤1) :
    Cap.arc (X e t) = t*B t := by
  have ha : 1-X e t^2 = t^2*(2-t^2) := by
    unfold X;linear_combination -(1-t^2)^2*sq_sign he
  unfold Cap.arc B
  rw [ha,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]
theorem J_eq {e t : ℝ} (he : e = -1 ∨ e=1) (ht : 0≤t) (ht' : t^2≤1) :
    J e t=V (X e t) := by rw [V,K,arc_lift he ht ht'];rfl

theorem third_order (e : ℝ) (he : e = -1 ∨ e=1) :
    (fun h : ℝ => F₃ (W e-e*h)-H e 0*Real.sqrt h) =O[𝓝[>] 0] (fun h : ℝ => h) := by
  obtain ⟨C,hC,hC'⟩ := Asymptotics.isBigO_iff'.mp (diffH e).isBigO_sub
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hC'
  have hj := (diffJ e).continuousAt.tendsto.eventually (lt_mem_nhds (show J e 0/2<J e 0 by linarith [Jpos e]))
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp hj
  let z (h:ℝ) := e*(e-I (W e-e*h))
  have z0 : z 0=0 := by simp [z,inv_W]
  have zc : Continuous z := by have hc := inv_cont;unfold z;fun_prop
  have zt : Tendsto (fun h => Real.sqrt (z h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [z0,Real.sqrt_zero] using ((zc.tendsto 0).sqrt.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  let k := Real.sqrt (2/J e 0)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos (by norm_num) (Jpos e))
  have hk2 : k^2=2/J e 0 := Real.sq_sqrt (div_nonneg (by norm_num) (Jpos e).le)
  refine Asymptotics.isBigO_iff.mpr ⟨C*k,?_⟩
  filter_upwards [self_mem_nhdsWithin,zt.eventually (gt_mem_nhds (lt_min hε (lt_min hη (by norm_num : (0:ℝ)<1))))] with h hp hb
  have hp : 0<h := hp
  let t := Real.sqrt (z h)
  have hz : 0<z h := by
    rcases he with rfl|rfl
    · have hh : W (-1)<W (I (W (-1)-(-1)*h)) := by rw [W_inv];linarith
      have hh' := mono.lt_iff_lt.mp hh
      dsimp [z];linarith
    · have hh : W (I (W 1-1*h))<W 1 := by rw [W_inv];linarith
      have hh' := mono.lt_iff_lt.mp hh
      dsimp [z];linarith
  have ht : 0<t := Real.sqrt_pos.mpr hz
  have ht2 : t^2=z h := Real.sq_sqrt hz.le
  have he2 := sq_sign he
  have hX : X e t=I (W e-e*h) := by
    unfold X;rw [ht2];dsimp [z];linear_combination (I (W e-e*h)-e)*he2
  have hsmall : t < min ε (min η 1) := hb
  have ht1 : t^2 ≤ 1 := by nlinarith [lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_right _ _)),sq_nonneg (1-t),mul_nonneg ht.le (sub_nonneg.mpr (lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_right _ _))).le)]
  let f (w : ℝ) := e*(W e-W (e-e*w))
  have df (w : ℝ) : HasDerivAt f (V (e-e*w)) w := by
    have hh := (((hasDerivAt_const w (W e)).sub ((dW _).comp w ((hasDerivAt_const w e).sub ((hasDerivAt_id w).const_mul e)))).const_mul e)
    apply hh.congr_deriv
    simp only [Pi.sub_apply,id_eq,mul_one,zero_sub,mul_neg,neg_neg];linear_combination V (e-e*w)*he2
  have f0 : f 0=0 := by simp [f]
  have fz : f (z h)=h := by
    change e*(W e-W (e-e*z h))=h
    rw [←ht2,←show X e t=e-e*t^2 from rfl,hX,W_inv];linear_combination h*he2
  obtain ⟨w,hw,hwv⟩ := exists_hasDerivAt_eq_slope f (fun w => V (e-e*w)) hz
    (continuous_iff_continuousAt.mpr (fun w => (df w).continuousAt)).continuousOn (fun w _ => df w)
  let u := Real.sqrt w
  have hu : 0<u := Real.sqrt_pos.mpr hw.1
  have hu2 : u^2=w := Real.sq_sqrt hw.1.le
  have hut : u≤t := Real.sqrt_le_sqrt hw.2.le
  have hu1 : u^2 ≤ 1 := (pow_le_pow_left₀ hu.le hut 2).trans ht1
  have hJ : J e u*t^2=h := by
    rw [J_eq he hu.le hu1,X,hu2,ht2]
    rw [fz,f0,sub_zero,sub_zero] at hwv
    exact (eq_div_iff hz.ne').mp hwv
  have hjlo : J e 0/2 < J e u := hη' (show dist u 0 < η by rw [Real.dist_eq,sub_zero,abs_of_pos hu];exact hut.trans_lt (hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hju : 0<J e u := lt_trans (half_pos (Jpos e)) hjlo
  have hroot : Real.sqrt h=t*Real.sqrt (J e u) := by
    rw [←hJ,Real.sqrt_mul hju.le,Real.sqrt_sq ht.le,mul_comm]
  have htbd : t ≤ k*Real.sqrt h := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (mul_nonneg hk.le (Real.sqrt_nonneg h))
    rw [mul_pow,hk2,Real.sq_sqrt hp.le,←hJ]
    calc t^2 ≤ (2*J e u/J e 0)*t^2 := le_mul_of_one_le_left (sq_nonneg t) ((one_le_div (Jpos e)).mpr (by linarith))
         _ = _ := by ring
  have hnorm : ‖((t,u):ℝ×ℝ)‖=t := by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hu,max_eq_left hut]
  have hb' := hε' (y := (t,u)) (show dist (t,u) 0 < ε by rw [dist_zero_right,hnorm];exact hsmall.trans_le (min_le_left _ _))
  change ‖H e (t,u)-H e 0‖ ≤ C*‖((t,u):ℝ×ℝ)-0‖ at hb'
  rw [sub_zero,hnorm] at hb'
  have hid : F₃ (W e-e*h)=Real.sqrt h*H e (t,u) := by
    unfold F₃ H
    simp only [←hX,Prod.fst,Prod.snd,arc_lift he ht.le ht1,hroot,J_eq he ht.le ht1]
    field_simp [Real.pi_ne_zero,(speed_pos _).ne',(Real.sqrt_pos.mpr hju).ne'] <;> ring
  rw [hid,show Real.sqrt h*H e (t,u)-H e 0*Real.sqrt h=Real.sqrt h*(H e (t,u)-H e 0) by ring,norm_mul,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg h)]
  change Real.sqrt h*‖H e (t,u)-H e 0‖≤C*k*‖h‖
  rw [show ‖h‖=h from (Real.norm_eq_abs h).trans (abs_of_pos hp)]
  nlinarith only [Real.sq_sqrt hp.le,show C*k*Real.sqrt h^2 = C*k*h by rw [Real.sq_sqrt hp.le],mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left htbd hC.le)) (Real.sqrt_nonneg h)]

end ConstrainedGinibre.Stage9.Proofs.EndpointLift
end
