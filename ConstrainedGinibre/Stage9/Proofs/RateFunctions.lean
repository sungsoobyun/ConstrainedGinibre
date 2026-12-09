module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.RateChart
public import ConstrainedGinibre.Stage9.Proofs.AngularMoment

/-! Stage 9. RateFunctions. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.RateFunctions

open RateChart
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)

theorem mixed_R (q : QParam) : R q = qRadius q := by
  have hd : D q = 3/2+(Real.arcsin q+(q:ℝ)*Real.sqrt (1-(q:ℝ)^2))/Real.pi := by
    unfold D Cap.cap Real.arccos;field_simp [Real.pi_ne_zero];ring
  rw [R,hd,qRadius]

theorem mixed_W (q : QParam) : W q = qWall q := by
  rw [W,mixed_R,qWall,three_halves_pow (Real.sqrt_pos.mp (Cap.arc_pos q.property)).le];unfold Cap.arc;ring

theorem left_branch {x:ℝ} (hx : x ≤ -1) : W x=x ∧ M x=0 ∧ E x=0 := by
  have hr : R x = 1 := by simp [R,D_left hx]
  have hw : W x=x := by simp [W,hr,arc_left hx]
  refine ⟨hw,?_,?_⟩ <;> simp [M,E,hr,hw] <;> first | right;ring | ring

theorem right_branch {x:ℝ} (hx : 1 ≤ x) :
    W x=Real.sqrt 2*x ∧ M x=Real.sqrt 2*x ∧ E x=(Real.sqrt 2*x)^2+Real.log 2/2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  have hr : R x = 1/Real.sqrt 2 := by rw [R,D_right hx]
  have hw : W x=Real.sqrt 2*x := by simp [W,hr,arc_right hx,mul_comm]
  refine ⟨hw,?_,?_⟩
  · rw [M,hr,hw]; field_simp [hn] <;> norm_num [hs]
  · rw [E,hr,hw,one_div,Real.log_inv,Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2),neg_neg]
    field_simp [hn] <;> ring_nf <;> simp [hs] <;> ring

theorem speed_pos (x:ℝ) : 0 < V x := by
  have hr := posR x
  by_cases h : x ∈ Ioo (-1:ℝ) 1
  · have hs := Cap.arc_pos h
    have hs2 : Cap.arc x^2=1-x^2 := Real.sq_sqrt (Real.sqrt_pos.mp hs).le
    have hs1 : Cap.arc x ≤ 1 := by nlinarith only [hs2,sq_nonneg x,sq_nonneg (Cap.arc x-1)]
    have hk : 0 ≤ K x := div_nonneg hs.le Real.pi_pos.le
    have hk' : K x ≤ 1/Real.pi := div_le_div_of_nonneg_right hs1 Real.pi_pos.le
    have hp : R x^2*K x ≤ 1/Real.pi := (mul_le_of_le_one_left hk (boundsR x).2).trans hk'
    have ha : R x^2*K x*(x+1)<1 := by
      calc _ ≤ (1/Real.pi)*(x+1) := mul_le_mul_of_nonneg_right hp (by linarith [h.1])
           _ < 1 := by field_simp;linarith [Real.pi_gt_three,h.2]
    have hb : 0 < 1-R x^2*K x*(x-1) := by
      have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg (R x)) hk) (sub_nonpos.mpr h.2.le)
      linarith
    have he : V x = ((1-R x^2*K x*(x+1))*(1-R x^2*K x*(x-1)))/R x := by
      rw [V,hs2];field_simp [hr.ne'];ring
    rw [he];exact div_pos (mul_pos (sub_pos.mpr ha) hb) hr
  · have hs : Cap.arc x=0 := by
      by_cases hl : x ≤ -1
      · exact arc_left hl
      · exact arc_right (le_of_not_gt (fun hr => h ⟨lt_of_not_ge hl,hr⟩))
    simpa [V,K,hs] using hr

theorem mono : StrictMono W := strictMono_of_deriv_pos fun x => (dW x).deriv.symm ▸ speed_pos x

theorem onto : Function.Surjective W := by
  intro a
  by_cases h : a ≤ -1
  · exact ⟨a,(left_branch h).1⟩
  by_cases hb : Real.sqrt 2 ≤ a
  · refine ⟨a/Real.sqrt 2,?_⟩
    rw [(right_branch ((one_le_div (by positivity)).mpr hb)).1];field_simp
  obtain ⟨q,_,he⟩ := qWall_strictMono_bijOn.2.surjOn (show a ∈ Ioo (-1:ℝ) (Real.sqrt 2) from ⟨lt_of_not_ge h,lt_of_not_ge hb⟩)
  exact ⟨q,(mixed_W q).trans he⟩

def I : ℝ → ℝ := (mono.orderIsoOfSurjective W onto).symm
theorem W_inv (a : ℝ) : W (I a)=a := (mono.orderIsoOfSurjective W onto).apply_symm_apply _
theorem inv_W (x : ℝ) : I (W x)=x := (mono.orderIsoOfSurjective W onto).symm_apply_apply _
theorem inv_cont : Continuous I := (mono.orderIsoOfSurjective W onto).symm.continuous
theorem dI (a : ℝ) : HasDerivAt I (V (I a))⁻¹ a :=
  (dW (I a)).of_local_left_inverse inv_cont.continuousAt (speed_pos _).ne' (Eventually.of_forall W_inv)

theorem full_chart (x : ℝ) : fullRate (W x)=E x := by
  rcases le_or_gt x (-1) with h | h
  · obtain ⟨hw,-,he⟩ := left_branch h
    rw [he,hw,fullRate,dite_eq_right (fun hx => h.not_gt hx.1),ite_eq_left h]
  rcases lt_or_ge x 1 with h' | h'
  · let q : QParam := ⟨x,h,h'⟩
    rw [mixed_W q,fullRate,dite_eq_left (qWall_strictMono_bijOn.2.mapsTo (mem_univ q)),Moment.inverse_wall,
      mixedRate,E,mixed_R q,mixed_W q]
  · obtain ⟨hw,-,he⟩ := right_branch h'
    have hb : Real.sqrt 2 ≤ W x := by rw [hw];nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h')]
    have hn : ¬W x ≤ -1 := by linarith [Real.sqrt_nonneg 2]
    rw [fullRate,dite_eq_right (fun hx => hb.not_gt hx.2),ite_eq_right hn,hw,he]

theorem rate_deriv (a : ℝ) : HasDerivAt fullRate (2*M (I a)) a := by
  have hf : fullRate = E ∘ I := funext fun y => by simpa only [W_inv,Function.comp_apply] using full_chart (I y)
  rw [hf];apply ((dE _).comp a (dI a)).congr_deriv
  field_simp [(speed_pos _).ne']

theorem moment_eq (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (a : ℝ) :
    M (I a) = fullFirstMoment a := by
  obtain ⟨x,rfl⟩ := onto a
  rw [inv_W]
  obtain ⟨-,hl,hm,hr⟩ := Moment.fullFirstMoment_branches ap kernel weyl removal
  rcases le_or_gt x (-1) with h | h
  · rw [(left_branch h).1,hl _ h,(left_branch h).2.1]
  rcases lt_or_ge x 1 with h' | h'
  · let q : QParam := ⟨x,h,h'⟩
    rw [M,mixed_W q,mixed_R q,hm q]
  · have hw := (right_branch h').1
    rw [hr _ (by rw [hw];nlinarith [Real.sqrt_nonneg 2,mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr h')]),hw,(right_branch h').2.1]

theorem moment_deriv (a : ℝ) : HasDerivAt (M ∘ I) (2*(1-R (I a)^2)) a := by
  apply ((dM (I a)).comp a (dI a)).congr_deriv;field_simp [(speed_pos _).ne']

theorem fullRate_hasDerivAt (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) (a : ℝ) :
    HasDerivAt fullRate (2*fullFirstMoment a) a := by
  rw [← moment_eq ap kernel weyl removal]
  exact rate_deriv a

theorem fullRate_strictMono :
    StrictMonoOn fullRate (Ioi (-1)) ∧ ∀ a ∈ Ioi (-1 : ℝ), 0 < fullRate a := by
  have h : StrictMonoOn fullRate (Ici (-1)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ => (rate_deriv x).continuousAt.continuousWithinAt)
    intro a ha
    rw [interior_Ici] at ha
    rw [(rate_deriv a).deriv]
    apply mul_pos (by norm_num)
    obtain ⟨x,rfl⟩ := onto a
    rw [inv_W]
    rcases le_or_gt x (-1) with hl | hl
    · rw [(left_branch hl).1] at ha;exact (ha.not_ge hl).elim
    rcases lt_or_ge x 1 with hr | hr
    · let q : QParam := ⟨x,hl,hr⟩
      rw [M,mixed_R q,mixed_W q]
      have hval := AngularMoment.angular_value q
      have he := AngularMoment.angular_integral (Real.arccos x)
      have hp := AngularMoment.tail_pos (qAngle_spec q).1
      have hsin := (Real.sin_pos_of_pos_of_lt_pi (qAngle_spec q).1.1 (qAngle_spec q).1.2).le
      have hb := AngularMoment.radius_le q
      have hR := ConstrainedGinibre.Proofs.Coordinates.qRadius_pos q
      change 0 < (2/3:ℝ)*((3-qRadius q^2)*qWall q-2*qRadius q*(q:ℝ))
      rw [hval];apply mul_pos (by positivity)
      change 0 < ∫ v in Real.arccos x..Real.pi, Real.sin v*(Real.pi-v+Real.sin v*Real.cos v) at hp
      change 0 ≤ Real.sin (Real.arccos x) at hsin
      change 0 < Real.sin (Real.arccos x)+(Real.pi-Real.arccos x)*Real.cos (Real.arccos x)-qRadius q^2*Real.sin (Real.arccos x)^3/3
      nlinarith only [he,hp,mul_nonneg (show 0 ≤ 1-qRadius q^2 by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤1+qRadius q)]) (pow_nonneg hsin 3)]
    · rw [(right_branch hr).2.1];exact mul_pos (by positivity) (by linarith)
  refine ⟨h.mono Ioi_subset_Ici_self,fun a ha => ?_⟩
  have h0 : fullRate (-1)=0 := by simp [fullRate]
  simpa only [h0] using h (Set.mem_Ici.mpr le_rfl) (le_of_lt ha) ha

end ConstrainedGinibre.Stage9.Proofs.RateFunctions
end
