module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.EndpointLift
public import ConstrainedGinibre.Stage9.Proofs.GapJet
public import ConstrainedGinibre.Stage9.Proofs.IntegrateOrder

/-! Stage 9. EndpointRates. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.EndpointRates

open RateChart RateFunctions RateJet GapJet EndpointLift
def cL : ℝ := ((2:ℝ)^(13/2:ℝ)/(105*Real.pi))
def cU : ℝ := ((2:ℝ)^(15/4:ℝ)/(105*Real.pi))
theorem coefL : H (-1) 0=cL*(7/2)*(5/2)*(3/2) := by
  rw [Hzero,RL]
  unfold cL
  rw [show (13/2:ℝ) = (6:ℕ)+(1/2:ℝ) by norm_num,Real.rpow_add (by norm_num),Real.rpow_natCast,←Real.sqrt_eq_rpow]
  norm_num;ring
theorem coefU : H 1 0=cU*(7/2)*(5/2)*(3/2) := by
  rw [Hzero,RR]
  have hb : b^2=2 := Real.sq_sqrt (by norm_num)
  have hbpos : 0<b := by dsimp [b];positivity
  have hj : 1/(1/b)=b := by simp
  rw [hj]
  have hc : (2:ℝ)^(15/4:ℝ)*Real.sqrt b=16 := by
    rw [Real.sqrt_eq_rpow,b,Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
  change 8*(1/b)^4*b/(Real.pi*b*Real.sqrt b)=_
  unfold cU
  field_simp [hbpos.ne',Real.pi_ne_zero,(Real.sqrt_pos.mpr hbpos).ne']
  ring_nf <;> simp [show b^4=4 by nlinarith [sq_nonneg (b^2-2),congrArg (fun x:ℝ => x^2) hb] ] <;> linear_combination -420*hc
theorem left3 : (fun h => L₃ h-cL*(7/2)*(5/2)*(3/2)*h^(1/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^1) := by
  simpa only [WL,neg_one_mul,sub_neg_eq_add,coefL,←Real.sqrt_eq_rpow,pow_one,L₃] using third_order (-1) (Or.inl rfl)
theorem right3 : (fun h => U₃ h-cU*(7/2)*(5/2)*(3/2)*h^(1/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^1) := by
  simpa only [WR,one_mul,coefU,←Real.sqrt_eq_rpow,pow_one,U₃] using third_order 1 (Or.inr rfl)

theorem left2 : (fun h : ℝ => L₂ h-cL*(7/2)*(5/2)*h^(3/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^2) := by
  apply IntegrateOrder.descend (g:=L₃) 1 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dL₃ x).continuousAt))
    initialL.2.2 (fun h _ => dL₃ h)
  norm_num only [show (3/2:ℝ)-1=1/2 by norm_num]
  exact left3

theorem left1 : (fun h : ℝ => L₁ h-cL*(7/2)*h^(5/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^3) := by
  apply IntegrateOrder.descend (g:=L₂) 2 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dL₂ x).continuousAt))
    initialL.2.1 (fun h _ => dL₂ h)
  norm_num only [show (5/2:ℝ)-1=3/2 by norm_num]
  exact left2

theorem left0 : (fun h : ℝ => leftRateGap h-cL*h^(7/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  apply IntegrateOrder.descend (g:=L₁) 3 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dL₁ x).continuousAt))
    initialL.1 (fun h _ => dL₁ h)
  norm_num only [show (7/2:ℝ)-1=5/2 by norm_num]
  exact left1

theorem right2 : (fun h : ℝ => U₂ h-cU*(7/2)*(5/2)*h^(3/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^2) := by
  apply IntegrateOrder.descend (g:=U₃) 1 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dU₃ x).continuousAt))
    initialU.2.2 (fun h _ => dU₃ h)
  norm_num only [show (3/2:ℝ)-1=1/2 by norm_num]
  exact right3

theorem right1 : (fun h : ℝ => U₁ h-cU*(7/2)*h^(5/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^3) := by
  apply IntegrateOrder.descend (g:=U₂) 2 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dU₂ x).continuousAt))
    initialU.2.1 (fun h _ => dU₂ h)
  norm_num only [show (5/2:ℝ)-1=3/2 by norm_num]
  exact right2

theorem right0 : (fun h : ℝ => rightRateGap h-cU*h^(7/2:ℝ)) =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  apply IntegrateOrder.descend (g:=U₁) 3 (by norm_num) (continuous_iff_continuousAt.mpr (fun x => (dU₁ x).continuousAt))
    initialU.1 (fun h _ => dU₁ h)
  norm_num only [show (7/2:ℝ)-1=5/2 by norm_num]
  exact right1

theorem fullRate_endpoint_values :
    (fun h : ℝ => leftRateGap h - (2:ℝ)^(13/2:ℝ)/(105*Real.pi)*h^(7/2:ℝ))
      =O[𝓝[>] 0] (fun h : ℝ => h^4) ∧
    (fun h : ℝ => rightRateGap h - (2:ℝ)^(15/4:ℝ)/(105*Real.pi)*h^(7/2:ℝ))
      =O[𝓝[>] 0] (fun h : ℝ => h^4) := by
  exact ⟨left0,right0⟩

theorem fullRate_endpoint_derivatives (k : ℕ) (hk : k ∈ Icc 1 3) :
    let p := (7/2 : ℝ)
    let d := ∏ j ∈ Finset.range k, (p - (j:ℝ))
    ((fun h : ℝ => iteratedDeriv k leftRateGap h -
        (2:ℝ)^(13/2:ℝ)/(105*Real.pi)*d*h^(p-(k:ℝ)))
      =O[𝓝[>] 0] (fun h : ℝ => h^(4-k))) ∧
    ((fun h : ℝ => iteratedDeriv k rightRateGap h -
        (2:ℝ)^(15/4:ℝ)/(105*Real.pi)*d*h^(p-(k:ℝ)))
      =O[𝓝[>] 0] (fun h : ℝ => h^(4-k))) := by
  obtain ⟨hl,hr⟩ := hk
  interval_cases k
  · dsimp only
    rw [iterL.1,iterU.1]
    norm_num [Finset.prod_range_succ]
    constructor
    · convert left1 using 2 <;> simp only [cL,pow_one] <;> ring
    · convert right1 using 2 <;> simp only [cU,pow_one] <;> ring
  · dsimp only
    rw [iterL.2.1,iterU.2.1]
    norm_num [Finset.prod_range_succ]
    constructor
    · convert left2 using 2 <;> simp only [cL,pow_one] <;> ring
    · convert right2 using 2 <;> simp only [cU,pow_one] <;> ring
  · dsimp only
    rw [iterL.2.2,iterU.2.2]
    norm_num [Finset.prod_range_succ]
    constructor
    · convert left3 using 2 <;> simp only [cL,pow_one] <;> ring
    · convert right3 using 2 <;> simp only [cU,pow_one] <;> ring

end ConstrainedGinibre.Stage9.Proofs.EndpointRates
end
