module

public import ConstrainedGinibre.Stage9.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage9.Proofs.Cap
public import ConstrainedGinibre.Stage5.Proofs.Candidate
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open ConstrainedGinibre.Conditional

/-! Stage 9. MassTransition. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators Asymptotics Interval
namespace ConstrainedGinibre.Stage9.Proofs.MassTransition

open Profiles Cap
open ConstrainedGinibre.Proofs.Coordinates (qRadius_pos three_halves_pow)

theorem ratio_equiv {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {c : ℝ}
    (hg : ∀ i, g i ≠ 0) (hc : c ≠ 0) (h : Tendsto (fun i => f i/g i) l (𝓝 c)) :
    f ~[l] (fun i => c*g i) := by
  apply (Asymptotics.isEquivalent_iff_tendsto_one (.of_forall fun i => mul_ne_zero hc (hg i))).mpr
  have h' := h.div_const c
  rw [div_self hc] at h'
  apply h'.congr; intro i
  change f i/g i/c = f i/(c*g i); ring

theorem wall_ratio :
    Tendsto (fun q : QParam => (Real.sqrt 2-qWall q)/(1-(q:ℝ))) atTop (𝓝 (Real.sqrt 2)) := by
  let B := Real.sqrt 2
  have hB : 0 < B := by dsimp [B];positivity
  have hB2 : B^2=2 := Real.sq_sqrt (by norm_num)
  have hcap := cap_limit.comp right_filter
  have hroot := ((tendsto_const_nhds (x:=(1:ℝ))).sub q_right).sqrt
  have hplus := ((tendsto_const_nhds (x:=(1:ℝ))).add q_right).sqrt
  simp only [sub_self,Real.sqrt_zero] at hroot
  have hi : Tendsto (fun q : QParam => (qRadius q)⁻¹) atTop (𝓝 B) := by
    simpa [B] using radius_right.inv₀ (by positivity : (1/Real.sqrt 2:ℝ) ≠ 0)
  have hrad := ((hcap.mul hroot).div_const Real.pi).div (hi.const_add B) (by linarith : B+B ≠ 0)
  have hlast := (((radius_right.div_const Real.pi).mul hroot).mul (hplus.pow 3))
  have h := (hi.add hrad).sub hlast
  simp only [mul_zero,zero_div,zero_mul,add_zero,sub_zero] at h
  apply h.congr;intro q
  have hr := qRadius_pos q
  have hx := q.property.2
  have hs : 0 < root (q:ℝ) := Real.sqrt_pos.mpr (sub_pos.mpr hx)
  have hs2 : root (q:ℝ)^2 = 1-(q:ℝ) := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  have he := (hard_parameter_identities q).2
  change (qRadius q^2)⁻¹ = 2-(Real.arccos q-(q:ℝ)*Real.sin (Real.arccos q))/Real.pi at he
  rw [Real.sin_arccos,← show cap (q:ℝ) = Real.arccos q-(q:ℝ)*Real.sqrt (1-(q:ℝ)^2) from rfl] at he
  have hp : 0 < 1-(q:ℝ)^2 := Real.sqrt_pos.mp (arc_pos q.property)
  have hdiff : cap (q:ℝ)/Real.pi = (B-(qRadius q)⁻¹)*(B+(qRadius q)⁻¹) := by
    rw [← inv_pow] at he
    nlinarith only [he,hB2]
  change (qRadius q)⁻¹ + cap (q:ℝ)/root (q:ℝ)^3*root (q:ℝ)/Real.pi/(B+(qRadius q)⁻¹) -
    qRadius q/Real.pi*root (q:ℝ)*Real.sqrt (1+(q:ℝ))^3 = (B-qWall q)/(1-(q:ℝ))
  rw [qWall,three_halves_pow hp.le,← show arc q = Real.sqrt (1-(q:ℝ)^2) from rfl,arc_factor q.property,← hs2]
  have hD := (add_pos hB (inv_pos.mpr hr)).ne'
  have hh : cap (q:ℝ)/root (q:ℝ)^3*root (q:ℝ)/Real.pi/(B+(qRadius q)⁻¹) =
      (B-(qRadius q)⁻¹)/root (q:ℝ)^2 := by
    calc
      _ = (cap (q:ℝ)/Real.pi)/(B+(qRadius q)⁻¹)/root (q:ℝ)^2 := by field_simp [hs.ne',Real.pi_ne_zero,hD]
      _ = _ := by rw [hdiff,mul_div_cancel_right₀ _ hD]
  rw [hh]
  field_simp [hs.ne',hr.ne',Real.pi_ne_zero]
  linear_combination Real.pi*hs2

theorem leftTransition_mass (ap : AnnularArgumentPrinciple) (kernel : CauchyDensityPrinciple)
    (weyl : DbarWeylPrinciple) (removal : ContinuousRemovalPrinciple) :
    (fun q : QParam => ∫ y : ℝ, wallDensity q y) ~[atBot]
      (fun q : QParam => 4*Real.sqrt 2/(3*Real.pi)*(1+(q:ℝ))^(3/2:ℝ)) := by
  let x := fun q : QParam => -(q:ℝ)
  have hx (q : QParam) : x q ∈ Ioo (-1:ℝ) 1 := ⟨by dsimp [x];linarith [q.property.2],by dsimp [x];linarith [q.property.1]⟩
  have h₁ := cap_limit.comp left_filter
  have h₂ := error_limit hx (left_filter.mono_right nhdsWithin_le_nhds) radius_left
  have he (q : QParam) : (∫ y:ℝ, wallDensity q y) = (cap (x q)+qRadius q^2*arc (x q)^4/Real.pi)/Real.pi := by
    rw [(component_masses ap kernel weyl removal q).2.1]
    change 1-(Real.arccos q-qWall q*qRadius q*arc q)/Real.pi = _
    rw [wall_product];simp only [cap,x,Real.arccos_neg,arc,neg_sq]
    field_simp [Real.pi_ne_zero];ring
  apply ratio_equiv (g := fun q : QParam => (1+(q:ℝ))^(3/2:ℝ)) (c := 4*Real.sqrt 2/(3*Real.pi)) (fun q => (Real.rpow_pos_of_pos (by linarith [q.property.1] : 0 < 1+(q:ℝ)) _).ne') (by positivity)
  have h := (h₁.add h₂).div_const Real.pi
  change Tendsto _ _ (𝓝 ((4*Real.sqrt 2/3+0)/Real.pi)) at h
  rw [show (4*Real.sqrt 2/3+0)/Real.pi = 4*Real.sqrt 2/(3*Real.pi) by ring] at h
  apply h.congr; intro q
  rw [he,three_halves_pow (show 0 ≤ 1+(q:ℝ) by linarith [q.property.1])]
  dsimp [Function.comp_def,Pi.add_apply,x,root]
  simp only [sub_neg_eq_add]
  ring

theorem rightTransition_mass :
    (∀ q : QParam, normalisedArea (hardBulk q) < ⊤) ∧
    ((fun q : QParam => Real.sqrt 2 - qWall q) ~[atTop] (fun q : QParam => Real.sqrt 2*(1-(q:ℝ)))) ∧
    ((fun q : QParam => (normalisedArea (hardBulk q)).toReal) ~[atTop]
      (fun q : QParam => 4*Real.sqrt 2/(3*Real.pi)*(1-(q:ℝ))^(3/2:ℝ))) ∧
    ((fun q : QParam => (normalisedArea (hardBulk q)).toReal) ~[atTop]
      (fun q : QParam => (2:ℝ)^(7/4:ℝ)/(3*Real.pi)*(Real.sqrt 2-qWall q)^(3/2:ℝ))) := by
  let t (q : QParam) := 1-(q:ℝ)
  let Δ (q : QParam) := Real.sqrt 2-qWall q
  let c := 4*Real.sqrt 2/(3*Real.pi)
  let k := (2:ℝ)^(7/4:ℝ)/(3*Real.pi)
  have ht (q : QParam) : 0 < t q := sub_pos.mpr q.property.2
  have hd (q : QParam) : 0 < Δ q := sub_pos.mpr (qWall_strictMono_bijOn.2.mapsTo (mem_univ q)).2
  have hscale := wall_ratio
  have hmass : Tendsto (fun q : QParam => (normalisedArea (hardBulk q)).toReal/(t q)^(3/2:ℝ)) atTop (𝓝 c) := by
    have h := ((cap_limit.comp right_filter).sub (error_limit (fun q:QParam => q.property) q_right radius_right)).div_const Real.pi
    change Tendsto _ _ (𝓝 ((4*Real.sqrt 2/3-0)/Real.pi)) at h
    rw [show (4*Real.sqrt 2/3-0)/Real.pi = c by unfold c;ring] at h
    apply h.congr; intro q
    rw [bulk_mass,three_halves_pow (ht q).le]
    dsimp [Function.comp_def,Pi.sub_apply,root,t];ring
  refine ⟨fun q => ?_,ratio_equiv (fun q => (ht q).ne') (by positivity) hscale,
    ratio_equiv (fun q => (Real.rpow_pos_of_pos (ht q) _).ne') (by dsimp [c];positivity) hmass,?_⟩
  · letI := Stage5.Proofs.Candidate.finite q
    have h := measure_lt_top (explicitHardMeasure q) univ
    rw [explicitHardMeasure,Measure.add_apply,Measure.restrict_apply_univ] at h
    exact (le_add_right le_rfl).trans_lt h
  · have hr := hscale.rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))
    have hp : 0 < (Real.sqrt 2)^(3/2:ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h := hmass.div hr hp.ne'
    have he : c / (Real.sqrt 2)^(3/2:ℝ) = k := by
      unfold c k
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      have h4 : (4:ℝ) = (2:ℝ)^(2:ℝ) := by norm_num
      rw [h4,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
      rw [div_right_comm,← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      norm_num
    rw [he] at h
    apply ratio_equiv (fun q => (Real.rpow_pos_of_pos (hd q) _).ne') (by dsimp [k];positivity)
    apply h.congr;intro q
    change _ / (t q)^(3/2:ℝ) / ((Δ q)/(t q))^(3/2:ℝ) = _
    rw [Real.div_rpow (hd q).le (ht q).le]
    field_simp [(Real.rpow_pos_of_pos (hd q) (3/2:ℝ)).ne',(Real.rpow_pos_of_pos (ht q) (3/2:ℝ)).ne']

end ConstrainedGinibre.Stage9.Proofs.MassTransition
end
