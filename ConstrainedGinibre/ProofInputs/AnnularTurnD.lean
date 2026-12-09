module
public import ConstrainedGinibre.Stage2.Proofs.Turn
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.MeasureTheory.Integral.CircleIntegral
@[expose] public noncomputable section
open Set Filter Complex ConstrainedGinibre ConstrainedGinibre.Stage2.Proofs.Turn
open scoped Topology BigOperators
namespace Stage10D.Annulus

theorem turn_unique {f : ℝ → ℂ} {k l : ℤ} (hk : HasTurn f k) (hl : HasTurn f l) : k = l := by
  obtain ⟨_,_,hn,φ,hφ,eφ,wφ⟩ := hk
  obtain ⟨_,_,_,ψ,hψ,eψ,wψ⟩ := hl
  let D := fun t => (φ t-ψ t)/(2*Real.pi)
  have hm : MapsTo D J (range ((↑) : ℤ → ℝ)) := by
    intro t ht
    have he := (eφ t ht).symm.trans (eψ t ht)
    have hu := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn t ht))) he
    have hc : Circle.exp (φ t) = Circle.exp (ψ t) := by
      apply Subtype.ext
      simpa [circleMap,Circle.coe_exp] using hu
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp hc
    exact ⟨n,by dsimp [D]; apply (eq_div_iff Real.two_pi_pos.ne').mpr; linarith only [hn]⟩
  have hc : ContinuousOn D J := (hφ.sub hψ).div_const _
  have he := isPreconnected_Icc.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range hc hm
    (right_mem_Icc.mpr Real.two_pi_pos.le) (left_mem_Icc.mpr Real.two_pi_pos.le)
  change (_ - _) / _ = (_ - _) / _ at he
  have hdiff := (div_left_inj₀ Real.two_pi_pos.ne').mp he
  exact_mod_cast (show (k:ℝ) = (l:ℝ) by
    apply mul_left_cancel₀ Real.two_pi_pos.ne'; linarith only [hdiff,wφ,wψ])

theorem turn_congr {f g : ℝ → ℂ} {k : ℤ} (hf : HasTurn f k) (h : EqOn f g J) : HasTurn g k := by
  obtain ⟨hc,hp,hn,φ,hφ,he,hw⟩ := hf
  exact ⟨hc.congr (fun t ht => (h ht).symm), (h (right_mem_Icc.mpr Real.two_pi_pos.le)).symm.trans
    (hp.trans (h (left_mem_Icc.mpr Real.two_pi_pos.le))),fun t ht => h ht ▸ hn t ht,
    φ,hφ,fun t ht => h ht ▸ he t ht,hw⟩

theorem turn_mul {f g : ℝ → ℂ} {k l : ℤ} (hf : HasTurn f k) (hg : HasTurn g l) :
    HasTurn (fun t => f t*g t) (k+l) := by
  obtain ⟨hc,hp,hn,φ,hφ,he,hw⟩ := hf
  obtain ⟨gc,gp,gn,ψ,hψ,ge,gw⟩ := hg
  refine ⟨hc.mul gc,by simp only [hp,gp],fun t ht => mul_ne_zero (hn t ht) (gn t ht),
    fun t => φ t+ψ t,hφ.add hψ,?_,?_⟩
  · intro t ht
    rw [norm_mul,Complex.ofReal_mul,unit_add]
    calc
      _ = ((‖f t‖:ℂ)*circleMap 0 1 (φ t))*((‖g t‖:ℂ)*circleMap 0 1 (ψ t)) := congrArg₂ (·*·) (he t ht) (ge t ht)
      _ = _ := by ring
  · push_cast; linarith only [hw,gw]

theorem turn_inv {f : ℝ → ℂ} {k : ℤ} (hf : HasTurn f k) : HasTurn (fun t => (f t)⁻¹) (-k) := by
  obtain ⟨hc,hp,hn,φ,hφ,he,hw⟩ := hf
  refine ⟨hc.inv₀ hn,by simp only [hp],fun t ht => inv_ne_zero (hn t ht),fun t => -φ t,hφ.neg,?_,?_⟩
  · intro t ht
    rw [norm_inv,Complex.ofReal_inv]
    calc
      _ = ((‖f t‖:ℂ)*circleMap 0 1 (φ t))⁻¹ := congrArg Inv.inv (he t ht)
      _ = _ := by simp [circleMap,Complex.exp_neg,mul_comm]
  · push_cast; linarith only [hw]

theorem turn_pow {f : ℝ → ℂ} {k : ℤ} (hf : HasTurn f k) (n : ℕ) :
    HasTurn (fun t => f t ^ n) ((n:ℤ)*k) := by
  induction n with
  | zero => simpa using const_turn 1 one_ne_zero
  | succ n ih => simpa [pow_succ,add_mul] using turn_mul ih hf

theorem turn_prod {ι : Type*} (Z : Finset ι) (f : ι → ℝ → ℂ) (k : ι → ℤ)
    (hf : ∀ a ∈ Z, HasTurn (f a) (k a)) :
    HasTurn (fun t => ∏ a ∈ Z, f a t) (∑ a ∈ Z, k a) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using const_turn 1 one_ne_zero
  | @insert a Z ha ih =>
    simpa [ha] using turn_mul (hf a (Finset.mem_insert_self ..))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

theorem turn_factors {a : ℂ} {r R : ℝ} (hr : 0<r) (hi : r<‖a‖) (ho : ‖a‖<R) :
    HasTurn (fun t => circleMap 0 r t-a) 0 ∧ HasTurn (fun t => circleMap 0 R t-a) 1 := by
  constructor
  · apply stable (const_turn (-a) (neg_ne_zero.mpr (norm_pos_iff.mp (hr.trans hi))))
      (by fun_prop) (by simp [circleMap])
    intro t _; simpa [norm_circleMap_zero,abs_of_pos hr] using hi
  · apply stable (circle_turn R ((hr.trans hi).trans ho)) (by fun_prop) (by simp [circleMap])
    intro t _; simpa [sub_sub_cancel_left,norm_circleMap_zero,abs_of_pos ((hr.trans hi).trans ho)] using ho

abbrev band (r R : ℝ) := {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
theorem mem_rad {r R : ℝ} (hr : 0 < r) (s : Icc r R) (t : ℝ) : circleMap 0 s t ∈ band r R := by
  simpa only [band,mem_Icc,mem_ofPred_eq,norm_circleMap_zero,abs_of_pos (hr.trans_le s.property.1)] using s.property

theorem residual_turn {r R : ℝ} (hr : 0 < r) (hR : r < R) {g : ℂ → ℂ}
    (hc : ContinuousOn g (band r R)) (hn : ∀ z ∈ band r R, g z ≠ 0) {k : ℤ}
    (hk : HasTurn (fun t => g (circleMap 0 r t)) k) : HasTurn (fun t => g (circleMap 0 R t)) k := by
  let S := Icc r R
  let G := fun q : S × ℝ => g (circleMap 0 (q.1:ℝ) q.2)
  have hG : Continuous G := by
    apply hc.comp_continuous (by unfold circleMap; fun_prop)
    exact fun q => mem_rad hr q.1 q.2
  have hcont (s : S) : Continuous (fun t => G (s,t)) := hG.comp (continuous_const.prodMk continuous_id)
  have hper (s : S) : G (s,2*Real.pi) = G (s,0) := by simp [G,circleMap]
  let A := {s : S | HasTurn (fun t => G (s,t)) k}
  have localEq (s : S) : ∀ᶠ w in 𝓝 s, s ∈ A ↔ w ∈ A := by
    have hsmall : ∀ᶠ w in 𝓝 s, ∀ t ∈ J, ‖G (w,t)-G (s,t)‖ < ‖G (s,t)‖/2 := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro t _
      apply (isOpen_lt ((hG.sub ((hcont s).comp continuous_snd)).norm)
        (((hcont s).comp continuous_snd).norm.div_const 2)).mem_nhds
      simpa using half_pos (norm_pos_iff.mpr (hn _ (mem_rad hr s t)))
    filter_upwards [hsmall] with w hw
    constructor
    · intro h; apply stable h (hcont w).continuousOn (hper w)
      intro t ht; exact (hw t ht).trans_le (by linarith [norm_nonneg (G (s,t))])
    · intro h; apply stable h (hcont s).continuousOn (hper s)
      intro t ht
      have H := norm_sub_le (G (s,t)-G (w,t)) (-G (w,t))
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_sub_rev (G (s,t))] at H
      rw [norm_sub_rev]; linarith only [hw t ht,H]
  have hO : IsOpen A := isOpen_iff_mem_nhds.mpr (fun s hs => (localEq s).mono fun _ h => h.mp hs)
  have hC : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr
    (fun s hs => (localEq s).mono fun _ h => mt h.mpr hs))
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hall := IsClopen.eq_univ ⟨hC,hO⟩ (show A.Nonempty from ⟨⟨r,left_mem_Icc.mpr hR.le⟩,hk⟩)
  have he : (⟨R,right_mem_Icc.mpr hR.le⟩ : S) ∈ A := hall ▸ mem_univ _
  exact he
end Stage10D.Annulus
end
