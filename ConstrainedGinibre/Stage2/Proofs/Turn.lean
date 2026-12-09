module

public import ConstrainedGinibre.Stage2.Definitions
public import Mathlib.Tactic

/-! Proofs for the Turn results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Turn

local notation "unitAt" => circleMap (0 : ℂ) 1

abbrev J := Icc (0:ℝ) (2*Real.pi)

theorem polar (a : ℂ) : a = (‖a‖:ℂ)*unitAt a.arg := by
  simpa [circleMap] using (Complex.norm_mul_exp_arg_mul_I a).symm

theorem unit_add (a b : ℝ) : unitAt (a+b) = unitAt a * unitAt b := by
  simp [circleMap, add_mul, Complex.exp_add]

theorem of_ratio_mem {f g : ℝ → ℂ} {k : ℤ} (h : HasTurn f k) (hg : ContinuousOn g J)
    (hend : g (2*Real.pi) = g 0) (hq : ∀ t ∈ J, g t / f t ∈ Complex.slitPlane) : HasTurn g k := by
  obtain ⟨hf,hper,hfne,φ,hφ,he,hw⟩ := h
  let q := fun t => g t/f t
  change ∀ t ∈ J, q t ∈ Complex.slitPlane at hq
  have hqC : ContinuousOn q J := hg.div hf hfne
  have harg : ContinuousOn (fun t => (q t).arg) J := fun t ht =>
    (Complex.continuousAt_arg (hq t ht)).comp_continuousWithinAt (hqC t ht)
  have hrec (t : ℝ) (ht : t ∈ J) : f t * q t = g t := by dsimp [q]; field_simp [hfne t ht]
  have hqper : q (2*Real.pi) = q 0 := by simp [q,hend,hper]
  refine ⟨hg,hend,?_,fun t => φ t + (q t).arg,hφ.add harg,?_,?_⟩
  · intro t ht
    rw [← hrec t ht]
    exact mul_ne_zero (hfne t ht) (Complex.slitPlane_ne_zero (hq t ht))
  · intro t ht
    rw [← hrec t ht,norm_mul,Complex.ofReal_mul,unit_add]
    calc
      f t * q t = ((‖f t‖:ℂ)*unitAt (φ t)) * ((‖q t‖:ℂ)*unitAt (q t).arg) :=
        congrArg₂ (·*·) (he t ht) (polar _)
      _ = _ := by ring
  · dsimp only
    rw [hqper]
    linarith only [hw]

theorem stable {f g : ℝ → ℂ} {k : ℤ} (h : HasTurn f k) (hg : ContinuousOn g J)
    (hend : g (2*Real.pi) = g 0) (hclose : ∀ t ∈ J, ‖g t - f t‖ < ‖f t‖) : HasTurn g k := by
  apply of_ratio_mem h hg hend
  intro t ht
  let q := fun t => g t/f t
  have hfne := h.2.2.1
  have h1 : ‖q t-1‖ < 1 := by
    have hn := hfne t ht
    dsimp [q]
    rw [← div_self hn, ← sub_div,norm_div,div_lt_one (norm_pos_iff.mpr hn)]
    exact hclose t ht
  have H := Complex.re_le_norm (1-q t)
  rw [norm_sub_rev] at H
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.sub_re,Complex.one_re] at H; linarith))

theorem const_turn (a : ℂ) (ha : a ≠ 0) : HasTurn (fun _ => a) 0 := by
  exact ⟨continuousOn_const,rfl,fun _ _ => ha,fun _ => a.arg,continuousOn_const,
    fun _ _ => polar a,by simp⟩

theorem circle_turn (r : ℝ) (hr : 0 < r) : HasTurn (circleMap 0 r) 1 := by
  have h (t : ℝ) : ‖circleMap 0 r t‖ = r := by rw [norm_circleMap_zero,abs_of_pos hr]
  refine ⟨(by fun_prop : Continuous (circleMap 0 r)).continuousOn,?_,?_,id,continuous_id.continuousOn,?_,by simp⟩
  · simp [circleMap]
  · intro t _
    exact norm_pos_iff.mp ((h t).symm ▸ hr)
  · intro t _
    rw [h]
    simp [circleMap]

theorem local_turn {f : ℝ → ℂ} (hc : ContinuousOn f J) (hp : f (2*Real.pi) = f 0)
    {z : ℂ} (hz : ∀ t ∈ J, f t ≠ z) (k : ℤ) :
    ∀ᶠ w in 𝓝 z, HasTurn (fun t => f t-z) k ↔ HasTurn (fun t => f t-w) k := by
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr Real.two_pi_pos.le)
    (hc.sub continuousOn_const |>.norm : ContinuousOn (fun t => ‖f t-z‖) J)
  have he : 0 < ‖f a-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz a ha))
  filter_upwards [Metric.ball_mem_nhds z (half_pos he)] with w hw
  have hw' := Metric.mem_ball.mp hw
  rw [dist_eq_norm] at hw'
  constructor
  · intro H
    apply stable H (hc.sub continuousOn_const) (by simp only [Pi.sub_apply,hp])
    intro t ht
    simp only [Pi.sub_apply]
    rw [show (f t-w)-(f t-z) = z-w by ring,norm_sub_rev]
    exact hw'.trans_le ((half_le_self he.le).trans (hmin ht))
  · intro H
    apply stable H (hc.sub continuousOn_const) (by simp only [Pi.sub_apply,hp])
    intro t ht
    simp only [Pi.sub_apply]
    rw [show (f t-z)-(f t-w) = w-z by ring]
    have HH := norm_add_le (f t-w) (w-z)
    rw [sub_add_sub_cancel] at HH
    have hmt : ‖f a-z‖ ≤ ‖f t-z‖ := hmin ht
    linarith only [hw',HH,hmt]

theorem propagate {f : ℝ → ℂ} (hc : ContinuousOn f J) (hp : f (2*Real.pi) = f 0)
    {S : Set ℂ} (hS : IsConnected S) (hn : ∀ z ∈ S, ∀ t ∈ J, f t ≠ z) {k : ℤ}
    (hbase : ∃ z ∈ S, HasTurn (fun t => f t-z) k) :
    ∀ z ∈ S, HasTurn (fun t => f t-z) k := by
  let _ : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  let A := {z : S | HasTurn (fun t => f t-(z:ℂ)) k}
  have H (z : S) : ∀ᶠ w : S in 𝓝 z, (z ∈ A ↔ w ∈ A) :=
    continuous_subtypeVal.continuousAt.eventually (local_turn hc hp (hn z z.property) k)
  have hopen : IsOpen A := isOpen_iff_mem_nhds.mpr (fun z hz => (H z).mono (fun _ h => h.mp hz))
  have hclosed : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr
    (fun z hz => (H z).mono (fun _ h => mt h.mpr hz)))
  have hne : A.Nonempty := by obtain ⟨z,hz,hk⟩ := hbase; exact ⟨⟨z,hz⟩,hk⟩
  have hall := (IsClopen.eq_univ ⟨hclosed,hopen⟩ hne)
  intro z hz
  change (⟨z,hz⟩ : S) ∈ A
  rw [hall]
  trivial

end ConstrainedGinibre.Stage2.Proofs.Turn
end
