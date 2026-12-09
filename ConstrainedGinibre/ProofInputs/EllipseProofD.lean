module
public import ConstrainedGinibre.ProofInputs.EllipseGeometryD
@[expose] public noncomputable section
open Complex Set Filter Metric MeasureTheory ConstrainedGinibre
open Stage3.Proofs.WeakCalculus Stage3.Proofs.Laplacian Stage3.Proofs.Identification
open scoped NNReal Topology ComplexConjugate ENNReal
namespace Stage10D

theorem inside_derivative {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {z : ℂ}
    (hz : ‖coord _ _ (axes_gap ha hb) z‖ < 1) :
    DifferentiableAt ℝ (candidate A B ha hb) z ∧ dbar (candidate A B ha hb) z = 1 := by
  let L := Complex.conjCLE.toContinuousLinearMap - ContinuousLinearMap.mul ℝ ℂ (((A-B)/(A+B) : ℝ):ℂ)
  have he : candidate A B ha hb =ᶠ[𝓝 z] L := by
    filter_upwards [(coord_lip (axes_gap ha hb)).continuous.norm.continuousAt.eventually_lt_const hz] with y hy
    exact candidate_inside ha hb ((coord_disk ha hb y).mpr hy.le)
  have hd : HasFDerivAt (candidate A B ha hb) L z := L.hasFDerivAt.congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt, ?_⟩
  rw [dbar,hd.fderiv]
  change ((conj 1 - _*1) + I*(conj I-_*I))/2 = 1
  simp [mul_comm I _]
  ring_nf
  simp [I_sq]
  norm_num

theorem candidate_weak {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hg : LocallyIntegrableOn ((closedAxisEllipse 0 A B).indicator (fun _ => (1:ℂ))) univ normalisedArea) :
    HasWeakDbarOn (candidate A B ha hb) ((closedAxisEllipse 0 A B).indicator (fun _ => 1)) univ := by
  obtain ⟨_,hl⟩ := candidate_lip ha hb
  have ae : ∀ᵐ z ∂normalisedArea, DifferentiableAt ℝ (candidate A B ha hb) z ∧
      dbar (candidate A B ha hb) z = (closedAxisEllipse 0 A B).indicator (fun _ => (1:ℂ)) z := by
    filter_upwards [seam_null ha hb] with z hz
    rcases lt_or_gt_of_ne hz with hi | ho
    · simpa [((coord_disk ha hb z).mpr hi.le)] using inside_derivative ha hb hi
    · have hout := mt (coord_disk ha hb z).mp (not_le.mpr ho)
      have hh := candidate_outside ha hb hout
      simpa [hout] using And.intro (hh.restrictScalars ℝ) (holomorphic_dbar hh)
  exact weak_lipschitz hl (ae.mono fun _ => And.left) hg (ae.mono fun _ => And.right)

theorem cauchy_decay {K : Set ℂ} (hk : IsCompact K) {F : ℂ → ℂ}
    (hv : ∀ z, HasCauchyValue (normalisedArea.restrict K) z (F z)) :
    Tendsto F (cocompact ℂ) (𝓝 0) := by
  let μ := normalisedArea.restrict K
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hk.measure_lt_top (μ := normalisedArea)⟩
  obtain ⟨R,hR,hb⟩ := hk.isBounded.exists_pos_norm_le
  have hl : Tendsto (fun z : ℂ => 2*‖z⁻¹‖ * μ.real univ) (cocompact ℂ) (𝓝 0) := by
    simpa using (inv_limit.norm.const_mul 2).mul_const (μ.real univ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hl
  filter_upwards [tendsto_norm_cocompact_atTop (E := ℂ) (Ioi_mem_atTop (2*R))] with z hz
  change 2*R < ‖z‖ at hz
  have hK : ∀ᵐ w ∂μ, w ∈ K := ae_restrict_mem hk.measurableSet
  have hn := measure_eq_zero_iff_ae_notMem.mp (hv z).1
  have he := (hv z).2.2
  rw [Measure.restrict_eq_self_of_ae_mem hn] at he
  rw [he]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hK] with w hw
  simp only [norm_inv]
  have hr := hb w hw
  have ht := norm_add_le (z-w) w
  rw [sub_add_cancel] at ht
  have h1 : 0 < ‖z-w‖ := by linarith
  have h2 : 0 < ‖z‖ := by linarith
  rw [← one_div, ← div_eq_mul_inv,div_le_div_iff₀ h1 h2]; linarith

theorem candidate_decay {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    Tendsto (candidate A B ha hb) (cocompact ℂ) (𝓝 0) := by
  let h := axes_gap ha hb
  let e : ℂ ≃ₜ ℂ :=
    { toEquiv := (coord _ _ h).symm
      continuous_toFun := (continuous_const.mul continuous_id).add
                          (continuous_const.mul fold_lip.continuous)
      continuous_invFun := (coord_lip h).continuous }
  have ht : Tendsto (coord _ _ h) (cocompact ℂ) (cocompact ℂ) := e.symm.toCocompactMap.cocompact_tendsto'
  have hl := (inv_limit.comp ht).const_mul (cap A B : ℂ)
  apply (show Tendsto (fun z => (cap A B:ℂ)*(coord _ _ h z)⁻¹) _ (𝓝 0) by simpa using hl).congr'
  filter_upwards [(tendsto_norm_cocompact_atTop.comp ht) (Ioi_mem_atTop (1:ℝ))] with z hz
  change 1 < ‖coord _ _ h z‖ at hz
  simp [candidate,fold,not_le.mpr hz]

theorem ellipse_formulas (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    let K := closedAxisEllipse 0 A B
    let μ := normalisedArea.restrict K
    (∀ z ∈ K, HasCauchyValue μ z (star z - (((A - B)/(A + B) : ℝ):ℂ)*z)) ∧
    ∀ z ∉ K, ∃ w : ℂ, 1 < ‖w‖ ∧ z = (mid A B:ℂ)*w+(dif A B:ℂ)/w ∧ HasCauchyValue μ z ((cap A B:ℂ)/w) := by
  obtain ⟨F,hv,hF,hw⟩ := Stage10C.ellipse_density_values A B ha hb
  obtain ⟨L,hl⟩ := candidate_lip ha hb
  have hd := Stage10C.dbarWeyl.holomorphic _ _ isOpen_univ (hl.continuous.sub hF).continuousOn
    (weak_difference isOpen_univ hl.continuous hF (candidate_weak ha hb hw.2.1) hw)
  have h := differentiableOn_univ.mp hd
  have hzero := (candidate_decay ha hb).sub (cauchy_decay (Stage8.Proofs.Area.compact 0 ha hb) hv)
  have eqn (z : ℂ) : candidate A B ha hb z = F z :=
    sub_eq_zero.mp (h.apply_eq_of_tendsto_cocompact z (by simpa [Pi.sub_def] using hzero))
  dsimp only
  constructor
  · intro z hz
    rw [← candidate_inside ha hb hz, eqn]; exact hv z
  · intro z hz
    let w := coord _ _ (axes_gap ha hb) z
    have ho : 1 < ‖w‖ := lt_of_not_ge (mt (coord_disk ha hb z).mpr hz)
    refine ⟨w, ho, ?_, ?_⟩
    · calc
        z = T _ _ w := (T_coord (axes_gap ha hb) z).symm
        _ = _ := by simp [T,fold,not_le.mpr ho,div_eq_mul_inv]
    · have he : candidate A B ha hb z = (cap A B:ℂ)/w := by
        change (cap A B:ℂ)*fold w = _; simp [fold,not_le.mpr ho,div_eq_mul_inv]
      rw [← he, eqn]; exact hv z

theorem ellipseCauchy : EllipseCauchyPrinciple := ⟨fun A B ha hb _ => ellipse_formulas A B ha hb⟩
end Stage10D
end
