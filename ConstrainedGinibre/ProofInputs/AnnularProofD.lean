module
public import ConstrainedGinibre.ProofInputs.AnnularTurnD
public import ConstrainedGinibre.Stage2.Frozen.AnnularArgumentPrinciple
@[expose] public noncomputable section
open Complex Set Filter Metric ConstrainedGinibre ConstrainedGinibre.Stage2.Proofs.Turn Function MeromorphicOn
open scoped Topology BigOperators
namespace Stage10D.Annulus

theorem band_geometry {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    IsCompact (band r R) ∧ IsPreconnected (band r R) ∧ (band r R).Nontrivial := by
  have hclosed : IsClosed (band r R) := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hk := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset hclosed
    (fun z hz => mem_closedBall_zero_iff.mpr hz.2)
  let C := fun p : ℝ × ℝ => circleMap (0:ℂ) p.1 p.2
  have hC : Continuous C := by unfold C circleMap; fun_prop
  have he : C '' (Icc r R ×ˢ (univ : Set ℝ)) = band r R := by
    ext z; constructor
    · rintro ⟨⟨s,t⟩,h,rfl⟩; exact mem_rad hr ⟨s,h.1⟩ t
    · intro hz; exact ⟨(‖z‖, z.arg),⟨hz,mem_univ _⟩,circleMap_zero_norm_arg z⟩
  refine ⟨hk,he ▸ ((isPreconnected_Icc.prod isPreconnected_univ).image C hC.continuousOn),?_⟩
  refine ⟨r,?_,R,?_,by exact_mod_cast hR.ne⟩
  · change r ≤ ‖(r:ℂ)‖ ∧ ‖(r:ℂ)‖ ≤ R; simpa [abs_of_pos hr] using And.intro (le_refl r) hR.le
  · change r ≤ ‖(R:ℂ)‖ ∧ ‖(R:ℂ)‖ ≤ R; simpa [abs_of_pos (hr.trans hR)] using And.intro hR.le (le_refl R)

theorem boundary_nonzero {f : ℂ → ℂ} {s : ℝ} (hs : 0<s) {k : ℤ}
    (h : HasTurn (fun t => f (circleMap 0 s t)) k) {z : ℂ} (hz : ‖z‖=s) : f z ≠ 0 := by
  have hm : z ∈ sphere (0:ℂ) |s| := by simp [hz,abs_of_pos hs]
  rw [← image_circleMap_Ioc] at hm
  obtain ⟨t,ht,rfl⟩ := hm
  exact h.2.2.1 t ⟨ht.1.le,ht.2⟩

theorem factorization {f : ℂ → ℂ} {r R : ℝ} (hr : 0<r) (hR : r<R)
    (hf : AnalyticOnNhd ℂ f (band r R)) {i o : ℤ}
    (hi : HasTurn (fun t => f (circleMap 0 r t)) i) (ho : HasTurn (fun t => f (circleMap 0 R t)) o) :
    ∃ (Z : Finset ℂ) (g : ℂ → ℂ), (∀ z, z ∈ Z ↔ r<‖z‖ ∧ ‖z‖<R ∧ f z=0) ∧
      AnalyticOnNhd ℂ g (band r R) ∧ (∀ z ∈ band r R, g z ≠ 0) ∧
      ∀ z ∈ band r R, f z = (∏ a ∈ Z, (z-a)^analyticOrderNatAt f a)*g z := by
  classical
  let U := band r R
  obtain ⟨hK,hP,hN⟩ := band_geometry hr hR
  have hn : ∀ z ∈ U, analyticOrderAt f z ≠ ⊤ := by
    let x := circleMap (0:ℂ) r 0
    have hx : x ∈ U := mem_rad hr ⟨r,left_mem_Icc.mpr hR.le⟩ 0
    have h0 := (hf x hx).analyticOrderAt_eq_zero.mpr (hi.2.2.1 0 (left_mem_Icc.mpr Real.two_pi_pos.le))
    exact fun z hz => hf.analyticOrderAt_ne_top_of_isPreconnected hP hx hz (h0 ▸ ENat.zero_ne_top)
  let D := divisor f U
  have hfin : D.support.Finite := D.finiteSupport hK
  let Z := hfin.toFinset
  have he (z : ℂ) (hz : z ∈ U) : D z = (analyticOrderNatAt f z : ℤ) := by
    rw [show D z = _ from hf.divisor_apply hz, ← Nat.cast_analyticOrderNatAt (hn z hz)]; simp
  have hmem (z : ℂ) : z ∈ Z ↔ z ∈ U ∧ f z = 0 := by
    change z ∈ hfin.toFinset ↔ _
    rw [Set.Finite.mem_toFinset]
    constructor
    · intro h
      have hx := D.supportWithinDomain h
      refine ⟨hx,apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
      intro h0; exact h (by rw [he _ hx,h0]; rfl)
    · rintro ⟨hx,h0⟩
      change D z ≠ 0; rw [he _ hx,Int.natCast_ne_zero]
      intro h
      have hh : analyticOrderAt f z = 0 := by rw [← Nat.cast_analyticOrderNatAt (hn z hx),h]; rfl
      exact (hf z hx).analyticOrderAt_eq_zero.mp hh h0
  have hpos (z : U) : meromorphicOrderAt f z ≠ ⊤ := by
    rw [(hf z z.property).meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt (hn z z.property)]
    simp
  obtain ⟨g,hg,hne,hfg⟩ := hf.meromorphicOn.extract_zeros_poles hpos hfin
  refine ⟨Z,g,?_,hg,fun z hz => hne ⟨z,hz⟩,?_⟩
  · intro z; rw [hmem]; constructor
    · rintro ⟨hz,h0⟩
      exact ⟨lt_of_le_of_ne hz.1 (fun e => boundary_nonzero hr hi e.symm h0),
        lt_of_le_of_ne hz.2 (fun e => boundary_nonzero (hr.trans hR) ho e h0),h0⟩
    · rintro ⟨a,b,c⟩; exact ⟨⟨a.le,b.le⟩,c⟩
  · intro z hz
    let : (𝓝[U \ {z}] z).NeBot := accPt_principal_iff_nhdsWithin.mp
      (hP.preperfect_of_nontrivial hN z hz)
    have hD : 0 ≤ D z := by rw [he z hz]; positivity
    have eq := tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := U \ {z})))
      (((FactorizedRational.analyticAt hD).continuousAt.mul (hg z hz).continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := U \ {z})))
      (eventuallyEq_codiscreteWithin_iff_forall_eventuallyEq_nhdsWithin.mp hfg z hz)
    change f z = factorizedRational D z * g z at eq
    rw [eq]; congr 1
    rw [FactorizedRational.finprod_eq_fun hfin]
    change (∏ᶠ a, (z-a)^D a) = _
    rw [finprod_eq_prod_of_mulSupport_subset (fun a => (z-a)^D a) (s := Z) (by
      intro a ha; apply hfin.mem_toFinset.mpr; intro h; exact ha (by simp [show D a = 0 from h]))]
    apply Finset.prod_congr rfl
    intro a ha
    simp [he a ((hmem a).mp ha).1]

theorem annularArgument : AnnularArgumentPrinciple := by
  constructor
  intro f r R hr hR hf i o hi ho
  obtain ⟨Z,g,hZ,hg,hne,he⟩ := factorization hr hR hf hi ho
  refine ⟨Z,hZ,?_⟩
  let P := fun z : ℂ => ∏ a ∈ Z, (z-a)^analyticOrderNatAt f a
  have hin : HasTurn (fun t => P (circleMap 0 r t)) 0 := by
    have H := turn_prod Z (fun a t => (circleMap 0 r t-a)^analyticOrderNatAt f a) (fun _ => 0)
      (fun a ha => by simpa using turn_pow (turn_factors hr ((hZ a).mp ha).1 ((hZ a).mp ha).2.1).1 (analyticOrderNatAt f a))
    simpa [P] using H
  have hout : HasTurn (fun t => P (circleMap 0 R t)) (∑ a ∈ Z, (analyticOrderNatAt f a:ℤ)) := by
    apply turn_prod
    intro a ha; simpa using turn_pow (turn_factors hr ((hZ a).mp ha).1 ((hZ a).mp ha).2.1).2 (analyticOrderNatAt f a)
  have hi' : HasTurn (fun t => g (circleMap 0 r t)) i := by
    apply turn_congr (show HasTurn _ i by simpa only [neg_zero,zero_add] using turn_mul (turn_inv hin) hi)
    intro t ht
    change (P _)⁻¹ * f _ = _
    rw [he _ (mem_rad hr ⟨r,left_mem_Icc.mpr hR.le⟩ t)]
    exact inv_mul_cancel_left₀ (hin.2.2.1 t ht) _
  have hgo := residual_turn hr hR (fun z hz => (hg z hz).continuousAt.continuousWithinAt) hne hi'
  have got := turn_congr (turn_mul hout hgo)
    (fun t (_ : t ∈ J) => (he _ (mem_rad hr ⟨R,right_mem_Icc.mpr hR.le⟩ t)).symm)
  have H := turn_unique got ho
  omega
end Stage10D.Annulus
end
