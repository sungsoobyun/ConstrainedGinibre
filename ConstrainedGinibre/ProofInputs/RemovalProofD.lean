module
public import ConstrainedGinibre.ProofInputs.RemovalCountD
public import ConstrainedGinibre.Stage3.Frozen.ContinuousRemovalPrinciple
public import Mathlib.Topology.Baire.CompleteMetrizable
@[expose] public noncomputable section
open Set Complex Metric ConstrainedGinibre
open scoped Interval BigOperators NNReal Topology
namespace Stage10D.Removal

theorem arc_boundary {f : ℂ → ℂ} (hf : Continuous f) (γ : ℝ → ℂ) {L : ℝ≥0}
    (hL : LipschitzOnWith L γ (Icc 0 1)) {Ω : Set ℂ}
    (hd : DifferentiableOn ℂ f (Ω \ (γ '' Icc 0 1))) (a b c d : ℝ) (hsub : box a b c d ⊆ Ω) :
    boundary f a b c d = 0 := by
  classical
  by_cases hab : a = b
  · subst b; simp [boundary,H,V]
  by_cases hcd : c = d
  · subst d; simp [boundary,H,V]
  obtain ⟨B,hB⟩ := occupied_card a b c d hab hcd γ hL
  let S := |b-a|+|d-c|
  have hS : 0≤S := by dsimp [S]; positivity
  suffices all_bounds : ∀ ε > (0:ℝ), ‖boundary f a b c d‖ ≤ (4*(B:ℝ)*S)*ε by
    by_contra he
    have hp := norm_pos_iff.mpr he
    let C := 4*(B:ℝ)*S
    have hC : 0≤C := by dsimp [C]; positivity
    have h := all_bounds (‖boundary f a b c d‖/(C+1)) (div_pos hp (by linarith))
    change _ ≤ C*(_/(C+1)) at h
    rw [← mul_div_assoc,le_div_iff₀ (by linarith : 0<C+1)] at h
    linarith
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    ((boxCompact a b c d).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  obtain ⟨N,hNbig⟩ := exists_nat_gt (max 1 (S/δ))
  have hNpos : (0:ℝ)<N := by linarith [le_max_left (1:ℝ) (S/δ)]
  have hN : 0<N := by exact_mod_cast hNpos
  have hsize : S/N < δ := (div_lt_iff₀ hNpos).mpr (by
    have h := (div_lt_iff₀ hδ).mp ((le_max_right 1 (S/δ)).trans_lt hNbig); linarith)
  let x := node a b N
  let y := node c d N
  let val := fun p : ℕ × ℕ => boundary f (x p.1) (x (p.1+1)) (y p.2) (y (p.2+1))
  let Z := occupied a b c d N γ
  have hs := sum_grid f hf x y N
  have hbnd : boundary f a b c d = ∑ p ∈ Z,val p := by
    calc
      _ = ∑ p ∈ cells N,val p := by
        rw [cells,Finset.sum_product]; simpa only [val,x,y,node_zero,node_last _ _ hN] using hs.symm
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.filter_subset ..)
        intro p hp hbad
        apply boundary_zero (hd.mono ?_)
        intro z hz; refine ⟨hsub (cell_subset hN hp hz),?_⟩
        rintro ⟨t,ht,rfl⟩
        exact hbad (Finset.mem_filter.mpr ⟨hp,t,ht,hz⟩)
  have hval (p : ℕ × ℕ) (hp : p ∈ Z) : ‖val p‖ ≤ 2*S*ε/N := by
    have hp' := (Finset.mem_filter.mp hp).1
    have hbox := cell_subset (a := a) (b := b) (c := c) (d := d) hN hp'
    have size : |x (p.1+1)-x p.1|+|y (p.2+1)-y p.2| = S/N := by
      simp [x,y,node_step,abs_div,abs_of_pos hNpos,S,add_div]
    have H := boundary_small f hf (x p.1) (x (p.1+1)) (y p.2) (y (p.2+1)) ε (by
      intro z hz
      have hw : (⟨x p.1,y p.2⟩:ℂ) ∈ cell a b c d N p := ⟨left_mem_uIcc,left_mem_uIcc⟩
      have H := box_dist hz hw
      rw [size] at H
      simpa [dist_eq_norm] using (hclose z (hbox hz) _ (hbox hw) (H.trans_lt hsize)).le)
    rw [size] at H
    exact H.trans_eq (by ring)
  rw [hbnd]
  calc
    _ ≤ ∑ p ∈ Z,‖val p‖ := norm_sum_le ..
    _ ≤ ∑ _p ∈ Z,2*S*ε/N := Finset.sum_le_sum hval
    _ = (Z.card:ℝ)*(2*S*ε/N) := by simp
    _ ≤ ((N:ℝ)+1)*B*(2*S*ε/N) := by
      gcongr; exact_mod_cast hB N hN
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_iff₀ hNpos]
      have he : (1:ℝ) ≤ N := by exact_mod_cast hN
      have hh := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 2*(B:ℝ)*S*ε by positivity)
      linarith only [hh]

theorem arc_removal {f : ℂ → ℂ} (hf : Continuous f) (γ : ℝ → ℂ) {L : ℝ≥0}
    (hL : LipschitzOnWith L γ (Icc 0 1)) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hd : DifferentiableOn ℂ f (Ω \ (γ '' Icc 0 1))) : DifferentiableOn ℂ f Ω := by
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hΩ).mp
  refine ⟨?_,hf.continuousOn⟩
  intro z w hsub
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq]
  exact arc_boundary hf γ hL hd z.re w.re z.im w.im hsub

theorem continuousRemoval : ContinuousRemovalPrinciple := by
  constructor
  intro K f hK hcover hf hd
  obtain ⟨γ,hγ,hcov⟩ := hcover
  let S := {z | AnalyticAt ℂ f z}ᶜ
  have hS : IsClosed S := (isOpen_analyticAt ℂ f).isClosed_compl
  have hSK : S ⊆ K := by
    intro z hz; by_contra he
    exact hz (hd.analyticAt (hK.isClosed.isOpen_compl.mem_nhds he))
  intro z
  by_contra bad
  have hz : z ∈ S := fun h => bad h.differentiableAt
  let : Nonempty S := ⟨⟨z,hz⟩⟩
  let : CompleteSpace S := hS.completeSpace_coe
  let T := fun n => ((↑) : S → ℂ) ⁻¹' (γ n '' Icc 0 1)
  have hT (n : ℕ) : IsClosed (T n) := by
    obtain ⟨_,hL⟩ := hγ n
    exact (isCompact_Icc.image_of_continuousOn hL.continuousOn).isClosed.preimage continuous_subtypeVal
  have hu : ⋃ n,T n = univ := eq_univ_of_forall (fun x => by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hcov (hSK x.property))
    exact mem_iUnion.mpr ⟨n,hn⟩)
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hT hu
  obtain ⟨Ω,hΩ,he⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (T n)))
  have hxΩ : (x:ℂ) ∈ Ω := by
    change x ∈ ((↑) : S → ℂ) ⁻¹' Ω
    rw [he]; exact hx
  obtain ⟨L,hL⟩ := hγ n
  have ha := arc_removal hf (γ n) hL hΩ (by
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    by_contra h
    have hyS : y ∈ S := fun hh => h hh.differentiableAt
    exact hy.2 (interior_subset (s := T n) (he ▸ (show (⟨y,hyS⟩ : S) ∈ ((↑) : S → ℂ) ⁻¹' Ω from hy.1))))
  exact x.property (ha.analyticAt (hΩ.mem_nhds hxΩ))

end Stage10D.Removal
end
