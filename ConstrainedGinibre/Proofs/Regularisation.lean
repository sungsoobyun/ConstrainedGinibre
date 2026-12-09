module

public import ConstrainedGinibre.Proofs.Angular
public import ConstrainedGinibre.Frozen.Strength
public import ConstrainedGinibre.Frozen.Angle
public import ConstrainedGinibre.Frozen.ClosedPoint
public import ConstrainedGinibre.Frozen.HardStrength
public import ConstrainedGinibre.Frozen.RegStrength
public import ConstrainedGinibre.Frozen.MixedWalls
public import ConstrainedGinibre.Frozen.AngularRadius
public import ConstrainedGinibre.Frozen.AngularWall
public import ConstrainedGinibre.Frozen.StrictAntiAngularWall
public import ConstrainedGinibre.Frozen.AngleAtWall
public import ConstrainedGinibre.Frozen.AngleAtWallSpec

/-! Proofs for the Regularisation part of stage 1. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace ConstrainedGinibre.Proofs.Regularisation

open ConstrainedGinibre.Proofs.Angular (continuous_radius_pair continuous_wall_pair)

theorem regularised_parameters_tendsto (a : mixedWalls hardStrength) :
    let α := angleAtWall hardStrength a
    let R := angularRadius hardStrength (closedPoint α)
    ∀ U ∈ 𝓝 ((α : ℝ), R), ∀ᶠ t : Ici (0 : ℝ) in atTop,
      ∃ h : (a : ℝ) ∈ mixedWalls (regStrength t),
        let θ := angleAtWall (regStrength t) ⟨(a : ℝ), h⟩
        ((θ : ℝ), angularRadius (regStrength t) (closedPoint θ)) ∈ U := by
  classical
  let α := angleAtWall hardStrength a
  let P := (hardStrength, closedPoint α)
  let F (p : Strength × Angle) : ℝ × ℝ := (p.1, angularWall p.1 p.2)
  have hF : Continuous F :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_wall_pair
  have hemb := hF.isClosedEmbedding (by
    rintro ⟨s,x⟩ ⟨s',x'⟩ he
    obtain rfl : s = s' := Subtype.ext (congrArg Prod.fst he)
    obtain rfl : x = x' := (strictAnti_angularWall s).injective (congrArg Prod.snd he)
    rfl)
  have ht : Tendsto (fun t : Ici (0 : ℝ) => (t : ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.2 ⟨⟨max b 0, (le_max_right b 0 : 0 ≤ max b 0)⟩,
      fun _ h => (le_max_left _ _).trans h⟩
  have hd : Tendsto (fun t : Ici (0 : ℝ) => (t : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) ht
  have hs : Tendsto (fun t => (regStrength t : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hd)
    rw [sub_zero] at h
    apply h.congr
    intro t
    change 1 - 2 / ((t : ℝ) + 2) = (t : ℝ) / (t + 2)
    have ht0 : 0 ≤ (t : ℝ) := t.property
    field_simp [show (t : ℝ) + 2 ≠ 0 by linarith]
    ring
  have hbound : Tendsto (fun t => Real.sqrt (1 + (regStrength t : ℝ))) atTop
      (𝓝 (Real.sqrt (1 + (hardStrength : ℝ)))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.add hs)
  have hm : ∀ᶠ t in atTop, (a : ℝ) ∈ mixedWalls (regStrength t) :=
    (hbound.eventually (lt_mem_nhds a.property.2)).mono fun _ h => ⟨a.property.1, h⟩
  let X (t : Ici (0 : ℝ)) : Strength × Angle :=
    (regStrength t, if h : (a : ℝ) ∈ mixedWalls (regStrength t) then
      closedPoint (angleAtWall (regStrength t) ⟨a, h⟩) else closedPoint α)
  have hval : angularWall hardStrength (closedPoint α) = (a : ℝ) :=
    (angleAtWall_spec _ _ _).2 rfl
  have hX : Tendsto X atTop (𝓝 P) := by
    apply hemb.tendsto_nhds_iff.2
    change Tendsto _ _ (𝓝 ((1 : ℝ), angularWall hardStrength (closedPoint α)))
    rw [hval]
    apply (hs.prodMk_nhds (tendsto_const_nhds (x := (a : ℝ)))).congr'
    filter_upwards [hm] with t h
    refine Prod.ext ?_ ?_
    · rfl
    simp only [Function.comp_apply, F, X, dite_eq_left h]
    exact ((angleAtWall_spec (regStrength t) ⟨(a : ℝ), h⟩ _).2 rfl).symm
  have hpair :=
    ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_radius_pair).continuousAt
      (x := P) |>.tendsto.comp hX
  dsimp only
  intro U hU
  have hmem : ∀ᶠ t in atTop, (((X t).2 : ℝ), angularRadius (X t).1 (X t).2) ∈ U := hpair hU
  filter_upwards [hm, hmem] with t ht' h
  exact ⟨ht', by simpa only [Function.comp_apply, X, dite_eq_left ht', closedPoint] using h⟩

end ConstrainedGinibre.Proofs.Regularisation
end
