module

public import ConstrainedGinibre.Stage5.Definitions
public import Mathlib.Tactic
public import ConstrainedGinibre.Stage4.Proofs.Families

/-! Stage 5. Path. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre.Stage5.Proofs.Path

theorem time_tendsto (q : QParam) : Tendsto MixedWall.time (fixedWallFilter q) atTop :=
  (tendsto_comap : Tendsto MixedWall.time (comap MixedWall.time atTop) atTop).mono_left inf_le_left

theorem wall_eventually (q : QParam) : ∀ᶠ p in fixedWallFilter q, (p.wall : ℝ) = qWall q :=
  show {p : MixedWall | (p.wall : ℝ) = qWall q} ∈ fixedWallFilter q from
    (show fixedWallFilter q ≤ Filter.principal _ from inf_le_right) (Filter.mem_principal_self _)

theorem fixedWallFilter_neBot (q : QParam) :
    (fixedWallFilter q).NeBot := by
  rw [fixedWallFilter,Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨s,hs,hsU⟩ := hU
  obtain ⟨t,ht,hm⟩ := (Filter.Eventually.and (show ∀ᶠ t in atTop, t ∈ s from hs)
    (Stage4.Proofs.Families.eventually_mixed q)).exists
  exact ⟨⟨t,⟨qWall q,hm⟩⟩,hsU ht,rfl⟩

end ConstrainedGinibre.Stage5.Proofs.Path
end
