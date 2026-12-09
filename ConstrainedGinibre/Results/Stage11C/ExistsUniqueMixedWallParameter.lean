module

public import ConstrainedGinibre.Frozen.QWallStrictMonoBijOn

/-! Uniqueness of the parameter of a wall in the mixed regime. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set
namespace ConstrainedGinibre

theorem existsUnique_mixedWallParameter (a : Ioo (-1 : ℝ) (Real.sqrt 2)) :
    ∃! q : QParam, qWall q = (a : ℝ) := by
  obtain ⟨q, _, hq⟩ := qWall_strictMono_bijOn.2.surjOn a.property
  exact ⟨q, hq, fun y hy => qWall_strictMono_bijOn.1.injective (hy.trans hq.symm)⟩

end ConstrainedGinibre
end
