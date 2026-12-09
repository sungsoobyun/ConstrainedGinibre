module

public import ConstrainedGinibre.Results.Stage11C.ExistsUniqueMixedWallParameter
public import ConstrainedGinibre.Stage9.Frozen.MixedWallParameter

/-! The wall equation characterizes the chosen inverse on its full domain. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set
namespace ConstrainedGinibre

theorem mixedWallParameter_spec (a : Ioo (-1 : ℝ) (Real.sqrt 2)) (q : QParam) :
    qWall q = (a : ℝ) ↔ q = mixedWallParameter a := by
  have hchosen : qWall (mixedWallParameter a) = (a : ℝ) :=
    (qWall_strictMono_bijOn.2.surjOn a.property).choose_spec.2
  exact ⟨fun h => (existsUnique_mixedWallParameter a).unique h hchosen,
    fun h => h ▸ hchosen⟩

end ConstrainedGinibre
end
