module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def wallDensity (q : QParam) (y : ℝ) : ℝ :=
  if h : |y| ≤ peakHeight q then
    let lo := (uMinus q ⟨|y|, abs_nonneg y, h⟩ : ℝ)
    if hc : |y| ≤ contactHeight q then qRadius q / Real.pi * ((q : ℝ) - lo)
    else qRadius q / Real.pi * ((uPlus q ⟨|y|, le_of_not_ge hc, h⟩ : ℝ) - lo)
  else 0

end ConstrainedGinibre
end
