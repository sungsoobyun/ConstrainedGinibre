module

public import ConstrainedGinibre.Stage4.Base

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal Asymptotics
namespace ConstrainedGinibre

def boundedLogKernel (B : ℝ) (n : ℕ) (zw : ℂ × ℂ) : ℝ :=
  max (-B) (-Real.log (max (Real.exp (-(n : ℝ))) ‖zw.1 - zw.2‖))

end ConstrainedGinibre
end
