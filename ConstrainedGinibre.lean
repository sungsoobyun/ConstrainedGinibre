import ConstrainedGinibre.Basic
import ConstrainedGinibre.Height
import ConstrainedGinibre.Stage2
import ConstrainedGinibre.Stage3
import ConstrainedGinibre.Stage4
import ConstrainedGinibre.Stage5
import ConstrainedGinibre.Stage6
import ConstrainedGinibre.Stage7
import ConstrainedGinibre.Stage8
import ConstrainedGinibre.Stage9
import ConstrainedGinibre.Stage9B
import ConstrainedGinibre.Results
import Mathlib

theorem test_lean (x : ℝ) : 0 ≤ x ^ 2 := by
  positivity

#print axioms test_lean
