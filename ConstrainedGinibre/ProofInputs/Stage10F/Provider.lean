module
public import ConstrainedGinibre.ProofInputs.Stage10F.Lower
public import ConstrainedGinibre.ProofInputs.Stage10F.UpperDiscrete
public import ConstrainedGinibre.ProofInputs.Stage10F.Envelope
@[expose] public noncomputable section
open MeasureTheory Filter Set Metric ConstrainedGinibre
open scoped ENNReal Topology
namespace Stage10F

private theorem small_error (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t*C-Real.log (1-t) < ε := by
  let f (t : ℝ) := t*C-Real.log (1-t)
  have hf : ContinuousAt f 0 := by
    apply ContinuousAt.sub (continuousAt_id.mul continuousAt_const)
    exact (Real.continuousAt_log (x:=1-(0:ℝ)) (by norm_num)).comp (continuousAt_const.sub continuousAt_id)
  have hf0 : f 0 = 0 := by simp [f]
  have hh := (Metric.continuousAt_iff.mp hf) ε hε
  obtain ⟨δ,hδ,h⟩ := hh
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hδ zero_lt_one)
  refine ⟨t,ht,ht'.trans_le (min_le_right _ _),?_⟩
  have hh := h (x:=t) (by simpa [Real.dist_eq,abs_of_pos ht] using ht'.trans_le (min_le_left _ _))
  rw [hf0,Real.dist_eq,sub_zero] at hh
  exact (le_abs_self (f t)).trans_lt hh

/-- Leading free energy on a closed convex constraint with interior, in the frozen Lebesgue normalization. -/
theorem gaussianFreeEnergy {K : Set ℂ} {μ : Measure ℂ} {e : ℝ}
    (h : GaussianWZHypotheses K μ) (hm : quadraticWeightedEnergy 0 μ = gaussianMinimum K)
    (he : (gaussianMinimum K : EReal) = (e : EReal)) :
    Tendsto (fun n : ℕ => Real.log (lebesguePartition n K).toReal / (2*(n:ℝ)^2))
      atTop (𝓝 (-(e/2))) := by
  obtain ⟨b,hb⟩ := h.2.2.1
  obtain ⟨d,hd,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hb)
  let C := (‖b‖+d)^2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨t,ht,ht',herr⟩ := small_error C hε
  let E := t*C-Real.log (1-t)
  let D := -Real.log (t*d)+1/2
  let U := D+Real.log Real.pi
  obtain ⟨B,hB⟩ := lower h hm he hd hball ht ht'
  have large (v : ℝ) : ∀ᶠ n : ℕ in atTop, v < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop v)
  filter_upwards [eventually_gt_atTop 0,large (1/t),large (|B|/ε),large (|U|/ε)] with n hn htN hBN hUN
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnt : 1 ≤ (n:ℝ)*t := ((div_lt_iff₀ ht).mp htN).le
  have hu : U < ε*n := by have := (div_lt_iff₀ hε).mp hUN; linarith [le_abs_self U]
  have hl : -(ε*n) < B := by have := (div_lt_iff₀ hε).mp hBN; linarith [neg_abs_le B]
  obtain ⟨hz,hlo⟩ := hB n hn
  have hhi := log_partition_upper h.1.measurableSet hz (confine_weight hn he h.1 h.2.1 hd hball ht ht' hnt)
  let Z := Real.log (lebesguePartition n K).toReal
  change -(e+t*C-Real.log (1-t))*(n:ℝ)^2+B*n ≤ Z at hlo
  change Z ≤ (-e+t*C-Real.log (1-t))*(n:ℝ)^2+n*D+n*Real.log Real.pi at hhi
  change E < ε at herr
  have h1 : -(e+E)*(n:ℝ)^2+B*n ≤ Z := by dsimp [E]; linarith
  have h2 : Z ≤ (-e+E)*(n:ℝ)^2+n*U := by dsimp [E,U]; linarith
  have hn2 : 0 < 2*(n:ℝ)^2 := by positivity
  change dist (Z/(2*(n:ℝ)^2)) (-(e/2)) < ε
  rw [Real.dist_eq,abs_lt]
  have hE := mul_lt_mul_of_pos_right herr (sq_pos_of_pos hnR)
  have hBU := mul_lt_mul_of_pos_right hl hnR
  have hUU := mul_lt_mul_of_pos_right hu hnR
  constructor
  · apply lt_sub_iff_add_lt.mpr
    apply (lt_div_iff₀ hn2).mpr
    nlinarith only [h1,hE,hBU]
  · apply sub_lt_iff_lt_add.mpr
    apply (div_lt_iff₀ hn2).mpr
    nlinarith only [h2,hE,hUU]

theorem gaussianWZ : GaussianWZPrinciple :=
  ⟨fun _ _ _ h hm he => gaussianFreeEnergy h hm he⟩
end Stage10F
end
