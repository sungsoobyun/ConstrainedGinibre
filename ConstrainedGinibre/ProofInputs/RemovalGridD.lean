module
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Tactic
@[expose] public noncomputable section
open Complex Set MeasureTheory intervalIntegral Metric
open scoped Interval BigOperators
namespace Stage10D.Removal

def node (a b : ℝ) (N i : ℕ) := a+(i:ℝ)*((b-a)/N)

@[simp] theorem node_zero (a b : ℝ) (N : ℕ) : node a b N 0 = a := by simp [node]
theorem node_last (a b : ℝ) {N : ℕ} (hN : 0<N) : node a b N N = b := by
  unfold node; field_simp; ring
theorem node_step (a b : ℝ) (N i : ℕ) : node a b N (i+1) - node a b N i = (b-a)/N := by
  unfold node; push_cast; ring
theorem node_within (a b : ℝ) {N i : ℕ} (hN : 0<N) (hi : i ≤ N) : node a b N i ∈ [[a,b]] := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ht : (i:ℝ)/N ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hi)
  have h0 : 0 ≤ (i:ℝ)/N := by positivity
  rw [show node a b N i = a+((i:ℝ)/N)*(b-a) by unfold node; ring]
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

def H (f : ℂ → ℂ) (a b y : ℝ) := ∫ x in a..b, f ((x:ℂ)+(y:ℂ)*I)
def V (f : ℂ → ℂ) (c d x : ℝ) := I * ∫ y in c..d, f ((x:ℂ)+(y:ℂ)*I)
def boundary (f : ℂ → ℂ) (a b c d : ℝ) := H f a b c-H f a b d+V f c d b-V f c d a

theorem sum_grid (f : ℂ → ℂ) (hc : Continuous f) (x y : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      boundary f (x i) (x (i+1)) (y j) (y (j+1))) = boundary f (x 0) (x N) (y 0) (y N) := by
  let M := Finset.range N
  have horiz (v : ℝ) : ∑ i ∈ M,H f (x i) (x (i+1)) v = H f (x 0) (x N) v :=
    sum_integral_adjacent_intervals fun i _ => (hc.comp (by fun_prop)).intervalIntegrable ..
  have vert (v : ℝ) : ∑ j ∈ M,V f (y j) (y (j+1)) v = V f (y 0) (y N) v := by
    unfold V; rw [← Finset.mul_sum]; congr 1
    exact sum_integral_adjacent_intervals fun i _ => (hc.comp (by fun_prop)).intervalIntegrable ..
  have tel (g : ℕ → ℂ) : ∑ j ∈ M,(g j-g (j+1)) = g 0-g N := by
    dsimp [M]; clear horiz vert M; induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; abel
  change (∑ i ∈ M, ∑ j ∈ M, _) = _
  unfold boundary
  simp_rw [show ∀ a b c d : ℂ, a-b+c-d = (a-b)+(c-d) by intros; abel,Finset.sum_add_distrib]
  simp_rw [tel,Finset.sum_sub_distrib,vert,horiz]
  have h := tel (fun i => V f (y 0) (y N) (x i))
  rw [Finset.sum_sub_distrib] at h
  linear_combination -h

def box (a b c d : ℝ) : Set ℂ := {z | z.re ∈ [[a,b]] ∧ z.im ∈ [[c,d]]}
theorem boxCompact (a b c d : ℝ) : IsCompact (box a b c d) := by
  exact (isCompact_uIcc.reProdIm isCompact_uIcc)
theorem box_subset {a b c d A B C D : ℝ} (ha : a ∈ [[A,B]]) (hb : b ∈ [[A,B]])
    (hc : c ∈ [[C,D]]) (hd : d ∈ [[C,D]]) : box a b c d ⊆ box A B C D :=
  fun _ h => ⟨uIcc_subset_uIcc ha hb h.1,uIcc_subset_uIcc hc hd h.2⟩
theorem box_dist {a b c d : ℝ} {z w : ℂ} (hz : z ∈ box a b c d) (hw : w ∈ box a b c d) :
    dist z w ≤ |b-a|+|d-c| := by
  have h1 := Real.dist_le_of_mem_uIcc hz.1 hw.1
  have h2 := Real.dist_le_of_mem_uIcc hz.2 hw.2
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm a b] at h1
  rw [Real.dist_eq,Real.dist_eq,abs_sub_comm c d] at h2
  rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im (z-w)).trans (add_le_add h1 h2)

theorem boundary_small (f : ℂ → ℂ) (hc : Continuous f) (a b c d ε : ℝ)
    (hε : ∀ z ∈ box a b c d, ‖f z - f ⟨a,c⟩‖ ≤ ε) :
    ‖boundary f a b c d‖ ≤ 2*(|b-a|+|d-c|)*ε := by
  let g := fun z => f z-f ⟨a,c⟩
  have hiH (y : ℝ) : H g a b y = H f a b y - (b-a) • f ⟨a,c⟩ := by
    dsimp [g,H]; rw [intervalIntegral.integral_sub (f := fun x : ℝ => f ((x:ℂ)+(y:ℂ)*I)) (g := fun _ => f ⟨a,c⟩) (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const]; simp
  have hiV (x : ℝ) : V g c d x = V f c d x - I*((d-c) • f ⟨a,c⟩) := by
    dsimp [g,V]; rw [intervalIntegral.integral_sub (f := fun y : ℝ => f ((x:ℂ)+(y:ℂ)*I)) (g := fun _ => f ⟨a,c⟩) (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const]; simp [mul_sub]
  have he : boundary g a b c d = boundary f a b c d := by unfold boundary; rw [hiH,hiH,hiV,hiV]; abel
  have hH (y : ℝ) (hy : y ∈ [[c,d]]) : ‖H g a b y‖ ≤ ε*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx; apply hε; exact ⟨by simpa using uIoc_subset_uIcc hx,by simpa using hy⟩
  have hV (x : ℝ) (hx : x ∈ [[a,b]]) : ‖V g c d x‖ ≤ ε*|d-c| := by
    unfold V; rw [norm_mul,Complex.norm_I,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy; apply hε; exact ⟨by simpa using hx,by simpa using uIoc_subset_uIcc hy⟩
  rw [← he]; unfold boundary
  calc
    _ ≤ (‖H g a b c‖+‖H g a b d‖)+‖V g c d b‖+‖V g c d a‖ := by
      exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
    _ ≤ _ := by linarith only [hH c left_mem_uIcc,hH d right_mem_uIcc,hV b right_mem_uIcc,hV a left_mem_uIcc]

theorem boundary_zero {f : ℂ → ℂ} {a b c d : ℝ} (hf : DifferentiableOn ℂ f (box a b c d)) :
    boundary f a b c d = 0 := by
  exact integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,c⟩ ⟨b,d⟩ hf

end Stage10D.Removal
end
