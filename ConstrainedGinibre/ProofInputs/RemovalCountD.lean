module
public import ConstrainedGinibre.ProofInputs.RemovalGridD
@[expose] public noncomputable section
open Set Complex Metric
open scoped Interval BigOperators NNReal
namespace Stage10D.Removal

def cells (N : ℕ) := Finset.range N ×ˢ Finset.range N
def cell (a b c d : ℝ) (N : ℕ) (p : ℕ × ℕ) :=
  box (node a b N p.1) (node a b N (p.1+1)) (node c d N p.2) (node c d N (p.2+1))
def occupied (a b c d : ℝ) (N : ℕ) (γ : ℝ → ℂ) : Finset (ℕ × ℕ) := by
  classical exact (cells N).filter fun p => ∃ t ∈ Icc (0:ℝ) 1, γ t ∈ cell a b c d N p

theorem cell_subset {a b c d : ℝ} {N : ℕ} (hN : 0<N) {p : ℕ × ℕ} (hp : p ∈ cells N) :
    cell a b c d N p ⊆ box a b c d := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
  have hx := Finset.mem_range.mp hx
  have hy := Finset.mem_range.mp hy
  exact box_subset (node_within _ _ hN hx.le) (node_within _ _ hN hx)
    (node_within _ _ hN hy.le) (node_within _ _ hN hy)

def centerIndex (a b v : ℝ) (N : ℕ) := (v-a)*(N:ℝ)/(b-a)

theorem index_window {a b u v L : ℝ} (hab : a ≠ b) {N i : ℕ} (hN : 0<N)
    (hu : u ∈ [[node a b N i,node a b N (i+1)]]) (hv : |u-v| ≤ L/N) :
    |(i:ℝ)-centerIndex a b v N| ≤ (|b-a|+L)/|b-a| := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have h := abs_sub_left_of_mem_uIcc hu
  rw [node_step,abs_div,abs_of_pos hn,abs_sub_comm u] at h
  have hs := (abs_sub_le (node a b N i) u v).trans (add_le_add h hv)
  rw [← add_div] at hs
  have he : ((i:ℝ)-centerIndex a b v N)*(b-a) = (node a b N i-v)*N := by
    unfold centerIndex node; field_simp [sub_ne_zero.mpr hab.symm]; ring
  apply (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hab.symm))).mpr
  rw [← abs_mul,he,abs_mul,abs_of_pos hn]; exact (le_div_iff₀ hn).mp hs

theorem in_window {i : ℕ} {v : ℝ} {M : ℕ} (h : |(i:ℝ)-v|+1 ≤ M) :
    (i:ℤ) ∈ Finset.Icc (⌊v⌋-(M:ℤ)) (⌊v⌋+(M:ℤ)) := by
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  have h3 := le_abs_self ((i:ℝ)-v)
  have h4 := neg_le_abs ((i:ℝ)-v)
  rw [Finset.mem_Icc]
  constructor
  · exact_mod_cast (show (⌊v⌋:ℝ)-(M:ℝ) ≤ i by linarith)
  · exact_mod_cast (show (i:ℝ) ≤ (⌊v⌋:ℝ)+(M:ℝ) by linarith)

theorem window_card {T : Finset (ℕ × ℕ)} {v w : ℝ} {M : ℕ}
    (h : ∀ p ∈ T, |(p.1:ℝ)-v|+1 ≤ M ∧ |(p.2:ℝ)-w|+1 ≤ M) :
    T.card ≤ (2*M+1)^2 := by
  let A := Finset.Icc (⌊v⌋-(M:ℤ)) (⌊v⌋+(M:ℤ))
  let B := Finset.Icc (⌊w⌋-(M:ℤ)) (⌊w⌋+(M:ℤ))
  have he : T.card ≤ (A ×ˢ B).card := Finset.card_le_card_of_injOn
    (fun p : ℕ × ℕ => ((p.1:ℤ),(p.2:ℤ))) (fun p hp =>
      Finset.mem_product.mpr ⟨in_window (h p hp).1,in_window (h p hp).2⟩)
    (fun p _ q _ he => Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst he)) (Int.ofNat_inj.mp (congrArg Prod.snd he)))
  have hcard (x : ℤ) : (Finset.Icc (x-(M:ℤ)) (x+(M:ℤ))).card = 2*M+1 := by
    rw [Int.card_Icc]; omega
  simpa [A,B,hcard,pow_two] using he

theorem occupied_card (a b c d : ℝ) (hab : a ≠ b) (hcd : c ≠ d) (γ : ℝ → ℂ)
    {L : ℝ≥0} (hL : LipschitzOnWith L γ (Icc 0 1)) :
    ∃ B : ℕ, ∀ N : ℕ, 0<N → (occupied a b c d N γ).card ≤ (N+1)*B := by
  classical
  obtain ⟨M,hM⟩ := exists_nat_gt (max ((|b-a|+L)/|b-a|) ((|d-c|+L)/|d-c|)+1)
  refine ⟨(2*M+1)^2,?_⟩; intro N hN
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  let τ := fun k : ℕ => (k:ℝ)/N
  let T := fun k : ℕ => (cells N).filter (fun p => ∃ t ∈ Icc (0:ℝ) 1,
    |t-τ k| ≤ 1/N ∧ γ t ∈ cell a b c d N p)
  have sub : occupied a b c d N γ ⊆ (Finset.range (N+1)).biUnion T := by
    intro p hp
    obtain ⟨hcell,t,ht,hpt⟩ := Finset.mem_filter.mp hp
    let k := ⌊t*(N:ℝ)⌋₊
    have hk : k ≤ N := Nat.floor_le_of_le (by nlinarith [ht.2])
    have hlow := Nat.floor_le (mul_nonneg ht.1 hn.le)
    have hupp := Nat.lt_floor_add_one (t*(N:ℝ))
    have hd : |t-τ k| ≤ 1/N := by
      have e : (t-τ k)*N = t*N-k := by unfold τ; field_simp
      rw [le_div_iff₀ hn,← abs_of_pos hn,← abs_mul,e,abs_le]
      change -1 ≤ t*N-(⌊t*(N:ℝ)⌋₊:ℝ) ∧ t*N-(⌊t*(N:ℝ)⌋₊:ℝ) ≤ 1
      constructor <;> linarith
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hcell,t,ht,hd,hpt⟩⟩
  have card (k : ℕ) (hk : k ∈ Finset.range (N+1)) : (T k).card ≤ (2*M+1)^2 := by
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    have hτ : τ k ∈ Icc (0:ℝ) 1 := ⟨by dsimp [τ]; positivity,(div_le_one hn).mpr (by exact_mod_cast hkN)⟩
    apply window_card (v := centerIndex a b (γ (τ k)).re N) (w := centerIndex c d (γ (τ k)).im N)
    intro p hp
    obtain ⟨_,t,ht,hd,hpt⟩ := Finset.mem_filter.mp hp
    have hnrm : ‖γ t-γ (τ k)‖ ≤ (L:ℝ)/N := by
      have HH := hL.dist_le_mul t ht (τ k) hτ
      rw [dist_eq_norm,Real.dist_eq] at HH
      exact HH.trans ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (by ring))
    have hr := index_window hab hN hpt.1 ((Complex.abs_re_le_norm _).trans hnrm)
    have hi := index_window hcd hN hpt.2 ((Complex.abs_im_le_norm _).trans hnrm)
    exact ⟨by linarith only [hr,hM,le_max_left ((|b-a|+L)/|b-a|) ((|d-c|+L)/|d-c|)],
      by linarith only [hi,hM,le_max_right ((|b-a|+L)/|b-a|) ((|d-c|+L)/|d-c|)]⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (N+1),(2*M+1)^2 := Finset.sum_le_sum card
    _ = _ := by simp

end Stage10D.Removal
end
