module

public import ConstrainedGinibre.Stage2.Definitions
public import ConstrainedGinibre.Stage2.Frozen.ExteriorMapCountingAnnulus
public import ConstrainedGinibre.Stage2.Proofs.Growth
public import ConstrainedGinibre.Stage2.Proofs.Analytic
public import Mathlib.Tactic

/-! Proofs for the Preimages results of Stage 2. -/

set_option autoImplicit false
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Asymptotics
namespace ConstrainedGinibre.Stage2.Proofs.Preimages

local notation "unitAt" => circleMap (0 : ℂ) 1
local notation "kernelAt" => fun (w : ℂ) (v : ℝ) => (w + unitAt v) / (w - unitAt v)
local notation "Hform" => fun (p : MixedWall) (w : ℂ) =>
  (1 / (2 * (Real.pi : ℂ))) * ∫ v in -Real.pi..Real.pi,
    kernelAt w v * (boundaryX p v : ℂ)
local notation "Fform" => fun (p : MixedWall) (w : ℂ) =>
  (p.radius : ℂ) * (w - w⁻¹) + Hform p w

theorem exterior_connected : IsConnected openExterior := by
  let m := fun v : ℝ × ℝ => circleMap 0 v.1 v.2
  have hc : Continuous m := by unfold m circleMap; fun_prop
  have h : m '' (Ioi 1 ×ˢ univ) = openExterior := by
    ext z
    constructor
    · rintro ⟨⟨r,t⟩,⟨hr,_⟩,rfl⟩
      change 1 < ‖circleMap 0 r t‖
      change 1 < r at hr
      simpa [norm_circleMap_zero, abs_of_pos (by linarith : 0<r)] using hr
    · intro hz
      exact ⟨(‖z‖,z.arg),⟨hz,mem_univ _⟩,circleMap_zero_norm_arg z⟩
  rw [← h]
  exact (isConnected_Ioi.prod isConnected_univ).image _ hc.continuousOn

private theorem count (ap : AnnularArgumentPrinciple) (p : MixedWall) (z : ℂ)
    (hz : z ∉ frontier (filledRegion p)) (inner : ℤ)
    (hinner : (z ∈ interior (filledRegion p) ∧ inner = 1) ∨ (z ∉ filledRegion p ∧ inner = 0)) :
    ∃ Z : Finset ℂ, (∀ w, w ∈ Z ↔ w ∈ openExterior ∧ Fform p w = z) ∧
      (∀ w ∈ Z, 0 < analyticOrderNatAt (fun v => Fform p v-z) w) ∧
      (∀ w ∈ Z, (analyticOrderNatAt (fun v => Fform p v-z) w : ℕ∞) = analyticOrderAt (fun v => Fform p v-z) w) ∧
      (∑ w ∈ Z, (analyticOrderNatAt (fun v => Fform p v-z) w:ℤ)) = 1-inner := by
  obtain ⟨r,R,hr,hR,hloc,hA,ho,hi,he⟩ := exteriorMap_counting_annulus p hz
  have ht : HasTurn (fun v => Fform p (circleMap 0 r v)-z) inner := by
    rcases hinner with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact hi h
    · exact he h
  obtain ⟨Z,hZ,hcount⟩ := ap.count _ r R (zero_lt_one.trans hr) hR hA inner 1 ht ho
  let g := fun v : ℂ => Fform p v-z
  have hmap := (analytic_schwarz_map p).2.1
  have hg : AnalyticOnNhd ℂ g openExterior := hmap.sub analyticOnNhd_const
  have hiff (w : ℂ) : w ∈ Z ↔ w ∈ openExterior ∧ Fform p w = z := by
    rw [hZ]
    constructor
    · rintro ⟨h,_,h₀⟩
      exact ⟨hr.trans h,sub_eq_zero.mp h₀⟩
    · rintro ⟨h,h₀⟩
      obtain ⟨ha,hb⟩ := hloc ⟨w,h⟩ h₀
      exact ⟨ha,hb,sub_eq_zero.mpr h₀⟩
  obtain ⟨a,ha⟩ := Growth.large p z
  have horder : analyticOrderAt g (a:ℂ) ≠ ⊤ := by
    have h := (hg a a.property).analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr ha)
    rw [h]
    exact ENat.zero_ne_top
  have hfin (w : ℂ) (hw : w ∈ Z) := hg.analyticOrderAt_ne_top_of_isPreconnected exterior_connected.isPreconnected
    a.property ((hiff w).mp hw).1 horder
  refine ⟨Z,hiff,?_,fun w hw => Nat.cast_analyticOrderNatAt (hfin w hw),hcount⟩
  intro w hw
  apply Nat.pos_of_ne_zero
  intro h
  have h₀ := Nat.cast_analyticOrderNatAt (hfin w hw)
  change analyticOrderNatAt g w = 0 at h
  rw [h,Nat.cast_zero] at h₀
  exact ((hg w ((hiff w).mp hw).1).analyticOrderAt_eq_zero.mp h₀.symm) (sub_eq_zero.mpr ((hiff w).mp hw).2)

private theorem no_interior (ap : AnnularArgumentPrinciple) (p : MixedWall) {z : ℂ}
    (hz : z ∈ interior (filledRegion p)) (w : openExterior) : exteriorMap p w ≠ z := by
  obtain ⟨Z,hZ,hpos,_,hcount⟩ := count ap p z (fun h => h.2 hz) 1 (Or.inl ⟨hz,rfl⟩)
  intro he
  have hw := (hZ w).mpr ⟨w.property,he⟩
  have hle := Finset.single_le_sum (f := fun x : ℂ => (analyticOrderNatAt (fun v => Fform p v-z) x:ℤ))
    (fun x _ => Int.natCast_nonneg _) hw
  have hp := hpos w hw
  omega

theorem exteriorMap_preimages (ap : AnnularArgumentPrinciple) (p : MixedWall) (z : ℂ) :
    (z ∉ filledRegion p → ∃! w : openExterior, exteriorMap p w = z) ∧
    (∀ w : openExterior, exteriorMap p w = z →
      analyticOrderAt (fun v : ℂ => Fform p v - z) (w : ℂ) = 1) ∧
    (z ∈ filledRegion p → ∀ w : openExterior, exteriorMap p w ≠ z) := by
  classical
  have hS := (boundary_geometry p).2.2.1
  have avoid (w : openExterior) : exteriorMap p w ∉ filledRegion p := by
    intro h
    have hcl : exteriorMap p w ∈ closure (interior (filledRegion p)) := (boundary_geometry p).2.2.2.1 ▸ h
    have hopen := (analytic_schwarz_map p).2.1.is_constant_or_isOpen exterior_connected.isPreconnected
    have hnc : ¬∃ c, ∀ v ∈ openExterior, Fform p v = c := by
      rintro ⟨c,hc⟩
      obtain ⟨u,hu⟩ := Growth.large p c
      exact hu (hc u u.property)
    have ho := hopen.resolve_left hnc openExterior Subset.rfl Analytic.exterior_open
    obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ := mem_closure_iff.mp hcl _ ho ⟨w,w.property,rfl⟩
    exact no_interior ap p hy ⟨x,hx⟩ hxy
  have outside (hz : z ∉ filledRegion p) :
      (∃! w : openExterior, exteriorMap p w = z) ∧ ∀ w : openExterior, exteriorMap p w = z →
        analyticOrderAt (fun v : ℂ => Fform p v-z) (w:ℂ) = 1 := by
    obtain ⟨Z,hZ,hpos,hfin,hcount⟩ := count ap p z (fun h => hz (hS.isClosed.frontier_subset h)) 0 (Or.inr ⟨hz,rfl⟩)
    let n := fun x : ℂ => analyticOrderNatAt (fun v => Fform p v-z) x
    change (∑ x ∈ Z, (n x : ℤ)) = 1 - 0 at hcount
    rw [sub_zero] at hcount
    have hsum : ∑ x ∈ Z, n x = 1 := by exact_mod_cast hcount
    have hcard : Z.card ≤ 1 := calc
      _ = ∑ _ ∈ Z, (1:ℕ) := by simp
      _ ≤ ∑ x ∈ Z, n x := Finset.sum_le_sum (fun x hx => hpos x hx)
      _ = 1 := hsum
    have hne : Z.Nonempty := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨a,ha⟩ := hne
    obtain ⟨hExt,ha'⟩ := (hZ a).mp ha
    refine ⟨⟨⟨a,hExt⟩,ha',fun w hw => Subtype.ext ((Finset.card_le_one.mp hcard) _ ((hZ w).mpr ⟨w.property,hw⟩) _ ha)⟩,?_⟩
    intro w hw
    have hm := (hZ w).mpr ⟨w.property,hw⟩
    have hle : n w ≤ ∑ x ∈ Z, n x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
    have hone : n w = 1 := le_antisymm (hsum ▸ hle) (hpos w hm)
    rw [← hfin _ hm]
    change (n w : ℕ∞) = 1
    exact_mod_cast hone
  exact ⟨fun h => (outside h).1, fun w hw => (outside (hw ▸ avoid w)).2 w hw,
    fun h w hw => avoid w (hw ▸ h)⟩

end ConstrainedGinibre.Stage2.Proofs.Preimages
end
