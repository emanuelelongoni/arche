import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Deform

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Point

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Straighten Prism Deform

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

abbrev pt (x : X) (k : ℕ) : Chain X k := unitC (ContinuousMap.const _ x)

lemma pt_bd (x : X) (k : ℕ) :
    bd ℤ X k (pt x (k+1)) = if Even k then pt x k else 0 := by
  have e (i : Fin (k+1)) : (ContinuousMap.const (Δ (k+1)) x).comp (face i) =
      ContinuousMap.const (Δ k) x := rfl
  unfold pt unitC
  rw [bd_single]
  simp only [e,← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i),neg_one_geom_sum]
  by_cases h : Even k <;> simp [h,Nat.even_add_one]

/-- Every cycle concentrated at the point bounds. This includes the
augmentation in degree minus one. -/
lemma point_bounds (x : X) (a : ℤ) (k : ℕ)
    (e : ∀ j, k = j+1 → bd ℤ X j (a • pt x (j+1)) = 0) :
    ∃ b : Chain X (k+1), bd ℤ X k b = a • pt x k := by
  by_cases l : Even k
  · exact ⟨a • pt x (k+1), by rw [map_smul,pt_bd,ite_eq_left l]⟩
  cases k with
  | zero => exact (l (by simp)).elim
  | succ j =>
    have p : Even j := by simpa [Nat.even_add_one] using l
    have q := e j rfl
    rw [map_smul,pt_bd,ite_eq_left p] at q
    have m : a = 0 := by
      simpa [pt,unitC] using congrArg (fun z : Chain X j => z (ContinuousMap.const _ x)) q
    exact ⟨0,by rw [m,zero_smul,map_zero]⟩

lemma constant_bounds {z : Chain X (k+1)} (a : ℤ) (hz : z = a • pt x (k+1))
    (e : bd ℤ X k z = 0) : ∃ b : Chain X (k+2), bd ℤ X (k+1) b = z := by
  subst z
  exact point_bounds x a _ (fun j h => by obtain rfl := Nat.succ.inj h; exact e)

lemma reduced_bottom (x : X) : Subsingleton (HRed ℤ X 0) := by
  have f (a : HRed ℤ X 0) : a = 0 := by
    obtain ⟨z,hz,rfl⟩ := rep a
    let r : ℤ := (show Chain X 0 from z) (ContinuousMap.const _ x)
    have e : (show Chain X 0 from z) = r • pt x 0 := by
      ext φ
      rw [show φ = ContinuousMap.const _ x from ContinuousMap.ext fun y => isEmptyElim y]
      simp [pt,unitC,r]
    obtain ⟨b,hb⟩ := point_bounds x r 0 (by intros;omega)
    exact (cls_zero _).mpr (mem_B.mpr ⟨b,trivial,0,Submodule.zero_mem _,
      (add_zero _).trans (hb.trans e.symm)⟩)
  exact ⟨fun a b => (f a).trans (f b).symm⟩

variable [PathConnectedSpace X]

lemma R_low (h : ConnectedBelow x n) (l : k ≤ n) (z : Chain X k) :
    ∃ a : ℤ, R h k z = a • pt x k := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,zero_smul]⟩
  | add v w hv hw =>
    obtain ⟨a,e⟩ := hv
    obtain ⟨b,t⟩ := hw
    exact ⟨a+b,by rw [add_smul,map_add,e,t]⟩
  | single φ a =>
    have e : (Finsupp.single φ a : Chain X k) = a • unitC φ := by simp [unitC]
    exact ⟨a,by rw [e,map_smul,R_unit,(rho_good h φ).low l]⟩

theorem reduced_below (h : ConnectedBelow x n) (l : k < n) :
    Subsingleton (HRed ℤ X (k+1)) := by
  have f (a : HRed ℤ X (k+1)) : a = 0 := by
    obtain ⟨z,hz,rfl⟩ := rep a
    change Chain X (k+1) at z
    have e : bd ℤ X k z = 0 := (Submodule.mem_bot ℤ).mp hz.2
    have c : bd ℤ X k (R h (k+1) z) = 0 := by rw [R_bd,e,map_zero]
    obtain ⟨r,m⟩ := R_low (k := k+1) h l z
    obtain ⟨b,t⟩ := constant_bounds r m c
    refine (cls_zero _).mpr (mem_B.mpr ⟨b - D h (k+1) z,trivial,0,
      Submodule.zero_mem _,?_⟩)
    change bd ℤ X (k+1) _ + 0 = _
    rw [map_sub,t,difference h e,add_zero,sub_sub_cancel]
  exact ⟨fun a b => (f a).trans (f b).symm⟩
