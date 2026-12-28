import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Shared

/-! Consecutive special coordinates and the equivalent ordered division of a side. Collapsed sides have a single cut and no intervals. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Windows

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function
open Shared
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


structure Window (X : Set ℝ) where
  a : ℝ
  b : ℝ
  left : a ∈ X
  right : b ∈ X
  ab : a < b
  clear : ∀ t ∈ Ioo a b, t ∉ X

namespace Window
variable {X : Set ℝ}

@[ext] lemma ext (p q : Window X) (a : p.a = q.a) (b : p.b = q.b) : p = q := by
  cases p; cases q; congr

theorem finite (fin : X.Finite) : Finite (Window X) := by
  have := fin.to_subtype
  exact Finite.of_injective (fun p => ((⟨p.a,p.left⟩ : X),(⟨p.b,p.right⟩ : X))) (by
    intro p q e
    exact ext _ _ (congrArg Subtype.val (congrArg Prod.fst e))
      (congrArg Subtype.val (congrArg Prod.snd e)))

lemma order (p q : Window X) (n : p ≠ q) : p.b ≤ q.a ∨ q.b ≤ p.a := by
  by_contra! h
  have a : p.a = q.a :=
    le_antisymm (le_of_not_gt fun e => q.clear _ ⟨e,h.2⟩ p.left)
      (le_of_not_gt fun e => p.clear _ ⟨e,h.1⟩ q.left)
  have b : p.b = q.b :=
    le_antisymm (le_of_not_gt fun e => p.clear _ ⟨h.2,e⟩ q.right)
      (le_of_not_gt fun e => q.clear _ ⟨h.1,e⟩ p.right)
  exact n (ext _ _ a b)

lemma equal (p q : Window X) {x} (hp : x ∈ Ioo p.a p.b) (hq : x ∈ Icc q.a q.b) : p = q := by
  by_contra n
  exact (order p q n).elim (fun h => hp.2.not_ge (h.trans hq.1))
    (fun h => hp.1.not_ge (hq.2.trans h))

lemma find (fin : X.Finite) {l r : ℝ} (hl : l ∈ X) (hr : r ∈ X) (lt : l < r)
    {x} (hx : x ∈ Icc l r) :
    ∃ p : Window X, x ∈ Icc p.a p.b ∧ Icc p.a p.b ⊆ Icc l r := by
  rcases hx.2.lt_or_eq with e|e
  · obtain ⟨a,⟨ha,ax⟩,max⟩ := (fin.inter_of_left (Iic x)).isCompact.exists_isGreatest
      ⟨l,hl,hx.1⟩
    obtain ⟨b,⟨hb,bx⟩,min⟩ := (fin.inter_of_left (Ioi x)).isCompact.exists_isLeast
      ⟨r,hr,e⟩
    have gap : ∀ t ∈ Ioo a b, t ∉ X := by
      intro t ht h
      rcases le_or_gt t x with g|g
      · exact ht.1.not_ge (max ⟨h,g⟩)
      · exact ht.2.not_ge (min ⟨h,g⟩)
    exact ⟨⟨a,b,ha,hb,lt_of_le_of_lt ax bx,gap⟩,⟨ax,le_of_lt bx⟩,
      Icc_subset_Icc (max ⟨hl,hx.1⟩) (min ⟨hr,e⟩)⟩
  · subst x
    obtain ⟨a,⟨ha,ax⟩,max⟩ := (fin.inter_of_left (Iio r)).isCompact.exists_isGreatest
      ⟨l,hl,lt⟩
    exact ⟨⟨a,r,ha,hr,ax,fun t ht h => ht.1.not_ge (max ⟨h,ht.2⟩)⟩,
      ⟨le_of_lt ax,le_rfl⟩,Icc_subset_Icc (max ⟨hl,lt⟩) le_rfl⟩

lemma sorted (fin : X.Finite) {l r} (hl : IsLeast X l) (hr : IsGreatest X r) :
    ∃ (n : ℕ) (u : ℕ → ℝ), u 0 = l ∧ u n = r ∧
      (∀ j ≤ n, u j ∈ X) ∧ (∀ j < n, u j < u (j+1) ∧ ∀ x ∈ Ioo (u j) (u (j+1)), x ∉ X) := by
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr (show fin.toFinset.Nonempty from ⟨l,fin.mem_toFinset.mpr hl.1⟩)).ne'
  let a := fin.toFinset.orderEmbOfFin h
  have rng : range a = X := (Finset.range_orderEmbOfFin _ _).trans fin.coe_toFinset
  let u := fun j => if hj : j ≤ n then a ⟨j,Nat.lt_succ_of_le hj⟩ else r
  have eq {j} (hj : j ≤ n) : u j = a ⟨j,Nat.lt_succ_of_le hj⟩ := dite_eq_left hj
  have mem (j) (hj : j ≤ n) : u j ∈ X := rng ▸ ⟨_,(eq hj).symm⟩
  have all {x} (hx : x ∈ X) : ∃ j : Fin (n+1), a j = x := rng.symm.subset hx
  refine ⟨n,u,le_antisymm ?_ (hl.2 (mem _ (Nat.zero_le _))),
    le_antisymm (hr.2 (mem _ le_rfl)) ?_,mem,?_⟩
  · obtain ⟨j,e⟩ := all hl.1
    rw [eq (Nat.zero_le n),← e]; exact a.monotone (Fin.zero_le _)
  · obtain ⟨j,e⟩ := all hr.1
    rw [eq le_rfl,← e]; exact a.monotone (Fin.le_last _)
  intro j hj
  rw [eq hj.le,eq hj]
  refine ⟨a.strictMono (show (⟨j,_⟩ : Fin (n+1)) < ⟨j+1,_⟩ from Nat.lt_succ_self _),?_⟩
  rintro x ⟨h₁,h₂⟩ hx
  obtain ⟨k,rfl⟩ := all hx
  have h₃ : j < k.val := a.lt_iff_lt.mp h₁
  have h₄ : k.val < j+1 := a.lt_iff_lt.mp h₂
  omega
end Window

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Windows
