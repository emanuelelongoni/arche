import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Compress
import Arche.Lessons.Fibrations.Cutting

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Cuts

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Arche.Lessons.Fibrations.Boundary Arche.Lessons.Fibrations.Cutting

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-- The two maps on the slabs may be kept at their original sizes. Apply
the stretching lemma on each, with the opposite slab constant. Mathlib
uses composition order, so the upper slab acts on the left. -/
theorem slabs (f u l : Ω^ (Fin (n+1)) X x) (m : Fin (n+1)) (a : I)
    (lo : ∀ t, t m ≤ a → f t = l t ∧ u t = x)
    (hi : ∀ t, a ≤ t m → f t = u t ∧ l t = x) : cl f = cl u * cl l := by
  have P (t) (e : t m = a) : f t = x := (lo t e.le).1.trans (hi t e.ge).2
  have U (t) (e : t m = a) : u t = x := (lo t e.le).2
  have L (t) (e : t m = a) : l t = x := (hi t e.ge).2
  have bot (t : Fin (n+1) → I) : Function.update t m (a * t m) m ≤ a := by
    rw [Function.update_self]
    change (a:ℝ) * (t m:ℝ) ≤ a
    exact mul_le_of_le_one_right a.2.1 (t m).2.2
  have top (t : Fin (n+1) → I) :
      a ≤ Function.update t m (σ (σ a * σ (t m))) m := by
    rw [Function.update_self]
    change (a:ℝ) ≤ (σ (σ a * σ (t m)) : ℝ)
    rw [unitInterval.coe_symm_eq,Set.Icc.coe_mul,unitInterval.coe_symm_eq]
    nlinarith [(σ (t m)).2.2,a.2.2]
  have ul : lower u m a U = GenLoop.const := GenLoop.ext _ _ fun t => (lo _ (bot t)).2
  have lu : upper l m a L = GenLoop.const := GenLoop.ext _ _ fun t => (hi _ (top t)).2
  have fu : upper f m a P = upper u m a U := GenLoop.ext _ _ fun t => (hi _ (top t)).1
  have fl : lower f m a P = lower l m a L := GenLoop.ext _ _ fun t => (lo _ (bot t)).1
  rw [cut f m a P,cut u m a U,cut l m a L,ul,lu,fu,fl,← cl_one,mul_one,one_mul]

/-- At least two distinct centres can be separated into two nonempty
families by a coordinate cut that misses every centre. -/
theorem plane {ι : Type*} (p : ι → Fin (n+1) → I) (s : Finset ι) (h : 1 < s.card)
    (inj : Set.InjOn p (s : Set ι)) :
    ∃ (m : Fin (n+1)) (a : I), (∀ i ∈ s, p i m ≠ a) ∧
      (∃ i ∈ s, p i m < a) ∧ ∃ i ∈ s, a < p i m := by
  obtain ⟨i,j,hi,hj,ne⟩ := Finset.one_lt_card_iff.mp h
  obtain ⟨m,e⟩ := Function.ne_iff.mp (show p i ≠ p j from fun u => ne (inj hi hj u))
  have pick (i j) (hi : i ∈ s) (hj : j ∈ s) (l : p i m < p j m) :
      ∃ (a : I), (∀ k ∈ s, p k m ≠ a) ∧
        (∃ k ∈ s, p k m < a) ∧ ∃ k ∈ s, a < p k m := by
    have big := Set.Ioo_infinite (show (p i m:ℝ) < p j m from l)
    have small := (s.finite_toSet.image fun k => (p k m:ℝ))
    obtain ⟨t,⟨lt,gt⟩,v⟩ := Set.not_subset.mp (fun u => big (small.subset u))
    exact ⟨⟨t,(p i m).2.1.trans lt.le,gt.le.trans (p j m).2.2⟩,
      fun k hk ek => v ⟨k,hk,congrArg Subtype.val ek⟩,⟨i,hi,lt⟩,⟨j,hj,gt⟩⟩
  exact ⟨m,(lt_or_gt_of_ne e).elim (pick i j hi hj) (pick j i hj hi)⟩
