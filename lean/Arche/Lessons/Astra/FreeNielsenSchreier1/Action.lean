import Arche.Lessons.Astra.FreeNielsenSchreier1.Shared
import Arche.Lessons.GroupProofs.FreeWords2.Tree


namespace Arche.Lessons.Astra.FreeNielsenSchreier1.Action

open FreeGroup hiding map_one map_mul map_inv
open Arche.Lessons.GroupProofs.FreeUniversal2.CoreGraphs
open Arche.Lessons.GroupProofs.FreeWords1.Shared
open Arche.Lessons.GroupProofs.FreeGraphs1.SchreierBasis

variable {X : Type*} {H : Subgroup (FreeGroup X)} {r : Cosets H → FreeGroup X}
open Arche.Lessons.GroupProofs.FreeWords1.ReducedProduct
open Arche.Lessons.GroupProofs.FreeWords2 WalkInTree
open scoped Classical

noncomputable def word (g : FreeGroup X) : ReducedWord X := ⟨g.toWord, isReduced_toWord⟩
noncomputable def tree (X : Type*) := (graph X).comap word

theorem word_mk (w : ReducedWord X) : word (mk w.1) = w :=
  Subtype.ext (toWord_mk.trans w.2.reduce_eq)

theorem isTree : (tree X).IsTree := by
  let f : SimpleGraph.Hom (graph X) (tree X) :=
    ⟨fun w => mk w.1, by
      intro a b h
      change (graph X).Adj (word (mk a.1)) (word (mk b.1))
      rwa [word_mk, word_mk]⟩
  refine ⟨Tree.connected.map f (fun g => ⟨word g, mk_toWord⟩), fun u p hp => ?_⟩
  apply Tree.no_cycle p.length hp.three_le_length (fun i => word (p.getVert i))
    (by simp) _ (fun i hi => p.adj_getVert_succ hi)
  intro i hi j hj e
  apply hp.getVert_injOn' (by simp; omega) (by simp; omega)
  simpa only [word,mk_toWord] using congrArg (fun w : ReducedWord X => mk w.1) e

theorem read_mul {u v : ReducedWord X} {y : X × Bool} (h : Reads u y v) :
    mk u.1 * mk [y] = mk v.1 := by
  rcases h with h | h
  · rw [mul_mk,h]
  · rw [h, ← mul_mk, mk_bar, inv_mul_cancel_right]

theorem adj {u v : FreeGroup X} : (tree X).Adj u v ↔ ∃ y : X × Bool, u * mk [y] = v := by
  change (graph X).Adj (word u) (word v) ↔ _
  rw [adj_iff]
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y, by simpa only [word,mk_toWord] using read_mul h⟩
  · rintro ⟨y,rfl⟩
    have h := reads_move (word u) y
    have e : u * mk [y] = mk (WalkInTree.move (word u) y).1 := by
      simpa only [word,mk_toWord] using read_mul h
    rw [e, word_mk]
    exact ⟨y,h⟩

theorem distinct (g : FreeGroup X) : Function.Injective (fun y : X × Bool => g * mk [y]) := by
  intro a b h
  simpa using eq_of_mk (u := [a]) (v := [b]) .singleton .singleton (mul_left_cancel h)

theorem left (g : FreeGroup X) {u v : FreeGroup X} (e : (tree X).Adj u v) :
    (tree X).Adj (g * u) (g * v) := by
  obtain ⟨y,rfl⟩ := adj.mp e
  exact adj.mpr ⟨y,mul_assoc _ _ _⟩

theorem act (g : H) {u v : FreeGroup X} (e : (tree X).Adj u v) :
    (tree X).Adj (g • u) (g • v) := left g.val e

theorem orbit (H : Subgroup (FreeGroup X)) (d v : FreeGroup X) :
    v ∈ MulAction.orbit H d ↔ coset H d = coset H v := by
  rw [coset_eq]
  constructor
  · rintro ⟨g,rfl⟩
    change (g.val * d) * d⁻¹ ∈ H
    simp
  · intro h
    exact ⟨⟨_,h⟩, inv_mul_cancel_right v d⟩

theorem noSwap (g : FreeGroup X) {u v : FreeGroup X} (e : (tree X).Adj u v)
    (a : g * u = v) (b : g * v = u) : False := by
  obtain ⟨y,rfl⟩ := adj.mp e
  rw [← mul_assoc, a] at b
  have c : y = bar y := distinct u (show u * mk [y] = u * mk [bar y] by rw [mk_bar, eq_mul_inv_iff_mul_eq]; exact b)
  cases y with | mk x s => cases s <;> simp [bar] at c


def edge (p : FreeGroup X × X) := s(p.1,p.1 * of p.2)

theorem edges {u v : FreeGroup X} : (tree X).Adj u v ↔ s(u,v) ∈ Set.range edge := by
  constructor
  · intro h
    obtain ⟨⟨x,_|_⟩, rfl⟩ := adj.mp h
    · refine ⟨(u * (of x)⁻¹,x), ?_⟩
      change s(u * (of x)⁻¹,u * (of x)⁻¹ * of x) = s(u,u * (of x)⁻¹)
      rw [inv_mul_cancel_right,Sym2.eq_swap]
    · exact ⟨(u,x),rfl⟩
  · rintro ⟨⟨g,x⟩,h⟩
    have e : (tree X).Adj g (g * of x) := adj.mpr ⟨(x,true),rfl⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact e.symm

theorem edge_inj : Function.Injective (edge (X := X)) := by
  rintro ⟨g,x⟩ ⟨k,y⟩ h
  change s(g,g * of x) = s(k,k * of y) at h
  rcases Sym2.eq_iff.mp h with ⟨rfl,e⟩ | ⟨rfl,e⟩
  · exact Prod.ext rfl (FreeGroup.of_injective (mul_left_cancel e))
  · have c : (y,true) = (x,false) := distinct k
      (show k * of y = k * (of x)⁻¹ from eq_mul_inv_iff_mul_eq.mpr e)
    simp at c

theorem fixed (g : H) (u : FreeGroup X) (h : g • u = u) : g = 1 :=
  Subtype.ext (mul_right_cancel (h.trans (one_mul u).symm : g.val * u = 1 * u))

theorem certificate (H : Subgroup (FreeGroup X)) :
    (tree X).IsTree ∧
    (∀ u v, (tree X).Adj u v ↔ ∃ y : X × Bool, u * mk [y] = v) ∧
    (∀ u : FreeGroup X, Function.Injective (fun y : X × Bool => u * mk [y])) ∧
    (∀ u v, (tree X).Adj u v ↔ s(u,v) ∈ Set.range edge) ∧
    Function.Injective (edge (X := X)) ∧
    (∀ g u v : FreeGroup X, (tree X).Adj u v → (tree X).Adj (g * u) (g * v)) ∧
    (∀ g u : FreeGroup X, g * u = u → g = 1) ∧
    (∀ g u v : FreeGroup X, (tree X).Adj u v → g * u = v → g * v = u → False) ∧
    (∀ (g : H) u v, (tree X).Adj u v → (tree X).Adj (g • u) (g • v)) ∧
    (∀ (g : H) (u : FreeGroup X), g • u = u → g = 1) ∧
    (∀ (g : H) u v, (tree X).Adj u v → g • u = v → g • v = u → False) ∧
    ∀ d v, v ∈ MulAction.orbit H d ↔ coset H d = coset H v :=
  ⟨isTree,fun _ _ => adj,distinct,fun _ _ => edges,edge_inj,fun g _ _ => left g,
   fun _ u h => mul_right_cancel (h.trans (one_mul u).symm),fun g _ _ => noSwap g,
   fun g _ _ => act g,fixed,fun g _ _ => noSwap g.val,orbit H⟩

end Arche.Lessons.Astra.FreeNielsenSchreier1.Action
