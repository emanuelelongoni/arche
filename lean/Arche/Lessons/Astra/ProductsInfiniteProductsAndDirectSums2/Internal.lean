import Mathlib
import Arche.Lessons.GroupProofs.ProductsDirect3.MapsOutOfSum
import Arche.Lessons.GroupProofs.ProductsDirect5.KernelByIndependence

namespace Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Internal
open Arche.Lessons.GroupProofs.ProductsDirect2.Shared
open Arche.Lessons.GroupProofs.ProductsDirect3.DirectSum
open Arche.Lessons.GroupProofs.ProductsDirect3.MapsOutOfSum
open Arche.Lessons.GroupProofs.ProductsDirect5.KernelByIndependence
open Subgroup
open scoped Classical
noncomputable section

variable {I G : Type*} [Group G] (H : I → Subgroup G)
abbrev S := directSum (fun i => ↥(H i))
abbrev φ (i : I) := (H i).subtype
def InternalSum : Prop := (∀ i, (H i).Normal) ∧ (⨆ i, H i) = ⊤ ∧ Independent H

/-- A reduced expression records every unspecified coordinate as 1. The
support of f is its finite set of indices. The list witnesses an order. -/
def Reduced (g : G) (f : S H) : Prop :=
  ∃ l : List I, Lists l f.val ∧ prodOver (φ H) l f.val = g

def Result : Prop :=
  ImagesCommute (φ H) ∧
  (∀ (f : ∀ i, H i) (l l' : List I), l.Nodup → l.Perm l' →
    prodOver (φ H) l f = prodOver (φ H) l' f) ∧
  (∀ g : G, ∃! f : S H, Reduced H g f) ∧
  ∃ e : S H ≃* G, (∀ f l, Lists l f.val → e f = prodOver (φ H) l f.val) ∧
    ∀ i (x : H i), e (sumIncl i x) = x.val

abbrev piece (l : List I) : Subgroup G := ⨆ j, H (l.get j)

lemma finiteIso (h : InternalSum H) (l : List I) (nd : l.Nodup) :
    ∃ e : (∀ j, H (l.get j)) ≃* ↥(piece H l),
      ∀ x, (e x).val = (List.ofFn fun j => (x j).val).prod := by
  let P := piece H l
  let D (j : Fin l.length) := (H (l.get j)).subgroupOf P
  have inc (j) : H (l.get j) ≤ P := le_iSup (fun j => H (l.get j)) j
  have norm (j) : (D j).Normal := by
    have := h.1 (l.get j)
    unfold D Subgroup.subgroupOf
    infer_instance
  have gen : (⨆ j, D j) = ⊤ := by
    apply map_subtype_inj (H := P) |>.mp
    rw [Subgroup.map_iSup,Subgroup.map_top,range_subtype]
    exact iSup_congr fun j => map_subgroupOf_eq_of_le (inc j)
  have ind : Independent D := by
    intro j
    apply bot_unique
    rintro x ⟨hx,hy⟩
    have t : (⨆ k, ⨆ _ : k ≠ j, D k) ≤
        (⨆ i, ⨆ _ : i ≠ l.get j, H i).comap P.subtype := by
      refine iSup₂_le fun k hk => ?_
      exact fun _ hx => (le_iSup₂_of_le (l.get k) (mt nd.get_inj_iff.mp hk) le_rfl :
        H (l.get k) ≤ ⨆ i, ⨆ _ : i ≠ l.get j, H i) hx
    have m : x.val ∈ H (l.get j) ⊓ (⨆ i, ⨆ _ : i ≠ l.get j, H i) := ⟨hx,t hy⟩
    rw [h.2.2,mem_bot] at m
    exact mem_bot.mpr (Subtype.ext m)
  obtain ⟨e,he⟩ := multiplication_isomorphism D norm ind (by rwa [← iSup_eq_closure])
  let t := MulEquiv.piCongrRight fun j => (subgroupOfEquivOfLe (inc j)).symm
  refine ⟨t.trans e,fun x => ?_⟩
  change P.subtype (e (t x)) = _
  rw [he,map_list_prod,List.map_ofFn]
  rfl

lemma evalPiece (h : InternalSum H) (l : List I) (nd : l.Nodup) :
    ∃ e : (∀ j, H (l.get j)) ≃* ↥(piece H l),
      ∀ f : ∀ i, H i, (e fun j => f (l.get j)).val = prodOver (φ H) l f := by
  obtain ⟨e,he⟩ := finiteIso H h l nd
  refine ⟨e,fun f => ?_⟩
  rw [he,prodOver]
  conv_rhs => rw [← List.ofFn_get l,List.map_ofFn]
  rfl
end

end Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Internal
