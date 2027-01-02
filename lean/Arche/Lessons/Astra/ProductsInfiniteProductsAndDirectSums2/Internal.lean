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

lemma finiteCommute (h : InternalSum H) : ImagesCommute (φ H) := by
  intro i j ne x y
  have nd : [i,j].Nodup := by simp [ne]
  obtain ⟨e,he⟩ := evalPiece H h _ nd
  let a := incl (G := fun i => ↥(H i)) i x
  let b := incl (G := fun i => ↥(H i)) j y
  have ax : (e fun k => a ([i,j].get k)).val = x.val := by
    rw [he]
    simp [prodOver,a,φ,Pi.mulSingle_eq_of_ne ne.symm]
  have by' : (e fun k => b ([i,j].get k)).val = y.val := by
    rw [he]
    simp [prodOver,b,φ,Pi.mulSingle_eq_of_ne ne]
  have hc : a * b = b * a := congrArg Subtype.val
    (incl_commute (G := fun i => ↥(H i)) ne x y)
  have hi := congrArg (fun f : ∀ k, H k => e fun t => f ([i,j].get t)) hc
  change e ((fun k => a ([i,j].get k)) * (fun k => b ([i,j].get k))) =
    e ((fun k => b ([i,j].get k)) * (fun k => a ([i,j].get k))) at hi
  rw [map_mul,map_mul] at hi
  change x.val * y.val = y.val * x.val
  rw [← ax,← by']
  exact congrArg Subtype.val hi

variable {H}
abbrev μ (c : ImagesCommute (φ H)) := sumMap (φ H) c

lemma raised (c : ImagesCommute (φ H)) (f : S H) (l : List I)
    (nd : l.Nodup) (hs : ∀ i ∈ supp f.val, i ∈ l) :
    μ c f = prodOver (φ H) l f.val :=
  (prodOver_superset c (exists_lists f).choose_spec nd hs).symm

lemma finiteInjective (h : InternalSum H) (c : ImagesCommute (φ H)) :
    Function.Injective (μ c) := by
  intro f g eq
  obtain ⟨l,hl⟩ := exists_lists f
  obtain ⟨k,hk⟩ := exists_lists g
  let t := l ∪ k
  have nd : t.Nodup := hk.1.union _
  have cover1 : ∀ i ∈ supp f.val, i ∈ t := fun i m => List.mem_union_iff.mpr (.inl ((hl.2 i).mpr m))
  have cover2 : ∀ i ∈ supp g.val, i ∈ t := fun i m => List.mem_union_iff.mpr (.inr ((hk.2 i).mpr m))
  obtain ⟨e,he⟩ := evalPiece H h t nd
  rw [raised c f t nd cover1,raised c g t nd cover2,← he,← he] at eq
  have same := e.injective (Subtype.ext eq)
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ t
  · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact congrFun same j
  · have a : f.val i = 1 := by_contra fun hn => hi (cover1 i hn)
    have b : g.val i = 1 := by_contra fun hn => hi (cover2 i hn)
    exact a.trans b.symm

lemma inclEval (c : ImagesCommute (φ H)) (i : I) (x : H i) :
    μ c (sumIncl i x) = x.val :=
  DFunLike.congr_fun (sumMap_incl (φ H) c i) x

lemma matchReduced (c : ImagesCommute (φ H)) (x : G) (f : S H) :
    Reduced H x f ↔ μ c f = x := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact sumMap_eq _ c f l hl
  · intro e
    obtain ⟨l,hl⟩ := exists_lists f
    exact ⟨l,hl,(sumMap_eq _ c f l hl).symm.trans e⟩


lemma inPiece {x : G} (hx : x ∈ ⨆ i, H i) :
    ∃ F : Finset I, x ∈ ⨆ i ∈ F, H i := by
  refine Subgroup.iSup_induction H (C := fun g => ∃ F : Finset I, g ∈ ⨆ i ∈ F, H i)
    hx ?_ ⟨∅,one_mem _⟩ ?_
  · intro i g h
    exact ⟨{i},(le_iSup₂_of_le i (Finset.mem_singleton_self i) le_rfl :
      H i ≤ ⨆ j ∈ ({i} : Finset I), H j) h⟩
  · rintro u v ⟨F,hF⟩ ⟨D,hD⟩
    have inc (R : Finset I) (hr : R ⊆ F ∪ D) :
        (⨆ i ∈ R, H i) ≤ ⨆ i ∈ F ∪ D, H i :=
      iSup₂_le fun i hi => le_iSup₂_of_le i (hr hi) le_rfl
    exact ⟨F ∪ D,Subgroup.mul_mem _ (inc F Finset.subset_union_left hF)
      (inc D Finset.subset_union_right hD)⟩

lemma finiteSurjective (h : InternalSum H) (c : ImagesCommute (φ H)) :
    Function.Surjective (μ c) := by
  intro x
  obtain ⟨F,hF⟩ := inPiece (H := H) (x := x) (by rw [h.2.1]; exact mem_top _)
  let l := F.toList
  have mem : x ∈ piece H l := by
    refine (show (⨆ i ∈ F, H i) ≤ piece H l from ?_) hF
    refine iSup₂_le fun i hi => ?_
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (show i ∈ l from Finset.mem_toList.mpr hi)
    exact le_iSup (fun j => H (l.get j)) j
  obtain ⟨e,he⟩ := finiteIso H h l F.nodup_toList
  obtain ⟨t,ht⟩ := e.surjective ⟨x,mem⟩
  refine ⟨(List.ofFn fun j => sumIncl (G := fun i => ↥(H i)) (l.get j) (t j)).prod,?_⟩
  rw [map_list_prod,List.map_ofFn]
  have eq : (μ c) ∘ (fun j => sumIncl (G := fun i => ↥(H i)) (l.get j) (t j)) =
      (fun j => (t j).val) := funext fun j => inclEval c _ _
  rw [eq,← he,ht]

lemma result (c : ImagesCommute (φ H)) (onto : Function.Surjective (μ c))
    (inj : Function.Injective (μ c)) : Result H := by
  refine ⟨c,fun f _ _ nd p => prodOver_perm c f nd p,fun g => ?_,
    MulEquiv.ofBijective _ ⟨inj,onto⟩,fun f l hl => sumMap_eq _ c f l hl,inclEval c⟩
  obtain ⟨f,hf⟩ := onto g
  exact ⟨f,(matchReduced c _ _).mpr hf,fun g' hg' => inj (((matchReduced c _ _).mp hg').trans hf.symm)⟩

lemma collect (c : ImagesCommute (φ H)) {x : G} (hx : x ∈ ⨆ i, H i) :
    ∃ f, μ c f = x := by
  refine Subgroup.iSup_induction H (C := fun y => ∃ f, μ c f = y) hx ?_ ⟨1,map_one _⟩ ?_
  · exact fun i g hg => ⟨sumIncl i ⟨g,hg⟩,inclEval c i _⟩
  · rintro a b ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f*g,map_mul _ _ _⟩

lemma collectedInjective (h : InternalSum H) (c : ImagesCommute (φ H)) :
    Function.Injective (μ c) := by
  intro f g he
  let d := f*g⁻¹
  have hd : μ c d = 1 := by unfold d; rw [map_mul,map_inv,he,mul_inv_cancel]
  obtain ⟨l,hl⟩ := exists_lists d
  rw [show μ c d = _ from sumMap_eq _ c d l hl] at hd
  have empty : l = [] := by
    by_contra ne
    apply prod_ne_one h.2.2 (fun i => (d.val i).property) l hl.1 ne _ hd
    intro i hi e
    exact ((hl.2 i).mp hi) (Subtype.ext e)
  apply mul_inv_eq_one.mp
  change d = 1
  apply Subtype.ext
  funext i
  by_contra hi
  exact List.not_mem_nil (((hl.2 i).mpr hi) |> fun h => empty ▸ h)

theorem collectByIndex (h : InternalSum H) : Result H := by
  have c : ImagesCommute (φ H) := fun _ _ ne x y =>
    (commute_of_independent h.1 h.2.2 ne x.property y.property).eq
  exact result c (fun x => collect c (by rw [h.2.1]; exact mem_top x)) (collectedInjective h c)


lemma converse (c : ImagesCommute (φ H)) (uniq : ∀ g : G, ∃! f : S H, Reduced H g f) :
    InternalSum H := by
  have gen : (⨆ i, H i) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨f,⟨l,_,rfl⟩,_⟩ := uniq g
    apply Subgroup.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (le_iSup H i) (f.val i).property
  refine ⟨fun j => ?_,gen,fun j => ?_⟩
  · apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← gen]
    apply iSup_le
    intro i
    by_cases h : i = j
    · subst i
      exact le_normalizer
    · intro x hx
      apply centralizer_le_normalizer
      exact mem_centralizer_iff.mpr fun y hy => (c i j h ⟨x,hx⟩ ⟨y,hy⟩).symm
  · apply bot_unique
    rintro x ⟨hx,hy⟩
    have alt : ∃ f : S H, μ c f = x ∧ f.val j = 1 := by
      have hh : x ∈ ⨆ i : {i // i ≠ j}, H i.val := by rw [iSup_subtype]; exact hy
      refine Subgroup.iSup_induction (fun i : {i // i ≠ j} => H i.val)
        (C := fun g => ∃ f : S H, μ c f = g ∧ f.val j = 1) hh ?_ ⟨1,map_one _,rfl⟩ ?_
      · intro i y hy
        exact ⟨sumIncl i.val ⟨y,hy⟩,inclEval c _ _,Pi.mulSingle_eq_of_ne i.property.symm _⟩
      · rintro u v ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
        refine ⟨f*g,map_mul _ _ _,?_⟩
        change f.val j * g.val j = 1
        rw [hf,hg,one_mul]
    obtain ⟨f,he,hf⟩ := alt
    let y : H j := ⟨x,hx⟩
    have eq : f = sumIncl j y := (uniq x).unique ((matchReduced c _ _).mpr he)
      ((matchReduced c _ _).mpr (inclEval c j y))
    rw [eq] at hf
    change (Pi.mulSingle j y : ∀ i, H i) j = 1 at hf
    rw [Pi.mulSingle_eq_same] at hf
    exact mem_bot.mpr (congrArg Subtype.val hf)

theorem reduceToFinite (H : I → Subgroup G) :
    (InternalSum H → Result H) ∧
    (ImagesCommute (φ H) → (∀ g : G, ∃! f : S H, Reduced H g f) → InternalSum H) := by
  refine ⟨fun h => ?_,converse⟩
  have c := finiteCommute H h
  exact result c (finiteSurjective h c) (finiteInjective h c)

end

end Arche.Lessons.Astra.ProductsInfiniteProductsAndDirectSums2.Internal
