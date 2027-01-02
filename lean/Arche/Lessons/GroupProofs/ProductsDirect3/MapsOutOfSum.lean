import Arche.Lessons.GroupProofs.ProductsDirect3.DirectSum

set_option autoImplicit false

/-!
# Homomorphisms out of a direct sum: families of homomorphisms with commuting images
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.MapsOutOfSum

open Arche.Lessons.GroupProofs.ProductsDirect2.Shared
open Arche.Lessons.GroupProofs.ProductsDirect3.DirectSum

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {K : Type*} [Group K]

/-- The images of the `φ_i` for distinct places commute elementwise. -/
def ImagesCommute (φ : ∀ i, G i →* K) : Prop :=
  ∀ i j, i ≠ j → ∀ (x : G i) (y : G j), φ i x * φ j y = φ j y * φ i x

/-- `l` lists the support of `f`, each place once. -/
def Lists (l : List I) (f : ∀ i, G i) : Prop := l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ supp f

/-- The product `φ_{i₁}(f(i₁)) ⋯ φ_{iₘ}(f(iₘ))` over a list of places. -/
def prodOver (φ : ∀ i, G i →* K) (l : List I) (f : ∀ i, G i) : K :=
  (l.map fun i => φ i (f i)).prod

/-- The remark on order: a rearrangement is a sequence of swaps of neighbours, and each swap leaves
the product unchanged. -/
theorem prod_perm {l l' : List K} (perm : l.Perm l') (commute : l.Pairwise fun x y => x * y = y * x) :
    l.prod = l'.prod := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [List.prod_cons, List.prod_cons, ih (List.pairwise_cons.1 commute).2]
  | swap x y l =>
    have e : y * x = x * y := (List.pairwise_cons.1 commute).1 x List.mem_cons_self
    simp only [List.prod_cons, ← mul_assoc, e]
  | trans p _ ih ih' =>
    exact (ih commute).trans (ih' (p.pairwise commute fun h => h.symm))

theorem pairwise_images {φ : ∀ i, G i →* K} (commute : ImagesCommute φ) (f : ∀ i, G i)
    {l : List I} (nodup : l.Nodup) :
    (l.map fun i => φ i (f i)).Pairwise fun x y => x * y = y * x :=
  List.pairwise_map.2 (nodup.imp fun ne => commute _ _ ne _ _)

theorem prodOver_perm {φ : ∀ i, G i →* K} (commute : ImagesCommute φ) (f : ∀ i, G i)
    {l l' : List I} (nodup : l.Nodup) (perm : l.Perm l') : prodOver φ l f = prodOver φ l' f :=
  prod_perm (perm.map _) (pairwise_images commute f nodup)

/-- Extra places contribute `φ_i(e) = e`. -/
theorem prodOver_filter (φ : ∀ i, G i →* K) (f : ∀ i, G i) (p : I → Bool)
    (hp : ∀ i, p i = false → f i = 1) (l : List I) :
    prodOver φ (l.filter p) f = prodOver φ l f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons]
    by_cases h : p i = true
    · rw [ite_eq_left h]
      exact congrArg (φ i (f i) * ·) ih
    · rw [ite_eq_right h, ih]
      change _ = φ i (f i) * prodOver φ l f
      rw [hp i (Bool.eq_false_iff.2 h), map_one, one_mul]

/-- A larger finite set of places gives the same product as the support. -/
theorem prodOver_superset {φ : ∀ i, G i →* K} (commute : ImagesCommute φ) {f : ∀ i, G i}
    {l s : List I} (hl : Lists l f) (nodup : s.Nodup) (all : ∀ i ∈ supp f, i ∈ s) :
    prodOver φ s f = prodOver φ l f := by
  classical
  rw [← prodOver_filter φ f (fun i => decide (i ∈ supp f))
    (fun i hi => by_contra fun h => of_decide_eq_false hi h) s]
  refine prodOver_perm commute f (nodup.filter _) ?_
  refine (List.perm_ext_iff_of_nodup (nodup.filter _) hl.1).2 fun i => ?_
  rw [List.mem_filter, decide_eq_true_iff, hl.2]
  exact ⟨And.right, fun h => ⟨all i h, h⟩⟩

/-- `x₁ y₁ x₂ y₂ ⋯ xₘ yₘ = x₁ ⋯ xₘ y₁ ⋯ yₘ`, by induction on `m`: `y₁` moves to the right past
`x₂, …, xₘ`. -/
theorem prodOver_mul {φ : ∀ i, G i →* K} (commute : ImagesCommute φ) (f g : ∀ i, G i)
    {l : List I} (nodup : l.Nodup) :
    prodOver φ l (f * g) = prodOver φ l f * prodOver φ l g := by
  induction l with
  | nil => exact (one_mul 1).symm
  | cons i l ih =>
    rw [List.nodup_cons] at nodup
    have move : Commute (φ i (g i)) (prodOver φ l f) :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact commute i j (fun e => nodup.1 (e ▸ hj)) _ _
    change φ i (f i * g i) * prodOver φ l (f * g) =
      φ i (f i) * prodOver φ l f * (φ i (g i) * prodOver φ l g)
    rw [map_mul, ih nodup.2, mul_assoc, ← mul_assoc (φ i (g i)), move.eq]
    simp only [mul_assoc]

variable [DecidableEq I]

/-- `ι_j` with values in the direct sum. -/
def sumIncl (j : I) : G j →* directSum G := (incl j).codRestrict (directSum G) (incl_mem j)

omit [DecidableEq I] in
theorem exists_lists (f : directSum G) : ∃ l, Lists l (f : ∀ i, G i) := by
  classical
  exact exists_list f.2

/-- The map given by the formula. -/
noncomputable def sumMap (φ : ∀ i, G i →* K) (commute : ImagesCommute φ) : directSum G →* K :=
  MonoidHom.mk' (fun f => prodOver φ (exists_lists f).choose f) fun f g => by
    have hf := (exists_lists f).choose_spec
    have hg := (exists_lists g).choose_spec
    have hfg := (exists_lists (f * g)).choose_spec
    let s := (exists_lists f).choose ∪ (exists_lists g).choose
    have nodup : s.Nodup := hg.1.union _
    have inF : ∀ i ∈ supp (f : ∀ i, G i), i ∈ s := fun i hi => List.mem_union_iff.2 (.inl ((hf.2 i).2 hi))
    have inG : ∀ i ∈ supp (g : ∀ i, G i), i ∈ s := fun i hi => List.mem_union_iff.2 (.inr ((hg.2 i).2 hi))
    rw [← prodOver_superset commute hf nodup inF, ← prodOver_superset commute hg nodup inG,
      ← prodOver_superset commute hfg nodup fun i hi => (supp_mul _ _ hi).elim (inF i) (inG i)]
    exact prodOver_mul commute _ _ nodup

theorem sumMap_eq (φ : ∀ i, G i →* K) (commute : ImagesCommute φ) (f : directSum G) (l : List I)
    (hl : Lists l (f : ∀ i, G i)) : sumMap φ commute f = prodOver φ l f :=
  prodOver_superset commute hl (exists_lists f).choose_spec.1
    fun i hi => ((exists_lists f).choose_spec.2 i).2 hi

theorem sumMap_incl (φ : ∀ i, G i →* K) (commute : ImagesCommute φ) (i : I) :
    (sumMap φ commute).comp (sumIncl i) = φ i := by
  ext g
  change prodOver φ _ (incl i g) = φ i g
  have places : ∀ j ∈ supp (incl (G := G) i g), j ∈ [i] := fun j hj => by
    by_contra h
    exact hj (Pi.mulSingle_eq_of_ne (fun e => h (List.mem_singleton.2 e)) g)
  refine (prodOver_superset commute (exists_lists (sumIncl i g)).choose_spec
    (List.nodup_singleton i) places).symm.trans ?_
  change φ i (Pi.mulSingle i g i) * 1 = φ i g
  rw [mul_one, Pi.mulSingle_eq_same]

/-- `ι_i(g)` and `ι_j(g')` commute for `i ≠ j`: in each place one of them is the identity. -/
theorem incl_commute {i j : I} (ne : i ≠ j) (x : G i) (y : G j) :
    sumIncl i x * sumIncl j y = sumIncl j y * sumIncl i x := by
  refine Subtype.ext (funext fun k => ?_)
  change incl i x k * incl j y k = incl j y k * incl i x k
  by_cases h : k = i
  · have e : incl j y k = 1 := Pi.mulSingle_eq_of_ne (h.trans_ne ne) y
    rw [e, one_mul, mul_one]
  · have e : incl i x k = 1 := Pi.mulSingle_eq_of_ne h x
    rw [e, one_mul, mul_one]

/-- Part 2 of the proposition on the direct sum, read inside the direct sum. -/
theorem eq_prod_sum (f : directSum G) (l : List I) (hl : Lists l (f : ∀ i, G i)) :
    (l.map fun i => sumIncl i ((f : ∀ i, G i) i)).prod = f := by
  apply Subtype.ext
  rw [← Subgroup.coe_subtype, map_list_prod, List.map_map]
  exact eq_prod _ l hl.1 fun i hi => (hl.2 i).2 hi

/-- Two homomorphisms that agree on the coordinate subgroups agree on what these generate. -/
theorem unique {ψ χ : directSum G →* K} (same : ∀ i, ψ.comp (sumIncl i) = χ.comp (sumIncl i)) :
    ψ = χ := by
  refine MonoidHom.ext fun f => ?_
  have all : directSum G ≤ (ψ.eqLocus χ).map (directSum G).subtype := by
    refine closure_eq.symm.trans_le ((Subgroup.closure_le _).2 ?_)
    rintro _ hx
    obtain ⟨j, g, rfl⟩ := Set.mem_iUnion.1 hx
    exact ⟨sumIncl j g, DFunLike.congr_fun (same j) g, rfl⟩
  obtain ⟨f', hf', e⟩ := all f.2
  obtain rfl : f' = f := Subtype.ext e
  exact hf'

/-- Certifies `grp.products.homs-from-sum-commuting-images.proof-multiply-over-the-support`. -/
theorem maps_out_of_sum (φ : ∀ i, G i →* K) :
    (∀ ψ : directSum G →* K, (∀ i, ψ.comp (sumIncl i) = φ i) →
      (∀ i j, i ≠ j → ∀ x ∈ (φ i).range, ∀ y ∈ (φ j).range, x * y = y * x) ∧
      ∀ (f : directSum G) (l : List I), l.Nodup → (∀ i, i ∈ l ↔ i ∈ supp (f : ∀ i, G i)) →
        ψ f = (l.map fun i => φ i ((f : ∀ i, G i) i)).prod) ∧
    ((∀ i j, i ≠ j → ∀ x ∈ (φ i).range, ∀ y ∈ (φ j).range, x * y = y * x) →
      ∃ ψ : directSum G →* K,
        (∀ (f : directSum G) (l : List I), l.Nodup → (∀ i, i ∈ l ↔ i ∈ supp (f : ∀ i, G i)) →
          ψ f = (l.map fun i => φ i ((f : ∀ i, G i) i)).prod) ∧
        (∀ i, ψ.comp (sumIncl i) = φ i) ∧
        ∀ χ : directSum G →* K, (∀ i, χ.comp (sumIncl i) = φ i) → χ = ψ) := by
  constructor
  · intro ψ hψ
    have value (i : I) (x : G i) : ψ (sumIncl i x) = φ i x := DFunLike.congr_fun (hψ i) x
    constructor
    · rintro i j ne _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [← value, ← value, ← map_mul, ← map_mul, incl_commute ne]
    · intro f l nodup hl
      conv_lhs => rw [← eq_prod_sum f l ⟨nodup, hl⟩]
      rw [map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ => value i _)
  · intro h
    have commute : ImagesCommute φ := fun i j ne x y => h i j ne _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨sumMap φ commute, fun f l nodup hl => sumMap_eq φ commute f l ⟨nodup, hl⟩,
      sumMap_incl φ commute, fun χ hχ => unique fun i => (hχ i).trans (sumMap_incl φ commute i).symm⟩

end Arche.Lessons.GroupProofs.ProductsDirect3.MapsOutOfSum
