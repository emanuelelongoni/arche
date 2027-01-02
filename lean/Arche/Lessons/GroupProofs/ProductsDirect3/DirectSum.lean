import Arche.Lessons.GroupProofs.ProductsDirect2.Shared
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option autoImplicit false

/-!
# The direct sum inside the direct product of a family of groups
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect3.DirectSum

open Arche.Lessons.GroupProofs.ProductsDirect2.Shared

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)]

/-- `supp f`, the set of the places where `f` is not the identity. -/
def supp (f : ∀ i, G i) : Set I := {i | f i ≠ 1}

theorem supp_mul (f g : ∀ i, G i) : supp (f * g) ⊆ supp f ∪ supp g := fun i hi => by
  by_contra h
  simp only [supp, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hi (by rw [Pi.mul_apply, h.1, h.2, one_mul])

theorem supp_conj (h f : ∀ i, G i) : supp (h * f * h⁻¹) = supp f := by
  ext i
  exact not_congr (conj_eq_one_iff (a := h i) (b := f i))

instance directSum_normal : (directSum G).Normal :=
  ⟨fun f hf h => show (supp (h * f * h⁻¹)).Finite from (supp_conj h f).symm ▸ hf⟩

variable [DecidableEq I]

/-- `ι_j : G_j → ∏ G_i`: the element in place `j`, the identity in the other places. -/
abbrev incl (j : I) : G j →* ∀ i, G i := MonoidHom.mulSingle G j

theorem incl_mem (j : I) (g : G j) : incl j g ∈ directSum G :=
  (Set.finite_singleton j).subset fun i hi => by
    by_contra h
    exact hi (Pi.mulSingle_eq_of_ne h g)

/-- The product of the `ι_i(f(i))` over a list without repetition, computed place by place: it is
`f(j)` in a place `j` of the list, and the identity elsewhere. -/
theorem prod_apply (f : ∀ i, G i) (l : List I) (nodup : l.Nodup) (j : I) :
    (l.map fun i => incl i (f i)).prod j = if j ∈ l then f j else 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.nodup_cons] at nodup
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih nodup.2]
    by_cases h : j = i
    · subst h
      rw [ite_eq_right nodup.1, ite_eq_left List.mem_cons_self, mul_one]
      exact Pi.mulSingle_eq_same _ _
    · have e : incl i (f i) j = 1 := Pi.mulSingle_eq_of_ne h _
      rw [e, one_mul]
      simp only [List.mem_cons, h, false_or]

/-- `f` is the product of the `ι_i(f(i))` over any list without repetition that contains the
support. -/
theorem eq_prod (f : ∀ i, G i) (l : List I) (nodup : l.Nodup) (all : supp f ⊆ {i | i ∈ l}) :
    (l.map fun i => incl i (f i)).prod = f := by
  funext j
  rw [prod_apply f l nodup]
  split
  · rfl
  · next h => exact (not_not.1 fun hj => h (all hj)).symm

omit [DecidableEq I] in
/-- A finite support can be listed. -/
theorem exists_list {f : ∀ i, G i} (hf : f ∈ directSum G) :
    ∃ l : List I, l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ supp f :=
  ⟨(show (supp f).Finite from hf).toFinset.toList, Finset.nodup_toList _, fun i => by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]⟩

theorem closure_eq : Subgroup.closure (⋃ j, Set.range (incl (G := G) j)) = directSum G := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ hx
    obtain ⟨j, g, rfl⟩ := Set.mem_iUnion.1 hx
    exact incl_mem j g
  · intro f hf
    obtain ⟨l, nodup, hl⟩ := exists_list hf
    rw [← eq_prod f l nodup fun i hi => (hl i).2 hi]
    refine list_prod_mem fun x hx => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i, f i, rfl⟩)

omit [DecidableEq I] in
/-- The families that are not in the direct sum come from a choice of `a_i ≠ e` in the non-trivial
groups. -/
theorem eq_top_iff_finite : directSum G = ⊤ ↔ {i | Nontrivial (G i)}.Finite := by
  classical
  constructor
  · intro top
    have choice (i : I) : ∃ x : G i, Nontrivial (G i) → x ≠ 1 := by
      by_cases h : Nontrivial (G i)
      · exact (exists_ne (1 : G i)).imp fun _ hx _ => hx
      · exact ⟨1, fun h' => (h h').elim⟩
    choose a ha using choice
    have ha' : a ∈ directSum G := top ▸ Subgroup.mem_top a
    exact (show (supp a).Finite from ha').subset fun i hi => ha i hi
  · intro finite
    exact eq_top_iff.2 fun f _ => finite.subset fun i hi => ⟨f i, 1, hi⟩

/-- Certifies `grp.products.direct-sum.proof-count-the-support`: the families of finite support form
a normal subgroup of the product; it contains the coordinate subgroups, each of its elements `f` is
the product of the `ι_i(f(i))` over its support listed in any order, and it is the subgroup that the
coordinate subgroups generate; it is the whole product exactly when only finitely many `G_i` are
non-trivial. -/
theorem direct_sum_properties :
    ((directSum G : Set (∀ i, G i)) = {f | (supp f).Finite} ∧ (directSum G).Normal) ∧
    (∀ j, (incl (G := G) j).range ≤ directSum G) ∧
    (∀ f ∈ directSum G, (∃ l : List I, l.Nodup ∧ ∀ i, i ∈ l ↔ i ∈ supp f) ∧
      ∀ l : List I, l.Nodup → (∀ i, i ∈ l ↔ i ∈ supp f) →
        (l.map fun i => incl i (f i)).prod = f) ∧
    Subgroup.closure (⋃ j, ((incl (G := G) j).range : Set (∀ i, G i))) = directSum G ∧
    (directSum G = ⊤ ↔ {i | Nontrivial (G i)}.Finite) ∧
    (Finite I → directSum G = ⊤) := by
  refine ⟨⟨rfl, directSum_normal⟩, ?_, fun f hf => ⟨exists_list hf, fun l nodup hl =>
    eq_prod f l nodup fun i hi => (hl i).2 hi⟩, ?_, eq_top_iff_finite,
    fun _ => eq_top_iff_finite.2 (Set.toFinite _)⟩
  · rintro j _ ⟨g, rfl⟩
    exact incl_mem j g
  · simp only [MonoidHom.coe_range]
    exact closure_eq

end Arche.Lessons.GroupProofs.ProductsDirect3.DirectSum
