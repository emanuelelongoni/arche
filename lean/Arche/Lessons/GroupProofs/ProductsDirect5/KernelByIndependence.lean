import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange

set_option autoImplicit false

/-!
# The multiplication map of an independent family of normal subgroups

The product `h₁ h₂ ⋯ hₙ` is the ordered product of a list, so nothing about commuting factors is
hidden in the notation.
-/

namespace Arche.Lessons.GroupProofs.ProductsDirect5.KernelByIndependence

open Subgroup

variable {G : Type*} [Group G] {ι : Type*}

/-- The family is independent: each member meets the join of the others only in the identity. -/
def Independent (H : ι → Subgroup G) : Prop :=
  ∀ i, H i ⊓ (⨆ j, ⨆ _ : j ≠ i, H j) = ⊥

/-- Two different members of an independent family of normal subgroups commute elementwise. -/
theorem commute_of_independent {H : ι → Subgroup G} (normal : ∀ i, (H i).Normal)
    (ind : Independent H) {i j : ι} (ne : i ≠ j) {x y : G} (hx : x ∈ H i) (hy : y ∈ H j) :
    Commute x y := by
  have le : H i ⊓ H j ≤ H i ⊓ (⨆ j, ⨆ _ : j ≠ i, H j) :=
    inf_le_inf_left _ (le_iSup₂_of_le j ne.symm le_rfl)
  have trivial : Disjoint (H i) (H j) := disjoint_iff.mpr (le_bot_iff.mp (le.trans (ind i).le))
  exact commute_of_normal_of_disjoint _ _ (normal i) (normal j) trivial x y hx hy

/-- Moving the factors of the second product to the left, one after the other. -/
theorem prod_mul_of_commute {f g : ι → G} (comm : ∀ i j, i ≠ j → Commute (g i) (f j)) :
    ∀ l : List ι, l.Nodup →
      (l.map f).prod * (l.map g).prod = (l.map fun i => f i * g i).prod
  | [], _ => by simp
  | a :: l, nodup => by
    have ⟨notMem, nodup'⟩ := List.nodup_cons.mp nodup
    have move : Commute (g a) (l.map f).prod := by
      refine Commute.list_prod_right _ _ fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact comm a j fun h => notMem (h ▸ hj)
    simp only [List.map_cons, List.prod_cons]
    rw [← prod_mul_of_commute comm l nodup']
    calc f a * (l.map f).prod * (g a * (l.map g).prod)
        = f a * ((l.map f).prod * g a) * (l.map g).prod := by simp only [mul_assoc]
      _ = f a * (g a * (l.map f).prod) * (l.map g).prod := by rw [move.eq]
      _ = f a * g a * ((l.map f).prod * (l.map g).prod) := by simp only [mul_assoc]

/-- Non-identity elements of distinct members of an independent family never multiply to the
identity: otherwise the first one would lie in the join of the other members. -/
theorem prod_ne_one {H : ι → Subgroup G} (ind : Independent H) {f : ι → G}
    (mem : ∀ i, f i ∈ H i) (l : List ι) (nodup : l.Nodup) (nonempty : l ≠ [])
    (nontrivial : ∀ i ∈ l, f i ≠ 1) : (l.map f).prod ≠ 1 := by
  cases l with
  | nil => exact absurd rfl nonempty
  | cons a l =>
    intro one
    rw [List.map_cons, List.prod_cons] at one
    have rest : (l.map f).prod ∈ ⨆ j, ⨆ _ : j ≠ a, H j := by
      refine Subgroup.list_prod_mem _ fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have ne : j ≠ a := fun h => (List.nodup_cons.mp nodup).1 (h ▸ hj)
      exact (le_iSup₂_of_le j ne le_rfl : H j ≤ _) (mem j)
    have both : f a ∈ H a ⊓ (⨆ j, ⨆ _ : j ≠ a, H j) :=
      ⟨mem a, by rw [eq_inv_of_mul_eq_one_left one]; exact Subgroup.inv_mem _ rest⟩
    rw [ind a] at both
    exact nontrivial a (by simp) (mem_bot.mp both)

/-- Factors equal to the identity can be deleted from a product. -/
theorem prod_delete_ones [DecidableEq G] (f : ι → G) (l : List ι) :
    ((l.filter fun i => f i ≠ 1).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : f a = 1
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.prod_cons, h, one_mul]
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.prod_cons, ih,
        List.map_cons, List.prod_cons]

/-- A product with at most one factor different from the identity. -/
theorem prod_of_single {f : ι → G} {i : ι} (other : ∀ j, j ≠ i → f j = 1) :
    ∀ l : List ι, l.Nodup → i ∈ l → (l.map f).prod = f i
  | [], _, h => by simp at h
  | a :: l, nodup, h => by
    have ⟨notMem, nodup'⟩ := List.nodup_cons.mp nodup
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have ones : (l.map f).prod = 1 := List.prod_eq_one fun x hx => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact other j fun e => notMem (e ▸ hj)
      rw [ones, mul_one]
    · rw [other a fun e => notMem (e ▸ h), one_mul, prod_of_single other l nodup' h]

/-- The multiplication map `(h₁, …, hₙ) ↦ h₁ ⋯ hₙ` is a homomorphism. -/
def multiply {n : ℕ} (H : Fin n → Subgroup G) (normal : ∀ i, (H i).Normal)
    (ind : Independent H) : (∀ i, H i) →* G :=
  MonoidHom.mk' (fun h => (List.ofFn fun i => (h i : G)).prod) fun h h' => by
    simp only [List.ofFn_eq_map]
    exact (prod_mul_of_commute (fun i j ne => commute_of_independent normal ind ne
      (h' i).2 (h j).2) _ (List.nodup_finRange n)).symm

/-- Certifies `grp.products.internal-product-of-many.proof-kernel-by-independence`: if normal
subgroups `H₁, …, Hₙ` are independent and generate `G`, then `(h₁, …, hₙ) ↦ h₁ ⋯ hₙ` is an
isomorphism from their direct product onto `G`. (The case `n = 0` is included.) -/
theorem multiplication_isomorphism {n : ℕ} (H : Fin n → Subgroup G)
    (normal : ∀ i, (H i).Normal) (ind : Independent H)
    (generate : closure (⋃ i, (H i : Set G)) = ⊤) :
    ∃ e : (∀ i, H i) ≃* G, ∀ h, e h = (List.ofFn fun i => (h i : G)).prod := by
  classical
  have injective : Function.Injective (multiply H normal ind) := by
    rw [injective_iff_map_eq_one]
    intro h one
    change (List.ofFn fun i => (h i : G)).prod = 1 at one
    rw [List.ofFn_eq_map, ← prod_delete_ones] at one
    have empty : ((List.finRange n).filter fun i => (h i : G) ≠ 1) = [] := by
      by_contra nonempty
      exact prod_ne_one ind (fun i => (h i).2) _ ((List.nodup_finRange n).filter _) nonempty
        (fun i hi => by simpa using (List.mem_filter.mp hi).2) one
    funext i
    apply Subtype.ext
    simpa using List.filter_eq_nil_iff.mp empty i (List.mem_finRange i)
  have surjective : Function.Surjective (multiply H normal ind) := by
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← generate, closure_le]
    refine Set.iUnion_subset fun i x hx => ⟨Pi.mulSingle i ⟨x, hx⟩, ?_⟩
    change (List.ofFn fun j => ((Pi.mulSingle i ⟨x, hx⟩ : ∀ j, H j) j : G)).prod = x
    rw [List.ofFn_eq_map, prod_of_single (i := i) (fun j ne => by
      rw [Pi.mulSingle_eq_of_ne ne]; rfl) _ (List.nodup_finRange n) (List.mem_finRange i),
      Pi.mulSingle_eq_same]
  exact ⟨MulEquiv.ofBijective _ ⟨injective, surjective⟩, fun _ => rfl⟩

end Arche.Lessons.GroupProofs.ProductsDirect5.KernelByIndependence
