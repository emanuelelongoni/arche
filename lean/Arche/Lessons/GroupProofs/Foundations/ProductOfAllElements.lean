import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The product of all the elements of a finite abelian group

Two proofs that the product is the element of order 2 if there is exactly one, and the identity
otherwise. Both first cancel the elements that are not their own inverses.
-/

namespace Arche.Lessons.GroupProofs.Foundations.ProductOfAllElements

open Finset

/-- The claim of the statement atom `grp.foundations.product-of-all-elements`. -/
def ProductClaim (G : Type*) [CommGroup G] [Fintype G] : Prop :=
  (∀ t : G, orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) → ∏ x : G, x = t) ∧
  ((¬ ∃! t : G, orderOf t = 2) ↔
    (∀ t : G, orderOf t ≠ 2) ∨ ∃ s t : G, s ≠ t ∧ orderOf s = 2 ∧ orderOf t = 2) ∧
  ((¬ ∃! t : G, orderOf t = 2) → ∏ x : G, x = 1) ∧
  (∏ x : G, x) ^ 2 = 1

variable {G : Type*} [CommGroup G]

/-- The subgroup `T` of the elements with square the identity. -/
def squareOne (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 2 = 1
    rw [mul_pow, show x ^ 2 = 1 from hx, show y ^ 2 = 1 from hy, one_mul]
  inv_mem' {x} hx := by
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, show x ^ 2 = 1 from hx, inv_one]

private theorem mem_T {x : G} : x ∈ squareOne G ↔ x ^ 2 = 1 := Iff.rfl

private theorem order_two {x : G} : orderOf x = 2 ↔ x ∈ squareOne G ∧ x ≠ 1 :=
  orderOf_eq_prime_iff

private theorem not_unique_iff : (¬ ∃! t : G, orderOf t = 2) ↔
    (∀ t : G, orderOf t ≠ 2) ∨ ∃ s t : G, s ≠ t ∧ orderOf s = 2 ∧ orderOf t = 2 := by
  constructor
  · intro h
    by_cases h0 : ∀ t : G, orderOf t ≠ 2
    · exact Or.inl h0
    · push Not at h0
      obtain ⟨t, ht⟩ := h0
      by_contra! hc
      exact h ⟨t, ht, fun s hs => by_contra fun hne => hc.2 s t hne hs ht⟩
  · rintro (h | ⟨s, t, hne, hs, ht⟩) ⟨u, hu, huniq⟩
    · exact h u hu
    · exact hne ((huniq s hs).trans (huniq t ht).symm)

/-- The last sentence and the reformulation of "otherwise" follow from parts 1 and 2. -/
private theorem claim_of_parts [Fintype G]
    (h1 : ∀ t : G, orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) → ∏ x : G, x = t)
    (h2 : (¬ ∃! t : G, orderOf t = 2) → ∏ x : G, x = 1) : ProductClaim G := by
  refine ⟨h1, not_unique_iff, h2, ?_⟩
  by_cases h : ∃! t : G, orderOf t = 2
  · obtain ⟨t, ht, hu⟩ := h
    rw [h1 t ht hu]
    exact (order_two.mp ht).1
  · rw [h2 h, one_pow]

open Classical in
/-- Step 1 of both proofs: the elements outside `T` cancel in pairs `x, x⁻¹`. -/
private theorem prod_eq_prod_T [Fintype G] :
    ∏ x : G, x = ∏ x ∈ univ.filter (· ∈ squareOne G), x := by
  rw [← prod_filter_mul_prod_filter_not univ (· ∈ squareOne G)]
  have h : ∏ x ∈ univ.filter (fun x : G => ¬ x ∈ squareOne G), x = 1 := by
    refine prod_involution (fun x _ => x⁻¹) (fun x _ => mul_inv_cancel x) (fun x hx _ e => ?_)
      (fun x hx => ?_) (fun x _ => inv_inv x)
    · refine (mem_filter.mp hx).2 (mem_T.mpr ?_)
      calc x ^ 2 = x⁻¹ * x := by rw [e, sq]
        _ = 1 := inv_mul_cancel x
    · rw [mem_filter] at hx ⊢
      exact ⟨mem_univ _, fun h => hx.2 ((squareOne G).inv_mem_iff.mp h)⟩
  rw [h, mul_one]

/-! ### Proof A: pair by a translation -/

open Classical in
/-- A finite set of elements with square 1 that is stable under multiplication by `a`, where
`a ≠ 1` and `a² = 1`, falls into `m` pairs `x, a x`, each with product `a`. -/
private theorem pair_by_translation {a : G} (ha : a ^ 2 = 1) (ha1 : a ≠ 1) (S : Finset G) :
    (∀ x ∈ S, x ^ 2 = 1) → (∀ x ∈ S, a * x ∈ S) →
      ∃ m, S.card = 2 * m ∧ ∏ x ∈ S, x = a ^ m := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hsq hstab
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp, by simp⟩
    have haa : ∀ y : G, a * (a * y) = y := fun y => by rw [← mul_assoc, ← sq, ha, one_mul]
    have hne : a * x ≠ x := fun h => ha1 (mul_eq_right.mp h)
    have hax : a * x ∈ S.erase x := mem_erase.mpr ⟨hne, hstab x hx⟩
    obtain ⟨m, hm, hprod⟩ := ih ((S.erase x).erase (a * x))
      (lt_of_le_of_lt (erase_subset _ _) (erase_ssubset hx))
      (fun y hy => hsq y (mem_of_mem_erase (mem_of_mem_erase hy)))
      (fun y hy => by
        obtain ⟨h1, h2⟩ := mem_erase.mp hy
        obtain ⟨h3, h4⟩ := mem_erase.mp h2
        refine mem_erase.mpr ⟨fun h => h3 (mul_left_cancel h),
          mem_erase.mpr ⟨fun h => h1 ?_, hstab y h4⟩⟩
        rw [← h, haa])
    refine ⟨m + 1, ?_, ?_⟩
    · rw [← card_erase_add_one hx, ← card_erase_add_one hax, hm]; ring
    · rw [← mul_prod_erase S _ hx, ← mul_prod_erase _ _ hax, hprod, pow_succ']
      have : x * (a * x) = a := by
        rw [mul_left_comm, ← sq, hsq x hx, mul_one]
      rw [← mul_assoc, this]

/-- Atom
`grp.foundations.product-of-all-elements.proof-pair-with-inverse-then-pair-by-translation`. After
cancelling inverse pairs the product runs over the subgroup `T`. If `T` has one or two elements the
result is read off. If it has more, `P = a ^ m` with `m = |T| / 2` for every `a ≠ 1` in `T`; for
odd `m` this would make two different elements equal to `P`, so `m` is even and `P = 1`. -/
theorem product_by_pairing (G : Type*) [CommGroup G] [Fintype G] : ProductClaim G := by
  classical
  refine claim_of_parts (fun t ht hu => ?_) (fun h => ?_)
  · have hT : univ.filter (· ∈ squareOne G) = {1, t} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr (hu x (order_two.mpr ⟨hx, h1⟩))
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact (order_two.mp ht).1
    rw [prod_eq_prod_T, hT, prod_pair (order_two.mp ht).2.symm, one_mul]
  · rcases not_unique_iff.mp h with h0 | ⟨a, b, hab, ha, hb⟩
    · have hT : univ.filter (· ∈ squareOne G) = {1} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hx
          by_contra h1
          exact h0 x (order_two.mpr ⟨hx, h1⟩)
        · rintro rfl
          exact one_mem _
      rw [prod_eq_prod_T, hT, prod_singleton]
    · rw [order_two] at ha hb
      have key : ∀ c ∈ squareOne G, c ≠ 1 → ∃ m,
          (univ.filter (· ∈ squareOne G)).card = 2 * m ∧
            ∏ x ∈ univ.filter (· ∈ squareOne G), x = c ^ m := fun c hc hc1 =>
        pair_by_translation (mem_T.mp hc) hc1 _ (fun x hx => mem_T.mp (mem_filter.mp hx).2)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, mul_mem hc (mem_filter.mp hx).2⟩)
      obtain ⟨m, hm, hPa⟩ := key a ha.1 ha.2
      obtain ⟨m', hm', hPb⟩ := key b hb.1 hb.2
      obtain rfl : m = m' := by omega
      rw [prod_eq_prod_T]
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · rw [hPa, pow_mul, mem_T.mp ha.1, one_pow]
      · exfalso
        rw [pow_succ, pow_mul, mem_T.mp ha.1, one_pow, one_mul] at hPa
        rw [pow_succ, pow_mul, mem_T.mp hb.1, one_pow, one_mul] at hPb
        exact hab (hPa.symm.trans hPb)

/-! ### Proof B: count the subsets containing a generator -/

/-- The cited description of a finite group in which every square is the identity: its elements are
the products over the subsets of `k` elements, each once. -/
private theorem subset_products (H : Type*) [CommGroup H] [Finite H] (hsq : ∀ x : H, x ^ 2 = 1) :
    ∃ (k : ℕ) (a : Fin k → H), Function.Bijective fun I : Finset (Fin k) => ∏ i ∈ I, a i := by
  classical
  have := Fintype.ofFinite H
  let _ : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule fun x => hsq x.toMul
  let b := Module.finBasis (ZMod 2) (Additive H)
  refine ⟨_, fun i => (b i).toMul, ?_⟩
  rw [Fintype.bijective_iff_surjective_and_card]
  constructor
  · intro x
    refine ⟨univ.filter fun i => b.repr (Additive.ofMul x) i = 1, ?_⟩
    apply Additive.ofMul.injective
    have hx := b.sum_repr (Additive.ofMul x)
    refine Eq.trans ?_ hx
    change ∑ i ∈ univ.filter (fun i => b.repr (Additive.ofMul x) i = 1), b i = _
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    generalize b.repr (Additive.ofMul x) i = c
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl <;> simp
  · rw [Fintype.card_finset, Fintype.card_fin]
    have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive H)
    rw [Nat.card_zmod] at h
    rw [← Nat.card_eq_fintype_card, ← h]
    rfl

/-- `i` lies in `2 ^ (k - 1)` subsets: they are `{i}` together with any set of other indices. -/
private theorem subsets_containing {k : ℕ} (i : Fin k) :
    (univ.filter fun I : Finset (Fin k) => i ∈ I).card = 2 ^ (k - 1) := by
  have h : (univ.filter fun I : Finset (Fin k) => i ∈ I) =
      (univ.erase i).powerset.image (insert i) := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset]
    constructor
    · exact fun hi => ⟨I.erase i, erase_subset_erase _ (subset_univ _), insert_erase hi⟩
    · rintro ⟨J, -, rfl⟩
      exact mem_insert_self _ _
  rw [h, card_image_of_injOn, card_powerset, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin]
  intro I hI J hJ e
  have hiI : i ∉ I := fun hi => (mem_erase.mp (mem_powerset.mp hI hi)).1 rfl
  have hiJ : i ∉ J := fun hi => (mem_erase.mp (mem_powerset.mp hJ hi)).1 rfl
  rw [← erase_insert hiI, ← erase_insert hiJ]
  exact congrArg (fun K => K.erase i) e

private theorem subsets_of_one : ∀ I : Finset (Fin 1), I = ∅ ∨ I = {0} := by decide

/-- Atom
`grp.foundations.product-of-all-elements.proof-count-the-subsets-containing-a-generator`. After
cancelling inverse pairs, the elements of `T` are the products over the subsets of `a₁, …, aₖ`.
Collecting equal factors, the product is `∏ aᵢ ^ (2 ^ (k - 1))`, and the cases `k = 0`, `k = 1`
and `k ≥ 2` give the theorem. -/
theorem product_by_counting_subsets (G : Type*) [CommGroup G] [Fintype G] : ProductClaim G := by
  classical
  obtain ⟨k, a, hinj, hsurj⟩ := subset_products (squareOne G) fun x => Subtype.ext x.2
  have hsq : ∀ i, (a i : G) ^ 2 = 1 := fun i => (a i).2
  have hP : ∏ x : G, x = ∏ i, (a i : G) ^ 2 ^ (k - 1) := by
    calc ∏ x : G, x = ∏ x : squareOne G, (x : G) := by
          rw [prod_eq_prod_T]
          exact prod_subtype _ (fun x => by simp) _
      _ = ∏ I : Finset (Fin k), ((∏ i ∈ I, a i : squareOne G) : G) :=
          (Function.Bijective.prod_comp ⟨hinj, hsurj⟩ fun x : squareOne G => (x : G)).symm
      _ = ∏ I : Finset (Fin k), ∏ i, if i ∈ I then (a i : G) else 1 := by
          refine prod_congr rfl fun I _ => ?_
          rw [prod_ite_mem, univ_inter]
          exact map_prod (squareOne G).subtype a I
      _ = ∏ i, ∏ I : Finset (Fin k), if i ∈ I then (a i : G) else 1 := prod_comm
      _ = ∏ i, (a i : G) ^ 2 ^ (k - 1) := by
          refine prod_congr rfl fun i _ => ?_
          rw [← prod_filter, prod_const, subsets_containing]
  have hne : ∀ i, a i ≠ 1 := by
    intro i h
    have : ({i} : Finset (Fin k)) = ∅ := hinj (by simpa using h)
    exact notMem_empty i (this ▸ mem_singleton_self i)
  have hord : ∀ i, orderOf (a i : G) = 2 := fun i =>
    order_two.mpr ⟨(a i).2, fun h => hne i (Subtype.ext h)⟩
  match k, a, hinj, hsurj, hsq, hP, hne, hord with
  | 0, a, hinj, hsurj, hsq, hP, hne, hord =>
    have none : ∀ t : G, orderOf t ≠ 2 := by
      intro t ht
      obtain ⟨hT, h1⟩ := order_two.mp ht
      obtain ⟨I, hI⟩ := hsurj ⟨t, hT⟩
      have hI' : (1 : squareOne G) = ⟨t, hT⟩ := by
        rw [← hI, Subsingleton.elim I ∅]; simp
      exact h1 (congrArg Subtype.val hI').symm
    exact claim_of_parts (fun t ht _ => absurd ht (none t)) fun _ => by rw [hP]; simp
  | 1, a, hinj, hsurj, hsq, hP, hne, hord =>
    have hP' : ∏ x : G, x = a 0 := by rw [hP]; simp
    have only : ∀ s : G, orderOf s = 2 → s = a 0 := by
      intro s hs
      obtain ⟨hT, h1⟩ := order_two.mp hs
      obtain ⟨I, hI⟩ := hsurj ⟨s, hT⟩
      rcases subsets_of_one I with rfl | rfl
      · exact absurd (congrArg Subtype.val hI).symm (by simpa using h1)
      · simpa using (congrArg Subtype.val hI).symm
    exact claim_of_parts (fun t ht hu => by rw [hP']; exact hu _ (hord 0))
      fun h => absurd ⟨(a 0 : G), hord 0, only⟩ h
  | k + 2, a, hinj, hsurj, hsq, hP, hne, hord =>
    have h01 : (a 0 : G) ≠ a 1 := by
      intro h
      have : ({0} : Finset (Fin (k + 2))) = {1} :=
        hinj (by simpa using (Subtype.ext h : a 0 = a 1))
      exact absurd (singleton_injective this) (by simp)
    have hP' : ∏ x : G, x = 1 := by
      rw [hP]
      refine prod_eq_one fun i _ => ?_
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ', pow_mul, hsq, one_pow]
    exact claim_of_parts
      (fun t _ hu => absurd ((hu _ (hord 0)).trans (hu _ (hord 1)).symm) h01) fun _ => hP'

end Arche.Lessons.GroupProofs.Foundations.ProductOfAllElements
