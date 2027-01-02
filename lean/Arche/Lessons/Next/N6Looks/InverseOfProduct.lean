import Arche.Lessons.Next.N6Looks.Inverse

/-!
The inverse of a product in an internal group, by calculating with the two projections. In Lean
`f ≫ g` is the prose `g ∘ f`. The groups of arrows are those of `cat.looks.inverse`, (c).
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Looks.InverseOfProduct

open CategoryTheory Arche.InternalGroups Arche.Lessons.Next.N6Looks.Inverse

universe u v

variable {C : Type u} [Category.{v} C] (P : Products C) {M : C}
  {m : P.prod M M ⟶ M} {e : P.one ⟶ M} {i : M ⟶ M}

/-- Step 1. `⟨p, q⟩` is the identity of `M × M`. -/
theorem pair_projections : P.pair (P.fst (X := M) (Y := M)) P.snd = 𝟙 (P.prod M M) :=
  (P.unique _ _ _ (Category.id_comp _) (Category.id_comp _)).symm

/-- Step 1. `p ∗ q = m ∘ ⟨p, q⟩ = m`. -/
theorem general_product : Inverse.star P m P.fst P.snd = m := by
  unfold Inverse.star
  rw [pair_projections, Category.id_comp]

/-- Step 1. `i ∘ m = (p ∗ q)⁻¹ = q⁻¹ ∗ p⁻¹ = m ∘ ⟨i ∘ q, i ∘ p⟩`. -/
theorem inverse_of_product (h : P.Internal m e i) :
    m ≫ i = P.pair (P.snd ≫ i) (P.fst ≫ i) ≫ m := by
  let _ : Group (P.prod M M ⟶ M) := groupOf P h (P.prod M M)
  let p : P.prod M M ⟶ M := P.fst
  let q : P.prod M M ⟶ M := P.snd
  have pq : p * q = m := general_product P
  calc m ≫ i = m⁻¹ := rfl
    _ = (p * q)⁻¹ := by rw [pq]
    _ = q⁻¹ * p⁻¹ := mul_inv_rev p q
    _ = P.pair (P.snd ≫ i) (P.fst ≫ i) ≫ m := rfl

/-- Step 2. In the group of the arrows `M → M` the inverse of `1_M` is `i`, and that of `i` is
`i ∘ i`. -/
theorem inverse_twice (h : P.Internal m e i) : i ≫ i = 𝟙 M := by
  let _ : Group (M ⟶ M) := groupOf P h M
  have first : (𝟙 M : M ⟶ M)⁻¹ = i := Category.id_comp i
  calc i ≫ i = i⁻¹ := rfl
    _ = ((𝟙 M : M ⟶ M)⁻¹)⁻¹ := by rw [first]
    _ = 𝟙 M := inv_inv _

/-- Step 3. The condition says `(p ∗ q)⁻¹ = p⁻¹ ∗ q⁻¹ = (q ∗ p)⁻¹`, so `p ∗ q = q ∗ p`. -/
theorem order_does_not_matter (h : P.Internal m e i)
    (same : m ≫ i = P.pair (P.fst ≫ i) (P.snd ≫ i) ≫ m) : P.pair P.snd P.fst ≫ m = m := by
  let _ : Group (P.prod M M ⟶ M) := groupOf P h (P.prod M M)
  let p : P.prod M M ⟶ M := P.fst
  let q : P.prod M M ⟶ M := P.snd
  have pq : p * q = m := general_product P
  have inverses : (p * q)⁻¹ = (q * p)⁻¹ := by
    calc (p * q)⁻¹ = m⁻¹ := by rw [pq]
      _ = p⁻¹ * q⁻¹ := same
      _ = (q * p)⁻¹ := (mul_inv_rev q p).symm
  have commute : p * q = q * p := inv_injective inverses
  calc P.pair P.snd P.fst ≫ m = q * p := rfl
    _ = p * q := commute.symm
    _ = m := pq

/-- **`x.cat.looks.inverse-of-product.solution`.** Let `(M, m, e, i)` be an internal group and `p, q`
the projections of `M × M`. (a) `i ∘ m = m ∘ ⟨i ∘ q, i ∘ p⟩`. (b) `i ∘ i = 1_M`.
(c) If `i ∘ m = m ∘ ⟨i ∘ p, i ∘ q⟩`, then `m ∘ ⟨q, p⟩ = m`. -/
theorem solution (h : P.Internal m e i) :
    m ≫ i = P.pair (P.snd ≫ i) (P.fst ≫ i) ≫ m ∧
    i ≫ i = 𝟙 M ∧
    (m ≫ i = P.pair (P.fst ≫ i) (P.snd ≫ i) ≫ m → P.pair P.snd P.fst ≫ m = m) :=
  ⟨inverse_of_product P h, inverse_twice P h, order_does_not_matter P h⟩

end Arche.Lessons.Next.N6Looks.InverseOfProduct
