import Arche.Lessons.Products.ProductHomomorphisms

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Groups

open Arche.Lessons.Products.ProductHomomorphisms

universe u

theorem lovasz_groups {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (equal : ∀ (T : Type u) [Group T] [Finite T], Nat.card (T →* G) = Nat.card (T →* H)) :
    Nonempty (G ≃* H) :=
  ⟨finiteGroupsIsoByKernelSortedHomCounts (fun T _ _ _ => equal T)⟩

theorem cancel_groups {G H K : Type u} [Group G] [Group H] [Group K] [Finite G] [Finite H]
    [Finite K] (e : G × K ≃* H × K) : Nonempty (G ≃* H) :=
  ⟨finiteCancellationByDividingHomCounts (fun _ _ _ => FunLike.finite _) (MulEquiv.refl K) e⟩

abbrev R := ZMod 3

@[ext] structure Triple where
  a : R
  b : R
  c : R
  deriving DecidableEq, Fintype

instance : Group Triple where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0,0,0⟩
  inv x := ⟨-x.a,-x.b,-x.c + x.a*x.b⟩
  mul_assoc x y z := by ext <;> dsimp <;> ring
  one_mul x := by ext <;> dsimp <;> ring
  mul_one x := by ext <;> dsimp <;> ring
  inv_mul_cancel x := by ext <;> dsimp <;> ring

private abbrev Flat := (R × R) × R × R

private def pairs : {p : Triple × Triple // p.1 * p.2 = p.2 * p.1} ≃
    {v : Flat // v.1.1 * v.2.2 = v.2.1 * v.1.2} × (R × R) where
  toFun p := (⟨((p.val.1.a,p.val.1.b),(p.val.2.a,p.val.2.b)),by
    have e := congrArg Triple.c p.property
    change p.val.1.c + p.val.2.c + p.val.1.a * p.val.2.b =
      p.val.2.c + p.val.1.c + p.val.2.a * p.val.1.b at e
    rw [add_comm p.val.2.c] at e
    exact add_left_cancel e⟩,(p.val.1.c,p.val.2.c))
  invFun v := ⟨(⟨v.1.val.1.1,v.1.val.1.2,v.2.1⟩,⟨v.1.val.2.1,v.1.val.2.2,v.2.2⟩),by
    apply Triple.ext
    · exact add_comm _ _
    · exact add_comm _ _
    · exact congrArg₂ (· + ·) (add_comm _ _) v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem two_of_27 :
    (∀ x y : Triple, x * y = ⟨x.a + y.a,x.b + y.b,x.c + y.c + x.a * y.b⟩) ∧
    Nat.card Triple = 27 ∧ (∀ x : Triple, x ^ 3 = 1) ∧
    Nat.card {p : Triple × Triple // p.1 * p.2 = p.2 * p.1} = 297 := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro x
    have zero (r : R) : 3 * r = 0 := by revert r; decide
    rw [pow_succ,sq]
    apply Triple.ext
    · change x.a + x.a + x.a = 0
      linear_combination zero x.a
    · change x.b + x.b + x.b = 0
      linear_combination zero x.b
    · change x.c + x.c + x.a*x.b + x.c + (x.a + x.a)*x.b = 0
      linear_combination zero x.c + x.b * zero x.a
  · rw [Nat.card_congr pairs,Nat.card_prod,Nat.card_prod,Nat.card_zmod,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Groups
