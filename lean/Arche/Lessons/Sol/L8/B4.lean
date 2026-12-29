import Mathlib
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings
import Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Cyclic

/-!
Witnesses of false claims from the group theory zoo.
-/

namespace Arche.Lessons.Sol.L8.B4

open Subgroup

/-! ### A group isomorphic to a proper subgroup -/

lemma zIso (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℤ ≃+ AddSubgroup.zmultiples (n : ℤ), ∀ a, (e a : ℤ) = n * a := by
  have inj : Function.Injective (zmultiplesHom ℤ (n : ℤ)) := by
    intro a b h
    have h' : a * (n : ℤ) = b * n := by simpa using h
    exact mul_right_cancel₀ (by exact_mod_cast (by omega : n ≠ 0)) h'
  refine ⟨(AddMonoidHom.ofInjective inj).trans
    (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom (n : ℤ))), fun a => ?_⟩
  change (zmultiplesHom ℤ (n : ℤ)) a = n * a
  simp [mul_comm]

/-- grp.zoo.false-no-group-is-isomorphic-to-a-proper-subgroup.witness -/
theorem proper_copy :
    (∃ e : ℤ ≃+ AddSubgroup.zmultiples (2 : ℤ), ∀ a, (e a : ℤ) = 2 * a) ∧
    (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) ∧ AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ ∧
    (∀ n : ℕ, 1 ≤ n → Nonempty (ℤ ≃+ AddSubgroup.zmultiples (n : ℤ))) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H ≠ ⊤ → IsEmpty (G ≃* H)) := by
  have two := zIso 2 (by norm_num)
  have one : (1 : ℤ) ∉ AddSubgroup.zmultiples (2 : ℤ) := by
    rw [Int.mem_zmultiples_iff]
    decide
  have ne : AddSubgroup.zmultiples (2 : ℤ) ≠ ⊤ := fun h => one (h ▸ AddSubgroup.mem_top _)
  refine ⟨by simpa using two, one, ne, fun n hn => ⟨(zIso n hn).choose⟩, fun claim => ?_⟩
  have ne' : AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) ≠ ⊤ := by
    intro h
    exact one (show Multiplicative.ofAdd (1 : ℤ) ∈
      AddSubgroup.toSubgroup (AddSubgroup.zmultiples (2 : ℤ)) from h ▸ Subgroup.mem_top _)
  obtain ⟨e, -⟩ := two
  exact (claim (Multiplicative ℤ) _ ne').false (AddEquiv.toMultiplicative e)

/-! ### Semidirect products of cyclic groups -/

def unitAut (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod n) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by
    ext x
    simp
  map_mul' u v := by
    ext x
    simp [mul_assoc]

lemma unitAut_apply (n : ℕ) (u : (ZMod n)ˣ) (x : Multiplicative (ZMod n)) :
    unitAut n u x = Multiplicative.ofAdd ((u : ZMod n) * x.toAdd) := rfl

lemma unitAut_injective (n : ℕ) : Function.Injective (unitAut n) := by
  intro u v h
  have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod n))
  simp only [unitAut_apply, toAdd_ofAdd, mul_one] at this
  exact Units.ext (Multiplicative.ofAdd.injective this)

def powHom (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1) :
    Multiplicative (ZMod m) →* (ZMod n)ˣ where
  toFun k := u ^ k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ h).symm

def act (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1) :
    Multiplicative (ZMod m) →* MulAut (Multiplicative (ZMod n)) :=
  (unitAut n).comp (powHom n m u h)

abbrev S (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1) :=
  SemidirectProduct (Multiplicative (ZMod n)) (Multiplicative (ZMod m)) (act n m u h)

instance (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1) : DecidableEq (S n m u h) :=
  SemidirectProduct.equivProd.decidableEq

instance (n m : ℕ) [NeZero n] [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1) :
    Fintype (S n m u h) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

lemma range_act (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1)
    (gen : powHom n m u h (Multiplicative.ofAdd 1) = u) :
    (act n m u h).range = zpowers (unitAut n u) := by
  apply le_antisymm
  · rintro _ ⟨k, rfl⟩
    change unitAut n (u ^ k.toAdd.val) ∈ _
    rw [map_pow]
    exact Subgroup.npow_mem_zpowers _ _
  · rw [zpowers_le]
    exact ⟨Multiplicative.ofAdd 1, congrArg (unitAut n) gen⟩

lemma card_range_act (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1)
    (gen : powHom n m u h (Multiplicative.ofAdd 1) = u) :
    Nat.card (act n m u h).range = orderOf u := by
  rw [range_act n m u h gen, Nat.card_zpowers, orderOf_injective _ (unitAut_injective n)]

lemma act_ne_one (n m : ℕ) [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1)
    (gen : powHom n m u h (Multiplicative.ofAdd 1) = u) (hu : u ≠ 1) :
    act n m u h ≠ 1 := by
  intro e
  have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
  change unitAut n (powHom n m u h (Multiplicative.ofAdd 1)) = 1 at this
  rw [gen, ← map_one (unitAut n)] at this
  exact hu (unitAut_injective n this)

/-- The unit `k` of `ZMod n` with inverse `l`. -/
abbrev U (n : ℕ) (k l : ZMod n) (h : k * l = 1 := by decide) (h' : l * k = 1 := by decide) :
    (ZMod n)ˣ := ⟨k, l, h, h'⟩

/-! ### C₅ ⋊ C₄ and C₂ on C₈ -/

abbrev u2 : (ZMod 5)ˣ := U 5 2 3
abbrev u3 : (ZMod 5)ˣ := U 5 3 2
abbrev u4 : (ZMod 5)ˣ := U 5 4 4
lemma h2 : u2 ^ 4 = 1 := by decide
lemma h3 : u3 ^ 4 = 1 := by decide
lemma h4 : u4 ^ 4 = 1 := by decide
abbrev F2 := S 5 4 u2 h2
abbrev F3 := S 5 4 u3 h3
abbrev F4 := S 5 4 u4 h4

abbrev v3 : (ZMod 8)ˣ := U 8 3 3
abbrev v5 : (ZMod 8)ˣ := U 8 5 5
abbrev v7 : (ZMod 8)ˣ := U 8 7 7
lemma k3 : v3 ^ 2 = 1 := by decide
lemma k5 : v5 ^ 2 = 1 := by decide
lemma k7 : v7 ^ 2 = 1 := by decide

lemma centre2 : Nat.card (center F2) = 1 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma centre4 : Nat.card (center F4) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma not_iso_24 : IsEmpty (F2 ≃* F4) := by
  refine ⟨fun e => ?_⟩
  have := Nat.card_congr (Subgroup.centerCongr e).toEquiv
  rw [centre2, centre4] at this
  omega

lemma iso23 : Nonempty (F2 ≃* F3) := by
  let f : F2 → F3 := fun x => ⟨x.left, x.right ^ 3⟩
  have hm : ∀ x y, f (x * y) = f x * f y := by decide +kernel
  have hi : Function.Injective f := by
    unfold Function.Injective
    decide +kernel
  have hc : Fintype.card F2 = Fintype.card F3 := by decide +kernel
  exact ⟨MulEquiv.mk' (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, hc⟩)) hm⟩

lemma iso_dic : Nonempty (F4 ≃* QuaternionGroup 5) := by
  let f : F4 → QuaternionGroup 5 := fun x =>
    QuaternionGroup.a (2 * (x.left.toAdd.val : ZMod 10)) *
      QuaternionGroup.xa 0 ^ x.right.toAdd.val
  have hm : ∀ x y, f (x * y) = f x * f y := by decide +kernel
  have hi : Function.Injective f := by
    unfold Function.Injective
    decide +kernel
  have hc : Fintype.card F4 = Fintype.card (QuaternionGroup 5) := by decide +kernel
  exact ⟨MulEquiv.mk' (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, hc⟩)) hm⟩

lemma iso_d8 : Nonempty (S 8 2 v7 k7 ≃* DihedralGroup 8) := by
  let f : S 8 2 v7 k7 → DihedralGroup 8 := fun x =>
    DihedralGroup.r x.left.toAdd * DihedralGroup.sr 0 ^ x.right.toAdd.val
  have hm : ∀ x y, f (x * y) = f x * f y := by decide +kernel
  have hi : Function.Injective f := by
    unfold Function.Injective
    decide +kernel
  have hc : Fintype.card (S 8 2 v7 k7) = Fintype.card (DihedralGroup 8) := by decide +kernel
  exact ⟨MulEquiv.mk' (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi, hc⟩)) hm⟩

lemma orderOf_two_pow {G : Type*} [Monoid G] (x : G) (k : ℕ) :
    orderOf x = 2 ^ (k + 1) ↔ ¬ x ^ 2 ^ k = 1 ∧ x ^ 2 ^ (k + 1) = 1 := by
  constructor
  · intro h
    refine ⟨fun e => ?_, h ▸ pow_orderOf_eq_one x⟩
    have := Nat.le_of_dvd (by positivity) (orderOf_dvd_of_pow_eq_one e)
    rw [h, pow_succ] at this
    have : 0 < 2 ^ k := by positivity
    omega
  · rintro ⟨a, b⟩
    exact orderOf_eq_prime_pow a b

def counts (G : Type) [Monoid G] (a b c d : ℕ) : Prop :=
  Nat.card {x : G // orderOf x = 1} = a ∧ Nat.card {x : G // orderOf x = 2} = b ∧
  Nat.card {x : G // orderOf x = 4} = c ∧ Nat.card {x : G // orderOf x = 8} = d

lemma counts_of (G : Type) [Monoid G] [Fintype G] [DecidableEq G] (a b c d : ℕ)
    (ha : Fintype.card {x : G // x = 1} = a)
    (hb : Fintype.card {x : G // ¬ x ^ 1 = 1 ∧ x ^ 2 = 1} = b)
    (hc : Fintype.card {x : G // ¬ x ^ 2 = 1 ∧ x ^ 4 = 1} = c)
    (hd : Fintype.card {x : G // ¬ x ^ 4 = 1 ∧ x ^ 8 = 1} = d) : counts G a b c d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_eq_one_iff)
  · rw [← hb, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_two_pow x 0)
  · rw [← hc, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_two_pow x 1)
  · rw [← hd, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => orderOf_two_pow x 2)

lemma counts3 : counts (S 8 2 v3 k3) 1 5 6 4 :=
  counts_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
lemma counts5 : counts (S 8 2 v5 k5) 1 3 4 8 :=
  counts_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
lemma counts7 : counts (S 8 2 v7 k7) 1 9 2 4 :=
  counts_of _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma not_iso_counts {G H : Type} [Monoid G] [Monoid H] {a b c d a' b' c' d' : ℕ}
    (hG : counts G a b c d) (hH : counts H a' b' c' d') (ne : b ≠ b') : IsEmpty (G ≃* H) := by
  refine ⟨fun e => ne ?_⟩
  rw [← hG.2.1, ← hH.2.1]
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
  change orderOf x = 2 ↔ orderOf (e x) = 2
  rw [MulEquiv.orderOf_eq]

lemma aut8 (e : MulAut (Multiplicative (ZMod 8))) : ∃ u : (ZMod 8)ˣ, e = unitAut 8 u := by
  have key : ∀ (f : Multiplicative (ZMod 8) ≃* Multiplicative (ZMod 8)) x,
      f x = Multiplicative.ofAdd ((f (Multiplicative.ofAdd 1)).toAdd * x.toAdd) := by
    intro f x
    have hx : x = Multiplicative.ofAdd (1 : ZMod 8) ^ x.toAdd.val := by
      rw [← ofAdd_nsmul]
      simp
    conv_lhs => rw [hx, map_pow]
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  set a := (e (Multiplicative.ofAdd 1)).toAdd with ha
  set b := (e.symm (Multiplicative.ofAdd 1)).toAdd with hb
  have ab : a * b = 1 := by
    have := key e (e.symm (Multiplicative.ofAdd 1))
    rw [e.apply_symm_apply] at this
    exact (Multiplicative.ofAdd.injective this).symm
  refine ⟨⟨a, b, ab, mul_comm a b ▸ ab⟩, ?_⟩
  ext x
  exact congrArg _ (key e x)

lemma moves (N H : Type*) [Group N] [Group H] (φ : H →* MulAut N) (α : MulAut H) (β : MulAut N) :
    Nat.card ((MulAut.conj β).toMonoidHom.comp (φ.comp α.toMonoidHom)).range =
      Nat.card φ.range := by
  rw [MonoidHom.range_comp, Subgroup.card_map_of_injective (MulAut.conj β).injective,
    MonoidHom.range_comp, MonoidHom.range_eq_top.mpr α.surjective, ← MonoidHom.range_eq_map]

/-- grp.zoo.false-nontrivial-semidirect-products-of-same-factors-are-isomorphic.witness -/
theorem two_semidirect :
    -- the two actions of C₄ on C₅ and their products
    (act 5 4 u2 h2 ≠ 1 ∧ act 5 4 u4 h4 ≠ 1 ∧
      (∀ x, act 5 4 u4 h4 (Multiplicative.ofAdd 1) x = x⁻¹) ∧
      Nat.card (center F2) = 1 ∧ Nat.card (center F4) = 2 ∧ IsEmpty (F2 ≃* F4) ∧
      Nonempty (F4 ≃* QuaternionGroup 5)) ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ ψ : H →* MulAut N), φ ≠ 1 → ψ ≠ 1 →
        Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) ∧
    -- the two moves keep the size of the image
    (∀ (N H : Type*) [Group N] [Group H] (φ : H →* MulAut N) (α : MulAut H) (β : MulAut N),
      Nat.card ((MulAut.conj β).toMonoidHom.comp (φ.comp α.toMonoidHom)).range =
        Nat.card φ.range) ∧
    Nat.card (act 5 4 u2 h2).range = 4 ∧ Nat.card (act 5 4 u4 h4).range = 2 ∧
    (¬ ∃ (α : MulAut (Multiplicative (ZMod 4))) (β : MulAut (Multiplicative (ZMod 5))),
      (MulAut.conj β).toMonoidHom.comp ((act 5 4 u2 h2).comp α.toMonoidHom) = act 5 4 u4 h4) ∧
    -- cyclic acting group, conjugate (or equal) images
    (∀ (N H : Type*) [Group N] [Group H] [Finite H] [IsCyclic H] (φ ψ : H →* MulAut N)
      (α : MulAut N), φ.range.map (MulAut.conj α).toMonoidHom = ψ.range →
        Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) ∧
    -- the two faithful actions of C₄ on C₅
    (act 5 4 u2 h2).range = (act 5 4 u3 h3).range ∧ Nonempty (F2 ≃* F3) ∧
    -- images of the same size are not enough
    ((∀ e : MulAut (Multiplicative (ZMod 8)),
        e = unitAut 8 1 ∨ e = unitAut 8 v3 ∨ e = unitAut 8 v5 ∨ e = unitAut 8 v7) ∧
      v3 ^ 2 = 1 ∧ v5 ^ 2 = 1 ∧ v7 ^ 2 = 1 ∧
      (∀ e f : MulAut (Multiplicative (ZMod 8)), e * f = f * e) ∧
      (∀ φ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 8)), φ ≠ 1 →
        φ = act 8 2 v3 k3 ∨ φ = act 8 2 v5 k5 ∨ φ = act 8 2 v7 k7) ∧
      act 8 2 v3 k3 ≠ 1 ∧ act 8 2 v5 k5 ≠ 1 ∧ act 8 2 v7 k7 ≠ 1 ∧
      Nat.card (act 8 2 v3 k3).range = 2 ∧ Nat.card (act 8 2 v5 k5).range = 2 ∧
      Nat.card (act 8 2 v7 k7).range = 2 ∧
      (act 8 2 v3 k3).range ≠ (act 8 2 v5 k5).range ∧
      (act 8 2 v3 k3).range ≠ (act 8 2 v7 k7).range ∧
      (act 8 2 v5 k5).range ≠ (act 8 2 v7 k7).range ∧
      (∀ (β : MulAut (Multiplicative (ZMod 8)))
        (K : Subgroup (MulAut (Multiplicative (ZMod 8)))),
        K.map (MulAut.conj β).toMonoidHom = K) ∧
      IsEmpty (S 8 2 v3 k3 ≃* S 8 2 v5 k5) ∧ IsEmpty (S 8 2 v3 k3 ≃* S 8 2 v7 k7) ∧
      IsEmpty (S 8 2 v5 k5 ≃* S 8 2 v7 k7) ∧
      counts (S 8 2 v3 k3) 1 5 6 4 ∧ counts (S 8 2 v5 k5) 1 3 4 8 ∧
      counts (S 8 2 v7 k7) 1 9 2 4 ∧ Nonempty (S 8 2 v7 k7 ≃* DihedralGroup 8)) := by
  have g2 : powHom 5 4 u2 h2 (Multiplicative.ofAdd 1) = u2 := by decide
  have g3 : powHom 5 4 u3 h3 (Multiplicative.ofAdd 1) = u3 := by decide
  have g4 : powHom 5 4 u4 h4 (Multiplicative.ofAdd 1) = u4 := by decide
  have l3 : powHom 8 2 v3 k3 (Multiplicative.ofAdd 1) = v3 := by decide
  have l5 : powHom 8 2 v5 k5 (Multiplicative.ofAdd 1) = v5 := by decide
  have l7 : powHom 8 2 v7 k7 (Multiplicative.ofAdd 1) = v7 := by decide
  have n2 := act_ne_one 5 4 u2 h2 g2 (by decide)
  have n4 := act_ne_one 5 4 u4 h4 g4 (by decide)
  have o2 : orderOf u2 = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have o4 : orderOf u4 = 2 := orderOf_eq_prime (by decide) (by decide)
  have c2 := (card_range_act 5 4 u2 h2 g2).trans o2
  have c4 := (card_range_act 5 4 u4 h4 g4).trans o4
  have aut : ∀ e : MulAut (Multiplicative (ZMod 8)),
      e = unitAut 8 1 ∨ e = unitAut 8 v3 ∨ e = unitAut 8 v5 ∨ e = unitAut 8 v7 := by
    intro e
    obtain ⟨u, rfl⟩ := aut8 e
    have : ∀ u : (ZMod 8)ˣ, u = 1 ∨ u = v3 ∨ u = v5 ∨ u = v7 := by decide
    rcases this u with h | h | h | h <;> simp [h]
  have comm : ∀ e f : MulAut (Multiplicative (ZMod 8)), e * f = f * e := by
    intro e f
    obtain ⟨u, rfl⟩ := aut8 e
    obtain ⟨v, rfl⟩ := aut8 f
    rw [← map_mul, ← map_mul, mul_comm]
  have ov : ∀ v : (ZMod 8)ˣ, v ^ 2 = 1 → v ≠ 1 → orderOf v = 2 := fun v a b =>
    orderOf_eq_prime a b
  have r3 := (card_range_act 8 2 v3 k3 l3).trans (ov _ k3 (by decide))
  have r5 := (card_range_act 8 2 v5 k5 l5).trans (ov _ k5 (by decide))
  have r7 := (card_range_act 8 2 v7 k7 l7).trans (ov _ k7 (by decide))
  have diff : ∀ (a b : (ZMod 8)ˣ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1),
      powHom 8 2 a ha (Multiplicative.ofAdd 1) = a →
      (∀ k, powHom 8 2 b hb k ≠ a) → (act 8 2 a ha).range ≠ (act 8 2 b hb).range := by
    intro a b ha hb gen no eq
    have : unitAut 8 a ∈ (act 8 2 b hb).range :=
      eq ▸ ⟨Multiplicative.ofAdd 1, congrArg (unitAut 8) gen⟩
    obtain ⟨k, hk⟩ := this
    exact no k (unitAut_injective 8 hk)
  refine ⟨⟨n2, n4, ?_, centre2, centre4, not_iso_24, iso_dic⟩, ?_, moves, c2, c4, ?_, ?_, ?_,
    iso23, aut, k3, k5, k7, comm, ?_, act_ne_one 8 2 v3 k3 l3 (by decide),
    act_ne_one 8 2 v5 k5 l5 (by decide), act_ne_one 8 2 v7 k7 l7 (by decide), r3, r5, r7,
    diff _ _ k3 k5 l3 (by decide), diff _ _ k3 k7 l3 (by decide),
    diff _ _ k5 k7 l5 (by decide), ?_, not_iso_counts counts3 counts5 (by decide),
    not_iso_counts counts3 counts7 (by decide), not_iso_counts counts5 counts7 (by decide),
    counts3, counts5, counts7, iso_d8⟩
  · have : ∀ x : Multiplicative (ZMod 5),
        act 5 4 u4 h4 (Multiplicative.ofAdd 1) x = x⁻¹ := by decide
    exact this
  · intro claim
    obtain ⟨e⟩ := claim (Multiplicative (ZMod 5)) (Multiplicative (ZMod 4)) _ _ n2 n4
    exact not_iso_24.false e
  · rintro ⟨α, β, h⟩
    have := moves _ _ (act 5 4 u2 h2) α β
    rw [h, c2, c4] at this
    omega
  · intro N H _ _ _ _ φ ψ α h
    obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
    obtain ⟨-, k, -, -, e, -⟩ :=
      Arche.Lessons.Astra.ProductsSemidirectIsomorphismCriterion1.Cyclic.finite_change
        φ ψ x ((eq_top_iff' _).mpr hx) α h
    exact ⟨e⟩
  · rw [range_act 5 4 u2 h2 g2, range_act 5 4 u3 h3 g3]
    have a : u2 ^ 3 = u3 := by decide
    have b : u3 ^ 3 = u2 := by decide
    apply le_antisymm
    · rw [zpowers_le, ← b, map_pow]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [zpowers_le, ← a, map_pow]
      exact Subgroup.npow_mem_zpowers _ _
  · intro φ hφ
    have det : ∀ ψ χ : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 8)),
        ψ (Multiplicative.ofAdd 1) = χ (Multiplicative.ofAdd 1) → ψ = χ := by
      intro ψ χ h
      refine MonoidHom.ext fun k => ?_
      have : ∀ k : Multiplicative (ZMod 2), k = 1 ∨ k = Multiplicative.ofAdd 1 := by decide
      rcases this k with rfl | rfl
      · simp
      · exact h
    have img : ∀ (v : (ZMod 8)ˣ) (hv : v ^ 2 = 1),
        powHom 8 2 v hv (Multiplicative.ofAdd 1) = v →
        φ (Multiplicative.ofAdd 1) = unitAut 8 v → φ = act 8 2 v hv := fun v hv g h =>
      det _ _ (h.trans (congrArg (unitAut 8) g).symm)
    rcases aut (φ (Multiplicative.ofAdd 1)) with h | h | h | h
    · exact absurd (det φ 1 (by rw [h, map_one]; rfl)) hφ
    · exact Or.inl (img _ k3 l3 h)
    · exact Or.inr (Or.inl (img _ k5 l5 h))
    · exact Or.inr (Or.inr (img _ k7 l7 h))
  · intro β K
    have : (MulAut.conj β).toMonoidHom = MonoidHom.id _ := by
      refine MonoidHom.ext fun x => ?_
      change β * x * β⁻¹ = x
      rw [comm β x, mul_inv_cancel_right]
    rw [this, Subgroup.map_id]

/-! ### Normality in D₄ -/

abbrev D := DihedralGroup 4

def K1 : Subgroup D where
  carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide
  inv_mem' := by
    intro a
    revert a
    simp only [Set.mem_ofPred_eq]
    decide

instance : DecidablePred (· ∈ K1) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2))

def Ss : Subgroup D where
  carrier := {x | x = .r 0 ∨ x = .sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro a b ha hb
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide
  inv_mem' := by
    intro a
    revert a
    simp only [Set.mem_ofPred_eq]
    decide

instance : DecidablePred (· ∈ Ss) := fun x =>
  inferInstanceAs (Decidable (x = .r 0 ∨ x = .sr 0))

lemma Ss_eq : Ss = zpowers (DihedralGroup.sr 0 : D) := by
  apply le_antisymm
  · rintro x (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
  · rw [zpowers_le]
    exact Or.inr rfl

lemma K1_normal : K1.Normal := by
  refine ⟨fun n hn g => ?_⟩
  revert n g
  decide

/-- grp.zoo.false-normal-in-normal-is-normal.witness -/
theorem normal_not_transitive :
    Ss = zpowers (DihedralGroup.sr 0 : D) ∧ Ss ≤ K1 ∧ (Ss.subgroupOf K1).Normal ∧ K1.Normal ∧
    ¬ Ss.Normal ∧
    ¬ (∀ (G : Type) [Group G] (K : Subgroup G), K.Normal → ∀ L : Subgroup K, L.Normal →
      (L.map K.subtype).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ K : Subgroup G, K.Normal →
      ∀ L : Subgroup K, L.Normal → (L.map K.subtype).Normal) ∧
    Nat.card D = 8 ∧ (.r 1 : D) ∉ K1 ∧ (∀ a b : K1, a * b = b * a) ∧
    (.r 1 : D) * .sr 0 * (.r 1)⁻¹ = .sr 0 * .r 2 ∧ (.sr 0 * .r 2 : D) = .r 2 * .sr 0 ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G) [K.Normal] (L : Subgroup K) [L.Characteristic],
      (L.map K.subtype).Normal) := by
  have le : Ss ≤ K1 := by
    rintro x (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  have ab : ∀ a b : K1, a * b = b * a := by
    unfold K1
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    change a * b = b * a
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  have sn : (Ss.subgroupOf K1).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [ab g n, mul_inv_cancel_right]
    exact hn
  have nn : ¬ Ss.Normal := by
    intro h
    have := h.conj_mem (.sr 0) (Or.inr rfl) (.r 1)
    revert this
    decide
  have mapeq : (Ss.subgroupOf K1).map K1.subtype = Ss := by
    rw [Subgroup.map_subgroupOf_eq_of_le le]
  refine ⟨Ss_eq, le, sn, K1_normal, nn, fun claim => ?_, ?_, ?_, by decide, ab, by decide,
    by decide, ?_⟩
  · exact nn (mapeq ▸ claim D K1 K1_normal _ sn)
  · intro G _ _ small K hK L hL
    by_cases top : K = ⊤
    · exact hL.map K.subtype (fun g => ⟨⟨g, top ▸ mem_top g⟩, rfl⟩)
    by_cases bot : L = ⊥
    · rw [bot, Subgroup.map_bot]
      infer_instance
    by_cases full : L = ⊤
    · rw [full, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact hK
    exfalso
    have a : 1 < Nat.card L := (Subgroup.one_lt_card_iff_ne_bot L).mpr bot
    have b : 1 < L.index := Subgroup.one_lt_index_of_ne_top full
    have c : 1 < K.index := Subgroup.one_lt_index_of_ne_top top
    have e1 := Subgroup.card_mul_index L
    have e2 := Subgroup.card_mul_index K
    have : 2 * 2 * 2 ≤ Nat.card L * L.index * K.index :=
      Nat.mul_le_mul (Nat.mul_le_mul a b) c
    rw [e1, e2] at this
    omega
  · rw [Nat.card_eq_fintype_card]
    rfl
  · intro G _ K _ L _
    infer_instance

/-! ### A normal subgroup of prime order need not be central -/

abbrev w2 : (ZMod 7)ˣ := U 7 2 4
lemma m2 : w2 ^ 3 = 1 := by decide
abbrev C73 := S 7 3 w2 m2

/-- grp.zoo.false-normal-subgroup-of-prime-order-is-central.witness -/
theorem prime_order_not_central :
    -- C₇ ⋊ C₃
    ((SemidirectProduct.inl : _ →* C73).range.Normal ∧
      Nat.card (SemidirectProduct.inl : _ →* C73).range = 7 ∧ center C73 = ⊥ ∧
      Nat.card C73 = 21) ∧
    -- the translations of F₂₀
    ((SemidirectProduct.inl : _ →* F2).range.Normal ∧
      Nat.card (SemidirectProduct.inl : _ →* F2).range = 5 ∧
      ¬ (SemidirectProduct.inl : _ →* F2).range ≤ center F2) ∧
    ¬ (∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → (Nat.card N).Prime → N ≤ center G) ∧
    -- the conjugation action
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal],
      N ≤ center G ↔ (MulAut.conjNormal : G →* MulAut N) = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ), p.Prime →
      Nat.card N = p →
      Nat.card (MulAut N) = p - 1 ∧
      Nat.card (MulAut.conjNormal : G →* MulAut N).range ∣ Nat.card G ∧
      Nat.card (MulAut.conjNormal : G →* MulAut N).range ∣ p - 1 ∧
      (p = (Nat.card G).minFac → Nat.gcd (Nat.card G) (p - 1) = 1)) ∧
    Nat.gcd 21 (7 - 1) = 3 ∧
    -- the image in the group of order 21
    (∀ g : C73, ∃ c ∈ ({1, 2, 4} : Finset (ZMod 7)), ∀ n : Multiplicative (ZMod 7),
      g * SemidirectProduct.inl n * g⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (c * n.toAdd))) ∧
    (∀ c ∈ ({1, 2, 4} : Finset (ZMod 7)), ∃ g : C73, ∀ n : Multiplicative (ZMod 7),
      g * SemidirectProduct.inl n * g⁻¹ =
        SemidirectProduct.inl (Multiplicative.ofAdd (c * n.toAdd))) := by
  have normal : ∀ {n m : ℕ} [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1),
      (SemidirectProduct.inl : _ →* S n m u h).range.Normal := by
    intro n m _ u h
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have card : ∀ {n m : ℕ} [NeZero m] (u : (ZMod n)ˣ) (h : u ^ m = 1),
      Nat.card (SemidirectProduct.inl : _ →* S n m u h).range = n := by
    intro n m _ u h
    rw [← Nat.card_congr (MonoidHom.ofInjective
      (SemidirectProduct.inl_injective (φ := act n m u h))).toEquiv]
    exact Nat.card_zmod n
  have triv : center C73 = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [mem_bot]
    rw [mem_center_iff] at hz
    revert hz
    revert z
    decide +kernel
  have out : ¬ (SemidirectProduct.inl : _ →* F2).range ≤ center F2 := by
    intro h
    have := h ⟨Multiplicative.ofAdd 1, rfl⟩
    rw [mem_center_iff] at this
    revert this
    decide +kernel
  refine ⟨⟨normal _ _, card _ _, triv, ?_⟩, ⟨normal _ _, card _ _, out⟩, ?_, ?_, ?_, by decide,
    by decide +kernel, by decide +kernel⟩
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · intro claim
    exact out (claim F2 _ (normal _ _) (by rw [card]; norm_num))
  · intro G _ N _
    constructor
    · intro h
      refine MonoidHom.ext fun g => MulEquiv.ext fun n => Subtype.ext ?_
      change g * n * g⁻¹ = n
      rw [mem_center_iff.mp (h n.2) g, mul_inv_cancel_right]
    · intro h n hn
      rw [mem_center_iff]
      intro g
      have := congrArg (Subtype.val) (DFunLike.congr_fun (DFunLike.congr_fun h g) ⟨n, hn⟩)
      change g * n * g⁻¹ = n at this
      exact mul_inv_eq_iff_eq_mul.mp this
  · intro G _ _ N _ p hp hN
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic N := isCyclic_of_prime_card hN
    have aut : Nat.card (MulAut N) = p - 1 := by
      rw [Nat.card_congr (IsCyclic.mulAutMulEquiv N).toEquiv, hN, Nat.card_eq_fintype_card,
        ZMod.card_units]
    refine ⟨aut, Subgroup.card_range_dvd _, aut ▸ Subgroup.card_subgroup_dvd_card _, fun small => ?_⟩
    by_contra ne
    obtain ⟨q, hq, dvd⟩ := Nat.exists_prime_and_dvd ne
    have a := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd.trans (Nat.gcd_dvd_right _ _))
    have b := Nat.minFac_le_of_dvd hq.two_le (dvd.trans (Nat.gcd_dvd_left _ _))
    have := hp.two_le
    omega

/-! ### Normal subgroups of dihedral groups -/

lemma K1_index : K1.index = 2 ∧ Nat.card K1 = 4 := by
  have c : Nat.card K1 = 4 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have := Subgroup.card_mul_index K1
  rw [c, DihedralGroup.nat_card] at this
  exact ⟨by omega, c⟩

lemma dn_general (n : ℕ) (hn : 0 < n) (even : Even n) :
    (∀ a : ZMod n, {x : DihedralGroup n | IsConj (.sr a) x}.ncard = n / 2) ∧
    (∀ (a : ZMod n) (x y : DihedralGroup n), IsConj (.sr a) x → IsConj (.sr a) y →
      ∃ i : ℤ, x * y = .r ((2 * i : ℤ) : ZMod n)) ∧
    zpowers (.r 2 : DihedralGroup n) ≠ zpowers (.r 1) ∧
    normalClosure {(.sr 0 : DihedralGroup n)} = Subgroup.closure {(.r 2 : DihedralGroup n), .sr 0} ∧
    (Subgroup.closure {(.r 2 : DihedralGroup n), .sr 0}).index = 2 ∧
    normalClosure {(.sr 0 : DihedralGroup n)} ≠ ⊤ := by
  have : NeZero n := ⟨hn.ne'⟩
  have two : 2 ∣ n := even.two_dvd
  have cls : ∀ (a : ZMod n) (x : DihedralGroup n),
      IsConj (.sr a) x ↔ ∃ k : ZMod n, x = .sr (a + 2 * k) := by
    intro a x
    rw [isConj_iff]
    constructor
    · rintro ⟨c, rfl⟩
      rcases c with k | k
      · refine ⟨-k, ?_⟩
        simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1
        ring
      · refine ⟨k - a, ?_⟩
        simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
        congr 1
        ring
    · rintro ⟨k, rfl⟩
      refine ⟨.r (-k), ?_⟩
      simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1
      ring
  have size : ∀ a : ZMod n, {x : DihedralGroup n | IsConj (.sr a) x}.ncard = n / 2 := by
    intro a
    have e : {x : DihedralGroup n | IsConj (.sr a) x} =
        (fun j => DihedralGroup.sr (a + j)) ''
          (AddSubgroup.zmultiples (2 : ZMod n) : Set (ZMod n)) := by
      ext x
      change IsConj (.sr a) x ↔ _
      rw [cls]
      constructor
      · rintro ⟨k, rfl⟩
        refine ⟨2 * k, ?_, rfl⟩
        obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
        exact ⟨j, by simp [mul_comm]⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, by simp [mul_comm]⟩
    rw [e, Set.ncard_image_of_injective _
        (fun b c h => add_left_cancel (DihedralGroup.sr.inj h)), ← Nat.card_coe_set_eq]
    change Nat.card (AddSubgroup.zmultiples (2 : ZMod n)) = n / 2
    rw [Nat.card_zmultiples]
    have := ZMod.addOrderOf_coe 2 hn.ne'
    rw [Nat.cast_ofNat] at this
    rw [this, Nat.gcd_eq_right two]
  let c := ZMod.castHom two (ZMod 2)
  have neg : ∀ a : ZMod 2, -a = a := by decide
  let χ : DihedralGroup n →* Multiplicative (ZMod 2) :=
    MonoidHom.mk' (fun x => match x with
      | .r i => Multiplicative.ofAdd (c i)
      | .sr i => Multiplicative.ofAdd (c i)) (by
      rintro (i | i) (j | j) <;>
        simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
          DihedralGroup.sr_mul_sr, ← ofAdd_add, map_add, map_sub] <;>
        congr 1 <;> simp only [sub_eq_add_neg, neg, add_comm])
  have c2 : c 2 = 0 := by
    rw [map_ofNat]
    decide
  have c1 : c 1 ≠ 0 := by
    rw [map_one]
    decide
  have ne : zpowers (.r 2 : DihedralGroup n) ≠ zpowers (.r 1) := by
    intro h
    have m : (.r 1 : DihedralGroup n) ∈ zpowers (.r 2) := h ▸ mem_zpowers _
    have le : zpowers (.r 2 : DihedralGroup n) ≤ χ.ker := by
      rw [zpowers_le, MonoidHom.mem_ker]
      exact congrArg Multiplicative.ofAdd c2
    have := MonoidHom.mem_ker.mp (le m)
    exact c1 (Multiplicative.ofAdd.injective this)
  have idx : χ.ker.index = 2 := by
    have surj : Function.Surjective χ := by
      intro y
      have : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
      rcases this y with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨.r 1, congrArg Multiplicative.ofAdd (map_one c)⟩
    rw [index_ker, MonoidHom.range_eq_top.mpr surj, card_top]
    simp
  have dbl : ∀ k : ZMod n, c k = 0 → ∃ j : ZMod n, k = 2 * j := by
    intro k hk
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective k
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    obtain ⟨j, rfl⟩ := hk
    exact ⟨j, by push_cast; ring⟩
  have gens : ({.r 2, .sr 0} : Set (DihedralGroup n)) ⊆ χ.ker := by
    rintro x (rfl | rfl)
    · exact congrArg Multiplicative.ofAdd c2
    · exact congrArg Multiplicative.ofAdd (map_zero c)
  have low : χ.ker ≤ closure {(.r 2 : DihedralGroup n), .sr 0} := by
    have r2 : ∀ j : ZMod n,
        (.r (2 * j) : DihedralGroup n) ∈ closure {(.r 2 : DihedralGroup n), .sr 0} := by
      intro j
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective j
      have : (.r (2 * (z : ZMod n)) : DihedralGroup n) = .r 2 ^ z := by
        rw [show (.r 2 : DihedralGroup n) = .r 1 ^ (2 : ℤ) by
          rw [DihedralGroup.r_one_zpow]; simp, ← zpow_mul, DihedralGroup.r_one_zpow]
        simp
      rw [this]
      exact zpow_mem (subset_closure (Or.inl rfl)) z
    rintro (k | k) hk
    · obtain ⟨j, rfl⟩ := dbl k (Multiplicative.ofAdd.injective hk)
      exact r2 j
    · obtain ⟨j, rfl⟩ := dbl k (Multiplicative.ofAdd.injective hk)
      have : (.sr (2 * j) : DihedralGroup n) = .sr 0 * .r (2 * j) := by simp
      rw [this]
      exact mul_mem (subset_closure (Or.inr rfl)) (r2 j)
  have clo : closure {(.r 2 : DihedralGroup n), .sr 0} = χ.ker :=
    le_antisymm ((closure_le _).mpr gens) low
  have nc : normalClosure {(.sr 0 : DihedralGroup n)} = χ.ker := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro x rfl
      exact gens (Or.inr rfl)
    · have s0 : (.sr 0 : DihedralGroup n) ∈ normalClosure {(.sr 0 : DihedralGroup n)} :=
        subset_normalClosure rfl
      have sj : ∀ j : ZMod n,
          (.sr (2 * j) : DihedralGroup n) ∈ normalClosure {(.sr 0 : DihedralGroup n)} := by
        intro j
        obtain ⟨g, hg⟩ := isConj_iff.mp ((cls 0 (.sr (2 * j))).mpr ⟨j, by rw [zero_add]⟩)
        rw [← hg]
        exact normalClosure_normal.conj_mem _ s0 g
      rintro (k | k) hk
      · obtain ⟨j, rfl⟩ := dbl k (Multiplicative.ofAdd.injective hk)
        have : (.r (2 * j) : DihedralGroup n) = .sr 0 * .sr (2 * j) := by simp
        rw [this]
        exact mul_mem s0 (sj j)
      · obtain ⟨j, rfl⟩ := dbl k (Multiplicative.ofAdd.injective hk)
        exact sj j
  refine ⟨size, ?_, ne, nc.trans clo.symm, clo ▸ idx, ?_⟩
  · intro d x y hx hy
    obtain ⟨a, rfl⟩ := (cls d x).mp hx
    obtain ⟨b, rfl⟩ := (cls d y).mp hy
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (b - a)
    refine ⟨z, ?_⟩
    rw [DihedralGroup.sr_mul_sr]
    push_cast
    rw [hz]
    congr 1
    ring
  · rw [nc]
    intro h
    rw [h, index_top] at idx
    omega

/-- grp.zoo.false-normal-subgroups-of-dn-lie-in-the-rotations.witness -/
theorem dn_reflection :
    (K1 : Set D) = {1, .r 2, .sr 0, .sr 0 * .r 2} ∧ K1.index = 2 ∧ K1.Normal ∧
    (.sr 0 : D) ∈ K1 ∧ (.sr 0 : D) ∉ zpowers (.r 1 : D) ∧
    ¬ (∀ (n : ℕ) [NeZero n] (N : Subgroup (DihedralGroup n)), N.Normal → N ≠ ⊤ →
      N ≤ zpowers (.r 1)) ∧
    (∀ n : ℕ, 0 < n → Even n →
      (∀ a : ZMod n, {x : DihedralGroup n | IsConj (.sr a) x}.ncard = n / 2) ∧
      (∀ (a : ZMod n) (x y : DihedralGroup n), IsConj (.sr a) x → IsConj (.sr a) y →
        ∃ i : ℤ, x * y = .r ((2 * i : ℤ) : ZMod n)) ∧
      zpowers (.r 2 : DihedralGroup n) ≠ zpowers (.r 1) ∧
      normalClosure {(.sr 0 : DihedralGroup n)} = Subgroup.closure {(.r 2 : DihedralGroup n), .sr 0} ∧
      (Subgroup.closure {(.r 2 : DihedralGroup n), .sr 0}).index = 2 ∧
      normalClosure {(.sr 0 : DihedralGroup n)} ≠ ⊤) := by
  have mem : (.sr 0 : D) ∈ K1 := Or.inr (Or.inr (Or.inl rfl))
  have not : (.sr 0 : D) ∉ zpowers (.r 1 : D) := by
    rintro ⟨k, hk⟩
    have : (.r 1 : D) ^ k = .r (k : ZMod 4) := DihedralGroup.r_one_zpow k
    change (.r 1 : D) ^ k = _ at hk
    rw [this] at hk
    cases hk
  refine ⟨?_, K1_index.1, K1_normal, mem, not, fun claim => ?_, dn_general⟩
  · ext x
    change (x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · have ne : K1 ≠ ⊤ := by
      intro h
      have := K1_index.1
      rw [h, index_top] at this
      omega
    exact not (claim 4 K1 K1_normal ne mem)

/-! ### Normal subgroups of equal order -/

/-- grp.zoo.false-normal-subgroups-of-equal-order-are-isomorphic.witness -/
theorem equal_order_not_iso :
    (zpowers (.r 1 : D)).Normal ∧ K1.Normal ∧
    (K1 : Set D) = {1, .r 2, .sr 0, .r 2 * .sr 0} ∧
    (zpowers (.r 1 : D)).index = 2 ∧ K1.index = 2 ∧
    Nat.card (zpowers (.r 1 : D)) = 4 ∧ Nat.card K1 = 4 ∧
    (∃ x : zpowers (.r 1 : D), orderOf x = 4) ∧ (∀ x : K1, orderOf x ≠ 4) ∧
    IsEmpty (zpowers (.r 1 : D) ≃* K1) ∧
    ¬ (∀ (G : Type) [Group G] (M N : Subgroup G), M.Normal → N.Normal → Nat.card M = Nat.card N →
      Nonempty (M ≃* N)) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), N.Normal → ∀ g : G,
      N.map (MulAut.conj g).toMonoidHom = N) ∧
    Nat.card D = 2 ^ 3 := by
  have o : orderOf (.r 1 : D) = 4 := DihedralGroup.orderOf_r_one
  have card : Nat.card (zpowers (.r 1 : D)) = 4 := by rw [Nat.card_zpowers, o]
  have idx : (zpowers (.r 1 : D)).index = 2 := by
    have := Subgroup.card_mul_index (zpowers (.r 1 : D))
    rw [card, DihedralGroup.nat_card] at this
    omega
  have normal : (zpowers (.r 1 : D)).Normal := normal_of_index_eq_two idx
  have big : ∃ x : zpowers (.r 1 : D), orderOf x = 4 :=
    ⟨⟨.r 1, mem_zpowers _⟩, by rw [Subgroup.orderOf_mk, o]⟩
  have small : ∀ x : K1, orderOf x ≠ 4 := by
    intro x h
    have two : x ^ 2 = 1 := by
      have : ∀ y : D, y ∈ K1 → y ^ 2 = 1 := by decide
      exact Subtype.ext (this x.1 x.2)
    have := orderOf_dvd_of_pow_eq_one two
    rw [h] at this
    omega
  have no : IsEmpty (zpowers (.r 1 : D) ≃* K1) := by
    refine ⟨fun e => ?_⟩
    obtain ⟨x, hx⟩ := big
    exact small (e x) (by rw [MulEquiv.orderOf_eq, hx])
  refine ⟨normal, K1_normal, ?_, idx, K1_index.1, card, K1_index.2, big, small, no,
    fun claim => ?_, ?_, ?_⟩
  · ext x
    change (x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2) ↔ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x
    decide
  · obtain ⟨e⟩ := claim D _ K1 normal K1_normal (card.trans K1_index.2.symm)
    exact no.false e
  · intro G _ N hN g
    ext x
    rw [mem_map_equiv]
    change g⁻¹ * x * g ∈ N ↔ x ∈ N
    constructor
    · intro h
      simpa [mul_assoc] using hN.conj_mem _ h g
    · intro h
      simpa using hN.conj_mem _ h g⁻¹
  · rw [DihedralGroup.nat_card]
    rfl

/-! ### Normal subgroups of symmetric groups -/

section Sn

open Equiv Equiv.Perm Arche.Lessons.CertFour.PermSmall.Shared

lemma centre_sn (n : ℕ) (hn : 3 ≤ n) : center (Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [mem_bot]
  by_contra ne
  obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    push Not at h
    exact ne (Equiv.ext h)
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, σ i} : Finset (Fin n)) := by
    apply Finset.exists_mem_notMem_of_card_lt_card (s := {i, σ i}) (t := Finset.univ) ?_ |>.imp
    · exact fun k h => h.2
    · rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Finset.card_le_two (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  have comm := DFunLike.congr_fun (mem_center_iff.mp hσ (swap (σ i) k)) i
  simp only [mul_apply] at comm
  rw [swap_apply_left, swap_apply_of_ne_of_ne hi.symm (Ne.symm hk.1)] at comm
  exact hk.2 comm

lemma meets (n : ℕ) (hn : 3 ≤ n) (N : Subgroup (Perm (Fin n))) [hN : N.Normal] (ne : N ≠ ⊥) :
    N ⊓ alternatingGroup (Fin n) ≠ ⊥ := by
  intro h
  apply ne
  have inj : ∀ a ∈ N, ∀ b ∈ N, sign a = sign b → a = b := by
    intro a ha b hb e
    have : a * b⁻¹ ∈ N ⊓ alternatingGroup (Fin n) :=
      Subgroup.mem_inf.mpr ⟨N.mul_mem ha (N.inv_mem hb),
        mem_alternatingGroup.mpr (by rw [map_mul, map_inv, e, mul_inv_cancel])⟩
    rw [h, mem_bot] at this
    exact mul_inv_eq_one.mp this
  rw [eq_bot_iff]
  intro x hx
  rw [mem_bot]
  have : x ∈ center (Perm (Fin n)) := by
    rw [mem_center_iff]
    intro g
    have e := inj (g * x * g⁻¹) (hN.conj_mem x hx g) x hx (by
      rw [map_mul, map_mul, map_inv, mul_comm (sign g), mul_inv_cancel_right])
    exact mul_inv_eq_iff_eq_mul.mp e
  rwa [centre_sn n hn, mem_bot] at this

lemma large (n : ℕ) (hn : 5 ≤ n) (N : Subgroup (Perm (Fin n))) [hN : N.Normal] (ne : N ≠ ⊥) :
    alternatingGroup (Fin n) ≤ N ∧ (N = alternatingGroup (Fin n) ∨ N = ⊤) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (α := Fin n) (by simpa using hn)
  have nb : N.subgroupOf (alternatingGroup (Fin n)) ≠ ⊥ := by
    rw [Ne, subgroupOf_eq_bot, disjoint_iff]
    exact meets n (by omega) N ne
  have le : alternatingGroup (Fin n) ≤ N := by
    have : (N.subgroupOf (alternatingGroup (Fin n))).Normal := Normal.subgroupOf hN _
    rcases simple.eq_bot_or_eq_top_of_normal (N.subgroupOf (alternatingGroup (Fin n)))
      with h | h
    · exact absurd h nb
    · exact subgroupOf_eq_top.mp h
  refine ⟨le, ?_⟩
  have two : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
  have dvd := index_dvd_of_le le
  rw [two] at dvd
  rcases (Nat.dvd_prime Nat.prime_two).mp dvd with h | h
  · exact Or.inr (index_eq_one.mp h)
  · left
    have a := Subgroup.card_mul_index N
    have b := Subgroup.card_mul_index (alternatingGroup (Fin n))
    rw [h] at a
    rw [two] at b
    exact (eq_of_le_of_card_ge le (by omega)).symm

/-- grp.zoo.false-normal-subgroups-of-sn-have-index-at-most-two.witness -/
theorem sn_klein :
    V.Normal ∧ Nat.card V = 4 ∧ V.index = 6 ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧ V ≠ alternatingGroup (Fin 4) ∧
    ¬ (∀ (n : ℕ) (N : Subgroup (Perm (Fin n))), N.Normal → N ≠ ⊥ → N ≠ ⊤ →
      N = alternatingGroup (Fin n)) ∧
    -- the action on the three splittings
    (Nat.card Pairing = 3 ∧ ∃ φ : Perm (Fin 4) →* Perm Pairing,
      (∀ g p, (φ g p).val = p.val.image fun s => s.image g) ∧ Function.Surjective φ ∧
      φ.ker = V) ∧
    -- the general argument and where it stops
    (∀ n, 3 ≤ n → center (Perm (Fin n)) = ⊥) ∧
    (∀ n, 3 ≤ n → ∀ N : Subgroup (Perm (Fin n)), N.Normal → N ≠ ⊥ →
      N ⊓ alternatingGroup (Fin n) ≠ ⊥) ∧
    (∀ n, 5 ≤ n → ∀ N : Subgroup (Perm (Fin n)), N.Normal → N ≠ ⊥ →
      alternatingGroup (Fin n) ≤ N ∧ (N = alternatingGroup (Fin n) ∨ N = ⊤)) ∧
    (¬ IsSimpleGroup (alternatingGroup (Fin 4)) ∧ V ≤ alternatingGroup (Fin 4) ∧
      (V.subgroupOf (alternatingGroup (Fin 4))).Normal ∧
      V ⊓ alternatingGroup (Fin 4) = V) := by
  obtain ⟨three, rule, onto, ker, -, normal, -⟩ :=
    Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings.certificate
  have cV : Nat.card V = 4 := card_V
  have iV : V.index = 6 := by
    have := Subgroup.card_mul_index V
    rw [cV, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 from rfl] at this
    omega
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    rfl
  have nb : V ≠ ⊥ := by
    intro h
    rw [h, card_bot] at cV
    omega
  have nt : V ≠ ⊤ := by
    intro h
    rw [h, index_top] at iV
    omega
  have na : V ≠ alternatingGroup (Fin 4) := by
    intro h
    rw [h, cA] at cV
    omega
  have le : V ≤ alternatingGroup (Fin 4) := by
    intro g hg
    rw [mem_alternatingGroup]
    rcases Arche.Lessons.CertFour.PermSmall.Shared.mem_V.mp hg with h|h|h|h <;> rw [h] <;> decide
  have vn : (V.subgroupOf (alternatingGroup (Fin 4))).Normal := Normal.subgroupOf normal _
  have ns : ¬ IsSimpleGroup (alternatingGroup (Fin 4)) := by
    intro h
    rcases vn.eq_bot_or_eq_top with e | e
    · rw [subgroupOf_eq_bot, disjoint_iff, inf_eq_left.mpr le] at e
      exact nb e
    · exact na (le_antisymm le (subgroupOf_eq_top.mp e))
  exact ⟨normal, cV, iV, nb, nt, na, fun claim => na (claim 4 V normal nb nt),
    ⟨three, _, rule, onto, ker⟩, centre_sn, fun n hn N _ ne => meets n hn N ne,
    fun n hn N _ ne => large n hn N ne, ns, le, vn, inf_eq_left.mpr le⟩

end Sn

end Arche.Lessons.Sol.L8.B4
