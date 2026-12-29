import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.General
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Index
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow

/-! Certificates for worked solutions on matrix groups over small fields. -/

namespace Arche.Lessons.Sol.L8.B24

open Matrix Subgroup
open scoped MatrixGroups

abbrev G3 := SL(2, ZMod 3)

lemma ord2 {A : Type*} [Group A] (x : A) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_iff

lemma ord8 {A : Type*} [Group A] (x : A) : orderOf x = 8 ↔ x ^ 8 = 1 ∧ x ^ 4 ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro h
    refine ⟨(congrArg (x ^ ·) h).symm.trans (pow_orderOf_eq_one x), fun h4 => ?_⟩
    have := orderOf_dvd_of_pow_eq_one h4
    rw [h] at this; omega
  · rintro ⟨h8, h4⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 2) h4 h8

lemma noiso {A B : Type*} [Group A] [Group B] (n : ℕ) (x : A) (hx : orderOf x = n)
    (h : ∀ y : B, orderOf y ≠ n) : ¬ Nonempty (A ≃* B) := by
  rintro ⟨e⟩
  exact h (e x) (by rw [MulEquiv.orderOf_eq, hx])

/-! ### Exercise 06 -/

abbrev C3 := Multiplicative (ZMod 3)
abbrev C8 := Multiplicative (ZMod 8)
abbrev Q8 := QuaternionGroup 2
abbrev Dic6 := QuaternionGroup 6

def φ : C8 →* MulAut C3 where
  toFun j := if j.toAdd.val % 2 = 0 then 1 else MulEquiv.inv C3
  map_one' := by rfl
  map_mul' a b := by
    apply MulEquiv.ext
    revert a b
    decide

abbrev E := C3 ⋊[φ] C8
instance : DecidableEq E := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right) SemidirectProduct.ext_iff.symm
instance : Fintype E := Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

def xE : E := SemidirectProduct.inl (Multiplicative.ofAdd 1)
def yE : E := SemidirectProduct.inr (Multiplicative.ofAdd 1)

lemma sl12 (g : G3) : orderOf g ≠ 12 := by
  intro h
  have h12 : g ^ 12 = 1 := (congrArg (g ^ ·) h).symm.trans (pow_orderOf_eq_one g)
  have t : ∀ g : G3, g ^ 12 = 1 → g ^ 4 = 1 ∨ g ^ 6 = 1 := by decide +kernel
  rcases t g h12 with h' | h' <;>
  · have := orderOf_dvd_of_pow_eq_one h'
    rw [h] at this; omega

lemma sl8 (g : G3) : orderOf g ≠ 8 := by
  rw [Ne, ord8]
  have t : ∀ g : G3, g ^ 8 = 1 → g ^ 4 = 1 := by decide +kernel
  exact fun h => h.2 (t g h.1)

/-- x.grp.zoo.matrix-groups-over-small-fields.06.solution -/
theorem ex06 :
    -- Q8 × C3
    (Nat.card (Q8 × C3) = 24 ∧ (∀ z : Q8 × C3, orderOf z = 2 ↔ z = (QuaternionGroup.a 2, 1)) ∧
      (¬ ∀ a b : Q8 × C3, a * b = b * a) ∧
      center (Q8 × C3) = (center Q8).prod ⊤ ∧ Nat.card (center (Q8 × C3)) = 6 ∧
      Nat.card (center G3) = 2 ∧ (∃ z : Q8 × C3, orderOf z = 12) ∧ (∀ g : G3, orderOf g ≠ 12) ∧
      ¬ Nonempty ((Q8 × C3) ≃* G3)) ∧
    -- Dic6
    (Nat.card Dic6 = 24 ∧ (∃! z : Dic6, orderOf z = 2) ∧ (¬ ∀ a b : Dic6, a * b = b * a) ∧
      (∃ z : Dic6, orderOf z = 12) ∧ Nat.card (center Dic6) = 2 ∧
      ¬ Nonempty (Dic6 ≃* G3) ∧ ¬ Nonempty (Dic6 ≃* (Q8 × C3))) ∧
    -- C3 ⋊ C8
    (Nat.card E = 24 ∧ yE * xE * yE⁻¹ = xE⁻¹ ∧ yE * xE ≠ xE * yE ∧
      (∀ z : E, orderOf z = 2 ↔ z = yE ^ 4) ∧ {z : E | orderOf z = 8}.ncard = 12 ∧
      ¬ Nonempty (E ≃* G3) ∧ ¬ Nonempty (E ≃* (Q8 × C3)) ∧ ¬ Nonempty (E ≃* Dic6)) := by
  have q2 : ∀ z : Q8 × C3, orderOf z = 2 ↔ z = (QuaternionGroup.a 2, 1) := by
    intro z; rw [ord2]; revert z; decide +kernel
  have cz : center (Q8 × C3) = (center Q8).prod ⊤ := by
    ext z
    simp only [mem_prod, mem_top, and_true, mem_center_iff]
    refine ⟨fun h g => ?_, fun h g => ?_⟩
    · exact congrArg Prod.fst (h (g, 1))
    · exact Prod.ext (h g.1) (mul_comm _ _)
  have c6 : Nat.card (center (Q8 × C3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have c2 : Nat.card (center G3) = 2 :=
    Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Sheet.zcard
  have d2 : Nat.card (center Dic6) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have q12 : ∃ z : Q8 × C3, orderOf z = 12 := by
    refine ⟨(QuaternionGroup.a 1, Multiplicative.ofAdd 1), (orderOf_eq_iff (by omega)).2 ⟨by decide, ?_⟩⟩
    decide
  have d12 : ∃ z : Dic6, orderOf z = 12 := by
    exact ⟨QuaternionGroup.a 1, QuaternionGroup.orderOf_a_one⟩
  have nq : ¬ Nonempty ((Q8 × C3) ≃* G3) := by
    obtain ⟨z, hz⟩ := q12; exact noiso 12 z hz sl12
  have dic2 : ∃! z : Dic6, orderOf z = 2 := by
    have t : ∀ z : Dic6, (z ^ 2 = 1 ∧ z ≠ 1) ↔ z = QuaternionGroup.a 6 := by decide +kernel
    exact ⟨QuaternionGroup.a 6, (ord2 _).2 ((t _).2 rfl), fun y hy => (t y).1 ((ord2 _).1 hy)⟩
  have nd : ¬ Nonempty (Dic6 ≃* G3) := by
    obtain ⟨z, hz⟩ := d12; exact noiso 12 z hz sl12
  have ndq : ¬ Nonempty (Dic6 ≃* (Q8 × C3)) := by
    rintro ⟨e⟩
    have := Nat.card_congr (centerCongr e).toEquiv
    omega
  have e8 : {z : E | orderOf z = 8}.ncard = 12 := by
    have : {z : E | orderOf z = 8} = ↑(Finset.univ.filter fun z : E => z ^ 8 = 1 ∧ z ^ 4 ≠ 1) := by
      ext z; simp [ord8]
    rw [this, Set.ncard_coe_finset]; decide +kernel
  obtain ⟨w, hw⟩ : ∃ w : E, orderOf w = 8 := by
    have : {z : E | orderOf z = 8}.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    exact this
  have q8 : ∀ y : Q8 × C3, orderOf y ≠ 8 := by
    intro y; rw [Ne, ord8]; revert y; decide +kernel
  have d8 : ∀ y : Dic6, orderOf y ≠ 8 := by
    intro y; rw [Ne, ord8]; revert y; decide +kernel
  refine ⟨⟨?_, q2, ?_, cz, c6, c2, q12, sl12, nq⟩, ⟨?_, dic2, ?_, d12, d2, nd, ndq⟩,
    ⟨?_, ?_, ?_, ?_, e8, noiso 8 w hw sl8, noiso 8 w hw q8, noiso 8 w hw d8⟩⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · decide
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · decide
  · rw [Nat.card_eq_fintype_card]; decide
  · decide
  · decide
  · intro z; rw [ord2]; revert z; decide +kernel

/-! ### Exercise 07 -/

/-- x.grp.zoo.matrix-groups-over-small-fields.07.solution -/
theorem ex07 :
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      (∀ g : SL(2, ZMod p), orderOf g = 2 ↔ g = -1) ∧
      ¬ ∃ H : Subgroup SL(2, ZMod p),
        Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ∧
    ({g : SL(2, ZMod 2) | orderOf g = 2}.ncard = 3 ∧ (-1 : SL(2, ZMod 2)) = 1 ∧
      Function.Bijective (Matrix.SpecialLinearGroup.toGL (n := Fin 2) (R := ZMod 2))) := by
  refine ⟨fun p hp h2 => ?_, ?_, by decide, ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    have two : (2 : ZMod p) ≠ 0 := by
      intro h
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at this
      exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
    have key : ∀ g : SL(2, ZMod p), orderOf g = 2 ↔ g = -1 := fun g =>
      Arche.Lessons.Linear.SylowOfSL2.orderTwoOdd two g
    refine ⟨key, ?_⟩
    rintro ⟨H, ⟨e⟩⟩
    have img : ∀ a : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        a ^ 2 = 1 → a ≠ 1 → (e.symm a : SL(2, ZMod p)) = -1 := by
      intro a ha hn
      apply (key _).1
      rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ord2]
      exact ⟨ha, hn⟩
    have h1 := img (Multiplicative.ofAdd 1, 1) (by decide) (by decide)
    have h2' := img (1, Multiplicative.ofAdd 1) (by decide) (by decide)
    have := e.symm.injective (Subtype.ext (h1.trans h2'.symm))
    exact absurd this (by decide)
  · have : {g : SL(2, ZMod 2) | orderOf g = 2} =
        ↑(Finset.univ.filter fun g : SL(2, ZMod 2) => g ^ 2 = 1 ∧ g ≠ 1) := by
      ext z; simp [ord2]
    rw [this, Set.ncard_coe_finset]; decide +kernel
  · refine ⟨fun a b h => ?_, fun g => ?_⟩
    · apply Subtype.ext
      exact congrArg (fun u : GL (Fin 2) (ZMod 2) => u.val) h
    · have d : g.val.det = 1 := by
        have t : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact t _ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
      exact ⟨⟨g.val, d⟩, Units.ext rfl⟩

/-! ### Exercise 08 -/

open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1

lemma three_set : {x : G3 | orderOf x = 3}.ncard = 8 ∧ {x : G3 | orderOf x = 6}.ncard = 8 ∧
    {x : G3 | orderOf x = 6} = (fun x => -x) '' {x : G3 | orderOf x = 3} := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ∀ x : G3, orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have h6 : ∀ x : G3, orderOf x = 6 ↔ x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := by
    intro x
    constructor
    · intro h
      refine ⟨(congrArg (x ^ ·) h).symm.trans (pow_orderOf_eq_one x), fun h' => ?_, fun h' => ?_⟩ <;>
      · have := orderOf_dvd_of_pow_eq_one h'
        rw [h] at this; omega
    · rintro ⟨a, b, c⟩
      have d := orderOf_dvd_of_pow_eq_one a
      have m : orderOf x ∈ Nat.divisors 6 := Nat.mem_divisors.2 ⟨d, by omega⟩
      rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at m
      simp only [Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with m | m | m | m
      · exact absurd (by rw [orderOf_eq_one_iff.1 m, one_pow]) b
      · exact absurd ((congrArg (x ^ ·) m).symm.trans (pow_orderOf_eq_one x)) b
      · exact absurd ((congrArg (x ^ ·) m).symm.trans (pow_orderOf_eq_one x)) c
      · exact m
  have e3 : {x : G3 | orderOf x = 3} = ↑(Finset.univ.filter fun x : G3 => x ^ 3 = 1 ∧ x ≠ 1) := by
    ext z; simp [h3]
  have e6 : {x : G3 | orderOf x = 6} =
      ↑(Finset.univ.filter fun x : G3 => x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1) := by
    ext z; simp [h6]
  refine ⟨?_, ?_, ?_⟩
  · rw [e3, Set.ncard_coe_finset]; decide +kernel
  · rw [e6, Set.ncard_coe_finset]; decide +kernel
  · rw [e3, e6, ← Finset.coe_image]
    congr 1
    decide +kernel

/-- x.grp.zoo.matrix-groups-over-small-fields.08.solution -/
theorem ex08 :
    (∀ H : Subgroup G3, Nat.card H ≠ 12) ∧
    (∀ H : Subgroup G3, Nat.card H = 12 → H.index = 2 ∧ ∀ g : G3, g ^ 2 ∈ H) ∧
    (∀ x : G3, orderOf x = 3 → x = x ^ 4 ∧ x ^ 4 = (x ^ 2) ^ 2) ∧
    (∃ a : G3, a ^ 2 = -1) ∧
    {x : G3 | orderOf x = 3}.ncard = 8 ∧ {x : G3 | orderOf x = 6}.ncard = 8 ∧
    {x : G3 | orderOf x = 6} = (fun x => -x) '' {x : G3 | orderOf x = 3} ∧
    (∀ H : Subgroup G3, (∀ g : G3, g ^ 2 ∈ H) →
      (∀ x : G3, orderOf x = 3 → x ∈ H) ∧ (-1 : G3) ∈ H ∧
      (∀ x : G3, orderOf x = 3 → -x ∈ H) ∧ 18 ≤ Nat.card H) ∧
    Nat.card {H : Subgroup G3 // Nat.card H = 3} = 4 := by
  have c24 : Nat.card G3 = 24 := Special.card
  have l1 : ∀ H : Subgroup G3, Nat.card H = 12 → H.index = 2 ∧ ∀ g : G3, g ^ 2 ∈ H := by
    intro H h
    have hi := H.card_mul_index
    rw [c24, h] at hi
    have i2 : H.index = 2 := by omega
    exact ⟨i2, fun g => Subgroup.sq_mem_of_index_two i2 g⟩
  have le : ∀ x : G3, orderOf x = 3 → x = x ^ 4 ∧ x ^ 4 = (x ^ 2) ^ 2 := by
    intro x h
    have : x ^ 3 = 1 := (congrArg (x ^ ·) h).symm.trans (pow_orderOf_eq_one x)
    exact ⟨by rw [pow_succ, this, one_mul], by rw [← pow_mul]⟩
  have sq : ∃ a : G3, a ^ 2 = -1 := ⟨Special.a, Special.sq⟩
  obtain ⟨n3, n6, neg⟩ := three_set
  refine ⟨Index.no_twelve, l1, le, sq, n3, n6, neg, fun H hs => ?_,
    Sheet.nonCounts.1⟩
  have m3 : ∀ x : G3, orderOf x = 3 → x ∈ H := by
    intro x h
    rw [(le x h).1, (le x h).2]; exact hs _
  have m1 : (-1 : G3) ∈ H := by
    obtain ⟨a, ha⟩ := sq; exact ha ▸ hs a
  have mn : ∀ x : G3, orderOf x = 3 → -x ∈ H := fun x h => by
    simpa using H.mul_mem m1 (m3 x h)
  refine ⟨m3, m1, mn, ?_⟩
  have o1 : orderOf (-1 : G3) = 2 := (ord2 _).2 (by decide)
  have sub : ({1, -1} ∪ {x : G3 | orderOf x = 3} ∪ {x : G3 | orderOf x = 6}) ⊆ (H : Set G3) := by
    rintro x ((h | h) | h)
    · rcases h with rfl | h
      · exact H.one_mem
      · rw [show x = -1 from h]; exact m1
    · exact m3 x h
    · rw [neg] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact mn y hy
  have c : ({1, -1} ∪ {x : G3 | orderOf x = 3} ∪ {x : G3 | orderOf x = 6}).ncard = 18 := by
    rw [Set.ncard_union_eq, Set.ncard_union_eq, n3, n6, Set.ncard_pair (by decide)]
    · rw [Set.disjoint_left]
      rintro x (rfl | h) h3
      · simp at h3
      · rw [show x = -1 from h, Set.mem_ofPred_eq, o1] at h3; omega
    · rw [Set.disjoint_left]
      rintro x ((rfl | h) | h) h6
      · simp at h6
      · rw [show x = -1 from h, Set.mem_ofPred_eq, o1] at h6; omega
      · rw [Set.mem_ofPred_eq] at h h6; omega
  have := Set.ncard_le_ncard sub
  rw [c] at this
  exact this


/-! ### Exercise 09 -/

def u : G3 := ⟨!![1,1;0,1], by decide⟩
def v : G3 := ⟨!![1,0;1,1], by decide⟩

lemma split {A : Type*} [Group A] (H Z : Subgroup A) [H.Normal] [Z.Normal] (hZ : Z ≤ center A)
    (d : H ⊓ Z = ⊥) (t : H ⊔ Z = ⊤) : Nonempty (A ≃* H × Z) ∧ Nonempty ((A ⧸ Z) ≃* H) := by
  have comm : ∀ (h : H) (z : Z), Commute (H.subtype h) (Z.subtype z) :=
    fun h z => mem_center_iff.1 (hZ z.2) h.1
  let f := MonoidHom.noncommCoprod H.subtype Z.subtype comm
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨h, z⟩ e
    have e' : (h : A) * z = 1 := e
    have hz : (h : A) ∈ H ⊓ Z := ⟨h.2, by rw [eq_inv_of_mul_eq_one_left e']; exact Z.inv_mem z.2⟩
    rw [d, mem_bot] at hz
    rw [hz, one_mul] at e'
    exact Prod.ext (Subtype.ext hz) (Subtype.ext e')
  have sur : Function.Surjective f := fun g => by
    have : g ∈ H ⊔ Z := t ▸ mem_top g
    obtain ⟨h, hh, z, hz, e⟩ := mem_sup_of_normal_left.1 this
    exact ⟨(⟨h, hh⟩, ⟨z, hz⟩), e⟩
  refine ⟨⟨(MulEquiv.ofBijective f ⟨inj, sur⟩).symm⟩, ?_⟩
  let q := (QuotientGroup.mk' Z).comp H.subtype
  have qi : Function.Injective q := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro h e
    have : (h : A) ∈ H ⊓ Z := ⟨h.2, (QuotientGroup.eq_one_iff _).1 e⟩
    rw [d, mem_bot] at this
    exact Subtype.ext this
  have qs : Function.Surjective q := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
    obtain ⟨⟨h, z⟩, e⟩ := sur g
    refine ⟨h, ?_⟩
    change (QuotientGroup.mk (h : A) : A ⧸ Z) = QuotientGroup.mk g
    rw [QuotientGroup.eq, ← e]
    change (h : A)⁻¹ * ((h : A) * z) ∈ Z
    rw [inv_mul_cancel_left]; exact z.2
  exact ⟨(MulEquiv.ofBijective q ⟨qi, qs⟩).symm⟩

abbrev A4 := alternatingGroup (Fin 4)
abbrev C2 := Multiplicative (ZMod 2)

/-- x.grp.zoo.matrix-groups-over-small-fields.09.solution -/
theorem ex09 :
    -- the elements u, v and their product
    (orderOf u = 3 ∧ orderOf v = 3 ∧ (u * v).val = !![2,1;1,1] ∧
      (u * v).val = !![-1,1;1,1] ∧ (u * v).val.trace = 0 ∧ (u * v).val.det = 1 ∧
      (u * v) ^ 2 = -1 ∧ (-1 : G3) ∈ Subgroup.closure {x : G3 | orderOf x = 3} ∧
      Subgroup.closure {x : G3 | orderOf x = 3} = ⊤) ∧
    -- steps (1) to (4)
    (center G3 = zpowers (-1) ∧ (center G3 : Set G3) = {1, -1} ∧ Nat.card (center G3) = 2 ∧
      Nonempty ((G3 ⧸ center G3) ≃* A4) ∧
      (∀ x : G3, orderOf x = 3 → orderOf (QuotientGroup.mk' (center G3) x) = 3) ∧
      Set.InjOn (QuotientGroup.mk' (center G3)) {x : G3 | orderOf x = 3} ∧
      QuotientGroup.mk' (center G3) '' {x : G3 | orderOf x = 3} =
        {y : G3 ⧸ center G3 | orderOf y = 3} ∧
      Subgroup.closure {y : G3 ⧸ center G3 | orderOf y = 3} = ⊤ ∧
      (Subgroup.closure {x : G3 | orderOf x = 3}).map (QuotientGroup.mk' (center G3)) = ⊤) ∧
    -- step (6), from what step (5) asserts
    (∀ (A : Type) [Group A] (H Z : Subgroup A) [H.Normal] [Z.Normal], Z ≤ center A → H ⊓ Z = ⊥ → H ⊔ Z = ⊤ →
      Nonempty (A ≃* H × Z) ∧ Nonempty ((A ⧸ Z) ≃* H)) ∧
    -- the conclusion is false
    ({z : A4 × C2 | orderOf z = 2}.ncard = 7 ∧ {x : A4 | x ^ 2 = 1}.ncard = 4 ∧
      {y : C2 | y ^ 2 = 1}.ncard = 2 ∧ {x : G3 | orderOf x = 2}.ncard = 1 ∧
      ¬ Nonempty (G3 ≃* A4 × C2)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : ∀ x : G3, orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have ou : orderOf u = 3 := (h3 _).2 (by decide +kernel)
  have ov : orderOf v = 3 := (h3 _).2 (by decide +kernel)
  have s2 : (u * v) ^ 2 = -1 := by decide +kernel
  have m1 : (-1 : G3) ∈ Subgroup.closure {x : G3 | orderOf x = 3} :=
    s2 ▸ pow_mem (mul_mem (subset_closure ou) (subset_closure ov)) 2
  have c2 : Nat.card (center G3) = 2 := Sheet.zcard
  have cz : (center G3 : Set G3) = {1, -1} := Set.ext Sheet.center
  have zc : center G3 = zpowers (-1) := by
    symm
    refine eq_of_le_of_card_ge (zpowers_le.2 ((Sheet.center _).2 (.inr rfl))) ?_
    rw [c2, Nat.card_zpowers, (ord2 (-1 : G3)).2 (by decide)]
  let q := QuotientGroup.mk' (center G3)
  have qe : ∀ x y : G3, q x = q y ↔ y = x ∨ y = -x := by
    intro x y
    change (QuotientGroup.mk x : G3 ⧸ center G3) = QuotientGroup.mk y ↔ _
    rw [QuotientGroup.eq, Sheet.center]
    exact or_congr (by rw [inv_mul_eq_one, eq_comm])
      ⟨fun h => by rw [← mul_inv_cancel_left x y, h, mul_neg_one],
       fun h => by rw [h, mul_neg, inv_mul_cancel]⟩
  have o3 : ∀ x : G3, orderOf x = 3 → orderOf (q x) = 3 := by
    intro x hx
    refine orderOf_eq_prime ?_ ?_
    · have x3 : x ^ 3 = 1 := ((h3 _).1 hx).1
      rw [← map_pow, x3, map_one]
    · intro h
      rw [← map_one q, qe] at h
      rcases h with h | h
      · rw [← h, orderOf_one] at hx; omega
      · have : x = -1 := by rw [← neg_neg x, ← h]
        rw [this, (ord2 (-1 : G3)).2 (by decide)] at hx; omega
  have inj : Set.InjOn q {x : G3 | orderOf x = 3} := by
    intro x hx y hy h
    rcases (qe x y).1 h with h | h
    · exact h.symm
    · have t : ∀ x : G3, x ^ 3 = 1 → (-x) ^ 3 ≠ 1 := by decide +kernel
      exact absurd (h ▸ ((h3 _).1 hy).1) (t x ((h3 _).1 hx).1)
  have img : q '' {x : G3 | orderOf x = 3} = {y : G3 ⧸ center G3 | orderOf y = 3} := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩; exact o3 x hx
    · intro y hy
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (center G3) y
      have g3 : (q g) ^ 3 = 1 := orderOf_eq_prime_iff.1 (show orderOf (q g) = 3 from hy) |>.1
      rw [← map_pow, ← map_one q, qe] at g3
      have t : ∀ g : G3, (1 = g ^ 3 ∨ (1 : G3) = -(g ^ 3)) → g ≠ 1 → g ≠ -1 →
          (g ^ 3 = 1 ∧ g ≠ 1) ∨ ((-g) ^ 3 = 1 ∧ -g ≠ 1) := by decide +kernel
      have n1 : g ≠ 1 ∧ g ≠ -1 := by
        have o : orderOf (q g) = 3 := hy
        constructor <;> intro h <;>
        · have : q g = 1 := by
            rw [← map_one q, qe]; rw [h]; simp
          rw [this, orderOf_one] at o; omega
      have g3' : 1 = g ^ 3 ∨ (1 : G3) = -(g ^ 3) := by
        rcases g3 with h | h
        · exact .inl h
        · exact .inr h
      rcases t g g3' n1.1 n1.2 with h | h
      · exact ⟨g, (h3 _).2 h, rfl⟩
      · exact ⟨-g, (h3 _).2 h, ((qe g (-g)).2 (.inr rfl)).symm⟩
  have top : Subgroup.closure {x : G3 | orderOf x = 3} = ⊤ := by
    have e3 : {x : G3 | orderOf x = 3} = ↑(Finset.univ.filter fun x : G3 => x ^ 3 = 1 ∧ x ≠ 1) := by
      ext z; simp [h3]
    have gen : ∀ g : G3, ∃ a ∈ (Finset.univ.filter fun x : G3 => x ^ 3 = 1 ∧ x ≠ 1),
        ∃ b ∈ (Finset.univ.filter fun x : G3 => x ^ 3 = 1 ∧ x ≠ 1),
        ∃ c ∈ (Finset.univ.filter fun x : G3 => x ^ 3 = 1 ∧ x ≠ 1), g = a * b * c := by
      decide +kernel
    rw [eq_top_iff, e3]
    intro g _
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := gen g
    exact mul_mem (mul_mem (subset_closure ha) (subset_closure hb)) (subset_closure hc)
  have mt : (Subgroup.closure {x : G3 | orderOf x = 3}).map q = ⊤ := by
    rw [top, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  have qt : Subgroup.closure {y : G3 ⧸ center G3 | orderOf y = 3} = ⊤ := by
    rw [← img, ← MonoidHom.map_closure]; exact mt
  have a7 : {z : A4 × C2 | orderOf z = 2}.ncard = 7 := by
    have : {z : A4 × C2 | orderOf z = 2} =
        ↑(Finset.univ.filter fun z : A4 × C2 => z ^ 2 = 1 ∧ z ≠ 1) := by
      ext z; simp [ord2]
    rw [this, Set.ncard_coe_finset]; decide +kernel
  have a4 : {x : A4 | x ^ 2 = 1}.ncard = 4 := by
    have : {x : A4 | x ^ 2 = 1} = ↑(Finset.univ.filter fun x : A4 => x ^ 2 = 1) := by ext z; simp
    rw [this, Set.ncard_coe_finset]; decide +kernel
  have cc : {y : C2 | y ^ 2 = 1}.ncard = 2 := by
    have : {y : C2 | y ^ 2 = 1} = ↑(Finset.univ.filter fun y : C2 => y ^ 2 = 1) := by ext z; simp
    rw [this, Set.ncard_coe_finset]; decide +kernel
  have g1 : {x : G3 | orderOf x = 2}.ncard = 1 := by
    have : {x : G3 | orderOf x = 2} = {-1} := Special.sets.2.1
    rw [this, Set.ncard_singleton]
  refine ⟨⟨ou, ov, by decide, by decide, by decide +kernel, by decide, s2, m1, top⟩,
    ⟨zc, cz, c2, Sheet.alt, o3, inj, img, qt, mt⟩,
    fun A _ H Z _ _ a b c => split H Z a b c, a7, a4, cc, g1, ?_⟩
  rintro ⟨e⟩
  have : e '' {x : G3 | orderOf x = 2} = {z : A4 × C2 | orderOf z = 2} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (MulEquiv.orderOf_eq e x).trans hx
    · intro hz
      exact ⟨e.symm z, (MulEquiv.orderOf_eq e.symm z).trans hz, e.apply_symm_apply z⟩
  rw [← this, Set.ncard_image_of_injective _ e.injective, g1] at a7
  omega


/-! ### Exercise 10 -/

lemma fac {n p k : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ k ∣ n) (h' : ¬ p ^ (k + 1) ∣ n) :
    n.factorization p = k := by
  rw [hp.pow_dvd_iff_le_factorization hn] at h h'
  omega

lemma sylowCount {A : Type*} [Group A] [Finite A] (p k : ℕ) [Fact p.Prime]
    (h : (Nat.card A).factorization p = k) :
    Nat.card (Sylow p A) = Nat.card {H : Subgroup A // Nat.card H = p ^ k} := by
  have c : ∀ P : Sylow p A, Nat.card (P : Subgroup A) = p ^ k := fun P => by
    rw [P.card_eq_multiplicity, h]
  refine Nat.card_congr (Equiv.ofBijective (fun P => ⟨P.toSubgroup, c P⟩) ⟨?_, ?_⟩)
  · intro P Q e
    exact Sylow.ext (congrArg Subtype.val e)
  · rintro ⟨H, hH⟩
    exact ⟨Sylow.ofCard H (by rw [hH, h]), Subtype.ext rfl⟩

abbrev GL2 := GL (Fin 2) (ZMod 3)
abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 3)

instance (M : M2) : Decidable (∀ i j : Fin 2, M i j ≠ 0) :=
  decidable_of_iff (∀ p : Fin 2 × Fin 2, M p.1 p.2 ≠ 0) ⟨fun h i j => h (i,j), fun h p => h _ _⟩

/-- A vector on one of the two coordinate axes. -/
abbrev OnAxis (w : Fin 2 → ZMod 3) : Prop := w 0 = 0 ∨ w 1 = 0
/-- A vector with both coordinates nonzero, so on one of the two diagonals when it is over F₃. -/
abbrev OnDiag (w : Fin 2 → ZMod 3) : Prop := w 0 ≠ 0 ∧ w 1 ≠ 0

def Q (M : M2) : Prop :=
  (∀ i j, M i j ≠ 0) ∨ (Finset.univ.filter fun p : Fin 2 × Fin 2 => M p.1 p.2 = 0).card = 2

instance : DecidablePred Q := fun M => by unfold Q; infer_instance

def Pgl : Subgroup GL2 where
  carrier := {g | Q g.val}
  one_mem' := show Q (1 : GL2).val by decide
  mul_mem' := by
    have t : ∀ g h : GL2, Q g.val → Q h.val → Q (g * h).val := by decide +kernel
    exact fun {a b} ha hb => t a b ha hb
  inv_mem' := by
    have t : ∀ g : GL2, Q g.val → Q (g⁻¹ : GL2).val := by decide +kernel
    exact fun {a} ha => t a ha

instance : DecidablePred (· ∈ Pgl) := fun g => inferInstanceAs (Decidable (Q g.val))

def e1 : Fin 2 → ZMod 3 := ![1,0]

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
/-- x.grp.zoo.matrix-groups-over-small-fields.10.solution -/
theorem ex10 :
    -- the two numbers
    (Nat.card GL2 = 16 * 3 ∧ {g : GL2 | orderOf g = 3}.ncard = 8 ∧
      Nat.card (Sylow 3 GL2) = 4 ∧ Nat.card (Sylow 2 GL2) = 3) ∧
    -- each Sylow 3-subgroup fixes exactly one line pointwise, a different one for each
    ((∀ H : Subgroup GL2, Nat.card H = 3 → ∃ x : Fin 2 → ZMod 3, x ≠ 0 ∧
        ∀ w, (∀ g ∈ H, g.val *ᵥ w = w) ↔ ∃ c : ZMod 3, w = c • x) ∧
      (∀ H K : Subgroup GL2, Nat.card H = 3 → Nat.card K = 3 →
        (∀ w : Fin 2 → ZMod 3, (∀ g ∈ H, g.val *ᵥ w = w) ↔ (∀ g ∈ K, g.val *ᵥ w = w)) → H = K)) ∧
    -- the example of order 3
    (∃ U : Subgroup GL2, (U : Set GL2) = {g | ∃ β : ZMod 3, g.val = !![1,β;0,1]} ∧
      Nat.card U = 3 ∧ ∀ g ∈ U, g.val *ᵥ e1 = e1) ∧
    -- the example of order 16
    (∃ P : Subgroup GL2, (P : Set GL2) = {g | (∀ i j, g.val i j ≠ 0) ∨
        (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2} ∧
      Nat.card P = 16 ∧
      {g : GL2 | ∀ i j, g.val i j ≠ 0}.ncard = 8 ∧
      {g : GL2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2}.ncard = 8 ∧
      {M : M2 | ∀ i j, M i j ≠ 0}.ncard = 16 ∧
      {M : M2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => M p.1 p.2 = 0).card = 2}.ncard = 24) ∧
    -- the splitting of the four lines into the two axes and the two diagonals
    (∀ g : GL2,
      ((Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2 ↔
        OnAxis (g.val *ᵥ ![1,0]) ∧ OnAxis (g.val *ᵥ ![0,1]) ∧
        OnDiag (g.val *ᵥ ![1,1]) ∧ OnDiag (g.val *ᵥ ![1,-1])) ∧
      ((∀ i j, g.val i j ≠ 0) ↔
        OnDiag (g.val *ᵥ ![1,0]) ∧ OnDiag (g.val *ᵥ ![0,1]) ∧
        OnAxis (g.val *ᵥ ![1,1]) ∧ OnAxis (g.val *ᵥ ![1,-1]))) ∧
    -- the correspondence with the Sylow 2-subgroups of S4 through π
    (Function.Surjective Lines.π ∧ (∀ g : GL2, g ∈ Lines.π.ker ↔ g = 1 ∨ g = -1) ∧
      (∀ P : Subgroup GL2, Nat.card P = 16 → (-1 : GL2) ∈ P ∧ Nat.card (P.map Lines.π) = 8 ∧
        (P.map Lines.π).comap Lines.π = P) ∧
      (∀ K : Subgroup (Equiv.Perm (Fin 4)), Nat.card K = 8 → Nat.card (K.comap Lines.π) = 16) ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 4))) = 3) := by
  have c48 : Nat.card GL2 = 48 := GLClasses.card
  have o8 : {g : GL2 | orderOf g = 3}.ncard = 8 := GLClasses.counted 2
  have tot := General.certificate.2.2
  have nums := tot.2.2.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at nums
  have n3 : Nat.card {H : Subgroup GL2 // Nat.card H = 3} = 4 := nums.2.2.1
  have n16 : Nat.card {H : Subgroup GL2 // Nat.card H = 16} = 3 := nums.2.2.2.2.2.2.2.1
  have f2 : (Nat.card GL2).factorization 2 = 4 := by
    rw [c48]; exact fac (by decide) Nat.prime_two (by decide) (by decide)
  have f3 : (Nat.card GL2).factorization 3 = 1 := by
    rw [c48]; exact fac (by decide) Nat.prime_three (by decide) (by decide)
  have s3 : Nat.card (Sylow 3 GL2) = 4 := (sylowCount 3 1 f3).trans n3
  have s2 : Nat.card (Sylow 2 GL2) = 3 := (sylowCount 2 4 f2).trans n16
  have gen : ∀ H : Subgroup GL2, Nat.card H = 3 → ∃ g : GL2, g ^ 3 = 1 ∧ g ≠ 1 ∧ H = zpowers g := by
    intro H h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [h])
    have ox : orderOf (x : GL2) = 3 := (Subgroup.orderOf_coe x).trans hx
    obtain ⟨a, b⟩ := orderOf_eq_prime_iff.1 ox
    refine ⟨x, a, b, (eq_of_le_of_card_ge (zpowers_le.2 x.2) ?_).symm⟩
    rw [h, Nat.card_zpowers, ox]
  have fix : ∀ (g : GL2) (w : Fin 2 → ZMod 3),
      (∀ k ∈ zpowers g, k.val *ᵥ w = w) ↔ g.val *ᵥ w = w := by
    intro g w
    refine ⟨fun h => h g (mem_zpowers g), fun h k hk => ?_⟩
    have : zpowers g ≤ MulAction.stabilizer GL2 w := zpowers_le.2 h
    exact this hk
  have line : ∀ g : GL2, g ^ 3 = 1 → g ≠ 1 → ∃ x : Fin 2 → ZMod 3, x ≠ 0 ∧
      ∀ w, g.val *ᵥ w = w ↔ ∃ c : ZMod 3, w = c • x := by decide +kernel
  have same : ∀ g k : GL2, g ^ 3 = 1 → g ≠ 1 → k ^ 3 = 1 → k ≠ 1 →
      (∀ w : Fin 2 → ZMod 3, g.val *ᵥ w = w ↔ k.val *ᵥ w = w) → k = g ∨ k = g ^ 2 := by
    decide +kernel
  have uU : ∃ U : Subgroup GL2, (U : Set GL2) = {g | ∃ β : ZMod 3, g.val = !![1,β;0,1]} ∧
      Nat.card U = 3 ∧ ∀ g ∈ U, g.val *ᵥ e1 = e1 := by
    let U : Subgroup GL2 :=
      { carrier := {g | ∃ β : ZMod 3, g.val = !![1,β;0,1]}
        one_mem' := show ∃ β : ZMod 3, (1 : GL2).val = !![1,β;0,1] by decide
        mul_mem' := by
          have t : ∀ g h : GL2, (∃ β : ZMod 3, g.val = !![1,β;0,1]) →
              (∃ β : ZMod 3, h.val = !![1,β;0,1]) → ∃ β : ZMod 3, (g * h).val = !![1,β;0,1] := by
            decide +kernel
          exact fun {a b} ha hb => t a b ha hb
        inv_mem' := by
          have t : ∀ g : GL2, (∃ β : ZMod 3, g.val = !![1,β;0,1]) →
              ∃ β : ZMod 3, (g⁻¹ : GL2).val = !![1,β;0,1] := by decide +kernel
          exact fun {a} ha => t a ha }
    refine ⟨U, rfl, ?_, ?_⟩
    · have e : {g : GL2 | ∃ β : ZMod 3, g.val = !![1,β;0,1]} =
          ↑(Finset.univ.filter fun g : GL2 => ∃ β : ZMod 3, g.val = !![1,β;0,1]) := by ext; simp
      change Nat.card ↥{g : GL2 | ∃ β : ZMod 3, g.val = !![1,β;0,1]} = 3
      rw [Nat.card_coe_set_eq, e, Set.ncard_coe_finset]; decide +kernel
    · intro g hg
      have t : ∀ g : GL2, (∃ β : ZMod 3, g.val = !![1,β;0,1]) → g.val *ᵥ e1 = e1 := by
        decide +kernel
      exact t g hg
  have cP : Nat.card Pgl = 16 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have m1P : (-1 : GL2) ∈ Pgl := show Q (-1 : GL2).val by decide +kernel
  have r1 : {g : GL2 | ∀ i j, g.val i j ≠ 0}.ncard = 8 := by
    have e : {g : GL2 | ∀ i j, g.val i j ≠ 0} =
        ↑(Finset.univ.filter fun g : GL2 => ∀ i j, g.val i j ≠ 0) := by ext; simp
    rw [e, Set.ncard_coe_finset]; decide +kernel
  have r2 : {g : GL2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2}.ncard
      = 8 := by
    have e : {g : GL2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2} =
        ↑(Finset.univ.filter fun g : GL2 =>
          (Finset.univ.filter fun p : Fin 2 × Fin 2 => g.val p.1 p.2 = 0).card = 2) := by ext; simp
    rw [e, Set.ncard_coe_finset]; decide +kernel
  have r3 : {M : M2 | ∀ i j, M i j ≠ 0}.ncard = 16 := by
    have e : {M : M2 | ∀ i j, M i j ≠ 0} =
        ↑(Finset.univ.filter fun M : M2 => ∀ i j, M i j ≠ 0) := by ext; simp
    rw [e, Set.ncard_coe_finset]; decide +kernel
  have r4 : {M : M2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => M p.1 p.2 = 0).card = 2}.ncard
      = 24 := by
    have e : {M : M2 | (Finset.univ.filter fun p : Fin 2 × Fin 2 => M p.1 p.2 = 0).card = 2} =
        ↑(Finset.univ.filter fun M : M2 =>
          (Finset.univ.filter fun p : Fin 2 × Fin 2 => M p.1 p.2 = 0).card = 2) := by ext; simp
    rw [e, Set.ncard_coe_finset]; decide +kernel
  have split4 := Lines.four_lines
  have onto : Function.Surjective Lines.π := split4.2.2.1
  have ker := split4.2.1
  have c24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have half : ∀ P : Subgroup GL2, Lines.π.ker ≤ P → Nat.card P = 2 * Nat.card (P.map Lines.π) := by
    intro P h
    have a := P.card_mul_index
    have b := (P.map Lines.π).card_mul_index
    rw [index_map_eq P onto h, c24] at b
    rw [c48] at a
    have : P.index ≠ 0 := index_ne_zero_of_finite
    have : Nat.card P * P.index = (2 * Nat.card (P.map Lines.π)) * P.index := by
      rw [a, mul_assoc, b]
      norm_num
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have corr : ∀ P : Subgroup GL2, Nat.card P = 16 → (-1 : GL2) ∈ P ∧
      Nat.card (P.map Lines.π) = 8 ∧ (P.map Lines.π).comap Lines.π = P := by
    intro P hP
    have m1 : (-1 : GL2) ∈ P := by
      let S0 : Sylow 2 GL2 := Sylow.ofCard Pgl (by rw [cP, f2]; rfl)
      let S1 : Sylow 2 GL2 := Sylow.ofCard P (by rw [hP, f2]; rfl)
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq GL2 S0 S1
      have : (-1 : GL2) ∈ ((g • S0 : Sylow 2 GL2) : Subgroup GL2) := by
        rw [Sylow.coe_subgroup_smul]
        exact ⟨-1, m1P, by simp [MulDistribMulAction.toMonoidEnd_apply, MulAut.smul_def]⟩
      rw [hg] at this
      exact this
    have kle : Lines.π.ker ≤ P := by
      intro x hx
      rcases (ker x).1 hx with rfl | rfl
      · exact P.one_mem
      · exact m1
    have := half P kle
    exact ⟨m1, by omega, comap_map_eq_self kle⟩
  refine ⟨⟨c48, o8, s3, s2⟩, ⟨?_, ?_⟩, uU,
    ⟨Pgl, rfl, cP, r1, r2, r3, r4⟩, by decide +kernel, onto, ker, corr, ?_, ?_⟩
  · intro H h
    obtain ⟨g, a, b, rfl⟩ := gen H h
    obtain ⟨x, x0, hx⟩ := line g a b
    exact ⟨x, x0, fun w => (fix g w).trans (hx w)⟩
  · intro H K h k e
    obtain ⟨g, a, b, rfl⟩ := gen H h
    obtain ⟨g', a', b', rfl⟩ := gen K k
    have : g' = g ∨ g' = g ^ 2 :=
      same g g' a b a' b' fun w => ((fix g w).symm.trans (e w)).trans (fix g' w)
    have le : zpowers g' ≤ zpowers g := by
      rw [zpowers_le]
      rcases this with rfl | rfl
      · exact mem_zpowers _
      · exact pow_mem (mem_zpowers g) 2
    exact (eq_of_le_of_card_ge le (by rw [h, k])).symm
  · intro K hK
    have kle : Lines.π.ker ≤ K.comap Lines.π := ker_le_comap _ _
    rw [half _ kle, map_comap_eq_self_of_surjective onto, hK]
  · have f : (Nat.card (Equiv.Perm (Fin 4))).factorization 2 = 3 := by
      rw [c24]; exact fac (by decide) Nat.prime_two (by decide) (by decide)
    refine (sylowCount 2 3 f).trans ?_
    exact (Nat.card_coe_set_eq _).trans Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow.certificate.1

/-! ### Exercise 11 -/

abbrev PSL7 := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 2000000 in
/-- x.grp.zoo.matrix-groups-over-small-fields.11.solution -/
theorem ex11 :
    (¬ ∃ H : Subgroup PSL7, H.index = 2) ∧
    (∃ H : Subgroup PSL7, H.index = 7) ∧
    (∃ f : PSL7 →* alternatingGroup (Fin 7), Function.Injective f) ∧
    (¬ ∃ f : PSL7 →* Equiv.Perm (Fin 6), Function.Injective f) ∧
    -- the facts the answers rest on
    (IsSimpleGroup PSL7 ∧ Nat.card PSL7 = 168 ∧
      Nonempty (PSL7 ≃* GL (Fin 3) (ZMod 2)) ∧
      ∀ v w : Fin 3 → ZMod 2, v ≠ 0 → w ≠ 0 → ∃ A : GL (Fin 3) (ZMod 2), A.val *ᵥ v = w) := by
  have simple : IsSimpleGroup PSL7 := Seven.seven.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have card : Nat.card PSL7 = 168 := Seven.psl
  obtain ⟨-, cv, ⟨ρ, ρi, ρv⟩, ⟨e, -, -⟩, -, -⟩ :=
    Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano.certificate
  have : Finite PSL7 := Nat.finite_of_card_ne_zero (by omega)
  have tr : ∀ v w : Fin 3 → ZMod 2, v ≠ 0 → w ≠ 0 →
      ∃ A : GL (Fin 3) (ZMod 2), A.val *ᵥ v = w := by
    have t : ∀ v w : Fin 3 → ZMod 2, v ≠ 0 → w ≠ 0 →
        ∃ M : Matrix (Fin 3) (Fin 3) (ZMod 2), M.det ≠ 0 ∧ M *ᵥ v = w := by decide +kernel
    intro v w hv hw
    obtain ⟨M, d, h⟩ := t v w hv hw
    exact ⟨GeneralLinearGroup.mkOfDetNeZero M d, h⟩
  have no2 : ∀ H : Subgroup PSL7, H.index ≠ 2 := by
    intro H h
    have hn := Subgroup.normal_of_index_eq_two h
    have m := H.card_mul_index
    rw [card, h] at m
    rcases hn.eq_bot_or_eq_top with rfl | rfl
    · rw [card_bot] at m; omega
    · rw [index_top] at h; omega
  -- the action on the seven nonzero vectors
  let X := {v : Fin 3 → ZMod 2 // v ≠ 0}
  have cX : Nat.card X = 7 := cv
  let σ : PSL7 →* Equiv.Perm X := ρ.comp e.toMonoidHom
  have σi : Function.Injective σ := ρi.comp e.injective
  have index7 : ∃ H : Subgroup PSL7, H.index = 7 := by
    let x0 : X := ⟨![1, 0, 0], by decide⟩
    let : MulAction PSL7 X := MulAction.compHom X σ
    have : MulAction.IsPretransitive PSL7 X := ⟨fun v w => by
      obtain ⟨A, hA⟩ := tr v.1 w.1 v.2 w.2
      refine ⟨e.symm A, Subtype.ext ?_⟩
      change (ρ (e (e.symm A)) v).val = w.val
      rw [e.apply_symm_apply, ρv, hA]⟩
    exact ⟨MulAction.stabilizer PSL7 x0, (MulAction.index_stabilizer_of_transitive PSL7 x0).trans cX⟩
  have alt : ∃ f : PSL7 →* alternatingGroup (Fin 7), Function.Injective f := by
    classical
    have : Fintype X := Fintype.ofFinite X
    let ε : X ≃ Fin 7 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, cX])
    let τ : PSL7 →* Equiv.Perm (Fin 7) := ε.permCongrHom.toMonoidHom.comp σ
    have τi : Function.Injective τ := ε.permCongrHom.injective.comp σi
    let s := Equiv.Perm.sign.comp τ
    have top : s.ker = ⊤ := by
      rcases (s.normal_ker).eq_bot_or_eq_top with h | h
      · have inj : Function.Injective s := (MonoidHom.ker_eq_bot_iff _).1 h
        have := Nat.card_le_card_of_injective s inj
        rw [card, Nat.card_eq_fintype_card, Fintype.card_units_int] at this
        omega
      · exact h
    have mem : ∀ x, τ x ∈ alternatingGroup (Fin 7) := by
      intro x
      have : x ∈ s.ker := top ▸ mem_top x
      exact Equiv.Perm.mem_alternatingGroup.2 this
    exact ⟨τ.codRestrict _ mem, fun a b h => τi (congrArg Subtype.val h)⟩
  refine ⟨fun ⟨H, h⟩ => no2 H h, index7, alt, ?_, simple, card, ⟨e⟩, tr⟩
  rintro ⟨f, fi⟩
  have d := Subgroup.card_dvd_of_injective f fi
  rw [card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at d
  exact absurd d (by decide)

/-! ### Exercise 12 -/

lemma sylowSeven {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : (Nat.card G).factorization p = 1) :
    Nat.card {H : Subgroup G // Nat.card H = p} = Nat.card (Sylow p G) := by
  rw [sylowCount p 1 h, pow_one]

lemma countOrder {G : Type*} [Group G] [Finite G] (p : ℕ) (hp : p.Prime) :
    {x : G | orderOf x = p}.ncard = Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  let s : Finset G := Finset.univ.filter fun x => orderOf x = p
  let t : Finset (Subgroup G) := (Set.toFinite {H : Subgroup G | Nat.card H = p}).toFinset
  have es : {x : G | orderOf x = p} = ↑s := by ext; simp [s]
  have maps : Set.MapsTo (fun x : G => zpowers x) ↑s ↑t := by
    intro x hx
    simp only [s, t, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Set.Finite.coe_toFinset] at hx ⊢
    rw [Nat.card_zpowers, hx]
  have fib : ∀ H ∈ t, (s.filter fun x => zpowers x = H).card = p - 1 := by
    intro H hH
    have hH' : Nat.card H = p := by simpa [t] using hH
    have : (s.filter fun x => zpowers x = H) = (Set.toFinite ((H : Set G) \ {1})).toFinset := by
      ext x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨o, rfl⟩
        refine ⟨mem_zpowers x, fun h => ?_⟩
        rw [h, orderOf_one] at o
        exact hp.ne_one o.symm
      · rintro ⟨hx, hx1⟩
        have d : orderOf x ∣ p := by
          rw [← hH', show orderOf x = orderOf (⟨x, hx⟩ : H) from Subgroup.orderOf_coe (⟨x, hx⟩ : H)]
          exact orderOf_dvd_natCard _
        have o : orderOf x = p :=
          (hp.eq_one_or_self_of_dvd _ d).resolve_left (fun h => hx1 (orderOf_eq_one_iff.1 h))
        exact ⟨o, eq_of_le_of_card_ge (zpowers_le.2 hx) (by rw [hH', Nat.card_zpowers, o])⟩
    rw [this, ← Set.ncard_eq_toFinset_card, Set.ncard_sdiff_singleton_of_mem H.one_mem,
      ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) hH'
  rw [es, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise maps, Finset.sum_congr rfl fib,
    Finset.sum_const, smul_eq_mul]
  congr 1
  rw [← Nat.subtype_card t (p := fun H : Subgroup G => Nat.card H = p) (fun H => by simp [t])]

lemma simple168 (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 168) :
    Nat.card {H : Subgroup G // Nat.card H = 7} = 8 ∧ {x : G | orderOf x = 7}.ncard = 48 ∧
    (Nat.card {H : Subgroup G // Nat.card H = 3} = 7 ∨
      Nat.card {H : Subgroup G // Nat.card H = 3} = 28) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have f7 : (Nat.card G).factorization 7 = 1 := by
    rw [hG]; exact fac (by decide) (by decide) (by decide) (by decide)
  have f3 : (Nat.card G).factorization 3 = 1 := by
    rw [hG]; exact fac (by decide) Nat.prime_three (by decide) (by decide)
  have data : ∀ (p : ℕ) [Fact p.Prime], (Nat.card G).factorization p = 1 → p ≠ 168 →
      p ≠ 1 → Nat.card (Sylow p G) ∣ 168 / p ∧ Nat.card (Sylow p G) % p = 1 % p ∧
      Nat.card (Sylow p G) ≠ 1 := by
    intro p _ f hp hp1
    let P : Sylow p G := default
    have cP : Nat.card P = p := by rw [P.card_eq_multiplicity, f, pow_one]
    have ind : (P : Subgroup G).index = 168 / p := by
      have m := (P : Subgroup G).card_mul_index
      rw [cP, hG] at m
      rw [← m, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    refine ⟨ind ▸ P.card_dvd_index, card_sylow_modEq_one p G, fun h => ?_⟩
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h).1
    have n : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    rcases n.eq_bot_or_eq_top with b | b
    · rw [b, card_bot] at cP
      exact hp1 cP.symm
    · rw [b, card_top, hG] at cP
      exact hp cP.symm
  obtain ⟨d7, m7, n7⟩ := data 7 f7 (by decide) (by decide)
  obtain ⟨d3, m3, n3⟩ := data 3 f3 (by decide) (by decide)
  have s7 : Nat.card (Sylow 7 G) = 8 := by
    have mem : Nat.card (Sylow 7 G) ∈ Nat.divisors 24 := Nat.mem_divisors.2 ⟨d7, by decide⟩
    rw [show Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} by decide] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    omega
  have c7 : Nat.card {H : Subgroup G // Nat.card H = 7} = 8 := (sylowSeven 7 f7).trans s7
  refine ⟨c7, by rw [countOrder 7 (by decide), c7], ?_⟩
  rw [sylowSeven 3 f3]
  have mem : Nat.card (Sylow 3 G) ∈ Nat.divisors 56 := Nat.mem_divisors.2 ⟨d3, by decide⟩
  rw [show Nat.divisors 56 = {1, 2, 4, 7, 8, 14, 28, 56} by decide] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  have n4 : Nat.card (Sylow 3 G) ≠ 4 := by
    intro h
    let f := MulAction.toPermHom G (Sylow 3 G)
    have : Fintype (Sylow 3 G) := Fintype.ofFinite _
    have c4 : Fintype.card (Sylow 3 G) = 4 := by rw [← Nat.card_eq_fintype_card, h]
    rcases (f.normal_ker).eq_bot_or_eq_top with b | b
    · have inj : Function.Injective f := (MonoidHom.ker_eq_bot_iff _).1 b
      have := Nat.card_le_card_of_injective f inj
      rw [hG, Nat.card_perm, h] at this
      exact absurd this (by decide)
    · obtain ⟨P, Q, ne⟩ := Fintype.exists_pair_of_one_lt_card
        (show 1 < Fintype.card (Sylow 3 G) by omega)
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      have : g ∈ f.ker := b ▸ mem_top g
      have t : f g P = P := by rw [MonoidHom.mem_ker.1 this]; rfl
      exact ne (t.symm.trans hg)
  omega

/-- x.grp.zoo.matrix-groups-over-small-fields.12.solution -/
theorem ex12 :
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 168 →
      Nat.card {H : Subgroup G // Nat.card H = 7} = 8 ∧ {x : G | orderOf x = 7}.ncard = 48 ∧
      (Nat.card {H : Subgroup G // Nat.card H = 3} = 7 ∨
        Nat.card {H : Subgroup G // Nat.card H = 3} = 28)) ∧
    (IsSimpleGroup PSL7 ∧ Nat.card PSL7 = 168 ∧ {x : PSL7 | orderOf x = 3}.ncard = 56 ∧
      Nat.card {H : Subgroup PSL7 // Nat.card H = 3} = 28 ∧
      {x : PSL7 | orderOf x = 7}.ncard = 48) := by
  refine ⟨fun G _ _ h => simple168 G h, ?_⟩
  have simple : IsSimpleGroup PSL7 := Seven.seven.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have card : Nat.card PSL7 = 168 := Seven.psl
  have : Finite PSL7 := Nat.finite_of_card_ne_zero (by omega)
  have counts := Seven.seven.2.2.2.2.2.1
  have o3 : {x : PSL7 | orderOf x = 3}.ncard = 56 := counts 2
  have o7 : {x : PSL7 | orderOf x = 7}.ncard = 48 := counts 4
  have h := countOrder (G := PSL7) 3 Nat.prime_three
  exact ⟨simple, card, o3, by omega, o7⟩

/-! ### Exercise 13 -/

abbrev V3 := Fin 3 → ZMod 2
abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 2)

def pairs3 : Finset (V3 × V3) := Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0

lemma nil_image : (Finset.univ.filter fun N : M3 => N ≠ 0 ∧ N * N = 0) =
    pairs3.image fun p => vecMulVec p.1 p.2 := by decide +kernel

lemma nil_inj : (pairs3.image fun p => vecMulVec p.1 p.2).card = pairs3.card := by decide +kernel

/-- x.grp.zoo.matrix-groups-over-small-fields.13.solution -/
theorem ex13 :
    {g : GL (Fin 3) (ZMod 2) | orderOf g = 2}.ncard = 21 ∧
    (∀ g : GL (Fin 3) (ZMod 2), (g ^ 2 = 1 ↔ (g.val + 1) ^ 2 = 0) ∧ (g ≠ 1 ↔ g.val + 1 ≠ 0)) ∧
    (∀ g : GL (Fin 3) (ZMod 2), orderOf g = 2 ↔ (g.val + 1) ≠ 0 ∧ (g.val + 1) ^ 2 = 0) ∧
    (∀ g : GL (Fin 3) (ZMod 2), orderOf g = 2 ↔
      ∃! p : V3 × V3, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0 ∧ g.val = 1 + vecMulVec p.1 p.2) ∧
    (∀ v f : V3, v ≠ 0 → f ≠ 0 → f ⬝ᵥ v = 0 →
      ∃ g : GL (Fin 3) (ZMod 2), g.val = 1 + vecMulVec v f ∧ g⁻¹ = g ∧ orderOf g = 2) ∧
    pairs3.card = 21 ∧
    {x : PSL7 | orderOf x = 2}.ncard = 21 := by
  have c21 : {g : GL (Fin 3) (ZMod 2) | orderOf g = 2}.ncard = 21 :=
    Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Fano.certificate.2.2.2.2.2 1
  have two : (2 : M3) = 0 := by decide
  have add1 : ∀ M : M3, M + 1 + 1 = M := fun M => by
    rw [add_assoc, one_add_one_eq_two, two, add_zero]
  have sq : ∀ M : M3, (M + 1) ^ 2 = M ^ 2 + 1 := fun M => by
    rw [sq, sq, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
      show M * M + M + (M + 1) = M * M + (M + M) + 1 by abel, ← two_mul, two, zero_mul, add_zero]
  have zero1 : ∀ M : M3, M + 1 = 0 ↔ M = 1 := fun M => by
    constructor
    · intro h
      rw [← add1 M, h, zero_add]
    · rintro rfl
      rw [one_add_one_eq_two, two]
  have a : ∀ g : GL (Fin 3) (ZMod 2), g ^ 2 = 1 ↔ (g.val + 1) ^ 2 = 0 := fun g => by
    rw [sq, zero1, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have b : ∀ g : GL (Fin 3) (ZMod 2), g ≠ 1 ↔ g.val + 1 ≠ 0 := fun g => by
    rw [Ne, Ne, zero1, Units.val_eq_one]
  have c : ∀ g : GL (Fin 3) (ZMod 2), orderOf g = 2 ↔ (g.val + 1) ≠ 0 ∧ (g.val + 1) ^ 2 = 0 :=
    fun g => by rw [ord2, a, b, and_comm]
  have back : ∀ N : M3, N + 1 = 1 + N := fun N => add_comm _ _
  have inv : ∀ (g : GL (Fin 3) (ZMod 2)) (N : M3), g.val = 1 + N → g.val + 1 = N := by
    intro g N h; rw [h, add_comm 1 N, add1]
  have mk : ∀ v f : V3, v ≠ 0 → f ≠ 0 → f ⬝ᵥ v = 0 →
      ∃ g : GL (Fin 3) (ZMod 2), g.val = 1 + vecMulVec v f ∧ g⁻¹ = g ∧ orderOf g = 2 := by
    intro v f hv hf h
    have m : vecMulVec v f ∈ Finset.univ.filter fun N : M3 => N ≠ 0 ∧ N * N = 0 := by
      rw [nil_image]
      exact Finset.mem_image.2 ⟨(v, f), by simp [pairs3, hv, hf, h], rfl⟩
    obtain ⟨n0, n2⟩ := (Finset.mem_filter.1 m).2
    have s : (1 + vecMulVec v f) * (1 + vecMulVec v f) = 1 := by
      have := sq (vecMulVec v f)
      rw [back, pow_two, pow_two, n2, zero_add] at this
      exact this
    let g : GL (Fin 3) (ZMod 2) := ⟨1 + vecMulVec v f, 1 + vecMulVec v f, s, s⟩
    refine ⟨g, rfl, rfl, (c g).2 ?_⟩
    rw [inv g _ rfl, pow_two]
    exact ⟨n0, n2⟩
  have d : ∀ g : GL (Fin 3) (ZMod 2), orderOf g = 2 ↔
      ∃! p : V3 × V3, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ⬝ᵥ p.1 = 0 ∧ g.val = 1 + vecMulVec p.1 p.2 := by
    intro g
    constructor
    · intro h
      obtain ⟨n0, n2⟩ := (c g).1 h
      have m : g.val + 1 ∈ Finset.univ.filter fun N : M3 => N ≠ 0 ∧ N * N = 0 := by
        rw [Finset.mem_filter, ← pow_two]
        exact ⟨Finset.mem_univ _, n0, n2⟩
      rw [nil_image, Finset.mem_image] at m
      obtain ⟨p, hp, e⟩ := m
      have hp' := (Finset.mem_filter.1 hp).2
      have eg : g.val = 1 + vecMulVec p.1 p.2 := by rw [e, ← back, add1]
      refine ⟨p, ⟨hp'.1, hp'.2.1, hp'.2.2, eg⟩, fun q hq => ?_⟩
      have hq' : q ∈ pairs3 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.1, hq.2.1, hq.2.2.1⟩
      exact Finset.card_image_iff.1 nil_inj hq' hp ((inv g _ hq.2.2.2).symm.trans e.symm)
    · rintro ⟨p, ⟨hv, hf, h, e⟩, -⟩
      obtain ⟨k, ke, -, ko⟩ := mk p.1 p.2 hv hf h
      rwa [Units.ext (e.trans ke.symm)]
  refine ⟨c21, fun g => ⟨a g, b g⟩, c, d, mk, by decide +kernel, ?_⟩
  exact Seven.seven.2.2.2.2.2.1 1

end Arche.Lessons.Sol.L8.B24
