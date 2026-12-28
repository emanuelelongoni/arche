import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The solutions of `x ^ p = 1` and the subgroups of order `p` of a finite group
-/

namespace Arche.Lessons.PGroups.ElementsOfOrderP

open Subgroup Equiv.Perm

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- The solutions of `x ^ p = 1` are `1` and the elements of order `p`. -/
theorem card_solutions (hp : p.Prime) :
    Nat.card {x : G // x ^ p = 1} = Nat.card {x : G // orderOf x = p} + 1 := by
  classical
  have := Fact.mk hp
  have := Fintype.ofFinite G
  let e : {x : G // x ^ p = 1} ≃ Option {x : G // orderOf x = p} :=
    { toFun := fun x => if h : x.1 = 1 then none else some ⟨x.1, orderOf_eq_prime x.2 h⟩
      invFun := fun y => y.elim ⟨1, one_pow p⟩ fun x => ⟨x.1, orderOf_dvd_iff_pow_eq_one.1 x.2.dvd⟩
      left_inv := fun x => by
        by_cases h : x.1 = 1
        · simp [h, Subtype.ext_iff]
        · simp [h]
      right_inv := fun y => by
        cases y with
        | none => simp
        | some x =>
          have : x.1 ≠ 1 := fun h => hp.one_lt.ne (by rw [← x.2, h, orderOf_one])
          simp [this] }
  rw [Nat.card_congr e, Finite.card_option]

/-- Each subgroup of order `p` has `p - 1` elements of order `p`, and each element of order `p` lies
in exactly one subgroup of order `p`. -/
theorem card_order_p (hp : p.Prime) :
    Nat.card {x : G // orderOf x = p} = (p - 1) * Nat.card {K : Subgroup G // Nat.card K = p} := by
  classical
  have := Fact.mk hp
  -- an element `x ≠ 1` of a subgroup `K` of order `p` has order `p` and generates `K`
  have order {K : Subgroup G} (hK : Nat.card K = p) {x : G} (hx : x ∈ K) (h1 : x ≠ 1) :
      orderOf x = p := by
    have : orderOf x ∣ p := hK ▸ orderOf_dvd_natCard K hx
    exact (hp.eq_one_or_self_of_dvd _ this).resolve_left fun h => h1 (orderOf_eq_one_iff.1 h)
  have gen {K : Subgroup G} (hK : Nat.card K = p) {x : G} (hx : x ∈ K) (h : orderOf x = p) :
      zpowers x = K :=
    eq_of_le_of_card_ge (zpowers_le.2 hx) (by rw [hK, Nat.card_zpowers, h])
  let e : {x : G // orderOf x = p} ≃
      Σ K : {K : Subgroup G // Nat.card K = p}, {x : K.1 // x ≠ 1} :=
    { toFun := fun x => ⟨⟨zpowers x.1, by rw [Nat.card_zpowers, x.2]⟩, ⟨x.1, mem_zpowers _⟩,
        fun h => hp.one_lt.ne (by rw [← x.2, show x.1 = 1 from congrArg Subtype.val h, orderOf_one])⟩
      invFun := fun y => ⟨y.2.1.1, order y.1.2 y.2.1.2 fun h => y.2.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨x, hx⟩, h1⟩
        have ox := order hK hx fun h => h1 (Subtype.ext h)
        obtain rfl := gen hK hx ox
        rfl }
  have c (K : {K : Subgroup G // Nat.card K = p}) : Nat.card {x : K.1 // x ≠ 1} = p - 1 := by
    have h := Set.ncard_add_ncard_compl ({1} : Set K.1)
    rw [Set.ncard_singleton, K.2] at h
    have h2 : Nat.card {x : K.1 // x ≠ 1} = ({1}ᶜ : Set K.1).ncard := rfl
    omega
  have := Fintype.ofFinite {K : Subgroup G // Nat.card K = p}
  rw [Nat.card_congr e, Nat.card_sigma]
  simp only [c, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  rw [mul_comm]

/-- If the number of solutions is a multiple of `p`, the number `t` of subgroups of order `p` is
`1` modulo `p`: then `(p - 1) t + 1 ≡ 0`. -/
theorem subgroups_modEq (hp : p.Prime) (h : p ∣ Nat.card {x : G // x ^ p = 1}) :
    Nat.card {K : Subgroup G // Nat.card K = p} ≡ 1 [MOD p] := by
  rw [card_solutions hp, card_order_p hp] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  rw [← ZMod.natCast_eq_zero_iff] at h
  push_cast [Nat.cast_sub hp.one_le, ZMod.natCast_self] at h ⊢
  linear_combination -h

/-- `grp.pgroups.counting-elements-of-order-p.proof-cyclic-shift-on-p-tuples`. The last part is the
remark on primes that do not divide `|G|`. -/
theorem cyclic_shift {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] [Finite G] :
    (p ∣ Nat.card G →
      p ∣ Nat.card {x : G // x ^ p = 1} ∧
      (Nat.card {x : G // orderOf x = p} : ℤ) ≡ -1 [ZMOD p] ∧
      Nat.card {K : Subgroup G // Nat.card K = p} ≡ 1 [MOD p]) ∧
    (¬ p ∣ Nat.card G → ∀ x : G, x ^ p = 1 ↔ x = 1) := by
  classical
  have := Fact.mk hp
  refine ⟨fun hG => ?_, fun hG x => ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩⟩
  · have := Fintype.ofFinite G
    -- `X` is the set of `p`-tuples with product `1`; it has `|G| ^ (p - 1)` elements
    have hX : p ∣ Fintype.card (vectorsProdEqOne G p) := by
      rw [VectorsProdEqOne.card, ← Nat.card_eq_fintype_card]
      exact hG.trans (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.one_lt))
    -- the rotation, whose `p`-th power is the identity
    let r : vectorsProdEqOne G p → vectorsProdEqOne G p := fun v => VectorsProdEqOne.rotate v 1
    have hr (k : ℕ) (v) : r^[k] v = VectorsProdEqOne.rotate v k := by
      induction k with
      | zero => exact (VectorsProdEqOne.rotate_zero v).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        exact VectorsProdEqOne.rotate_rotate v k 1
    have hrp : r^[p ^ 1] = id := funext fun v => by
      rw [pow_one, hr]; exact VectorsProdEqOne.rotate_length v
    -- the fixed points are the constant tuples `(x, …, x)` with `x ^ p = 1`
    let c (x : {x : G // x ^ p = 1}) : r.fixedPoints :=
      ⟨⟨List.Vector.replicate p x.1, (List.prod_replicate p x.1).trans x.2⟩,
        Subtype.ext (Subtype.ext (List.rotate_replicate x.1 p 1))⟩
    have hc : Function.Bijective c := by
      constructor
      · intro x y h
        have h1 : List.replicate p x.1 = List.replicate p y.1 :=
          congrArg (fun z : r.fixedPoints => z.1.1.1) h
        exact Subtype.ext (List.replicate_right_injective hp.ne_zero h1)
      · rintro ⟨⟨⟨l, hl⟩, h1⟩, h2⟩
        have h3 : l.rotate 1 = l :=
          congrArg (fun z : vectorsProdEqOne G p => z.1.1) (show r _ = _ from h2)
        obtain ⟨x, hx⟩ := List.rotate_one_eq_self_iff_eq_replicate.1 h3
        rw [hl] at hx
        subst hx
        exact ⟨⟨x, (List.prod_replicate p x).symm.trans h1⟩, rfl⟩
    have first : p ∣ Nat.card {x : G // x ^ p = 1} := by
      rw [Nat.card_congr (Equiv.ofBijective c hc), Nat.card_eq_fintype_card]
      exact Nat.modEq_zero_iff_dvd.1
        ((card_fixedPoints_modEq hrp).symm.trans (Nat.modEq_zero_iff_dvd.2 hX))
    refine ⟨first, ?_, subgroups_modEq hp first⟩
    rw [card_solutions hp] at first
    refine (Int.modEq_iff_dvd.2 ?_).symm
    have := Int.natCast_dvd_natCast.2 first
    push_cast at this
    simpa using this
  · have h1 : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one h
    refine orderOf_eq_one_iff.1 ((hp.eq_one_or_self_of_dvd _ h1).resolve_right fun h2 => hG ?_)
    exact h2 ▸ orderOf_dvd_natCard x

end Arche.Lessons.PGroups.ElementsOfOrderP
