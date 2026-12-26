import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# The automorphisms of a cyclic group

Certificates for two proofs of the theorem on `Aut(C_n)` and `Aut(C)`: by picking out the bijective
power maps, and by matching automorphisms with generators.

"`C` is cyclic with generator `a`" is `∀ x, x ∈ Subgroup.zpowers a`; exponents are integers.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfCyclicGroups

open Subgroup

variable {C : Type*} [Group C]

/-- The bijection `f` is the power map `p_k`. -/
def IsPower (f : MulAut C) (k : ℤ) : Prop := ∀ x, f x = x ^ k

/-- Parts 1 to 3 of `grp.homs.aut-of-cyclic`, for `C = ⟨a⟩` of order `n`. -/
def FiniteClaim (C : Type*) [Group C] (a : C) (n : ℕ) : Prop :=
  -- 1
  (∀ k : ℤ, (∃ f : MulAut C, IsPower f k) ↔ Int.gcd k n = 1) ∧
  -- 2
  ((∀ f : MulAut C, (∃ k : ℤ, f a = a ^ k) ∧ ∀ k : ℤ, f a = a ^ k → IsPower f k) ∧
    ∀ k l : ℤ, (∀ x : C, x ^ k = x ^ l) ↔ k ≡ l [ZMOD n]) ∧
  -- 3
  ((∃ Φ : (ZMod n)ˣ ≃* MulAut C, ∀ (v : (ZMod n)ˣ) (k : ℤ), (k : ZMod n) = v → IsPower (Φ v) k) ∧
    (∀ f g : MulAut C, f * g = g * f) ∧ Nat.card (MulAut C) = Nat.totient n)

/-- Part 4 of `grp.homs.aut-of-cyclic`, for an infinite cyclic group `C`. -/
def InfiniteClaim (C : Type*) [Group C] : Prop :=
  (∃ f g : MulAut C, IsPower f 1 ∧ IsPower g (-1) ∧ f ≠ g ∧ ∀ h : MulAut C, h = f ∨ h = g) ∧
  Nat.card (MulAut C) = 2 ∧
  ∃ Ψ : ℤˣ ≃* MulAut C, ∀ v : ℤˣ, IsPower (Ψ v) v

/-- The whole theorem. -/
def AutOfCyclicClaim.{w} : Prop :=
  (∀ (C : Type w) [Group C] (a : C) (n : ℕ), 1 ≤ n → Nat.card C = n → (∀ x, x ∈ zpowers a) →
    FiniteClaim C a n) ∧
  ∀ (C : Type w) [Group C] (a : C), Infinite C → (∀ x, x ∈ zpowers a) → InfiniteClaim C

/-! ### What both proofs cite -/

theorem order_generator {a : C} {n : ℕ} (hn : Nat.card C = n) (ha : ∀ x, x ∈ zpowers a) :
    orderOf a = n := (orderOf_eq_card_of_forall_mem_zpowers ha).trans hn

theorem order_infinite [Infinite C] {a : C} (ha : ∀ x, x ∈ zpowers a) : orderOf a = 0 :=
  (orderOf_eq_card_of_forall_mem_zpowers ha).trans Nat.card_eq_zero_of_infinite

/-- A homomorphism with `f(a) = a^k` is the `k`-th power map. -/
theorem power_of_generator {a : C} (ha : ∀ x, x ∈ zpowers a) (f : C →* C) {k : ℤ}
    (h : f a = a ^ k) (x : C) : f x = x ^ k := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ha x)
  rw [map_zpow, h, zpow_comm]

/-- Power maps agree when they agree at the generator. -/
theorem powers_agree {a : C} (ha : ∀ x, x ∈ zpowers a) (k l : ℤ) :
    (∀ x : C, x ^ k = x ^ l) ↔ k ≡ l [ZMOD orderOf a] := by
  rw [← zpow_eq_zpow_iff_modEq]
  refine ⟨fun h => h a, fun h x => ?_⟩
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ha x)
  rw [zpow_comm, h, zpow_comm]

/-- A unit modulo `n` is a class coprime to `n`. -/
theorem unit_iff (n : ℕ) (k : ℤ) : IsUnit (k : ZMod n) ↔ Int.gcd k n = 1 := by
  rw [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]

theorem ext_power {f g : MulAut C} {k : ℤ} (hf : IsPower f k) (hg : IsPower g k) : f = g :=
  MulEquiv.ext fun x => (hf x).trans (hg x).symm

/-- The end of part 3: a unit group modulo `n` is abelian of order `φ(n)`. -/
theorem abelian_and_card {n : ℕ} (hn : 1 ≤ n) (Φ : (ZMod n)ˣ ≃* MulAut C) :
    (∀ f g : MulAut C, f * g = g * f) ∧ Nat.card (MulAut C) = Nat.totient n := by
  constructor
  · intro f g
    apply Φ.symm.injective
    rw [map_mul, map_mul, mul_comm]
  · have : NeZero n := ⟨by omega⟩
    rw [← Nat.card_congr Φ.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

/-- Part 4 from its two halves: `p₁` and `p₋₁` are automorphisms, and there are no others. -/
theorem infinite_claim [Infinite C] {a : C} (ha : ∀ x, x ∈ zpowers a) (g : MulAut C)
    (hg : IsPower g (-1)) (all : ∀ f : MulAut C, IsPower f 1 ∨ IsPower f (-1)) :
    InfiniteClaim C := by
  have one : IsPower (1 : MulAut C) 1 := fun x => (zpow_one x).symm
  -- they differ, because `a` has infinite order
  have exponents : ∀ {f : MulAut C} {k l : ℤ}, IsPower f k → IsPower f l → k = l := by
    intro f k l hk hl
    have := (powers_agree ha k l).mp fun x => (hk x).symm.trans (hl x)
    rwa [order_infinite ha, Nat.cast_zero, Int.modEq_zero_iff] at this
  have exist : ∀ v : ℤˣ, ∃ f : MulAut C, IsPower f v := by
    intro v
    rcases Int.units_eq_one_or v with rfl | rfl
    · exact ⟨1, one⟩
    · exact ⟨g, hg⟩
  choose F hF using exist
  let Ψ : ℤˣ →* MulAut C := MonoidHom.mk' F fun v w => by
    refine ext_power (hF _) fun x => ?_
    rw [MulAut.mul_apply, hF, hF, ← zpow_mul, Units.val_mul, mul_comm]
  have bij : Function.Bijective Ψ := by
    constructor
    · intro v w h
      have hw : IsPower (F v) w := by rw [show F v = F w from h]; exact hF w
      exact Units.ext (exponents (hF v) hw)
    · intro f
      rcases all f with h | h
      · exact ⟨1, ext_power (hF 1) h⟩
      · exact ⟨-1, ext_power (hF (-1)) h⟩
  let e := MulEquiv.ofBijective Ψ bij
  refine ⟨⟨1, g, one, hg, ?_, fun h => ?_⟩, ?_, e, hF⟩
  · rintro rfl
    exact absurd (exponents one hg) (by decide)
  · exact (all h).imp (fun k => ext_power k one) (fun k => ext_power k hg)
  · rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-! ### Proof A: pick out the bijective power maps -/

section PowerMaps

/-- Part 1, first half: Bezout gives an inverse power map. -/
theorem automorphism_of_coprime {a : C} {n : ℕ} (ha : ∀ x, x ∈ zpowers a) (oa : orderOf a = n)
    {k : ℤ} (hk : Int.gcd k n = 1) : ∃ f : MulAut C, IsPower f k := by
  obtain ⟨s, t, bezout⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hk
  have inverse : ∀ x : C, x ^ (s * k) = x := by
    intro x
    have : s * k ≡ 1 [ZMOD orderOf a] := by
      rw [oa, ← bezout]
      exact (Int.modEq_iff_dvd).mpr ⟨t, by ring⟩
    simpa only [zpow_one] using (powers_agree ha _ _).mpr this x
  refine ⟨{ toFun := fun x => x ^ k
            invFun := fun x => x ^ s
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            map_mul' := fun x y => ?_ }, fun x => rfl⟩
  · change (x ^ k) ^ s = x
    rw [← zpow_mul, mul_comm, inverse]
  · change (x ^ s) ^ k = x
    rw [← zpow_mul, inverse]
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ha x)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (ha y)
    exact (Commute.zpow_zpow_self a i j).mul_zpow k

/-- Part 1, second half: for `d = gcd(k, n) > 1` the element `a^(n/d)` lies in the kernel. -/
theorem coprime_of_automorphism {a : C} {n : ℕ} (hn : 1 ≤ n) (oa : orderOf a = n) {k : ℤ}
    (f : MulAut C) (hf : IsPower f k) : Int.gcd k n = 1 := by
  by_contra hd
  obtain ⟨d, ed⟩ : ∃ d, d = Int.gcd k n := ⟨_, rfl⟩
  rw [← ed] at hd
  obtain ⟨q, hq⟩ : (d : ℤ) ∣ k := ed ▸ Int.gcd_dvd_left ..
  obtain ⟨m, hm⟩ : d ∣ n := by
    have : (d : ℤ) ∣ n := ed ▸ Int.gcd_dvd_right ..
    exact_mod_cast this
  -- here `m = n/d` and `q = k/d`
  have m_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have d_pos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have m_lt : m < n := by
    rw [hm]
    exact (Nat.lt_mul_iff_one_lt_left m_pos).mpr (by omega)
  have ne : a ^ m ≠ 1 := pow_ne_one_of_lt_orderOf m_pos.ne' (oa ▸ m_lt)
  have killed : f (a ^ m) = 1 := by
    rw [hf, ← zpow_natCast, ← zpow_mul, hq,
      show (m : ℤ) * (d * q) = (n : ℤ) * q by rw [hm]; push_cast; ring, zpow_mul, zpow_natCast,
      ← oa, pow_orderOf_eq_one, one_zpow]
  exact ne (f.injective (killed.trans (map_one f).symm))

/-- `grp.homs.aut-of-cyclic.proof-filter-the-power-maps`.
Every endomorphism is a power map; Bezout gives the inverse of `p_k` for `k` coprime to `n`, and
`a^(n/d)` lies in the kernel otherwise; `[k] ↦ p_k` is then checked to be an isomorphism. In the
infinite case surjectivity of `p_k` gives `km = 1`. -/
theorem aut_of_cyclic_by_power_maps.{w} : AutOfCyclicClaim.{w} := by
  constructor
  · intro C _ a n hn card ha
    have oa := order_generator card ha
    have part1 : ∀ k : ℤ, (∃ f : MulAut C, IsPower f k) ↔ Int.gcd k n = 1 := fun k =>
      ⟨fun ⟨f, hf⟩ => coprime_of_automorphism hn oa f hf, automorphism_of_coprime ha oa⟩
    have part2 : ∀ f : MulAut C, (∃ k : ℤ, f a = a ^ k) ∧ ∀ k : ℤ, f a = a ^ k → IsPower f k :=
      fun f => ⟨(mem_zpowers_iff.mp (ha (f a))).imp fun _ h => h.symm,
        fun k h => power_of_generator ha f.toMonoidHom h⟩
    have equal : ∀ k l : ℤ, (∀ x : C, x ^ k = x ^ l) ↔ k ≡ l [ZMOD n] := by
      intro k l
      rw [powers_agree ha, oa]
    refine ⟨part1, ⟨part2, equal⟩, ?_⟩
    -- part 3: `Φ([k]) = p_k`, for any integer `k` in the class
    have exist : ∀ v : (ZMod n)ˣ, ∃ f : MulAut C, ∀ k : ℤ, (k : ZMod n) = v → IsPower f k := by
      intro v
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (v : ZMod n)
      obtain ⟨f, hf⟩ := (part1 k).mpr ((unit_iff n k).mp (hk ▸ v.isUnit))
      refine ⟨f, fun l hl x => (hf x).trans ?_⟩
      exact (equal k l).mpr ((ZMod.intCast_eq_intCast_iff k l n).mp (hk.trans hl.symm)) x
    choose F hF using exist
    let Φ : (ZMod n)ˣ →* MulAut C := MonoidHom.mk' F fun v w => by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (v : ZMod n)
      obtain ⟨l, hl⟩ := ZMod.intCast_surjective (w : ZMod n)
      refine ext_power (hF (v * w) (k * l) (by rw [Int.cast_mul, hk, hl, Units.val_mul]))
        fun x => ?_
      rw [MulAut.mul_apply, hF w l hl, hF v k hk, ← zpow_mul, mul_comm]
    have inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_one]
      intro v hv
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (v : ZMod n)
      have h1 : k ≡ 1 [ZMOD n] := (equal k 1).mp fun x => by
        rw [← hF v k hk x, show F v = 1 from hv, MulAut.one_apply, zpow_one]
      apply Units.ext
      rw [← hk, (ZMod.intCast_eq_intCast_iff k 1 n).mpr h1, Int.cast_one, Units.val_one]
    have surj : Function.Surjective Φ := by
      intro f
      obtain ⟨⟨k, hk⟩, h⟩ := part2 f
      have unit : IsUnit (k : ZMod n) := (unit_iff n k).mpr ((part1 k).mp ⟨f, h k hk⟩)
      exact ⟨unit.unit, ext_power (hF unit.unit k rfl) (h k hk)⟩
    let e := MulEquiv.ofBijective Φ ⟨inj, surj⟩
    exact ⟨⟨e, hF⟩, abelian_and_card hn e⟩
  · intro C _ a _ ha
    -- inversion is an automorphism, because `C` is abelian
    have comm : ∀ x y : C, x * y = y * x := by
      intro x y
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (ha x)
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp (ha y)
      exact (Commute.zpow_zpow_self a i j).eq
    let inversion : MulAut C :=
      { toFun := fun x => x⁻¹
        invFun := fun x => x⁻¹
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun x y => by rw [mul_inv_rev, comm] }
    refine infinite_claim ha inversion (fun x => (zpow_neg_one x).symm) fun f => ?_
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (ha (f a))
    have power : IsPower f k := power_of_generator ha f.toMonoidHom hk.symm
    -- `a = p_k(a^m) = a^(mk)`
    obtain ⟨y, hy⟩ := f.surjective a
    obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (ha y)
    rw [power, ← zpow_mul] at hy
    have : m * k = 1 := by
      have h : a ^ (m * k) = a ^ (1 : ℤ) := by rw [hy, zpow_one]
      rwa [zpow_eq_zpow_iff_modEq, order_infinite ha, Nat.cast_zero, Int.modEq_zero_iff] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl power
    · exact Or.inr power

end PowerMaps

/-! ### Proof B: automorphisms and generators -/

section Generators

/-- The set of generators of `C`. -/
abbrev Gen (C : Type*) [Group C] := {b : C // ∀ x, x ∈ zpowers b}

/-- An automorphism sends the generator `a` to a generator. -/
def ε {a : C} (ha : ∀ x, x ∈ zpowers a) (f : MulAut C) : Gen C :=
  ⟨f a, fun y => by
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (ha x)
    exact mem_zpowers_iff.mpr ⟨k, (map_zpow f a k).symm⟩⟩

/-- Two automorphisms that agree on the generator are equal. -/
theorem ε_injective {a : C} (ha : ∀ x, x ∈ zpowers a) : Function.Injective (ε ha) := by
  intro f g h
  have h' : f a = g a := congrArg Subtype.val h
  refine MulEquiv.ext fun x => ?_
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (ha x)
  rw [map_zpow, map_zpow, h']

/-- Every generator is the image of `a`: the cited homomorphism with `a ↦ b` is onto, and it is
injective by finiteness, or in the infinite case because its kernel is trivial. -/
theorem ε_surjective {a : C} (ha : ∀ x, x ∈ zpowers a) : Function.Surjective (ε ha) := by
  rintro ⟨b, hb⟩
  have order : orderOf b = orderOf a :=
    (orderOf_eq_card_of_forall_mem_zpowers hb).trans (orderOf_eq_card_of_forall_mem_zpowers ha).symm
  let f : C →* C := monoidHomOfForallMemZpowers ha order.dvd
  have fa : f a = b := monoidHomOfForallMemZpowers_apply_gen ha order.dvd
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hb y)
    exact ⟨a ^ k, by rw [map_zpow, fa]⟩
  have inj : Function.Injective f := by
    rcases finite_or_infinite C with _ | _
    · exact Finite.injective_iff_surjective.mpr surj
    · rw [injective_iff_map_eq_one]
      intro x hx
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (ha x)
      rw [map_zpow, fa, ← zpow_zero b, zpow_eq_zpow_iff_modEq, order_infinite hb, Nat.cast_zero,
        Int.modEq_zero_iff] at hx
      rw [hx, zpow_zero]
  exact ⟨MulEquiv.ofBijective f ⟨inj, surj⟩, Subtype.ext fa⟩

/-- `grp.homs.aut-of-cyclic.proof-generators-to-generators`.
Evaluation at `a` is a bijection from `Aut(C)` onto the set of generators. For order `n` these are
the `a^k` with `k` coprime to `n`, and `f ↦ [k]` is an isomorphism whose inverse is `Φ`; for
infinite order they are `a` and `a⁻¹`. -/
theorem aut_of_cyclic_by_generators.{w} : AutOfCyclicClaim.{w} := by
  constructor
  · intro C _ a n hn card ha
    have oa := order_generator card ha
    -- the cited description of the generators
    have generators : ∀ k : ℤ, (∀ x, x ∈ zpowers (a ^ k)) ↔ Int.gcd k n = 1 := by
      intro k
      rw [← oa, ← mem_zpowers_zpow_iff]
      refine ⟨fun h => h a, fun h x => ?_⟩
      exact (zpowers_le.mpr h) (ha x)
    have part2 : ∀ f : MulAut C, (∃ k : ℤ, f a = a ^ k) ∧ ∀ k : ℤ, f a = a ^ k → IsPower f k :=
      fun f => ⟨(mem_zpowers_iff.mp (ha (f a))).imp fun _ h => h.symm,
        fun k h => power_of_generator ha f.toMonoidHom h⟩
    have part1 : ∀ k : ℤ, (∃ f : MulAut C, IsPower f k) ↔ Int.gcd k n = 1 := by
      intro k
      rw [← generators]
      constructor
      · rintro ⟨f, hf⟩
        rw [← hf a]
        exact (ε ha f).2
      · intro h
        obtain ⟨f, hf⟩ := ε_surjective ha ⟨a ^ k, h⟩
        exact ⟨f, (part2 f).2 k (congrArg Subtype.val hf)⟩
    have equal : ∀ k l : ℤ, a ^ k = a ^ l ↔ (k : ZMod n) = l := by
      intro k l
      rw [zpow_eq_zpow_iff_modEq, oa, ZMod.intCast_eq_intCast_iff]
    refine ⟨part1, ⟨part2, fun k l => by rw [powers_agree ha, oa]⟩, ?_⟩
    -- part 3: `Ψ(f) = [k]` where `f(a) = a^k`
    have exist : ∀ f : MulAut C, ∃ v : (ZMod n)ˣ, ∀ k : ℤ, f a = a ^ k → (k : ZMod n) = v := by
      intro f
      obtain ⟨⟨k, hk⟩, h⟩ := part2 f
      have unit : IsUnit (k : ZMod n) := (unit_iff n k).mpr ((part1 k).mp ⟨f, h k hk⟩)
      exact ⟨unit.unit, fun l hl => (equal l k).mp (hl.symm.trans hk)⟩
    choose P hP using exist
    let Ψ : MulAut C →* (ZMod n)ˣ := MonoidHom.mk' P fun f g => by
      obtain ⟨⟨k, hk⟩, -⟩ := part2 f
      obtain ⟨⟨l, hl⟩, -⟩ := part2 g
      have : (f * g) a = a ^ (k * l) := by rw [MulAut.mul_apply, hl, map_zpow, hk, ← zpow_mul]
      apply Units.ext
      rw [Units.val_mul, ← hP _ _ this, ← hP f k hk, ← hP g l hl, Int.cast_mul]
    have inj : Function.Injective Ψ := by
      intro f g h
      obtain ⟨⟨k, hk⟩, -⟩ := part2 f
      obtain ⟨⟨l, hl⟩, -⟩ := part2 g
      apply ε_injective ha
      apply Subtype.ext
      change f a = g a
      rw [hk, hl, equal, hP f k hk, hP g l hl]
      exact congrArg Units.val h
    have surj : Function.Surjective Ψ := by
      intro v
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (v : ZMod n)
      have h := (generators k).mpr ((unit_iff n k).mp (hk ▸ v.isUnit))
      obtain ⟨f, hf⟩ := ε_surjective ha ⟨a ^ k, h⟩
      exact ⟨f, Units.ext ((hP f k (congrArg Subtype.val hf)).symm.trans hk)⟩
    let e := (MulEquiv.ofBijective Ψ ⟨inj, surj⟩).symm
    refine ⟨⟨e, fun v k hk => ?_⟩, abelian_and_card hn e⟩
    obtain ⟨⟨l, hl⟩, h⟩ := part2 (e v)
    have hv : P (e v) = v := (MulEquiv.ofBijective Ψ ⟨inj, surj⟩).apply_symm_apply v
    refine h k (hl.trans ((equal l k).mpr ?_))
    rw [hP _ l hl, hv, hk]
  · intro C _ a _ ha
    have hinv : ∀ x, x ∈ zpowers a⁻¹ := fun x => by rw [zpowers_inv]; exact ha x
    obtain ⟨g, hg⟩ := ε_surjective ha ⟨a⁻¹, hinv⟩
    have ga : g a = a ^ (-1 : ℤ) := (congrArg Subtype.val hg).trans (zpow_neg_one a).symm
    refine infinite_claim ha g (power_of_generator ha g.toMonoidHom ga) fun f => ?_
    -- `f(a) = a^k` is a generator, so `a = (a^k)^m`
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (ha (f a))
    have power : IsPower f k := power_of_generator ha f.toMonoidHom hk.symm
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp ((ε ha f).2 a)
    change f a ^ m = a at hm
    rw [← hk, ← zpow_mul] at hm
    have : k * m = 1 := by
      have h : a ^ (k * m) = a ^ (1 : ℤ) := by rw [hm, zpow_one]
      rwa [zpow_eq_zpow_iff_modEq, order_infinite ha, Nat.cast_zero, Int.modEq_zero_iff] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl power
    · exact Or.inr power

end Generators

end Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsOfCyclicGroups
