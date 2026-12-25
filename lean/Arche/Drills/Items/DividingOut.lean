import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.homs.first-isomorphism.dividing-out-the-kernel`.
The points `1, 2, 3` are `0, 1, 2`. `G ⧸ N` is the set of cosets `aN`, `f.ker` the kernel and `f.range` the
image of a homomorphism `f`. `zmultiples a` consists of the multiples of `a`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.DividingOut

open AddSubgroup (zmultiples)

/-- The rule `aN ↦ h(a)` is a map on the cosets of `N`: all names of one coset give the same value. Here `h`
is any function on `G`. -/
@[to_additive AddIsMap /-- The rule `a + N ↦ h(a)` is a map on the cosets of `N`, in a group that is written
additively. -/]
def IsMap {G X : Type*} [Group G] (N : Subgroup G) (h : G → X) : Prop :=
  ∃ g : G ⧸ N → X, ∀ a : G, g a = h a

/-- The rule is a map exactly when `h` has the same value at any two names `a`, `an` of one coset. -/
@[to_additive addIsMap_iff /-- The rule is a map exactly when `h` has the same value at any two names `a`,
`a + n` of one coset. -/]
theorem isMap_iff {G X : Type*} [Group G] (N : Subgroup G) (h : G → X) :
    IsMap N h ↔ ∀ a, ∀ n ∈ N, h (a * n) = h a := by
  constructor
  · rintro ⟨g, hg⟩ a n hn
    rw [← hg, ← hg, QuotientGroup.mk_mul_of_mem a hn]
  · intro H
    refine ⟨fun q => h q.out, fun a => ?_⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N a
    change h (Quotient.out (a : G ⧸ N)) = h a
    rw [hn, H a n n.2]

/-- For a homomorphism the rule is a map exactly when each element of `N` goes to the identity. -/
@[to_additive addIsMap_hom /-- For a homomorphism the rule is a map exactly when each element of `N` goes to
zero. -/]
theorem isMap_hom {G H : Type*} [Group G] [Group H] (N : Subgroup G) (f : G →* H) :
    IsMap N f ↔ ∀ n ∈ N, f n = 1 := by
  rw [isMap_iff]
  exact ⟨fun h n hn => by simpa using h 1 n hn, fun h a n hn => by rw [map_mul, h n hn, mul_one]⟩

/-- For a homomorphism to the multiples of one element: it is enough to look at this element. -/
theorem addIsMap_zmultiples {G H : Type*} [AddGroup G] [AddGroup H] (c : G) (f : G →+ H) :
    AddIsMap (zmultiples c) f ↔ f c = 0 := by
  rw [addIsMap_hom]
  refine ⟨fun h => h c (AddSubgroup.mem_zmultiples c), ?_⟩
  rintro h _ ⟨k, rfl⟩
  simp [h]

/-- The permutations of `1, 2, 3`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The subgroup `{e, (1 2 3), (1 3 2)}`. -/
def rotations : Subgroup S3 where
  carrier := {x | x = 1 ∨ x = c[0, 1, 2] ∨ x = c[0, 2, 1]}
  one_mem' := .inl rfl
  mul_mem' {a b} := by revert a b; simp only [Set.mem_ofPred_eq]; decide +kernel
  inv_mem' {a} := by revert a; simp only [Set.mem_ofPred_eq]; decide +kernel

/-- The difference `(x, y) ↦ x - y`, a homomorphism from `ℤ × ℤ` to `ℤ`. -/
def diff : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

/-- `(1, 1)` is not a multiple of `(2, 2)`. -/
theorem one_one : ((1, 1) : ℤ × ℤ) ∉ zmultiples ((2, 2) : ℤ × ℤ) := by
  rintro ⟨k, hk⟩
  have : k * 2 = 1 := by simpa using congrArg Prod.fst hk
  omega

/-- Drill `dev.grp.homs.first-isomorphism.dividing-out-the-kernel/rules-on-cosets`. First, for every
homomorphism and every normal subgroup `N`: the rule is a map exactly when each element of `N` goes to the
identity. Then the five lines: the rule is a map in the first, the third and the fifth, and not in the second
and the fourth. `{e, (1 2 3), (1 3 2)}` is normal. Then the names in the notes: `0` and `10` name one coset of
`10ℤ`, `e` and `(1 2 3)` one coset of the subgroup of `S₃`, and their values differ. In the first line
`(1, 1)` lies in the kernel and not in `N`. -/
theorem rules_on_cosets :
    (∀ (G H : Type*) [Group G] [Group H] (N : Subgroup G) [N.Normal] (f : G →* H),
      IsMap N f ↔ ∀ n ∈ N, f n = 1) ∧
    (AddIsMap (zmultiples ((2, 2) : ℤ × ℤ)) (fun p : ℤ × ℤ => p.1 - p.2) ∧
      ¬ AddIsMap (zmultiples (10 : ℤ)) (fun x : ℤ => (x : ZMod 4)) ∧
      AddIsMap (zmultiples (12 : ℤ)) (fun x : ℤ => (x : ZMod 4)) ∧
      ¬ IsMap rotations (fun a : S3 => a) ∧
      IsMap rotations (fun a : S3 => Equiv.Perm.sign a)) ∧
    (rotations.Normal ∧ (rotations : Set S3) = {1, c[0, 1, 2], c[0, 2, 1]}) ∧
    (((0 : ℤ) : ℤ ⧸ zmultiples (10 : ℤ)) = ((10 : ℤ) : ℤ ⧸ zmultiples (10 : ℤ)) ∧
      ((0 : ℤ) : ZMod 4) ≠ ((10 : ℤ) : ZMod 4)) ∧
    (((1 : S3) : S3 ⧸ rotations) = ((c[0, 1, 2] : S3) : S3 ⧸ rotations) ∧ (1 : S3) ≠ c[0, 1, 2]) ∧
    (diff (1, 1) = 0 ∧ ((1, 1) : ℤ × ℤ) ∉ zmultiples ((2, 2) : ℤ × ℤ)) := by
  refine ⟨fun G H _ _ N _ f => isMap_hom N f, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_⟩, rfl⟩, ⟨?_, by decide⟩,
    ⟨?_, by decide⟩, by simp [diff], one_one⟩
  · exact (addIsMap_zmultiples _ diff).2 (by simp [diff])
  · exact fun h => absurd ((addIsMap_zmultiples _ (Int.castAddHom (ZMod 4))).1 h) (by decide)
  · exact (addIsMap_zmultiples _ (Int.castAddHom (ZMod 4))).2 (by decide)
  · exact fun h => absurd ((isMap_hom _ (MonoidHom.id S3)).1 h c[0, 1, 2] (.inr (.inl rfl))) (by decide)
  · refine (isMap_hom _ Equiv.Perm.sign).2 ?_
    rintro n (rfl | rfl | rfl) <;> decide
  · have h : ∀ n : S3, (n = 1 ∨ n = c[0, 1, 2] ∨ n = c[0, 2, 1]) → ∀ g : S3,
        g * n * g⁻¹ = 1 ∨ g * n * g⁻¹ = c[0, 1, 2] ∨ g * n * g⁻¹ = c[0, 2, 1] := by decide +kernel
    exact h
  · exact QuotientAddGroup.eq.2 (by simp)
  · exact QuotientGroup.eq.2 (.inr (.inl (by simp)))

/-- A function on the integers gives a map on the cosets of `3ℤ` exactly when it has the same value at `x` and
at `x + 3`, for every `x`. -/
theorem mod_three {X : Type*} (h : ℤ → X) :
    AddIsMap (zmultiples (3 : ℤ)) h ↔ ∀ x, h (x + 3) = h x := by
  rw [addIsMap_iff]
  refine ⟨fun H x => H x 3 (AddSubgroup.mem_zmultiples 3), ?_⟩
  rintro H x _ ⟨k, rfl⟩
  have p : Function.Periodic h 3 := H
  simpa using p.int_mul k x

/-- Drill `dev.grp.homs.first-isomorphism.dividing-out-the-kernel/functions-on-cosets`. For every function `h`
on the integers, `x + 3ℤ ↦ h(x)` is a map exactly when `h(x + 3) = h(x)` for every `x`. It is a map for the
first and the last function and not for the other two. The second function is `0` on all of `3ℤ`, but has the
values `1` at `1` and `4` at `4`; the third has the values `0` at `0` and `3` at `3`. In both pairs the two
numbers name one coset. -/
theorem functions_on_cosets :
    (∀ (X : Type*) (h : ℤ → X), AddIsMap (zmultiples (3 : ℤ)) h ↔ ∀ x, h (x + 3) = h x) ∧
    (AddIsMap (zmultiples (3 : ℤ)) (fun x : ℤ => x ^ 2 % 3) ∧
      ¬ AddIsMap (zmultiples (3 : ℤ)) (fun x : ℤ => if 3 ∣ x then 0 else x) ∧
      ¬ AddIsMap (zmultiples (3 : ℤ)) (fun x : ℤ => x % 6) ∧
      AddIsMap (zmultiples (3 : ℤ)) (fun x : ℤ => if 3 ∣ x then (1 : ℤ) else 2)) ∧
    (∀ x : ℤ, x ∈ zmultiples (3 : ℤ) → (if 3 ∣ x then 0 else x) = 0) ∧
    ((if (3 : ℤ) ∣ 1 then (0 : ℤ) else 1) = 1 ∧ (if (3 : ℤ) ∣ 4 then (0 : ℤ) else 4) = 4 ∧
      ((1 : ℤ) : ℤ ⧸ zmultiples (3 : ℤ)) = ((4 : ℤ) : ℤ ⧸ zmultiples (3 : ℤ))) ∧
    ((0 : ℤ) % 6 = 0 ∧ (3 : ℤ) % 6 = 3 ∧
      ((0 : ℤ) : ℤ ⧸ zmultiples (3 : ℤ)) = ((3 : ℤ) : ℤ ⧸ zmultiples (3 : ℤ))) := by
  refine ⟨fun X h => mod_three h, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨by decide, by decide, ?_⟩, by decide, by decide, ?_⟩
  · refine (mod_three _).2 fun x => ?_
    rw [show (x + 3) ^ 2 = x ^ 2 + 3 * (2 * x + 3) by ring, Int.add_mul_emod_self_left]
  · exact fun h => absurd ((mod_three _).1 h 1) (by decide)
  · exact fun h => absurd ((mod_three _).1 h 0) (by decide)
  · refine (mod_three _).2 fun x => ?_
    simp
  · intro x hx
    rw [ite_eq_left (Int.mem_zmultiples_iff.1 hx)]
  · exact QuotientAddGroup.eq.2 (Int.mem_zmultiples_iff.2 (by norm_num))
  · exact QuotientAddGroup.eq.2 (Int.mem_zmultiples_iff.2 (by norm_num))

/-- The homomorphism `x ↦ 12x` from `ℤ/60` to itself. -/
def twelve : ZMod 60 →+ ZMod 60 := AddMonoidHom.mulLeft 12

/-- The subgroup `{0, 15, 30, 45}` of `ℤ/60`. -/
def fifteens : AddSubgroup (ZMod 60) where
  carrier := {x | x ∈ ({0, 15, 30, 45} : Finset (ZMod 60))}
  zero_mem' := by decide
  add_mem' {a b} ha hb :=
    (by decide : ∀ a ∈ ({0, 15, 30, 45} : Finset (ZMod 60)), ∀ b ∈ ({0, 15, 30, 45} : Finset (ZMod 60)),
      a + b ∈ ({0, 15, 30, 45} : Finset (ZMod 60))) a ha b hb
  neg_mem' {a} ha :=
    (by decide : ∀ a ∈ ({0, 15, 30, 45} : Finset (ZMod 60)),
      -a ∈ ({0, 15, 30, 45} : Finset (ZMod 60))) a ha

/-- Drill `dev.grp.homs.first-isomorphism.dividing-out-the-kernel/count-the-steps`. For every group `G` with
`60` elements, every homomorphism `f` on `G` with `5` values, every normal subgroup `N` with `4` elements in
the kernel of `f`, and the map `g` with `g(aN) = f(a)`: the kernel of `f` has `12` elements, `G/N` has `15`,
the kernel of `g` has `3` and the image of `g` has `5`. Each fibre of `f` has `12` elements. The kernel of `g`
consists of the cosets `kN` with `k` in the kernel of `f`, and the image of `g` is that of `f`. The last part
is the example `f(x) = 12x` on `ℤ/60` with `N = {0, 15, 30, 45}`, which meets all the assumptions. -/
theorem count_the_steps :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal] (g : G ⧸ N → H),
      Nat.card G = 60 → Nat.card f.range = 5 → Nat.card N = 4 → N ≤ f.ker → (∀ a : G, g a = f a) →
      (Nat.card f.ker = 12 ∧ Nat.card (G ⧸ N) = 15 ∧ Nat.card {q | g q = 1} = 3 ∧
        Nat.card (Set.range g) = 5) ∧
      (∀ a, Nat.card {x | f x = f a} = 12) ∧
      {q | g q = 1} = (fun k : G => (k : G ⧸ N)) '' f.ker ∧
      Set.range g = Set.range f) ∧
    (Nat.card (ZMod 60) = 60 ∧ Nat.card twelve.range = 5 ∧ Nat.card fifteens = 4 ∧
      fifteens ≤ twelve.ker ∧ (∀ x, twelve x = 12 * x) ∧
      (fifteens : Set (ZMod 60)) = {0, 15, 30, 45}) := by
  constructor
  · intro G H _ _ f N _ g hG hf hN hle hg
    have k : Nat.card f.ker = 12 := by
      have := Subgroup.card_ker_mul_card_range f
      rw [hG, hf] at this; omega
    have q : Nat.card (G ⧸ N) = 15 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup N
      rw [hG, hN] at this; omega
    obtain rfl : g = QuotientGroup.lift N f hle := by
      funext x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      exact hg a
    have r : Set.range (QuotientGroup.lift N f hle) = Set.range f := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    have r5 : Nat.card (Set.range (QuotientGroup.lift N f hle)) = 5 := by rw [r]; exact hf
    refine ⟨⟨k, q, ?_, r5⟩, fun a => ?_, ?_, r⟩
    · have := Subgroup.card_ker_mul_card_range (QuotientGroup.lift N f hle)
      change _ * Nat.card (Set.range (QuotientGroup.lift N f hle)) = _ at this
      rw [q, r5] at this
      change Nat.card (QuotientGroup.lift N f hle).ker = 3
      omega
    · rw [← k]
      refine Nat.card_congr ⟨fun x => ⟨a⁻¹ * x, ?_⟩, fun y => ⟨a * y, ?_⟩, fun x => ?_, fun y => ?_⟩
      · have : f x = f a := x.2
        rw [MonoidHom.mem_ker, map_mul, map_inv, this, inv_mul_cancel]
      · change f (a * y) = f a
        rw [map_mul, MonoidHom.mem_ker.1 y.2, mul_one]
      · simp
      · simp
    · ext x
      constructor
      · intro hx
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
  · have n : Nat.card (ZMod 60) = 60 := Nat.card_zmod 60
    have k : Nat.card twelve.ker = 12 := by
      change Nat.card {x : ZMod 60 // 12 * x = 0} = 12
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      decide +kernel
    refine ⟨n, ?_, ?_, ?_, fun _ => rfl, ?_⟩
    · have := AddSubgroup.card_ker_mul_card_range twelve
      rw [n, k] at this; omega
    · change Nat.card ↥({0, 15, 30, 45} : Finset (ZMod 60)) = 4
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      decide
    · exact (by decide : ∀ a ∈ ({0, 15, 30, 45} : Finset (ZMod 60)), 12 * a = 0)
    · ext x
      change x ∈ ({0, 15, 30, 45} : Finset (ZMod 60)) ↔ _
      simp

/-- The homomorphism from `ℤ/12` to `ℤ/18` that sends `1` to `c`, where `12c = 0`. -/
def send (c : ZMod 18) (h : (12 : ℤ) • c = 0) : ZMod 12 →+ ZMod 18 :=
  ZMod.lift 12 ⟨zmultiplesHom (ZMod 18) c, by simpa using h⟩

/-- `send c` sends `1` to `c`. -/
theorem send_one (c : ZMod 18) (h : (12 : ℤ) • c = 0) : send c h 1 = c := by
  have := ZMod.lift_coe 12 ⟨zmultiplesHom (ZMod 18) c, by simpa using h⟩ 1
  simpa [send] using this

/-- The values of a homomorphism on `ℤ/12` are the multiples of its value at `1`. -/
theorem range_eq (f : ZMod 12 →+ ZMod 18) : Nat.card f.range = addOrderOf (f 1) := by
  rw [← Nat.card_zmultiples]
  congr 2
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val, ?_⟩
    change (a.val : ℤ) • f 1 = f a
    rw [← map_zsmul]
    simp
  · rintro ⟨k, rfl⟩
    exact ⟨k • 1, map_zsmul f k 1⟩

/-- Drill `dev.grp.homs.first-isomorphism.dividing-out-the-kernel/size-of-the-image`. For all groups `G` with
`12` and `H` with `18` elements and every homomorphism `f` between them, the number of values is `12` divided
by the size of the kernel; it divides `12`, `18` and `6`, and is not `4`, `9` or `12`. The homomorphisms from
`ℤ/12` to `ℤ/18` that send `1` to `3` and `1` to `9` exist, and have six and two values. -/
theorem size_of_the_image :
    (∀ (G H : Type*) [Group G] [Group H] (f : G →* H), Nat.card G = 12 → Nat.card H = 18 →
      Nat.card f.range = 12 / Nat.card f.ker ∧
      (Nat.card f.range ∣ 12 ∧ Nat.card f.range ∣ 18 ∧ Nat.card f.range ∣ 6) ∧
      Nat.card f.range ≠ 4 ∧ Nat.card f.range ≠ 9 ∧ Nat.card f.range ≠ 12) ∧
    (Nat.card (ZMod 12) = 12 ∧ Nat.card (ZMod 18) = 18 ∧
      (∃ f : ZMod 12 →+ ZMod 18, f 1 = 3 ∧ Nat.card f.range = 6) ∧
      (∃ f : ZMod 12 →+ ZMod 18, f 1 = 9 ∧ Nat.card f.range = 2)) := by
  constructor
  · intro G H _ _ f hG hH
    have m := Subgroup.card_ker_mul_card_range f
    rw [hG] at m
    have d : Nat.card f.range ∣ 12 := Dvd.intro_left _ m
    have e : Nat.card f.range ∣ 18 := hH ▸ Subgroup.card_subgroup_dvd_card f.range
    have pos : 0 < Nat.card f.ker := Nat.pos_of_ne_zero fun h => by rw [h] at m; omega
    refine ⟨(Nat.div_eq_of_eq_mul_right pos m.symm).symm, ⟨d, e, Nat.dvd_gcd d e⟩, ?_, ?_, ?_⟩ <;>
      intro h <;> rw [h] at d e <;> revert d e <;> decide
  · refine ⟨Nat.card_zmod 12, Nat.card_zmod 18, ⟨send 3 (by decide), send_one _ _, ?_⟩,
      send 9 (by decide), send_one _ _, ?_⟩
    · rw [range_eq, send_one]
      exact (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩
    · rw [range_eq, send_one]
      exact (addOrderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩

/-- The homomorphism `(x, y) ↦ (x - y, y + 2ℤ)`. -/
def both : ℤ × ℤ →+ ℤ × ZMod 2 :=
  diff.prod ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ))

/-- Every pair is a value of `both`. -/
theorem both_surjective : Function.Surjective both := by
  rintro ⟨m, e⟩
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective e
  exact ⟨(m + y, y), by simp [both, diff]⟩

/-- `both` is zero exactly when `x = y` and `y` is even. -/
theorem both_zero (x y : ℤ) : both (x, y) = 0 ↔ x = y ∧ Even y := by
  simp [both, diff, Prod.ext_iff, sub_eq_zero, ZMod.intCast_eq_zero_iff_even]

/-- The kernel of `both` consists of the multiples of `(2, 2)`. -/
theorem both_ker : both.ker = zmultiples ((2, 2) : ℤ × ℤ) := by
  ext ⟨x, y⟩
  rw [AddMonoidHom.mem_ker, both_zero, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨rfl, k, rfl⟩
    exact ⟨k, by ext <;> simp <;> ring⟩
  · rintro ⟨k, hk⟩
    have h1 : k * 2 = x := by simpa using congrArg Prod.fst hk
    have h2 : k * 2 = y := by simpa using congrArg Prod.snd hk
    exact ⟨h1.symm.trans h2, k, by omega⟩

/-- Drill `dev.grp.homs.first-isomorphism.dividing-out-the-kernel/more-than-a-difference`. `ℤ × ℤ` modulo the
multiples of `(2, 2)` is isomorphic to `ℤ × ℤ/2`, and to none of the groups `ℤ`, `ℤ/2` and `ℤ/2 × ℤ/2`. The
difference is `0` at `(2, 2)` and at `(1, 1)`, which is not in the subgroup. `(x, y) ↦ (x - y, y + 2ℤ)` is a
homomorphism onto `ℤ × ℤ/2`, it is zero exactly when `x = y` and `y` is even, and its kernel is the subgroup.
The coset of `(1, 1)` is not zero, but twice it is; in `ℤ` there is no such element. The quotient is infinite,
and the two last groups are finite. -/
theorem more_than_a_difference :
    (¬ Nonempty ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ) ≃+ ℤ) ∧
      ¬ Nonempty ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ) ≃+ ZMod 2) ∧
      Nonempty ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ) ≃+ ℤ × ZMod 2) ∧
      ¬ Nonempty ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ) ≃+ ZMod 2 × ZMod 2)) ∧
    ((∀ x y, diff (x, y) = x - y) ∧ diff (2, 2) = 0 ∧ diff (1, 1) = 0 ∧
      ((1, 1) : ℤ × ℤ) ∉ zmultiples ((2, 2) : ℤ × ℤ)) ∧
    ((∀ x y : ℤ, both (x, y) = (x - y, (y : ZMod 2))) ∧ Function.Surjective both ∧
      (∀ x y, both (x, y) = 0 ↔ x = y ∧ Even y) ∧ both.ker = zmultiples ((2, 2) : ℤ × ℤ)) ∧
    ((((1, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) ≠ 0 ∧
      2 • (((1, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) = 0 ∧
      ∀ z : ℤ, 2 • z = 0 → z = 0) ∧
    (Infinite ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) ∧ Finite (ZMod 2) ∧ Finite (ZMod 2 × ZMod 2)) := by
  have iso : (ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ) ≃+ ℤ × ZMod 2 :=
    (QuotientAddGroup.quotientAddEquivOfEq both_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective both both_surjective)
  have inf : Infinite ((ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) := iso.toEquiv.infinite_iff.2 inferInstance
  have ne : (((1, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) ≠ 0 :=
    fun h => one_one ((QuotientAddGroup.eq_zero_iff _).1 h)
  have two : 2 • (((1, 1) : ℤ × ℤ) : (ℤ × ℤ) ⧸ zmultiples ((2, 2) : ℤ × ℤ)) = 0 :=
    (QuotientAddGroup.eq_zero_iff (2 • ((1, 1) : ℤ × ℤ))).2 ⟨1, by simp⟩
  have int : ∀ z : ℤ, 2 • z = 0 → z = 0 := fun z hz => by simpa using hz
  refine ⟨⟨?_, ?_, ⟨iso⟩, ?_⟩, ⟨fun _ _ => rfl, by simp [diff], by simp [diff], one_one⟩,
    ⟨fun _ _ => rfl, both_surjective, both_zero, both_ker⟩, ⟨ne, two, int⟩,
    inf, inferInstance, inferInstance⟩
  · rintro ⟨e⟩
    exact ne ((map_eq_zero_iff e e.injective).1 (int _ (by rw [← map_nsmul, two, map_zero])))
  · rintro ⟨e⟩
    exact not_finite_iff_infinite.2 inf (Finite.of_equiv _ e.symm.toEquiv)
  · rintro ⟨e⟩
    exact not_finite_iff_infinite.2 inf (Finite.of_equiv _ e.symm.toEquiv)

end Arche.Drills.Items.DividingOut
