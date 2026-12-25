import Arche.Lessons.First.W2Laws.Preserved
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.ULift
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.NoneAndSome
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures (groupAlg groupSig)
open Arche.Lessons.First.W2Laws.Preserved (mulT invT oneT)

/-!
Certificates for the drills of `library/drills/dev.alg.laws.preserved.none-and-some.yaml`.

An algebra with one operation is a type with a multiplication (`Mul`) of which nothing else is assumed.
A subset closed under the operation is a `Subsemigroup` of Mathlib, which for a mere `Mul` is just that,
a homomorphism is a `MulHom`, and pairs are multiplied entry by entry. Laws in the symbols of groups are
pairs of terms, as in `alg.universal.variety`.
-/

universe u v x

/-! ### Always the same value? -/

/-- Drill `dev.alg.laws.preserved.none-and-some/laws-of-subtraction`. Options 0, 1 and 4 hold for all
whole numbers. Option 2 fails for `x = 1`, `y = 0`, and option 3 for `x = y = 0`, `z = 1`, where the
sides are `1` and `-1`. In option 0 both sides are `0`, in option 1 both are `x - y - z`. -/
theorem laws_of_subtraction :
    ((∀ x y : ℤ, x - x = y - y) ∧ (∀ x y z : ℤ, (x - y) - z = (x - z) - y) ∧
      ¬ (∀ x y : ℤ, x - y = y - x) ∧ ¬ (∀ x y z : ℤ, x - (y - z) = (x - y) - z) ∧
      ∀ x y : ℤ, x - (x - y) = y) ∧
    ((∀ x : ℤ, x - x = 0) ∧ (∀ x y z : ℤ, (x - z) - y = x - y - z) ∧
      (∀ x y : ℤ, x - (x - y) = x - x + y ∧ x - x + y = y)) ∧
    (1 - 0 : ℤ) ≠ 0 - 1 ∧ (0 - (0 - 1) : ℤ) = 1 ∧ ((0 - 0) - 1 : ℤ) = -1 := by
  refine ⟨⟨fun x y => by ring, fun x y z => by ring, fun h => ?_, fun h => ?_, fun x y => by ring⟩,
    ⟨fun x => by ring, fun x y z => by ring, fun x y => ⟨by ring, by ring⟩⟩, by norm_num, by norm_num,
    by norm_num⟩
  · exact absurd (h 1 0) (by norm_num)
  · exact absurd (h 0 0 1) (by norm_num)

/-- Drill `dev.alg.laws.preserved.none-and-some/true-for-generators`. The answer is no. In the group of
the permutations of `0, 1, 2` let `a` exchange the first two and `b` the last two. Then `aa = bb = e`,
each of the six permutations is a product of factors `a` and `b`, the product `ab` moves every one of
the three things, and `(ab)(ab) ≠ e`. -/
theorem true_for_generators :
    (¬ ∀ (G : Type) [Group G] (a b : G),
      (∀ x : G, ∃ l : List G, (∀ y ∈ l, y = a ∨ y = b) ∧ l.prod = x) → a * a = 1 → b * b = 1 →
        ∀ x : G, x * x = 1) ∧
    ∃ a b : Equiv.Perm (Fin 3), a = Equiv.swap 0 1 ∧ b = Equiv.swap 1 2 ∧ a * a = 1 ∧ b * b = 1 ∧
      Fintype.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∀ x : Equiv.Perm (Fin 3), ∃ l : List (Equiv.Perm (Fin 3)), (∀ y ∈ l, y = a ∨ y = b) ∧
        l.prod = x) ∧
      (∀ i, (a * b) i ≠ i) ∧ (∀ i, (a * b) ((a * b) ((a * b) i)) = i) ∧ (a * b) * (a * b) ≠ 1 := by
  have gen : ∀ x : Equiv.Perm (Fin 3), ∃ l : List (Equiv.Perm (Fin 3)),
      (∀ y ∈ l, y = Equiv.swap 0 1 ∨ y = Equiv.swap 1 2) ∧ l.prod = x := by
    intro x
    have six : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 1 2 ∨
        x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ x = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        x = Equiv.swap 0 1 * (Equiv.swap 1 2 * Equiv.swap 0 1) := by decide
    rcases six x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[Equiv.swap 0 1], by simp, by simp⟩
    · exact ⟨[Equiv.swap 1 2], by simp, by simp⟩
    · exact ⟨[Equiv.swap 0 1, Equiv.swap 1 2], by simp, by simp⟩
    · exact ⟨[Equiv.swap 1 2, Equiv.swap 0 1], by simp, by simp⟩
    · exact ⟨[Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1], by simp, by simp⟩
  have ne : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) *
      (Equiv.swap 0 1 * Equiv.swap 1 2) ≠ 1 := by decide
  exact ⟨fun h => ne (h _ _ _ gen (by decide) (by decide) _),
    _, _, rfl, rfl, by decide, by decide, by decide, gen, by decide, by decide, ne⟩

/-! ### Does it come along? -/

/-- Drill `dev.alg.laws.preserved.none-and-some/where-is-it-sure`. If `xy = yx` holds in `A`, it holds in
each closed subset, in the algebra of the pairs, and in `B` if a homomorphism leads from `A` onto all of
`B`. It need not hold in `B` if there is only some homomorphism from `A` to `B`, or if `A` is a closed
subset of `B`. A homomorphism still gives `xy = yx` for its values. In every group the element `e` alone is
closed under the product and the inverse, and `xy = yx` holds in it; the permutations of three things
do not all commute. -/
theorem where_is_it_sure :
    ((∀ (A : Type u) [Mul A], (∀ x y : A, x * y = y * x) →
        ∀ (S : Subsemigroup A) (x y : S), x * y = y * x) ∧
      (∀ (A : Type u) [Mul A], (∀ x y : A, x * y = y * x) → ∀ p q : A × A, p * q = q * p) ∧
      (∀ (A : Type u) (B : Type v) [Mul A] [Mul B], (∀ x y : A, x * y = y * x) →
        ∀ f : A →ₙ* B, Function.Surjective f → ∀ x y : B, x * y = y * x) ∧
      ¬ (∀ (A B : Type) [Mul A] [Mul B], (∀ x y : A, x * y = y * x) → Nonempty (A →ₙ* B) →
        ∀ x y : B, x * y = y * x) ∧
      ¬ (∀ (B : Type) [Mul B] (A : Subsemigroup B), (∀ x y : A, x * y = y * x) →
        ∀ x y : B, x * y = y * x)) ∧
    (∀ (A : Type u) (B : Type v) [Mul A] [Mul B], (∀ x y : A, x * y = y * x) →
      ∀ (f : A →ₙ* B) (x y : A), f x * f y = f y * f x) ∧
    (∀ (G : Type u) [Group G], ∃ H : Subgroup G, (H : Set G) = {1} ∧ ∀ x y : H, x * y = y * x) ∧
    ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
  have val : ∀ (A : Type u) (B : Type v) [Mul A] [Mul B], (∀ x y : A, x * y = y * x) →
      ∀ (f : A →ₙ* B) (x y : A), f x * f y = f y * f x := by
    intro A B _ _ h f x y
    rw [← map_mul, h, map_mul]
  have s3 : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide
  have one : ∀ x y : (⊥ : Subgroup (Equiv.Perm (Fin 3))), x * y = y * x := fun x y =>
    Subsingleton.elim _ _
  refine ⟨⟨fun A _ h S x y => Subtype.ext (h x y), fun A _ h p q => Prod.ext (h _ _) (h _ _), ?_,
    fun h => s3 (h (⊥ : Subgroup (Equiv.Perm (Fin 3))) _ one ⟨(Subgroup.subtype _).toMulHom⟩),
    fun h => s3 (h _ (⊥ : Subgroup (Equiv.Perm (Fin 3))).toSubsemigroup one)⟩, val,
    fun G _ => ⟨⊥, Subgroup.coe_bot, fun x y => Subsingleton.elim _ _⟩, s3⟩
  intro A B _ _ h f hf x y
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  exact val A B h f a b

/-- Drill `dev.alg.laws.preserved.none-and-some/smallest-multiple`. The numbers are `4`, `2`, `12`, `4`;
`n • x` is the sum `x + ⋯ + x` with `n` summands. In each of the groups exactly the multiples of the
number make all elements `0`. For the pairs modulo `4` and `6` these are the common multiples of `4` and
`6`. The multiples of `3` modulo `12` are `0, 3, 6, 9`, and `n • 3 = 0` needs a multiple of `4`. -/
theorem smallest_multiple :
    (IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x : ZMod 4, n • x = 0} 4 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x : ZMod 2 × ZMod 2, n • x = 0} 2 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x : ZMod 4 × ZMod 6, n • x = 0} 12 ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ ∀ x ∈ AddSubgroup.zmultiples (3 : ZMod 12), n • x = 0} 4) ∧
    ((∀ n : ℕ, n • (1 : ZMod 4) = 0 ↔ 4 ∣ n) ∧ (∀ x : ZMod 4, 4 • x = 0) ∧
      (∀ x : ZMod 2 × ZMod 2, 2 • x = 0) ∧
      (∀ n : ℕ, (∀ x : ZMod 4 × ZMod 6, n • x = 0) ↔ 4 ∣ n ∧ 6 ∣ n) ∧
      ((AddSubgroup.zmultiples (3 : ZMod 12) : Set (ZMod 12)) = {0, 3, 6, 9}) ∧
      ∀ n : ℕ, n • (3 : ZMod 12) = 0 ↔ 4 ∣ n) := by
  have one (m n : ℕ) : n • (1 : ZMod m) = 0 ↔ m ∣ n := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]
  have all (m n : ℕ) (h : m ∣ n) (x : ZMod m) : n • x = 0 := by
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n m).mpr h, zero_mul]
  have pair (n : ℕ) : (∀ x : ZMod 4 × ZMod 6, n • x = 0) ↔ 4 ∣ n ∧ 6 ∣ n := by
    refine ⟨fun h => ?_, fun h x => Prod.ext (all _ _ h.1 _) (all _ _ h.2 _)⟩
    have h1 := h (1, 1)
    exact ⟨(one 4 n).mp (congrArg Prod.fst h1), (one 6 n).mp (congrArg Prod.snd h1)⟩
  have three (n : ℕ) : n • (3 : ZMod 12) = 0 ↔ 4 ∣ n := by
    have e : n • (3 : ZMod 12) = ((n * 3 : ℕ) : ZMod 12) := by push_cast; rw [nsmul_eq_mul]
    rw [e, ZMod.natCast_eq_zero_iff]
    omega
  have set : (AddSubgroup.zmultiples (3 : ZMod 12) : Set (ZMod 12)) = {0, 3, 6, 9} := by
    ext x
    simp only [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have : ∀ y : ZMod 12, y * 3 = 0 ∨ y * 3 = 3 ∨ y * 3 = 6 ∨ y * 3 = 9 := by decide
      rw [zsmul_eq_mul]
      exact this _
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  refine ⟨⟨⟨⟨by norm_num, all 4 4 dvd_rfl⟩, ?_⟩, ⟨⟨by norm_num, fun x =>
    Prod.ext (all 2 2 dvd_rfl _) (all 2 2 dvd_rfl _)⟩, ?_⟩, ⟨⟨by norm_num, (pair 12).mpr (by norm_num)⟩,
    ?_⟩, ⟨⟨by norm_num, ?_⟩, ?_⟩⟩, one 4, all 4 4 dvd_rfl,
    fun x => Prod.ext (all 2 2 dvd_rfl _) (all 2 2 dvd_rfl _), pair, set, three⟩
  · rintro n ⟨h, k⟩
    exact Nat.le_of_dvd h ((one 4 n).mp (k 1))
  · rintro n ⟨h, k⟩
    exact Nat.le_of_dvd h ((one 2 n).mp (congrArg Prod.fst (k (1, 1))))
  · rintro n ⟨h, k⟩
    have := (pair n).mp k
    omega
  · rintro _ ⟨k, rfl⟩
    change 4 • (k • (3 : ZMod 12)) = 0
    rw [smul_comm, (three 4).mpr dvd_rfl, smul_zero]
  · rintro n ⟨h, k⟩
    exact Nat.le_of_dvd h ((three n).mp (k 3 (AddSubgroup.mem_zmultiples _)))

/-! ### What gets lost? -/

/-- The addition of the drill on `{0, 1}`: a sum is `0` only if both parts are. -/
def plus : Fin 2 → Fin 2 → Fin 2
  | 0, 0 => 0
  | _, _ => 1

/-- Drill `dev.alg.laws.preserved.none-and-some/what-the-shepherd-knows`. Options 0, 1 and 4 hold for all
`x, y, z`. Option 2 fails for `x = 0`, `y = z = 1`, and option 3 for `x = y = 1`. Both of these hold for
the numbers `0, 1, 2, …`, and `x + x = x` does not. The set `{0, 1}` with this addition is an image of these
numbers, by the map that sends `0` to `0` and all others to `1`. -/
theorem what_the_shepherd_knows :
    (plus 0 0 = 0 ∧ plus 0 1 = 1 ∧ plus 1 0 = 1 ∧ plus 1 1 = 1) ∧
    ((∀ x y, plus x y = 0 → x = 0) ∧ (∀ x y, plus x x = plus y y → x = y) ∧
      ¬ (∀ x y z, plus x z = plus y z → x = y) ∧ ¬ (∀ x y, plus x y = y → x = 0) ∧
      ∀ x, plus x x = x) ∧
    ((∀ x y, plus x y = 0 ↔ x = 0 ∧ y = 0) ∧ (plus 0 1 = plus 1 1 ∧ (0 : Fin 2) ≠ 1) ∧
      (plus 1 1 = 1 ∧ (1 : Fin 2) ≠ 0)) ∧
    ((∀ x y z : ℕ, x + z = y + z → x = y) ∧ (∀ x y : ℕ, x + y = y → x = 0) ∧
      ¬ ∀ x : ℕ, x + x = x) ∧
    ∃ f : ℕ → Fin 2, Function.Surjective f ∧ f 0 = 0 ∧ (∀ n, n ≠ 0 → f n = 1) ∧
      ∀ m n, f (m + n) = plus (f m) (f n) := by
  refine ⟨by decide, by decide, by decide, ⟨fun x y z h => by omega, fun x y h => by omega,
    fun h => absurd (h 1) (by norm_num)⟩, fun n => if n = 0 then 0 else 1, ?_, rfl,
    fun n hn => ite_eq_right hn, fun m n => ?_⟩
  · intro y
    fin_cases y
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn, plus]

/-- Drill `dev.alg.laws.preserved.none-and-some/every-element-a-square`. If to each `x` there is a `y` with
`yy = x`, the same holds in each image and in the algebra of the pairs, but not always in a closed
subset. The example: each positive real number is the square of a positive one, the positive rational
numbers are closed under multiplication, and `2` is not the square of a rational number. -/
theorem every_element_a_square :
    (¬ (∀ (A : Type) [Mul A], (∀ x : A, ∃ y, y * y = x) →
        ∀ (S : Subsemigroup A) (x : S), ∃ y : S, y * y = x) ∧
      (∀ (A : Type u) (B : Type v) [Mul A] [Mul B], (∀ x : A, ∃ y, y * y = x) →
        ∀ f : A →ₙ* B, Function.Surjective f → ∀ x : B, ∃ y, y * y = x) ∧
      (∀ (A : Type u) [Mul A], (∀ x : A, ∃ y, y * y = x) → ∀ x : A × A, ∃ y, y * y = x)) ∧
    ((∀ (A : Type u) (B : Type v) [Mul A] [Mul B] (f : A →ₙ* B) (a b : A), b * b = a →
        f b * f b = f a) ∧
      (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y * y = x) ∧
      (∀ p q : ℚ, 0 < p → 0 < q → 0 < p * q) ∧ ¬ ∃ q : ℚ, q * q = 2) := by
  have im : ∀ (A : Type u) (B : Type v) [Mul A] [Mul B] (f : A →ₙ* B) (a b : A), b * b = a →
      f b * f b = f a := by
    rintro A B _ _ f _ b rfl
    exact (map_mul f b b).symm
  have sq : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y * y = x := fun x hx =>
    ⟨√x, Real.sqrt_pos.mpr hx, Real.mul_self_sqrt hx.le⟩
  have two : ¬ ∃ q : ℚ, q * q = 2 := by
    rintro ⟨q, h⟩
    have h' : (q : ℝ) * q = 2 := by exact_mod_cast h
    refine irrational_sqrt_two ⟨|q|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, h']
  refine ⟨⟨fun H => ?_, ?_, ?_⟩, im, sq, fun p q => mul_pos, two⟩
  · let S : Subsemigroup {x : ℝ // 0 < x} :=
      { carrier := {x | ∃ q : ℚ, (q : ℝ) = x}
        mul_mem' := by
          rintro x y ⟨p, hp⟩ ⟨q, hq⟩
          exact ⟨p * q, by rw [Rat.cast_mul, hp, hq]; rfl⟩ }
    obtain ⟨⟨y, q, hq⟩, hy⟩ := H {x : ℝ // 0 < x}
      (fun x => (sq x.1 x.2).elim fun y hy => ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩) S
      ⟨⟨2, two_pos⟩, 2, by norm_num⟩
    have h2 : (y : ℝ) * y = 2 := congrArg (fun z : S => (z.1.1 : ℝ)) hy
    exact two ⟨q, by rw [← hq] at h2; exact_mod_cast h2⟩
  · intro A B _ _ h f hf x
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, hb⟩ := h a
    exact ⟨f b, im A B f a b hb⟩
  · rintro A _ h ⟨x, y⟩
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := h y
    exact ⟨(a, b), Prod.ext ha hb⟩

/-! ### Can laws describe it? -/

/-- The class `K` consists exactly of the groups that satisfy all laws of some set `E`, over some set `X` of
variables. A law is a pair of terms in the product, the inverse and `e`. -/
def ByLaws (K : ∀ (G : Type u) [Group G], Prop) : Prop :=
  ∃ (X : Type x) (E : Set (Term groupSig X × Term groupSig X)),
    ∀ (G : Type u) [Group G], K G ↔ ∀ e ∈ E, Holds (groupAlg G) e.1 e.2

/-- A homomorphism of groups respects the three symbols. -/
def homOf {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) :
    Hom (groupAlg G) (groupAlg H) where
  toFun := f
  map_op
    | .mul, _ => map_mul f _ _
    | .inv, _ => map_inv f _
    | .one, _ => map_one f

/-- A law passes to a group whose elements are told apart by homomorphisms to groups with the law, for
instance to a product. -/
lemma holds_of_homs {X : Type x} {I : Type v} {G : Type u} [Group G] {H : I → Type u}
    [∀ i, Group (H i)] (f : ∀ i, G →* H i) (sep : ∀ a b, (∀ i, f i a = f i b) → a = b)
    {t t' : Term groupSig X} (h : ∀ i, Holds (groupAlg (H i)) t t') : Holds (groupAlg G) t t' := by
  intro a
  refine sep _ _ fun i => ?_
  exact ((homOf (f i)).map_value a t).trans ((h i _).trans ((homOf (f i)).map_value a t').symm)

/-- So a class described by laws contains the group `G`, if it contains the groups `H i`. -/
lemma ByLaws.mem {K : ∀ (G : Type u) [Group G], Prop} (h : ByLaws.{u, x} K) {I : Type v} {G : Type u}
    [Group G] {H : I → Type u} [∀ i, Group (H i)] (f : ∀ i, G →* H i)
    (sep : ∀ a b, (∀ i, f i a = f i b) → a = b) (hH : ∀ i, K (H i)) : K G := by
  obtain ⟨X, E, hE⟩ := h
  exact (hE G).mpr fun e he => holds_of_homs f sep fun i => (hE (H i)).mp (hH i) e he

/-- A class given by one law. -/
lemma byLaws_one {K : ∀ (G : Type u) [Group G], Prop} (t t' : Term groupSig (Fin 2))
    (h : ∀ (G : Type u) [Group G], K G ↔ Holds (groupAlg G) t t') : ByLaws.{u, 0} K :=
  ⟨Fin 2, {(t, t')}, fun G _ => by rw [h G]; simp⟩

/-- The group of the remainders modulo `2`, written with a product, in any universe. -/
abbrev C2 : Type u := ULift.{u} (Multiplicative (ZMod 2))

/-- Pairs of remainders modulo `2` are not cyclic: each pair is its own inverse, so one element
generates at most two. -/
lemma pairs_not_cyclic : ¬ IsCyclic (C2.{u} × C2.{u}) := by
  rintro ⟨⟨g, hg⟩⟩
  have sq : ∀ z : Multiplicative (ZMod 2), z * z = 1 := by decide
  have g2 : g * g = 1 := Prod.ext (ULift.ext (sq _)) (ULift.ext (sq _))
  have pow (y) : y = 1 ∨ y = g := by
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left; rw [zpow_mul, zpow_two, g2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_two, g2, one_zpow, one_mul, zpow_one]
  let c : C2.{u} := ⟨Multiplicative.ofAdd 1⟩
  have hc : c ≠ 1 := fun h => absurd (congrArg ULift.down h) (by decide)
  have h1 := (pow (c, 1)).resolve_left fun h => hc (congrArg Prod.fst h)
  have h2 := (pow (1, c)).resolve_left fun h => hc (congrArg Prod.snd h)
  exact hc (congrArg Prod.fst (h1.trans h2.symm))

lemma c2_cyclic : IsCyclic C2.{u} :=
  isCyclic_of_surjective (MulEquiv.ulift.symm : Multiplicative (ZMod 2) ≃* C2.{u})
    (MulEquiv.surjective _)

/-- Drill `dev.alg.laws.preserved.none-and-some/which-classes-of-groups`. Options 0, 1 and 4 are described
by one law each, namely `xy = yx`, `xx = e` and `(xy)(xy) = (xx)(yy)`; for the second, `x` is its own inverse
exactly if `xx = e`. Options 2 and 3 are described by no set of laws, over no set of variables, however
large. Laws pass to products of groups. The product of infinitely many groups with two elements is
infinite, and the pairs of remainders modulo `2` are a product of two cyclic groups and not cyclic. -/
theorem which_classes_of_groups :
    (ByLaws.{u, 0} (fun G _ => ∀ x y : G, x * y = y * x) ∧
      ByLaws.{u, 0} (fun G _ => ∀ x : G, x⁻¹ = x) ∧
      ¬ ByLaws.{u, x} (fun G _ => Finite G) ∧
      ¬ ByLaws.{u, x} (fun G _ => IsCyclic G) ∧
      ByLaws.{u, 0} (fun G _ => ∀ x y : G, (x * y) * (x * y) = (x * x) * (y * y))) ∧
    (∀ (G : Type u) [Group G], (∀ x y : G, x * y = y * x) ↔
      Holds (groupAlg G) (mulT (.var (0 : Fin 2)) (.var 1)) (mulT (.var 1) (.var 0))) ∧
    (∀ (G : Type u) [Group G], (∀ x : G, x⁻¹ = x) ↔
      Holds (groupAlg G) (mulT (.var (0 : Fin 2)) (.var 0)) oneT) ∧
    (∀ (X : Type x) (t t' : Term groupSig X) (I : Type u) (H : I → Type u) [∀ i, Group (H i)],
      (∀ i, Holds (groupAlg (H i)) t t') → Holds (groupAlg (∀ i, H i)) t t') ∧
    (Nat.card C2.{u} = 2 ∧ Infinite (ℕ → C2.{u})) ∧
    IsCyclic C2.{u} ∧ ¬ IsCyclic (C2.{u} × C2.{u}) := by
  have ab (G : Type u) [Group G] : (∀ x y : G, x * y = y * x) ↔
      Holds (groupAlg G) (mulT (.var (0 : Fin 2)) (.var 1)) (mulT (.var 1) (.var 0)) :=
    ⟨fun h a => h (a 0) (a 1), fun h x y => h ![x, y]⟩
  have inv (G : Type u) [Group G] : (∀ x : G, x⁻¹ = x) ↔
      Holds (groupAlg G) (mulT (.var (0 : Fin 2)) (.var 0)) oneT :=
    ⟨fun h a => (inv_eq_iff_mul_eq_one (G := G)).mp (h (a 0)), fun h x => inv_eq_iff_mul_eq_one.mpr (h ![x, x])⟩
  have card : Nat.card C2.{u} = 2 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have nt : Nontrivial C2.{u} := Equiv.ulift.nontrivial
  have fin : Finite C2.{u} := Nat.finite_of_card_ne_zero (by rw [card]; norm_num)
  refine ⟨⟨byLaws_one _ _ fun G _ => ab G, byLaws_one _ _ fun G _ => inv G, fun h => ?_, fun h => ?_,
    byLaws_one (mulT (mulT (.var 0) (.var 1)) (mulT (.var 0) (.var 1)))
      (mulT (mulT (.var 0) (.var 0)) (mulT (.var 1) (.var 1))) fun G _ =>
      ⟨fun h a => h (a 0) (a 1), fun h x y => h ![x, y]⟩⟩, fun G _ => ab G, fun G _ => inv G,
    fun X t t' I H _ h => holds_of_homs (fun i => Pi.evalMonoidHom H i) (fun a b => funext) h,
    ⟨card, inferInstance⟩, c2_cyclic, pairs_not_cyclic⟩
  · have : Finite (ℕ → C2.{u}) := h.mem (H := fun _ : ℕ => C2.{u})
      (fun i => Pi.evalMonoidHom _ i) (fun a b => funext) fun _ => fin
    exact not_finite (ℕ → C2.{u})
  · exact pairs_not_cyclic (h.mem (H := fun _ : Bool => C2.{u})
      (fun i => if i then MonoidHom.fst _ _ else MonoidHom.snd _ _)
      (fun a b k => Prod.ext (k true) (k false)) fun _ => c2_cyclic)

end Arche.Drills.Items.NoneAndSome
