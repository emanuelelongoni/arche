import Arche.Lessons.First.W2Structures.Basic
import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichKeys
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.Signatures

/-!
Certificates for the drills of
`library/drills/dev.alg.structures.homomorphisms.which-keys.yaml`.

Algebras, homomorphisms (`Hom`) and subalgebras are those of `alg.universal.variety`. `IsSub A S` says
that the subset `S` is a subalgebra of `A`; the empty set may be one. `monoidAlg`, `intGroup`,
`groupAlg`, `ringAlg` and `latticeAlg` are the usual lists of operations.
-/

universe s u v w

/-- The algebra on `X` whose only key is `op`, with `n` places. -/
def oneKey {X : Type u} (n : ℕ) (op : (Fin n → X) → X) : Alg.{0, u} ⟨Unit, fun _ => n⟩ :=
  ⟨X, fun _ => op⟩

/-- For an algebra with one key a subalgebra is a set that this key does not leave. -/
lemma isSub_oneKey {X : Type u} (n : ℕ) (op : (Fin n → X) → X) (S : Set X) :
    IsSub (oneKey n op) S ↔ ∀ a, (∀ i, a i ∈ S) → op a ∈ S :=
  ⟨fun ⟨U, hU⟩ a h => hU ▸ U.closed () a fun i => hU.symm ▸ h i,
    fun h => ⟨⟨S, fun _ => h⟩, rfl⟩⟩

/-- The map `f` is a homomorphism from `A` to `B`. -/
def IsHom {σ : Signature.{s}} (A : Alg.{s, u} σ) (B : Alg.{s, v} σ) (f : A → B) : Prop :=
  ∃ g : Hom A B, ∀ x, g x = f x

lemma isHom_iff {σ : Signature.{s}} {A : Alg.{s, u} σ} {B : Alg.{s, v} σ} {f : A → B} :
    IsHom A B f ↔ ∀ c a, f (A.op c a) = B.op c (fun i => f (a i)) := by
  constructor
  · rintro ⟨g, hg⟩ c a
    rw [← hg, g.map_op]
    simp only [hg]
  · exact fun h => ⟨⟨f, h⟩, fun _ => rfl⟩

/-! ### Is it a key? -/

/-- A rule with `n` places says which `z` may come out for the elements `a 0, …, a (n - 1)`. It is an
operation on the set `S` if for all elements of `S` in all places exactly one thing comes out, and it
lies in `S`. -/
def IsOperation {Y : Type u} (n : ℕ) (S : Set Y) (rule : (Fin n → Y) → Y → Prop) : Prop :=
  ∀ a : Fin n → Y, (∀ i, a i ∈ S) → ∃ y ∈ S, ∀ z, rule a z ↔ z = y

/-- Drill `dev.alg.structures.homomorphisms.which-keys/which-are-operations`. Options 1, 3 and 4 are
operations: the larger of two integers, the midpoint in the plane, the inverse on the rational numbers
other than `0`. Option 0 is none: `2 - 5` is not among `0, 1, 2, …`. Option 2 is none: above each `x`
there are infinitely many integers. -/
theorem which_are_operations :
    (¬ IsOperation 2 naturals (fun a z => z = a 0 - a 1) ∧
      IsOperation 2 (Set.univ : Set ℤ) (fun a z => IsGreatest {a 0, a 1} z) ∧
      ¬ IsOperation 1 (Set.univ : Set ℤ) (fun a z => a 0 < z) ∧
      IsOperation 2 (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun a z => z = midpoint ℝ (a 0) (a 1)) ∧
      IsOperation 1 {q : ℚ | q ≠ 0} (fun a z => z = 1 / a 0)) ∧
    ((2 : ℤ) ∈ naturals ∧ (5 : ℤ) ∈ naturals ∧ (2 - 5 : ℤ) ∉ naturals) ∧
    (∀ x : ℤ, {z : ℤ | x < z}.Infinite) ∧
    (∀ q : ℚ, q ≠ 0 → q * (1 / q) = 1) := by
  have h0 : (2 : ℤ) ∈ naturals ∧ (5 : ℤ) ∈ naturals ∧ (2 - 5 : ℤ) ∉ naturals := by
    refine ⟨⟨2, rfl⟩, ⟨5, rfl⟩, ?_⟩
    rintro ⟨k, hk⟩
    have : (k : ℤ) = 2 - 5 := hk
    omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, h0, fun x => Set.Ioi_infinite x, fun q hq => mul_one_div_cancel hq⟩
  · intro h
    obtain ⟨y, hy, hz⟩ := h ![2, 5] (Fin.forall_fin_two.mpr ⟨h0.1, h0.2.1⟩)
    exact h0.2.2 ((hz (2 - 5)).mp rfl ▸ hy)
  · intro a _
    have g : IsGreatest {a 0, a 1} (max (a 0) (a 1)) := isGreatest_pair
    exact ⟨_, trivial, fun z => ⟨fun h => h.unique g, fun h => h ▸ g⟩⟩
  · intro h
    obtain ⟨y, -, hz⟩ := h (fun _ => 0) fun _ => trivial
    have h1 := (hz 1).mp (by norm_num)
    have h2 := (hz 2).mp (by norm_num)
    omega
  · exact fun a _ => ⟨_, trivial, fun _ => Iff.rfl⟩
  · exact fun a h => ⟨_, one_div_ne_zero (h 0), fun _ => Iff.rfl⟩

/-- Among the divisors of `n`, ordered by divisibility, `m` is the greatest lower bound of `x` and
`y`. -/
def IsMeet (n x y m : ℕ) : Prop :=
  m ∣ n ∧ (m ∣ x ∧ m ∣ y) ∧ ∀ k, k ∣ n → k ∣ x → k ∣ y → k ∣ m

/-- Among the divisors of `n`, ordered by divisibility, `m` is the least upper bound of `x` and `y`. -/
def IsJoin (n x y m : ℕ) : Prop :=
  m ∣ n ∧ (x ∣ m ∧ y ∣ m) ∧ ∀ k, k ∣ n → x ∣ k → y ∣ k → m ∣ k

lemma isMeet_iff {n x y : ℕ} (hx : x ∣ n) (m : ℕ) : IsMeet n x y m ↔ m = Nat.gcd x y := by
  have g : IsMeet n x y (Nat.gcd x y) :=
    ⟨(Nat.gcd_dvd_left x y).trans hx, ⟨Nat.gcd_dvd_left x y, Nat.gcd_dvd_right x y⟩,
      fun _ _ => Nat.dvd_gcd⟩
  constructor
  · exact fun h => Nat.dvd_antisymm (g.2.2 m h.1 h.2.1.1 h.2.1.2) (h.2.2 _ g.1 g.2.1.1 g.2.1.2)
  · rintro rfl
    exact g

lemma isJoin_iff {n x y : ℕ} (hx : x ∣ n) (hy : y ∣ n) (m : ℕ) :
    IsJoin n x y m ↔ m = Nat.lcm x y := by
  have g : IsJoin n x y (Nat.lcm x y) :=
    ⟨Nat.lcm_dvd hx hy, ⟨Nat.dvd_lcm_left x y, Nat.dvd_lcm_right x y⟩, fun _ _ => Nat.lcm_dvd⟩
  constructor
  · exact fun h => Nat.dvd_antisymm (h.2.2 _ g.1 g.2.1.1 g.2.1.2) (g.2.2 m h.1 h.2.1.1 h.2.1.2)
  · rintro rfl
    exact g

/-- Drill `dev.alg.structures.homomorphisms.which-keys/bounds-of-divisors`. The four numbers are `2`,
`60`, `6` and `60`, each as the only one with the property of a greatest lower or least upper bound
among the divisors of `60`, with the steps `4 ∨ 6 = 12` and `15 ∨ 6 = 30`. For the divisors of any
`n` the two bounds are the greatest common divisor and the least common multiple. -/
theorem bounds_of_divisors :
    ((∀ m, IsMeet 60 4 30 m ↔ m = 2) ∧
      (∀ m, IsJoin 60 4 30 m ↔ m = 60) ∧
      (∀ m, (∃ j, IsJoin 60 4 6 j ∧ IsMeet 60 j 30 m) ↔ m = 6) ∧
      ∀ m, (∃ j, IsJoin 60 15 6 j ∧ IsJoin 60 4 j m) ↔ m = 60) ∧
    ((∀ j, IsJoin 60 4 6 j ↔ j = 12) ∧ (∀ m, IsMeet 60 12 30 m ↔ m = 6) ∧
      ∀ j, IsJoin 60 15 6 j ↔ j = 30) ∧
    ((4 : ℕ) ∣ 60 ∧ 30 ∣ 60 ∧ 6 ∣ 60 ∧ 15 ∣ 60) ∧
    ∀ n x y : ℕ, x ∣ n → y ∣ n →
      ∀ m, (IsMeet n x y m ↔ m = Nat.gcd x y) ∧ (IsJoin n x y m ↔ m = Nat.lcm x y) := by
  have j1 : ∀ j, IsJoin 60 4 6 j ↔ j = 12 := isJoin_iff (by norm_num) (by norm_num)
  have j2 : ∀ j, IsJoin 60 15 6 j ↔ j = 30 := isJoin_iff (by norm_num) (by norm_num)
  have j3 : ∀ j, IsJoin 60 4 30 j ↔ j = 60 := isJoin_iff (by norm_num) (by norm_num)
  have m1 : ∀ m, IsMeet 60 12 30 m ↔ m = 6 := isMeet_iff (by norm_num)
  refine ⟨⟨isMeet_iff (by norm_num), j3, fun m => ?_, fun m => ?_⟩, ⟨j1, m1, j2⟩, by norm_num,
    fun n x y hx hy m => ⟨isMeet_iff hx m, isJoin_iff hx hy m⟩⟩
  · simp only [j1, exists_eq_left, m1]
  · simp only [j2, exists_eq_left, j3]

/-! ### Which sets does one not leave? -/

/-- The set `{0, 1, 2}` with the key that gives the larger of two numbers. -/
def larger : Alg.{0, 0} ⟨Unit, fun _ => 2⟩ := oneKey (X := Fin 3) 2 fun a => max (a 0) (a 1)

/-- The same with a second key without places, which names `0`. -/
def largerAndZero : Alg.{0, 0} monoidSig where
  carrier := Fin 3
  op
  | .mul, a => (max (a (0 : Fin 2)) (a (1 : Fin 2)) : Fin 3)
  | .one, _ => (0 : Fin 3)

/-- Two symbols, with two places and with one. -/
def flipSig : Signature.{0} := ⟨Bool, fun c => if c then 2 else 1⟩

/-- The larger of two numbers, and `x ↦ 2 - x`. -/
def largerAndFlip : Alg.{0, 0} flipSig where
  carrier := Fin 3
  op
  | true, a => (max (a (0 : Fin 2)) (a (1 : Fin 2)) : Fin 3)
  | false, a => (2 - a (0 : Fin 1) : Fin 3)

lemma max_mem {X : Type u} [LinearOrder X] {S : Set X} {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    max x y ∈ S := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

lemma sub_larger (S : Set (Fin 3)) : IsSub larger S :=
  (isSub_oneKey 2 _ S).mpr fun _ h => max_mem (h 0) (h 1)

lemma sub_largerAndZero (S : Set (Fin 3)) : IsSub largerAndZero S ↔ 0 ∈ S := by
  constructor
  · rintro ⟨U, rfl⟩
    exact U.closed .one Fin.elim0 fun i => i.elim0
  · intro h0
    refine ⟨⟨S, ?_⟩, rfl⟩
    rintro (_ | _) a h
    · exact max_mem (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact h0

lemma sub_largerAndFlip (S : Set (Fin 3)) : IsSub largerAndFlip S ↔ (0 ∈ S ↔ 2 ∈ S) := by
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨fun h => U.closed false (fun _ => (0 : Fin 3)) fun _ => h,
      fun h => U.closed false (fun _ => (2 : Fin 3)) fun _ => h⟩
  · intro h02
    refine ⟨⟨S, ?_⟩, rfl⟩
    rintro (_ | _) a h
    · have key : ∀ x : Fin 3, x ∈ S → 2 - x ∈ S := by
        intro x hx
        fin_cases x
        · exact h02.mp hx
        · exact hx
        · exact h02.mpr hx
      exact key _ (h (0 : Fin 1))
    · exact max_mem (h (0 : Fin 2)) (h (1 : Fin 2))

/-- Subsets of `{0, 1, 2}` can be counted as finite sets. -/
lemma ncard_sets (p : Set (Fin 3) → Prop) (q : Finset (Fin 3) → Prop) [DecidablePred q]
    (h : ∀ T : Finset (Fin 3), p (T : Set (Fin 3)) ↔ q T) :
    {S | p S}.ncard = (Finset.univ.filter q).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective]
  congr 1
  ext S
  constructor
  · intro hS
    refine ⟨S.toFinite.toFinset, ?_, by simp⟩
    simpa [← h] using hS
  · rintro ⟨T, hT, rfl⟩
    exact (h T).mpr (by simpa using hT)

/-- Drill `dev.alg.structures.homomorphisms.which-keys/count-the-parts`. There are `8`, `4` and `4`
subalgebras. The larger of two numbers is one of the two, so for the first key every subset is a
subalgebra, the empty one included. With a name for `0` these are the subsets that contain `0`. With
`x ↦ 2 - x` they are the subsets that contain `0` and `2` together or neither, and these are `∅`, `{1}`,
`{0, 2}` and `{0, 1, 2}`. -/
theorem count_the_parts :
    ({S : Set (Fin 3) | IsSub larger S}.ncard = 8 ∧
      {S : Set (Fin 3) | IsSub largerAndZero S}.ncard = 4 ∧
      {S : Set (Fin 3) | IsSub largerAndFlip S}.ncard = 4) ∧
    (∀ x y : Fin 3, max x y = x ∨ max x y = y) ∧
    ((∀ S : Set (Fin 3), IsSub larger S) ∧ IsSub larger (∅ : Set (Fin 3))) ∧
    (∀ S : Set (Fin 3), IsSub largerAndZero S ↔ 0 ∈ S) ∧
    (∀ S : Set (Fin 3), IsSub largerAndFlip S ↔ (0 ∈ S ↔ 2 ∈ S)) ∧
    ∀ S : Set (Fin 3), IsSub largerAndFlip S ↔
      S = ∅ ∨ S = {1} ∨ S = {0, 2} ∨ S = {0, 1, 2} := by
  refine ⟨⟨?_, ?_, ?_⟩, max_choice, ⟨sub_larger, sub_larger ∅⟩, sub_largerAndZero,
    sub_largerAndFlip, fun S => ?_⟩
  · rw [ncard_sets _ (fun _ => True) fun T => iff_true_intro (sub_larger T)]
    decide
  · rw [ncard_sets _ (fun T => 0 ∈ T) fun T => (sub_largerAndZero T).trans (by simp)]
    decide
  · rw [ncard_sets _ (fun T => 0 ∈ T ↔ 2 ∈ T) fun T => (sub_largerAndFlip T).trans (by simp)]
    decide
  · rw [sub_largerAndFlip]
    simp only [Set.ext_iff, Fin.forall_fin_succ, Set.mem_empty_iff_false, Set.mem_singleton_iff,
      Set.mem_insert_iff]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2]

/-- The numbers `1, 2, 4, 8, …` inside the rational numbers. -/
def powersOfTwo : Set ℚ := Set.range fun k : ℕ => (2 : ℚ) ^ k

/-- The rational numbers with the product, the number `1`, and `x ↦ 1/x` for `x ≠ 0` together with
`0 ↦ 0`. -/
def productOneInverse : Alg.{0, 0} groupSig where
  carrier := ℚ
  op
  | .mul, a => (a (0 : Fin 2) * a (1 : Fin 2) : ℚ)
  | .inv, a => (if a (0 : Fin 1) ≠ (0 : ℚ) then 1 / a (0 : Fin 1) else 0 : ℚ)
  | .one, _ => (1 : ℚ)

/-- A power of `2` is `1`, or `2`, or at least `4`. -/
lemma powersOfTwo_cases {q : ℚ} (h : q ∈ powersOfTwo) : q = 1 ∨ q = 2 ∨ 4 ≤ q := by
  obtain ⟨k, rfl⟩ := h
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have : (1 : ℚ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    exact Or.inr (Or.inr (by simp only [pow_add]; linarith))

/-- Drill `dev.alg.structures.homomorphisms.which-keys/which-keys-fit`. The powers of `2` are a
subalgebra for options 0, 1 and 4: the product; the product and `1`; the smaller and the larger. They
are none for the sum, since `1 + 2 = 3`; for the midpoint, since the one of `1` and `2` is `3/2`; and
with `x ↦ 1/x`, since `2` goes to `1/2`. -/
theorem which_keys_fit :
    (IsSub (oneKey (X := ℚ) 2 fun a => a 0 * a 1) powersOfTwo ∧
      IsSub (monoidAlg ℚ) powersOfTwo ∧
      ¬ IsSub (oneKey (X := ℚ) 2 fun a => a 0 + a 1) powersOfTwo ∧
      ¬ IsSub (oneKey (X := ℚ) 2 fun a => (a 0 + a 1) / 2) powersOfTwo ∧
      IsSub (latticeAlg ℚ) powersOfTwo ∧
      ¬ IsSub productOneInverse powersOfTwo) ∧
    ((1 : ℚ) ∈ powersOfTwo ∧ (2 : ℚ) ∈ powersOfTwo) ∧
    ((1 + 2 : ℚ) = 3 ∧ (3 : ℚ) ∉ powersOfTwo) ∧
    (((1 + 2) / 2 : ℚ) = 3 / 2 ∧ (3 / 2 : ℚ) ∉ powersOfTwo) ∧
    (1 / 2 : ℚ) ∉ powersOfTwo := by
  have h1 : (1 : ℚ) ∈ powersOfTwo := ⟨0, pow_zero _⟩
  have h2 : (2 : ℚ) ∈ powersOfTwo := ⟨1, pow_one _⟩
  have hm : ∀ x ∈ powersOfTwo, ∀ y ∈ powersOfTwo, x * y ∈ powersOfTwo := by
    rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    exact ⟨j + k, pow_add _ _ _⟩
  have n3 : (3 : ℚ) ∉ powersOfTwo := fun h => by
    rcases powersOfTwo_cases h with h | h | h <;> norm_num at h
  have n32 : (3 / 2 : ℚ) ∉ powersOfTwo := fun h => by
    rcases powersOfTwo_cases h with h | h | h <;> norm_num at h
  have n12 : (1 / 2 : ℚ) ∉ powersOfTwo := fun h => by
    rcases powersOfTwo_cases h with h | h | h <;> norm_num at h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h1, h2⟩, ⟨by norm_num, n3⟩, ⟨by norm_num, n32⟩, n12⟩
  · exact (isSub_oneKey _ _ _).mpr fun a h => hm _ (h 0) _ (h 1)
  · refine ⟨⟨powersOfTwo, ?_⟩, rfl⟩
    rintro (_ | _) a h
    · exact hm _ (h (0 : Fin 2)) _ (h (1 : Fin 2))
    · exact h1
  · intro h
    have := (isSub_oneKey _ _ _).mp h ![1, 2] (Fin.forall_fin_two.mpr ⟨h1, h2⟩)
    exact n3 (by convert this using 1; norm_num)
  · intro h
    have := (isSub_oneKey _ _ _).mp h ![1, 2] (Fin.forall_fin_two.mpr ⟨h1, h2⟩)
    exact n32 (by convert this using 1; norm_num)
  · refine ⟨⟨powersOfTwo, ?_⟩, rfl⟩
    rintro (_ | _) a h
    · have key : ∀ x y : ℚ, x ∈ powersOfTwo → y ∈ powersOfTwo → min x y ∈ powersOfTwo := by
        intro x y hx hy
        rcases min_choice x y with e | e <;> rw [e] <;> assumption
      exact key _ _ (h (0 : Fin 2)) (h (1 : Fin 2))
    · exact max_mem (X := ℚ) (h (0 : Fin 2)) (h (1 : Fin 2))
  · rintro ⟨U, hU⟩
    have h : (if (2 : ℚ) ≠ 0 then 1 / 2 else 0 : ℚ) ∈ U.set :=
      U.closed .inv (fun _ => (2 : ℚ)) fun _ => hU.symm ▸ h2
    rw [hU, ite_eq_left two_ne_zero] at h
    exact n12 h

/-- Drill `dev.alg.structures.homomorphisms.which-keys/unions-of-parts`. In every algebra whose
operations all have one place the union of any two subalgebras is a subalgebra. With an operation of
two places this may fail: the multiples of `2` and the multiples of `3` are subalgebras of the integers
with `+`, and `2 + 3 = 5` lies in neither, so their union is none. -/
theorem unions_of_parts :
    (∀ (σ : Signature.{s}) (A : Alg.{s, u} σ), (∀ c, σ.places c = 1) →
      ∀ S T : Set A, IsSub A S → IsSub A T → IsSub A (S ∪ T)) ∧
    (let plus := oneKey (X := ℤ) 2 fun a => a 0 + a 1
     IsSub plus {x : ℤ | 2 ∣ x} ∧ IsSub plus {x : ℤ | 3 ∣ x} ∧
       ((2 : ℤ) ∈ {x : ℤ | 2 ∣ x} ∧ (3 : ℤ) ∈ {x : ℤ | 3 ∣ x} ∧
         (2 + 3 : ℤ) = 5 ∧ (5 : ℤ) ∉ {x : ℤ | 2 ∣ x} ∧ (5 : ℤ) ∉ {x : ℤ | 3 ∣ x}) ∧
       ¬ IsSub plus ({x : ℤ | 2 ∣ x} ∪ {x : ℤ | 3 ∣ x})) := by
  constructor
  · rintro σ A h1 _ _ ⟨U, rfl⟩ ⟨V, rfl⟩
    refine ⟨⟨U.set ∪ V.set, fun c a h => ?_⟩, rfl⟩
    have only : ∀ i j : Fin (σ.places c), i = j := by
      intro i j
      have := h1 c
      exact Fin.ext (by omega)
    rcases h ⟨0, by rw [h1 c]; exact one_pos⟩ with h | h
    · exact Or.inl (U.closed c a fun i => only _ i ▸ h)
    · exact Or.inr (V.closed c a fun i => only _ i ▸ h)
  · have n2 : (5 : ℤ) ∉ {x : ℤ | 2 ∣ x} := by change ¬ (2 : ℤ) ∣ 5; norm_num
    have n3 : (5 : ℤ) ∉ {x : ℤ | 3 ∣ x} := by change ¬ (3 : ℤ) ∣ 5; norm_num
    refine ⟨(isSub_oneKey _ _ _).mpr fun a h => dvd_add (h 0) (h 1),
      (isSub_oneKey _ _ _).mpr fun a h => dvd_add (h 0) (h 1),
      ⟨dvd_refl _, dvd_refl _, by norm_num, n2, n3⟩, fun h => ?_⟩
    have := (isSub_oneKey _ _ _).mp h ![2, 3]
      (Fin.forall_fin_two.mpr ⟨Or.inl (dvd_refl _), Or.inr (dvd_refl _)⟩)
    exact this.elim n2 n3

/-! ### Which keys does the map respect? -/

/-- The map `f` respects the operation `op` with `n` places: it is a homomorphism for the algebra whose
only key is `op`. -/
def Respects {X : Type u} (f : X → X) (n : ℕ) (op : (Fin n → X) → X) : Prop :=
  IsHom (oneKey n op) (oneKey n op) f

lemma respects_iff {X : Type u} {f : X → X} {n : ℕ} {op : (Fin n → X) → X} :
    Respects f n op ↔ ∀ a, f (op a) = op fun i => f (a i) :=
  isHom_iff.trans ⟨fun h => h (), fun h _ => h⟩

/-- Drill `dev.alg.structures.homomorphisms.which-keys/respects-what`. On the real numbers `x ↦ x²`
respects the product and the named number `1`. It does not respect the sum, the change of sign, or the
larger of two numbers, by the numbers in the notes. -/
theorem respects_what :
    (let f : ℝ → ℝ := fun x => x ^ 2
     ¬ Respects f 2 (fun a => a 0 + a 1) ∧
     Respects f 2 (fun a => a 0 * a 1) ∧
     Respects f 0 (fun _ => 1) ∧
     ¬ Respects f 1 (fun a => -a 0) ∧
     ¬ Respects f 2 (fun a => max (a 0) (a 1))) ∧
    ((∀ x y : ℝ, (x * y) ^ 2 = x ^ 2 * y ^ 2) ∧ (1 : ℝ) ^ 2 = 1) ∧
    ((1 + 1 : ℝ) ^ 2 = 4 ∧ (1 : ℝ) ^ 2 + 1 ^ 2 = 2) ∧
    ((-1 : ℝ) ^ 2 = 1 ∧ -((1 : ℝ) ^ 2) = -1) ∧
    (max (-2 : ℝ) 1 = 1 ∧ (max (-2 : ℝ) 1) ^ 2 = 1 ∧ max ((-2 : ℝ) ^ 2) (1 ^ 2) = 4) := by
  have m1 : max (-2 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  have m2 : max ((-2 : ℝ) ^ 2) (1 ^ 2) = 4 := by rw [max_eq_left] <;> norm_num
  refine ⟨⟨fun h => ?_, respects_iff.mpr fun a => mul_pow _ _ _,
    respects_iff.mpr fun a => one_pow _, fun h => ?_, fun h => ?_⟩,
    ⟨fun x y => mul_pow _ _ _, one_pow _⟩, by norm_num, by norm_num, m1, by rw [m1, one_pow], m2⟩
  · have : (1 + 1 : ℝ) ^ 2 = 1 ^ 2 + 1 ^ 2 := respects_iff.mp h ![1, 1]
    norm_num at this
  · have : (-1 : ℝ) ^ 2 = -(1 ^ 2) := respects_iff.mp h fun _ => 1
    norm_num at this
  · have : (max (-2 : ℝ) 1) ^ 2 = max ((-2 : ℝ) ^ 2) (1 ^ 2) := respects_iff.mp h ![-2, 1]
    rw [m1, m2] at this
    norm_num at this

/-- Drill `dev.alg.structures.homomorphisms.which-keys/zero-map`. The map from the integers to the
integers that sends every number to `0` is a homomorphism for `+` alone, for `+`, the change of sign and
`0`, and for the smaller and the larger of two numbers. It is none for the five operations of a ring
with `1`: it respects the product, but `1` has to go to `1` and goes to `0`. -/
theorem zero_map :
    (let f : ℤ → ℤ := fun _ => 0
     IsHom (oneKey (X := ℤ) 2 fun a => a 0 + a 1) (oneKey (X := ℤ) 2 fun a => a 0 + a 1) f ∧
     IsHom intGroup intGroup f ∧
     ¬ IsHom (ringAlg ℤ) (ringAlg ℤ) f ∧
     IsHom (latticeAlg ℤ) (latticeAlg ℤ) f ∧
     (∀ x y, f (x + y) = f x + f y ∧ f (x * y) = f x * f y) ∧
     max (0 : ℤ) 0 = 0 ∧ min (0 : ℤ) 0 = 0 ∧
     f 1 ≠ 1) ∧
    ∀ g : Hom (ringAlg ℤ) (ringAlg ℤ), g (1 : ℤ) = (1 : ℤ) := by
  have one : ∀ g : Hom (ringAlg ℤ) (ringAlg ℤ), g (1 : ℤ) = (1 : ℤ) :=
    fun g => g.map_op .one Fin.elim0
  refine ⟨⟨isHom_iff.mpr fun _ _ => rfl, isHom_iff.mpr ?_, ?_, isHom_iff.mpr ?_,
    fun _ _ => ⟨rfl, rfl⟩, max_self _, min_self _, zero_ne_one⟩, one⟩
  · rintro (_ | _ | _) a <;> rfl
  · rintro ⟨g, hg⟩
    exact zero_ne_one (α := ℤ) ((hg (1 : ℤ)).symm.trans (one g))
  · rintro (_ | _) a
    · exact (min_self (0 : ℤ)).symm
    · exact (max_self (0 : ℤ)).symm

/-! ### Known from a few values -/

/-- `C n`: the remainders `0, 1, …, n - 1` with the key `s(x) = x + 1` modulo `n`. -/
def C (n : ℕ) [NeZero n] : Alg.{0, 0} ⟨Unit, fun _ => 1⟩ :=
  oneKey (X := Fin n) 1 fun a => ⟨((a 0).1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- The key `s` of `C n`. -/
def next {n : ℕ} [NeZero n] (x : Fin n) : Fin n := ⟨(x.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma isHom_C {m n : ℕ} [NeZero m] [NeZero n] (f : Fin m → Fin n) :
    IsHom (C m) (C n) f ↔ ∀ x, f (next x) = next (f x) :=
  isHom_iff.trans ⟨fun h x => h () fun _ => x, fun h _ a => h (a 0)⟩

/-- After `k` steps from `x` one is at `x + k` modulo `n`. -/
lemma next_iterate {n : ℕ} [NeZero n] (x : Fin n) (k : ℕ) : (next^[k] x).1 = (x.1 + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((next^[k] x).1 + 1) % n = _
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- `m` steps lead back in `C n` exactly when `m` is a multiple of `n`, from wherever one starts. -/
lemma back_iff {n : ℕ} [NeZero n] (y : Fin n) (m : ℕ) : next^[m] y = y ↔ n ∣ m := by
  have hy := Nat.mod_eq_of_lt y.2
  rw [Fin.ext_iff, next_iterate]
  constructor
  · intro h
    have e : y.1 + m ≡ y.1 + 0 [MOD n] := h.trans hy.symm
    exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_left_cancel' _ e)
  · rintro ⟨k, rfl⟩
    rw [Nat.add_mul_mod_self_left, hy]

lemma hom_iterate {m n : ℕ} [NeZero m] [NeZero n] {f : Fin m → Fin n} (h : IsHom (C m) (C n) f)
    (k : ℕ) : f (next^[k] 0) = next^[k] (f 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      (isHom_C f).mp h, ih]

lemma from_zero {m : ℕ} [NeZero m] (x : Fin m) : next^[x.1] (0 : Fin m) = x :=
  Fin.ext (by rw [next_iterate]; simp [Nat.mod_eq_of_lt x.2])

/-- The value at `0` decides a homomorphism. -/
lemma hom_ext_zero {m n : ℕ} [NeZero m] [NeZero n] {f g : Fin m → Fin n} (hf : IsHom (C m) (C n) f)
    (hg : IsHom (C m) (C n) g) (h : f 0 = g 0) : f = g := by
  funext x
  rw [← from_zero x, hom_iterate hf, hom_iterate hg, h]

/-- The value `y` at `0` is allowed exactly when `m` is a multiple of `n`. -/
lemma allowed_iff {m n : ℕ} [NeZero m] [NeZero n] (y : Fin n) :
    (∃ f : Fin m → Fin n, IsHom (C m) (C n) f ∧ f 0 = y) ↔ n ∣ m := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [← back_iff (f 0), ← hom_iterate hf, (back_iff 0 m).mpr dvd_rfl]
  · intro h
    refine ⟨fun x => next^[x.1] y, (isHom_C _).mpr fun x => ?_, rfl⟩
    rw [← Function.iterate_succ_apply' next]
    apply Fin.ext
    rw [next_iterate, next_iterate]
    change (y.1 + (x.1 + 1) % m) % n = (y.1 + (x.1 + 1)) % n
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ h, ← Nat.add_mod]

lemma count_homs (m n : ℕ) [NeZero m] [NeZero n] :
    {f : Fin m → Fin n | IsHom (C m) (C n) f}.ncard = if n ∣ m then n else 0 := by
  split_ifs with h
  · have e : (fun f : Fin m → Fin n => f 0) '' {f | IsHom (C m) (C n) f} = Set.univ :=
      Set.eq_univ_of_forall fun y => (allowed_iff y).mpr h
    rw [← Set.InjOn.ncard_image (fun f hf g hg => hom_ext_zero hf hg), e, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
    exact fun f hf => h ((allowed_iff (f 0)).mp ⟨f, hf, rfl⟩)

/-- Drill `dev.alg.structures.homomorphisms.which-keys/walk-round`. There are `3`, `0` and `1`
homomorphisms. For all `m, n ≥ 1`: a homomorphism `f` from `C m` to `C n` is a map with
`f(x + 1) = f(x) + 1`, and `f(0)` decides it. After `m` steps one is back at `0` in `C m`. In `C n`
the `m` steps lead back exactly when `m` is a multiple of `n`. Then each of the `n` values of `f(0)` is
allowed, and otherwise none is. -/
theorem walk_round :
    ({f : Fin 6 → Fin 3 | IsHom (C 6) (C 3) f}.ncard = 3 ∧
      {f : Fin 6 → Fin 4 | IsHom (C 6) (C 4) f}.ncard = 0 ∧
      {f : Fin 6 → Fin 1 | IsHom (C 6) (C 1) f}.ncard = 1) ∧
    ∀ (m n : ℕ) [NeZero m] [NeZero n],
      (∀ f : Fin m → Fin n, IsHom (C m) (C n) f ↔ ∀ x, f (next x) = next (f x)) ∧
      (∀ f g : Fin m → Fin n, IsHom (C m) (C n) f → IsHom (C m) (C n) g → f 0 = g 0 → f = g) ∧
      next^[m] (0 : Fin m) = 0 ∧
      (∀ y : Fin n, next^[m] y = y ↔ n ∣ m) ∧
      (∀ y : Fin n, (∃ f : Fin m → Fin n, IsHom (C m) (C n) f ∧ f 0 = y) ↔ n ∣ m) ∧
      {f : Fin m → Fin n | IsHom (C m) (C n) f}.ncard = if n ∣ m then n else 0 :=
  ⟨⟨(count_homs 6 3).trans (by decide), (count_homs 6 4).trans (by decide),
    (count_homs 6 1).trans (by decide)⟩, fun m n _ _ => ⟨isHom_C, fun _ _ => hom_ext_zero,
      (back_iff 0 m).mpr dvd_rfl, fun y => back_iff y m, allowed_iff, count_homs m n⟩⟩

/-- Drill `dev.alg.structures.homomorphisms.which-keys/agree-where`. The integers have `+`, the change
of sign and `0`, and the group `G` is arbitrary, not only commutative. Two homomorphisms that agree at
`6` and at `10` agree at `10 - 6 = 4`, at `6 - 4 = 2` and at all even numbers, since the numbers at which
they agree form a subgroup. For the remainders modulo `2`, `f(x) = 0` and `g(x)` the remainder of `x`
agree exactly at the even numbers: at `6` and `10`, but not at `15`, and they are not equal. -/
theorem agree_where :
    (∀ (G : Type u) [Group G] (f g : Hom intGroup (groupAlg G)),
      f (6 : ℤ) = g (6 : ℤ) → f (10 : ℤ) = g (10 : ℤ) →
        f (2 : ℤ) = g (2 : ℤ) ∧ (∀ x : ℤ, Even x → f x = g x) ∧ f (4 : ℤ) = g (4 : ℤ)) ∧
    (∀ (G : Type u) [Group G] (f g : Hom intGroup (groupAlg G)),
      IsSub intGroup {x | f x = g x}) ∧
    ∃ f g : Hom intGroup (groupAlg (Multiplicative (ZMod 2))),
      (∀ x : ℤ, f x = Multiplicative.ofAdd (0 : ZMod 2)) ∧
      (∀ x : ℤ, g x = Multiplicative.ofAdd (x : ZMod 2)) ∧
      (∀ x : ℤ, f x = g x ↔ Even x) ∧
      f (6 : ℤ) = g (6 : ℤ) ∧ f (10 : ℤ) = g (10 : ℤ) ∧
      f (15 : ℤ) ≠ g (15 : ℤ) ∧ f (1 : ℤ) ≠ g (1 : ℤ) ∧ f ≠ g := by
  refine ⟨fun G _ f g h6 h10 => ?_, fun G _ f g => ⟨agree f g, rfl⟩, ?_⟩
  · obtain ⟨n, hn⟩ := (sub_int_group _).mp ⟨agree f g, rfl⟩
    have key : ∀ x : ℤ, f x = g x ↔ (n : ℤ) ∣ x := fun x => Set.ext_iff.mp hn x
    have h2 : (n : ℤ) ∣ 2 := by
      have := dvd_sub (((key 6).mp h6).mul_left 2) ((key 10).mp h10)
      norm_num at this
      exact this
    exact ⟨(key 2).mpr h2, fun x hx => (key x).mpr (h2.trans hx.two_dvd),
      (key 4).mpr (h2.trans (by norm_num))⟩
  · let f : Hom intGroup (groupAlg (Multiplicative (ZMod 2))) :=
      ⟨fun _ => Multiplicative.ofAdd (0 : ZMod 2), by rintro (_ | _ | _) a <;> rfl⟩
    let g : Hom intGroup (groupAlg (Multiplicative (ZMod 2))) :=
      ⟨fun x => Multiplicative.ofAdd (Int.cast (R := ZMod 2) x), by
        rintro (_ | _ | _) a
        · exact congrArg Multiplicative.ofAdd (Int.cast_add (R := ZMod 2) _ _)
        · exact congrArg Multiplicative.ofAdd (Int.cast_neg (R := ZMod 2) _)
        · exact congrArg Multiplicative.ofAdd (Int.cast_zero (R := ZMod 2))⟩
    have key : ∀ x : ℤ, f x = g x ↔ Even x := by
      intro x
      change (0 : ZMod 2) = (x : ZMod 2) ↔ Even x
      rw [eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
      rfl
    have h1 : f (1 : ℤ) ≠ g (1 : ℤ) := fun h => absurd ((key 1).mp h) (by decide)
    exact ⟨f, g, fun _ => rfl, fun _ => rfl, key, (key 6).mpr (by decide), (key 10).mpr (by decide),
      fun h => absurd ((key 15).mp h) (by decide), h1, fun h => h1 (h ▸ rfl)⟩

/-! ### Where does it break? -/

/-- The map `f` between ordered sets respects the order. -/
def RespectsOrder {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q] (f : P → Q) : Prop :=
  ∀ x y, x ≤ y → f x ≤ f y

/-- The numbers `1, 2, 3, 6`. -/
def numbers : Finset ℕ := {1, 2, 3, 6}

/-- The numbers `1, 2, 3, 6`, ordered by divisibility. -/
def ByDivisibility : Type := {x : ℕ // x ∈ numbers}

/-- The numbers `1, 2, 3, 6` in their usual order. -/
abbrev BySize : Type := {x : ℕ // x ∈ numbers}

instance : Finite ByDivisibility := inferInstanceAs (Finite {x : ℕ // x ∈ numbers})

/-- `x ≤ y` means that `x` divides `y`; `⊓` is the greatest common divisor and `⊔` the least common
multiple. -/
instance : Lattice ByDivisibility where
  le x y := x.1 ∣ y.1
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h k := Subtype.ext (Nat.dvd_antisymm h k)
  inf x y := ⟨Nat.gcd x.1 y.1,
    (by decide : ∀ a ∈ numbers, ∀ b ∈ numbers, Nat.gcd a b ∈ numbers) _ x.2 _ y.2⟩
  sup x y := ⟨Nat.lcm x.1 y.1,
    (by decide : ∀ a ∈ numbers, ∀ b ∈ numbers, Nat.lcm a b ∈ numbers) _ x.2 _ y.2⟩
  inf_le_left _ _ := Nat.gcd_dvd_left _ _
  inf_le_right _ _ := Nat.gcd_dvd_right _ _
  le_inf _ _ _ := Nat.dvd_gcd
  le_sup_left _ _ := Nat.dvd_lcm_left _ _
  le_sup_right _ _ := Nat.dvd_lcm_right _ _
  sup_le _ _ _ := Nat.lcm_dvd

lemma byDivisibility_le (x y : ByDivisibility) : x ≤ y ↔ x.1 ∣ y.1 := Iff.rfl

/-- Leave every number where it is. -/
def stay : ByDivisibility ≃ BySize := Equiv.refl _

lemma stay_val (x : ByDivisibility) : (stay x).1 = x.1 := rfl

lemma stay_respects : RespectsOrder stay := by
  intro x y h
  have pos : ∀ a ∈ numbers, 0 < a := by decide
  exact Nat.le_of_dvd (pos _ y.2) h

/-- `2 ≤ 3`, but `2` does not divide `3`. -/
lemma stay_back : ∃ x y : ByDivisibility, x.1 = 2 ∧ y.1 = 3 ∧ stay x ≤ stay y ∧ ¬ x ≤ y :=
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, rfl, rfl, by change 2 ≤ 3; norm_num,
    fun h => absurd ((byDivisibility_le _ _).mp h) (by change ¬ 2 ∣ 3; norm_num)⟩

lemma stay_symm_not : ¬ RespectsOrder stay.symm := by
  obtain ⟨x, y, -, -, h, n⟩ := stay_back
  exact fun k => n (k _ _ h)

/-- Drill `dev.alg.structures.homomorphisms.which-keys/first-bad-line`. The bijection `f` and its inverse
`g` are an `Equiv`. The first line follows for all ordered sets. The second does not: for the numbers
`1, 2, 3, 6` with divisibility, sent to themselves in their usual order, `f` respects the order and
`f(2) ≤ f(3)`, but not `2 ≤ 3` on the left; and the conclusion is false there too. The third line would
follow from the second, and the last from the third. -/
theorem first_bad_line :
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] (f : P ≃ Q), RespectsOrder f →
      (∀ u v : Q, u ≤ v → f (f.symm u) ≤ f (f.symm v)) ∧
      ((∀ x y : P, f x ≤ f y → x ≤ y) → ∀ u v : Q, u ≤ v → f.symm u ≤ f.symm v) ∧
      ((∀ u v : Q, u ≤ v → f.symm u ≤ f.symm v) → RespectsOrder f.symm)) ∧
    ((∀ x y : ByDivisibility, x ≤ y ↔ x.1 ∣ y.1) ∧ (∀ x y : BySize, x ≤ y ↔ x.1 ≤ y.1) ∧
      (∀ x, (stay x).1 = x.1) ∧ RespectsOrder stay ∧
      (∃ u v : BySize, u.1 = 2 ∧ v.1 = 3 ∧ u ≤ v ∧ stay (stay.symm u) ≤ stay (stay.symm v) ∧
        ¬ stay.symm u ≤ stay.symm v) ∧
      ¬ RespectsOrder stay.symm) := by
  refine ⟨fun P Q _ _ f _ => ⟨fun u v h => by simpa using h, fun h u v huv => h _ _ (by simpa using huv),
    fun h => h⟩, byDivisibility_le, fun _ _ => Iff.rfl, stay_val, stay_respects, ?_, stay_symm_not⟩
  obtain ⟨x, y, hx, hy, h, n⟩ := stay_back
  exact ⟨stay x, stay y, hx, hy, h, h, n⟩

/-- Drill `dev.alg.structures.homomorphisms.which-keys/repair`. For every bijection between lattices that
respects the order, options 0 and 2 are enough: if `f` respects `∧`, then so does its inverse, and the
inverse respects the order; if any two elements of `P` are comparable, then `f(x) ≤ f(y)` gives `x ≤ y`,
because `y ≤ x` would give `x = y`. Options 1 and 3 are not enough, even together: the numbers
`1, 2, 3, 6` with divisibility, sent to themselves in their usual order, are finite lattices, any two
elements on the right are comparable, and the inverse does not respect the order. -/
theorem repair :
    (∀ (P : Type u) (Q : Type v) [Lattice P] [Lattice Q] (f : P ≃ Q), RespectsOrder f →
      ((∀ x y, f (x ⊓ y) = f x ⊓ f y) →
        (∀ u v, f.symm (u ⊓ v) = f.symm u ⊓ f.symm v) ∧ RespectsOrder f.symm) ∧
      ((∀ x y : P, x ≤ y ∨ y ≤ x) →
        (∀ x y, f x ≤ f y → y ≤ x → f x = f y ∧ x = y) ∧ RespectsOrder f.symm)) ∧
    ((∀ x y : ByDivisibility, x ≤ y ↔ x.1 ∣ y.1) ∧ (∀ x y : BySize, x ≤ y ↔ x.1 ≤ y.1) ∧
      (∀ x, (stay x).1 = x.1) ∧ RespectsOrder stay ∧
      (∀ u v : BySize, u ≤ v ∨ v ≤ u) ∧ (Finite ByDivisibility ∧ Finite BySize) ∧
      ¬ RespectsOrder stay.symm) := by
  refine ⟨fun P Q _ _ f hf => ⟨fun h => ?_, fun h => ?_⟩, byDivisibility_le, fun _ _ => Iff.rfl,
    stay_val, stay_respects, le_total, ⟨inferInstance, inferInstance⟩, stay_symm_not⟩
  · have inv : ∀ u v, f.symm (u ⊓ v) = f.symm u ⊓ f.symm v := fun u v => by
      rw [Equiv.symm_apply_eq, h, f.apply_symm_apply, f.apply_symm_apply]
    exact ⟨inv, fun u v huv => by rw [← inf_eq_left, ← inv, inf_eq_left.mpr huv]⟩
  · have back : ∀ x y, f x ≤ f y → y ≤ x → f x = f y ∧ x = y := fun x y hxy hyx =>
      have e := le_antisymm hxy (hf y x hyx)
      ⟨e, f.injective e⟩
    refine ⟨back, fun u v huv => ?_⟩
    have huv' : f (f.symm u) ≤ f (f.symm v) := by simpa using huv
    rcases h (f.symm u) (f.symm v) with k | k
    · exact k
    · exact (back _ _ huv' k).2.le

end Arche.Drills.Items.WhichKeys
