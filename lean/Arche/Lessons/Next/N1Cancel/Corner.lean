import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.NonUnitalSubring.Basic
import Mathlib.Tactic

/-!
# Parts of a ring with a one of their own, and a one from outside
-/

namespace Arche.Lessons.Next.N1Cancel.Corner

/-! ## The parts that have a one of their own -/

section Part

variable {R : Type*} [Ring R] {e : R}

/-- Step 1: for `e ^ 2 = e` the elements `ere` are those that `e` leaves unchanged on both sides. -/
theorem corner_iff (he : e ^ 2 = e) (s : R) : (∃ r, s = e * r * e) ↔ e * s = s ∧ s * e = s := by
  rw [pow_two] at he
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he], by rw [mul_assoc, he]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s, by rw [h1, h2]⟩

/-- Step 2: `eRe` is closed under sums, negatives and products. -/
def corner (e : R) (he : e ^ 2 = e) : NonUnitalSubring R where
  carrier := {s | ∃ r, s = e * r * e}
  zero_mem' := ⟨0, by rw [mul_zero, zero_mul]⟩
  add_mem' {s t} hs ht := by
    obtain ⟨h1, h2⟩ := (corner_iff he s).mp hs
    obtain ⟨h3, h4⟩ := (corner_iff he t).mp ht
    exact (corner_iff he _).mpr ⟨by rw [mul_add, h1, h3], by rw [add_mul, h2, h4]⟩
  neg_mem' {s} hs := by
    obtain ⟨h1, h2⟩ := (corner_iff he s).mp hs
    exact (corner_iff he _).mpr ⟨by rw [mul_neg, h1], by rw [neg_mul, h2]⟩
  mul_mem' {s t} hs ht := by
    obtain ⟨h1, _⟩ := (corner_iff he s).mp hs
    obtain ⟨_, h4⟩ := (corner_iff he t).mp ht
    exact (corner_iff he _).mpr ⟨by rw [← mul_assoc, h1], by rw [mul_assoc, h4]⟩

theorem mem_corner (he : e ^ 2 = e) (s : R) : s ∈ corner e he ↔ e * s = s ∧ s * e = s :=
  corner_iff he s

theorem self_mem (he : e ^ 2 = e) : e ∈ corner e he :=
  (mem_corner he e).mpr ⟨by rw [← pow_two, he], by rw [← pow_two, he]⟩

/-- Step 2: for `e ^ 2 = e` the set `eRe` is a ring with the operations of `R` and the identity `e`. -/
@[reducible] def cornerRing (e : R) (he : e ^ 2 = e) : Ring (corner e he) :=
  { (inferInstance : NonUnitalRing (corner e he)) with
    one := ⟨e, self_mem he⟩
    one_mul := fun s => Subtype.ext ((mem_corner he s).mp s.2).1
    mul_one := fun s => Subtype.ext ((mem_corner he s).mp s.2).2 }

/-- Step 3: a part with an identity `e` lies in `eRe`. -/
theorem part_le (S : NonUnitalSubring R) (heS : e ∈ S) (h : ∀ s ∈ S, e * s = s ∧ s * e = s) :
    ∃ he : e ^ 2 = e, S ≤ corner e he := by
  have he : e ^ 2 = e := by rw [pow_two]; exact (h e heS).1
  exact ⟨he, fun s hs => (mem_corner he s).mpr (h s hs)⟩

end Part

/-- Step 4: in a domain a part with an identity `e` of its own is zero, or `e = 1`. -/
theorem part_domain {R : Type*} [CommRing R] [IsDomain R] {e : R} (S : NonUnitalSubring R)
    (heS : e ∈ S) (h : ∀ s ∈ S, e * s = s ∧ s * e = s) : (S : Set R) = {0} ∨ e = 1 := by
  obtain ⟨he, -⟩ := part_le S heS h
  have h0 : e * (e - 1) = 0 := by rw [mul_sub, mul_one, ← pow_two, he, sub_self]
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left
    ext s
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [Set.mem_singleton_iff, ← (h s hs).1, h1, zero_mul]
    · rw [Set.mem_singleton_iff.mp hs]; exact S.zero_mem
  · exact Or.inr (sub_eq_zero.mp h1)

/-- `ring.cancel.corner.proof`. (a) For `e² = e` the set `eRe` is `{s | es = s = se}`, it is closed
under sums, negatives and products, and with the operations of `R` it is a ring with the identity `e`.
(b) If a nonempty `S`, closed under the operations, has an identity `e ∈ S`, then `e² = e` and
`S ⊆ eRe`. (c) In an integral domain then `S = {0}` or `e = 1`. -/
theorem cornerParts :
    (∀ (R : Type*) [Ring R] (e : R) (he : e ^ 2 = e),
      {s : R | ∃ r, s = e * r * e} = {s | e * s = s ∧ s * e = s} ∧
      (corner e he : Set R) = {s | ∃ r, s = e * r * e} ∧
      ∃ i : Ring (corner e he),
        (∀ s t : corner e he, ((i.add s t : corner e he) : R) = s + t) ∧
        (∀ s t : corner e he, ((i.mul s t : corner e he) : R) = s * t) ∧
        (∀ s : corner e he, ((i.neg s : corner e he) : R) = -s) ∧
        ((i.zero : corner e he) : R) = 0 ∧ ((i.one : corner e he) : R) = e) ∧
    (∀ (R : Type*) [Ring R] (S : NonUnitalSubring R) (e : R), e ∈ S →
      (∀ s ∈ S, e * s = s ∧ s * e = s) → e ^ 2 = e ∧ (S : Set R) ⊆ {s | ∃ r, s = e * r * e}) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (S : NonUnitalSubring R) (e : R), e ∈ S →
      (∀ s ∈ S, e * s = s ∧ s * e = s) → (S : Set R) = {0} ∨ e = 1) := by
  refine ⟨fun R _ e he => ⟨Set.ext (corner_iff he), rfl, cornerRing e he, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩, fun R _ S e heS h => ?_,
    fun R _ _ S e heS h => part_domain S heS h⟩
  obtain ⟨he, hle⟩ := part_le S heS h
  exact ⟨he, hle⟩

/-! ## When do the multiples of a number have a one? -/

/-- The multiples of `d` in `ℤ/n`. -/
def multiples (n d : ℕ) : Set (ZMod n) := {s | ∃ k : ℤ, s = ((d * k : ℤ) : ZMod n)}

section Multiples

variable {d c : ℕ}

/-- With `n = dc`: `n ∣ dx` exactly if `c ∣ x`. -/
theorem dvd_cofactor (hd : 0 < d) (x : ℤ) : ((d * c : ℕ) : ℤ) ∣ d * x ↔ (c : ℤ) ∣ x := by
  rw [Nat.cast_mul]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hd.ne')

/-- Step 1: the condition on a candidate. -/
theorem candidate (hd : 0 < d) (k : ℤ) :
    (∀ s ∈ multiples (d * c) d, ((d * k : ℤ) : ZMod (d * c)) * s = s) ↔ (c : ℤ) ∣ d * k - 1 := by
  have key : ∀ l : ℤ, ((d * k : ℤ) : ZMod (d * c)) * ((d * l : ℤ) : ZMod (d * c)) =
      ((d * l : ℤ) : ZMod (d * c)) ↔ (c : ℤ) ∣ l * (d * k - 1) := by
    intro l
    rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd,
      show (d * k * (d * l) - d * l : ℤ) = d * (l * (d * k - 1)) by ring, dvd_cofactor hd]
  constructor
  · intro h
    have := (key 1).mp (h _ ⟨1, rfl⟩)
    rwa [one_mul] at this
  · rintro h _ ⟨l, rfl⟩
    exact (key l).mpr (h.mul_left l)

/-- Step 2: when the condition can be met. -/
theorem can_be_met : (∃ k : ℤ, (c : ℤ) ∣ d * k - 1) ↔ Nat.gcd d c = 1 := by
  constructor
  · rintro ⟨k, y, hy⟩
    have h1 : ((Nat.gcd d c : ℕ) : ℤ) ∣ 1 := by
      have hA : ((Nat.gcd d c : ℕ) : ℤ) ∣ d := by exact_mod_cast Nat.gcd_dvd_left d c
      have hB : ((Nat.gcd d c : ℕ) : ℤ) ∣ c := by exact_mod_cast Nat.gcd_dvd_right d c
      have h2 := dvd_sub (hA.mul_right k) (hB.mul_right y)
      rwa [← hy, sub_sub_cancel] at h2
    exact Nat.dvd_one.mp (by exact_mod_cast h1)
  · intro h
    have hb := Nat.gcd_eq_gcd_ab d c
    rw [h, Nat.cast_one] at hb
    exact ⟨Nat.gcdA d c, -Nat.gcdB d c, by linear_combination -hb⟩

/-- Step 3: the one of `S` is the only class whose members are divisible by `d` and congruent to `1`
modulo `c`. -/
theorem only_class (hd : 0 < d) (e : ZMod (d * c)) (heS : e ∈ multiples (d * c) d)
    (h : ∀ s ∈ multiples (d * c) d, e * s = s) (x : ZMod (d * c)) :
    (∀ z : ℤ, (z : ZMod (d * c)) = x → (d : ℤ) ∣ z ∧ (c : ℤ) ∣ z - 1) ↔ x = e := by
  have hdn : (d : ℤ) ∣ ((d * c : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
  have hcn : (c : ℤ) ∣ ((d * c : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_left _ _
  obtain ⟨k, rfl⟩ := heS
  have hk : (c : ℤ) ∣ d * k - 1 := (candidate hd k).mp h
  -- the class `e` satisfies the two conditions, whatever member is taken
  have hme : ∀ z : ℤ, (z : ZMod (d * c)) = ((d * k : ℤ) : ZMod (d * c)) →
      (d : ℤ) ∣ z ∧ (c : ℤ) ∣ z - 1 := by
    intro z hz
    have hz' : ((d * c : ℕ) : ℤ) ∣ z - d * k := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz, sub_self]
    constructor
    · have := dvd_add (hdn.trans hz') (dvd_mul_right (d : ℤ) k)
      rwa [sub_add_cancel] at this
    · have := dvd_add (hcn.trans hz') hk
      rwa [sub_add_sub_cancel] at this
  refine ⟨fun hx => ?_, fun hx => hx ▸ hme⟩
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨h1, h2⟩ := hx z rfl
  obtain ⟨h3, h4⟩ := hme (d * k) rfl
  have hco : IsCoprime (d : ℤ) (c : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (can_be_met.mp ⟨k, hk⟩)
  have h5 : (c : ℤ) ∣ z - d * k := by
    have := dvd_sub h2 h4
    rwa [sub_sub_sub_cancel_right] at this
  have h6 : ((d * c : ℕ) : ℤ) ∣ z - d * k := by
    rw [Nat.cast_mul]
    exact hco.mul_dvd (dvd_sub h1 h3) h5
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h6

end Multiples

/-- `ring.cancel.multiples.proof`. For a divisor `d` of `n ≥ 1` the multiples of `d` in `ℤ/n` have a
one exactly if `gcd(d, n/d) = 1`. In this case the one is the only class all of whose members are
divisible by `d` and congruent to `1` modulo `n/d`. The examples: `6` is the one of the even
remainders modulo `10`, and modulo `8` the even remainders have no one. -/
theorem multiplesOne :
    (∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d ∣ n →
      ((∃ e ∈ multiples n d, ∀ s ∈ multiples n d, e * s = s) ↔ Nat.gcd d (n / d) = 1) ∧
      ∀ e ∈ multiples n d, (∀ s ∈ multiples n d, e * s = s) → ∀ x : ZMod n,
        ((∀ z : ℤ, (z : ZMod n) = x → (d : ℤ) ∣ z ∧ z ≡ 1 [ZMOD (n / d : ℕ)]) ↔ x = e)) ∧
    ((6 : ZMod 10) ∈ multiples 10 2 ∧ ∀ s ∈ multiples 10 2, 6 * s = s) ∧
    ¬ ∃ e ∈ multiples 8 2, ∀ s ∈ multiples 8 2, e * s = s := by
  have main : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → d ∣ n →
      ((∃ e ∈ multiples n d, ∀ s ∈ multiples n d, e * s = s) ↔ Nat.gcd d (n / d) = 1) ∧
      ∀ e ∈ multiples n d, (∀ s ∈ multiples n d, e * s = s) → ∀ x : ZMod n,
        ((∀ z : ℤ, (z : ZMod n) = x → (d : ℤ) ∣ z ∧ z ≡ 1 [ZMOD (n / d : ℕ)]) ↔ x = e) := by
    rintro _ d - hd ⟨c, rfl⟩
    rw [Nat.mul_div_cancel_left c hd]
    constructor
    · rw [← can_be_met]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, h⟩
        exact ⟨k, (candidate hd k).mp h⟩
      · rintro ⟨k, hk⟩
        exact ⟨_, ⟨k, rfl⟩, (candidate hd k).mpr hk⟩
    · intro e heS h x
      rw [← only_class hd e heS h x]
      refine forall_congr' fun z => imp_congr_right fun _ => and_congr_right fun _ => ?_
      rw [Int.modEq_comm, Int.modEq_iff_dvd]
  refine ⟨main, ⟨⟨3, by decide⟩, ?_⟩, fun h => ?_⟩
  · have h := (candidate (d := 2) (c := 5) (by norm_num) 3).mpr (by norm_num)
    intro s hs
    have := h s hs
    exact this
  · have := (main 8 2 (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num at this

/-! ## Six times an even number -/

/-- The even remainders modulo ten. -/
def evens : NonUnitalSubring (ZMod 10) where
  carrier := {0, 2, 4, 6, 8}
  zero_mem' := by simp
  add_mem' {a b} := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert a b; decide
  neg_mem' {a} := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert a; decide
  mul_mem' {a b} := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert a b; decide

/-- `ring.cancel.false-part-one.witness`. The even remainders modulo `10` are closed under the
operations and are not only `0`; `6` is an identity for them and is not `1`; and `6` cannot be
cancelled, as `6 · 5 = 0 = 6 · 0`. So the claim is false. -/
theorem partOne :
    ((evens : Set (ZMod 10)) = {0, 2, 4, 6, 8} ∧ (evens : Set (ZMod 10)) ≠ {0} ∧ 6 ∈ evens ∧
      (∀ s ∈ evens, 6 * s = s ∧ s * 6 = s) ∧ (6 : ZMod 10) ≠ 1 ∧
      ((6 * 5 : ZMod 10) = 0 ∧ (6 * 0 : ZMod 10) = 0 ∧ (5 : ZMod 10) ≠ 0)) ∧
    ¬ ∀ (R : Type) [Ring R] (S : NonUnitalSubring R) (e : R), (S : Set R) ≠ {0} → e ∈ S →
      (∀ s ∈ S, e * s = s ∧ s * e = s) → e = 1 := by
  have h2 : (2 : ZMod 10) ∈ (evens : Set (ZMod 10)) := Or.inr (Or.inl rfl)
  have hne : (evens : Set (ZMod 10)) ≠ {0} := by
    intro h
    rw [h] at h2
    exact absurd (Set.mem_singleton_iff.mp h2) (by decide)
  have h6 : (6 : ZMod 10) ∈ evens := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hone : ∀ s ∈ evens, 6 * s = s ∧ s * 6 = s := by
    rintro s (rfl | rfl | rfl | rfl | rfl) <;> decide
  have h1 : (6 : ZMod 10) ≠ 1 := by decide
  exact ⟨⟨rfl, hne, h6, hone, h1, by decide⟩, fun h => h1 (h _ evens 6 hne h6 hone)⟩

/-! ## Giving a one to a ring that has none -/

/-- The set `N⁺` of all pairs of an integer and an element of `N`. It is a type of its own, so that
it does not get the product of `ℤ × N` in each coordinate. -/
@[ext] structure Plus (N : Type*) where
  /-- The integer. -/
  int : ℤ
  /-- The element of `N`. -/
  elt : N

namespace Plus

variable {N : Type*} [NonUnitalRing N]

instance : Add (Plus N) := ⟨fun p q => ⟨p.int + q.int, p.elt + q.elt⟩⟩
instance : Neg (Plus N) := ⟨fun p => ⟨-p.int, -p.elt⟩⟩
instance : Zero (Plus N) := ⟨⟨0, 0⟩⟩
instance : One (Plus N) := ⟨⟨1, 0⟩⟩
instance : Mul (Plus N) :=
  ⟨fun p q => ⟨p.int * q.int, p.int • q.elt + q.int • p.elt + p.elt * q.elt⟩⟩

theorem mul_def (k l : ℤ) (x y : N) :
    (⟨k, x⟩ * ⟨l, y⟩ : Plus N) = ⟨k * l, k • y + l • x + x * y⟩ := rfl

theorem add_def (k l : ℤ) (x y : N) : (⟨k, x⟩ + ⟨l, y⟩ : Plus N) = ⟨k + l, x + y⟩ := rfl

/-- Both ways to bracket three factors give this element. -/
theorem bracket_left (k l m : ℤ) (x y z : N) : (⟨k, x⟩ * ⟨l, y⟩ * ⟨m, z⟩ : Plus N) =
    ⟨k * l * m, (k * l) • z + (k * m) • y + (l * m) • x + k • (y * z) + l • (x * z) +
      m • (x * y) + x * y * z⟩ := by
  rw [mul_def, mul_def]
  refine Plus.ext rfl ?_
  simp only [smul_add, add_mul, smul_mul_assoc, smul_smul, mul_comm m]
  abel

theorem bracket_right (k l m : ℤ) (x y z : N) : (⟨k, x⟩ * (⟨l, y⟩ * ⟨m, z⟩) : Plus N) =
    ⟨k * l * m, (k * l) • z + (k * m) • y + (l * m) • x + k • (y * z) + l • (x * z) +
      m • (x * y) + x * y * z⟩ := by
  rw [mul_def, mul_def]
  refine Plus.ext (mul_assoc k l m).symm ?_
  simp only [smul_add, mul_add, mul_smul_comm, smul_smul, mul_assoc]
  abel

/-- Step 1: `N⁺` is a ring with the identity `(1, 0)`. -/
instance : Ring (Plus N) where
  add_assoc p q r := Plus.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add p := Plus.ext (zero_add _) (zero_add _)
  add_zero p := Plus.ext (add_zero _) (add_zero _)
  add_comm p q := Plus.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel p := Plus.ext (neg_add_cancel _) (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  one_mul p := by
    refine Plus.ext (one_mul _) ?_
    change (1 : ℤ) • p.elt + p.int • (0 : N) + 0 * p.elt = p.elt
    rw [one_smul, smul_zero, zero_mul, add_zero, add_zero]
  mul_one p := by
    refine Plus.ext (mul_one _) ?_
    change p.int • (0 : N) + (1 : ℤ) • p.elt + p.elt * 0 = p.elt
    rw [one_smul, smul_zero, mul_zero, zero_add, add_zero]
  mul_assoc := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨m, z⟩
    exact (bracket_left k l m x y z).trans (bracket_right k l m x y z).symm
  left_distrib := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨m, z⟩
    rw [add_def, mul_def, mul_def, mul_def, add_def]
    refine Plus.ext (mul_add k l m) ?_
    simp only [smul_add, add_smul, mul_add]
    abel
  right_distrib := by
    rintro ⟨k, x⟩ ⟨l, y⟩ ⟨m, z⟩
    rw [add_def, mul_def, mul_def, mul_def, add_def]
    refine Plus.ext (add_mul k l m) ?_
    simp only [smul_add, add_smul, add_mul]
    abel
  zero_mul p := by
    refine Plus.ext (zero_mul _) ?_
    change (0 : ℤ) • p.elt + p.int • (0 : N) + 0 * p.elt = 0
    rw [zero_smul, smul_zero, zero_mul, add_zero, add_zero]
  mul_zero p := by
    refine Plus.ext (mul_zero _) ?_
    change p.int • (0 : N) + (0 : ℤ) • p.elt + p.elt * 0 = 0
    rw [zero_smul, smul_zero, mul_zero, add_zero, add_zero]

/-- Step 2: if `N` has an identity `e`, then `(k, x) ↦ (k, ke + x)` is an isomorphism onto `ℤ × N`
with products in each coordinate. -/
def iso (e : N) (he : ∀ x, e * x = x ∧ x * e = x) : Plus N ≃+* ℤ × N where
  toFun p := (p.int, p.int • e + p.elt)
  invFun q := ⟨q.1, q.2 - q.1 • e⟩
  left_inv p := Plus.ext rfl (add_sub_cancel_left _ _)
  right_inv q := Prod.ext rfl (add_sub_cancel _ _)
  map_add' := by
    rintro ⟨k, x⟩ ⟨l, y⟩
    refine Prod.ext rfl ?_
    change (k + l) • e + (x + y) = k • e + x + (l • e + y)
    rw [add_smul]
    abel
  map_mul' := by
    rintro ⟨k, x⟩ ⟨l, y⟩
    refine Prod.ext rfl ?_
    change (k * l) • e + (k • y + l • x + x * y) = (k • e + x) * (l • e + y)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (he _).1, (he _).2, smul_add, smul_smul]
    rw [mul_comm l k]
    abel

end Plus

open Filter Topology

/-- Step 3: the convergent real sequences, a ring with the identity `𝟏`. -/
def convergent : Subring (ℕ → ℝ) where
  carrier := {s | ∃ t, Tendsto s atTop (𝓝 t)}
  one_mem' := ⟨1, tendsto_const_nhds⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := fun ⟨t, ht⟩ ⟨u, hu⟩ => ⟨t + u, ht.add hu⟩
  mul_mem' := fun ⟨t, ht⟩ ⟨u, hu⟩ => ⟨t * u, ht.mul hu⟩
  neg_mem' := fun ⟨t, ht⟩ => ⟨-t, ht.neg⟩

/-- Step 3: `s` converges exactly if `s = t𝟏 + x` for some real `t` and some `x` in `c₀`. -/
theorem convergent_iff (s : ℕ → ℝ) : (∃ t, Tendsto s atTop (𝓝 t)) ↔
    ∃ (t : ℝ) (x : ℕ → ℝ), Tendsto x atTop (𝓝 0) ∧ s = t • (1 : ℕ → ℝ) + x := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, s - t • (1 : ℕ → ℝ), ?_, (add_sub_cancel _ _).symm⟩
    have h := ht.sub (tendsto_const_nhds (x := t))
    rw [sub_self] at h
    refine h.congr fun n => ?_
    simp
  · rintro ⟨t, x, hx, rfl⟩
    refine ⟨t, ?_⟩
    have h := (tendsto_const_nhds (x := t)).add hx
    rw [add_zero] at h
    refine h.congr fun n => ?_
    simp

/-- The sequences with limit zero have no identity. -/
theorem fading_no_one : ¬ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → e * x = x ∧ x * e = x := by
  rintro ⟨e, he, h⟩
  have h1 := (h _ tendsto_one_div_add_atTop_nhds_zero_nat).1
  have h2 : e = fun _ => 1 := by
    funext n
    have h3 : e n * (1 / ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := congrFun h1 n
    have h4 : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
    exact mul_right_cancel₀ h4 (h3.trans (one_mul _).symm)
  rw [h2] at he
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds he)

/-- `x.ring.cancel.adjoin-one.solution`. (a) `N⁺ = ℤ × N` with the sum in each coordinate and
`(k, x)(l, y) = (kl, ky + lx + xy)` is a ring with the identity `(1, 0)`, and `x ↦ (0, x)` is
injective and respects sums and products. (b) If `N` has an identity `e`, then `(k, x) ↦ (k, ke + x)`
is an isomorphism onto `ℤ × N` with products in each coordinate. (c) `c₀` has no identity; the
sequences `t𝟏 + x` with `x ∈ c₀` are exactly the convergent ones, and these form a ring with the
identity `𝟏`. -/
theorem adjoinOne :
    (∀ (N : Type*) [NonUnitalRing N], ∃ i : Ring (Plus N),
      (∀ (k l : ℤ) (x y : N), i.add ⟨k, x⟩ ⟨l, y⟩ = ⟨k + l, x + y⟩) ∧
      (∀ (k l : ℤ) (x y : N), i.mul ⟨k, x⟩ ⟨l, y⟩ = ⟨k * l, k • y + l • x + x * y⟩) ∧
      i.one = ⟨1, 0⟩ ∧
      Function.Injective (fun x : N => (⟨0, x⟩ : Plus N)) ∧
      (∀ x y : N, (⟨0, x + y⟩ : Plus N) = i.add ⟨0, x⟩ ⟨0, y⟩) ∧
      (∀ x y : N, (⟨0, x * y⟩ : Plus N) = i.mul ⟨0, x⟩ ⟨0, y⟩) ∧
      ∀ e : N, (∀ x, e * x = x ∧ x * e = x) →
        ∃ φ : Plus N ≃+* ℤ × N, (∀ (k : ℤ) (x : N), φ ⟨k, x⟩ = (k, k • e + x)) ∧ φ 1 = (1, e)) ∧
    ((¬ ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) → e * x = x ∧ x * e = x) ∧
      {s : ℕ → ℝ | ∃ t, Tendsto s atTop (𝓝 t)} =
        {s | ∃ (t : ℝ) (x : ℕ → ℝ), Tendsto x atTop (𝓝 0) ∧ s = t • (1 : ℕ → ℝ) + x} ∧
      ∃ C : Subring (ℕ → ℝ), (C : Set (ℕ → ℝ)) = {s | ∃ t, Tendsto s atTop (𝓝 t)}) := by
  refine ⟨fun N _ => ⟨inferInstance, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, rfl,
    fun x y h => congrArg Plus.elt h, fun x y => ?_, fun x y => ?_, fun e he =>
      ⟨Plus.iso e he, fun _ _ => rfl, ?_⟩⟩, fading_no_one, Set.ext convergent_iff, convergent, rfl⟩
  · exact Plus.ext (add_zero 0).symm rfl
  · refine Plus.ext (mul_zero 0).symm ?_
    change x * y = (0 : ℤ) • y + (0 : ℤ) • x + x * y
    rw [zero_smul, zero_smul, zero_add, zero_add]
  · refine Prod.ext rfl ?_
    change (1 : ℤ) • e + 0 = e
    rw [one_smul, add_zero]

end Arche.Lessons.Next.N1Cancel.Corner
