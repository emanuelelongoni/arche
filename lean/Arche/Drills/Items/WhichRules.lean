import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.foundations.exponent-two-abelian.which-rules`.
The identity `e` is `1`. A power with a negative exponent is written with an exponent in `ℤ`. A group written
with `+` is turned into one written with `*` by `Multiplicative`, and `ofAdd x * ofAdd y = ofAdd (x + y)`. In a
product of permutations the right factor acts first. -/

set_option autoImplicit false

open Multiplicative (ofAdd)

namespace Arche.Drills.Items.WhichRules

/-! ### One pair or all pairs? -/

/-- The rule for squares holds for `a` and `b` exactly when `ba = ab`. -/
theorem square_rule {G : Type*} [Group G] (a b : G) : (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ b * a = a * b := by
  rw [sq, sq, sq, mul_assoc, mul_assoc, mul_left_cancel_iff, ← mul_assoc, ← mul_assoc,
    mul_right_cancel_iff]

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/squares-of-one-pair`. In every group, if
`(ab)² = a²b²` for two particular elements, then `ab = ba` and `(ab)⁵ = a⁵b⁵`. The group need not be abelian:
in every group the equation holds for `a = b = e`, and the permutations of three points do not all commute. And
`a²` need not be the identity: in the integers under addition the equation holds for all `a` and `b`, but twice
`1` is not `0`. -/
theorem squares_of_one_pair :
    (∀ (G : Type*) [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2 →
      a * b = b * a ∧ (a * b) ^ 5 = a ^ 5 * b ^ 5) ∧
    (∀ (G : Type*) [Group G], ((1 : G) * 1) ^ 2 = 1 ^ 2 * 1 ^ 2) ∧
    (∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
    (∀ a b : Multiplicative ℤ, (a * b) ^ 2 = a ^ 2 * b ^ 2) ∧
    (ofAdd (1 : ℤ)) ^ 2 ≠ 1 := by
  refine ⟨fun G _ a b h => ?_, fun G _ => by simp, ⟨c[0, 1], c[1, 2], by decide⟩,
    fun a b => mul_pow a b 2, by decide⟩
  have hc : Commute a b := ((square_rule a b).1 h).symm
  exact ⟨hc, hc.mul_pow 5⟩

/-! ### Where does it break? -/

/-- The triples `(x, y, z)` of residues modulo `3`. -/
@[ext] structure Triple where
  /-- The first entry. -/
  x : ZMod 3
  /-- The second entry. -/
  y : ZMod 3
  /-- The third entry. -/
  z : ZMod 3
deriving DecidableEq, Fintype

namespace Triple

/-- `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + xy')`. -/
instance : Mul Triple := ⟨fun s t => ⟨s.x + t.x, s.y + t.y, s.z + t.z + s.x * t.y⟩⟩

/-- The neutral element is `(0, 0, 0)`. -/
instance : One Triple := ⟨⟨0, 0, 0⟩⟩

/-- The inverse of `(x, y, z)` is `(-x, -y, -z + xy)`. -/
instance : Inv Triple := ⟨fun s => ⟨-s.x, -s.y, -s.z + s.x * s.y⟩⟩

theorem mul_def (s t : Triple) : s * t = ⟨s.x + t.x, s.y + t.y, s.z + t.z + s.x * t.y⟩ := rfl

theorem one_def : (1 : Triple) = ⟨0, 0, 0⟩ := rfl

theorem inv_def (s : Triple) : s⁻¹ = ⟨-s.x, -s.y, -s.z + s.x * s.y⟩ := rfl

/-- The triples form a group. -/
instance : Group Triple :=
  Group.ofLeftAxioms
    (fun r s t => by simp only [mul_def, Triple.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun s => by simp [mul_def, one_def])
    (fun s => by simp only [mul_def, one_def, inv_def, Triple.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)

end Triple

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/cubes-and-a-wrong-step`. The first three lines
hold in every group in which `x³ = e` for every `x`. The fourth line does not follow, and the claim is false: in
the group of the triples every third power is `e`, and for `a = (1, 0, 0)` and `b = (0, 1, 0)` we have `abab =
bbaa`, but `ba` is not `ab`. -/
theorem cubes_and_a_wrong_step :
    (∀ (G : Type*) [Group G], (∀ x : G, x ^ 3 = 1) →
      (∀ x : G, x * x ^ 2 = 1 ∧ x⁻¹ = x ^ 2) ∧
      (∀ a b : G, (a * b) ^ 2 = (a * b)⁻¹ ∧ (a * b)⁻¹ = b⁻¹ * a⁻¹) ∧
      (∀ a b : G, b⁻¹ * a⁻¹ = b ^ 2 * a ^ 2 ∧ a * b * a * b = b * b * a * a)) ∧
    ((∀ t : Triple, t ^ 3 = 1) ∧
      ∀ a b : Triple, a = ⟨1, 0, 0⟩ → b = ⟨0, 1, 0⟩ → a * b * a * b = b * b * a * a ∧ b * a ≠ a * b) := by
  refine ⟨fun G _ h => ?_, by decide, ?_⟩
  · have h1 : ∀ x : G, x * x ^ 2 = 1 := fun x => by rw [← pow_succ', h]
    have h2 : ∀ x : G, x⁻¹ = x ^ 2 := fun x => inv_eq_of_mul_eq_one_right (h1 x)
    have h3 : ∀ a b : G, b⁻¹ * a⁻¹ = b ^ 2 * a ^ 2 := fun a b => by rw [h2, h2]
    refine ⟨fun x => ⟨h1 x, h2 x⟩, fun a b => ⟨(h2 _).symm, mul_inv_rev a b⟩, fun a b => ⟨h3 a b, ?_⟩⟩
    have := h3 a b
    rw [← mul_inv_rev, h2, sq, sq, sq] at this
    simpa only [mul_assoc] using this
  · rintro a b rfl rfl
    decide

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/third-entries`. The third entries are `2`, `0`,
`1` and `1`. The first part says that the product is the one of the question, and that `(0, 0, 0)` is neutral.
The inverse of `(1, 1, 0)` is `(2, 2, 1)`. -/
theorem third_entries :
    ((∀ x y z x' y' z' : ZMod 3,
        (⟨x, y, z⟩ * ⟨x', y', z'⟩ : Triple) = ⟨x + x', y + y', z + z' + x * y'⟩) ∧
      (1 : Triple) = ⟨0, 0, 0⟩) ∧
    ((⟨1, 2, 0⟩ * ⟨2, 1, 1⟩ : Triple).z.val = 2 ∧ (⟨1, 1, 1⟩ * ⟨1, 1, 1⟩ : Triple).z.val = 0 ∧
      (⟨1, 1, 0⟩⁻¹ : Triple).z.val = 1 ∧ (⟨2, 1, 0⟩ * ⟨1, 2, 0⟩ : Triple).z.val = 1) ∧
    ((⟨1, 1, 0⟩⁻¹ : Triple) = ⟨2, 2, 1⟩ ∧ (⟨1, 1, 0⟩ * ⟨2, 2, 1⟩ : Triple) = 1) :=
  ⟨⟨fun _ _ _ _ _ _ => rfl, rfl⟩, by decide, by decide⟩

/-! ### Which exponents are safe? -/

/-- The rule `(ab)^n = a^n b^n` holds for all `a` and `b` in `G`. -/
def PowerRule (G : Type*) [Group G] (n : ℤ) : Prop := ∀ a b : G, (a * b) ^ n = a ^ n * b ^ n

/-- The rule for `2` makes a group abelian. -/
theorem abelian_of_two {G : Type*} [Group G] (h : PowerRule G 2) (a b : G) : a * b = b * a :=
  ((square_rule a b).1 (by exact_mod_cast h a b)).symm

/-- The rule for `-1` makes a group abelian. -/
theorem abelian_of_neg_one {G : Type*} [Group G] (h : PowerRule G (-1)) (a b : G) : a * b = b * a := by
  have := h b⁻¹ a⁻¹
  simpa using this

/-- What holds in a group in which every fourth power is `e`. -/
theorem fourth_powers (G : Type*) [Group G] (h : ∀ x : G, x ^ 4 = 1) :
    (PowerRule G 4 ∧ PowerRule G 5 ∧ PowerRule G (-3)) ∧
    (∀ (q : ℤ) (a b : G), (a * b) ^ (4 * q) = 1 ∧ a ^ (4 * q) * b ^ (4 * q) = 1 ∧
      (a * b) ^ (4 * q + 1) = a * b ∧ a ^ (4 * q + 1) * b ^ (4 * q + 1) = a * b) ∧
    (∀ x : G, x ^ 7 = x ^ 8 * x⁻¹ ∧ x ^ 8 * x⁻¹ = x⁻¹) ∧
    (PowerRule G 2 → ∀ a b : G, a * b = b * a) ∧
    (PowerRule G 7 → ∀ a b : G, a * b = b * a) := by
  have h0 : ∀ (x : G) (q : ℤ), x ^ (4 * q) = 1 := fun x q => by
    rw [zpow_mul, show x ^ (4 : ℤ) = 1 by exact_mod_cast h x, one_zpow]
  have h1 : ∀ (x : G) (q : ℤ), x ^ (4 * q + 1) = x := fun x q => by rw [zpow_add_one, h0, one_mul]
  have h8 : ∀ x : G, x ^ 7 = x ^ 8 * x⁻¹ := fun x => by rw [pow_succ x 7, mul_inv_cancel_right]
  have h8' : ∀ x : G, x ^ 8 * x⁻¹ = x⁻¹ := fun x => by
    rw [show 8 = 4 * 2 from rfl, pow_mul, h, one_pow, one_mul]
  refine ⟨⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩, fun q a b => ?_, fun x => ⟨h8 x, h8' x⟩,
    abelian_of_two, fun r => abelian_of_neg_one fun a b => ?_⟩
  · rw [show (4 : ℤ) = 4 * 1 from rfl, h0, h0, h0, one_mul]
  · rw [show (5 : ℤ) = 4 * 1 + 1 from rfl, h1, h1, h1]
  · rw [show (-3 : ℤ) = 4 * (-1) + 1 from rfl, h1, h1, h1]
  · rw [h0, h0, h0, h1, h1, h1, one_mul]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · have h7 : ∀ x : G, x ^ (7 : ℤ) = x ^ (-1 : ℤ) := fun x => by
      rw [zpow_neg_one, ← h8' x, ← h8 x]
      exact_mod_cast rfl
    rw [← h7, ← h7, ← h7]
    exact r a b

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/all-orders-divide-four`. In every group in which
`x⁴ = e` for every `x`, the rule `(ab)^n = a^n b^n` holds for `n = 4`, `5` and `-3`. For `n = 4q` both sides are
`e`, and for `n = 4q + 1` both are `ab`. The rules for `2` and for `7` would make the group abelian, the second
because `x⁷ = x⁸x⁻¹ = x⁻¹`. In the group of the quaternions `±1, ±i, ±j, ±k` (here `m` is `-1`) every `x`
satisfies `x⁴ = e`, but it is not abelian, and the rules for `2` and `7` fail. -/
theorem all_orders_divide_four :
    (∀ (G : Type*) [Group G], (∀ x : G, x ^ 4 = 1) →
      (PowerRule G 4 ∧ PowerRule G 5 ∧ PowerRule G (-3)) ∧
      (∀ (q : ℤ) (a b : G), (a * b) ^ (4 * q) = 1 ∧ a ^ (4 * q) * b ^ (4 * q) = 1 ∧
        (a * b) ^ (4 * q + 1) = a * b ∧ a ^ (4 * q + 1) * b ^ (4 * q + 1) = a * b) ∧
      (∀ x : G, x ^ 7 = x ^ 8 * x⁻¹ ∧ x ^ 8 * x⁻¹ = x⁻¹) ∧
      (PowerRule G 2 → ∀ a b : G, a * b = b * a) ∧ (PowerRule G 7 → ∀ a b : G, a * b = b * a)) ∧
    (∀ (G : Type*) [Group G], PowerRule G (-1) → ∀ a b : G, a * b = b * a) ∧
    ((∃ m i j k : QuaternionGroup 2, m ≠ 1 ∧ m * m = 1 ∧ (∀ x, m * x = x * m) ∧
        i * i = m ∧ j * j = m ∧ k * k = m ∧ i * j = k ∧ j * i = m * k ∧
        (∀ x, x = 1 ∨ x = m ∨ x = i ∨ x = m * i ∨ x = j ∨ x = m * j ∨ x = k ∨ x = m * k)) ∧
      Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ x : QuaternionGroup 2, x ^ 4 = 1) ∧ (∃ a b : QuaternionGroup 2, a * b ≠ b * a) ∧
      ¬ PowerRule (QuaternionGroup 2) 2 ∧ ¬ PowerRule (QuaternionGroup 2) 7) := by
  have q4 : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
  have nc : ∃ a b : QuaternionGroup 2, a * b ≠ b * a := by decide
  obtain ⟨a, b, hab⟩ := nc
  refine ⟨fourth_powers, fun G _ => abelian_of_neg_one, ⟨.a 2, .a 1, .xa 0, .a 1 * .xa 0, by decide⟩, ?_, q4,
    ⟨a, b, hab⟩, fun r => hab (abelian_of_two r a b),
    fun r => hab ((fourth_powers _ q4).2.2.2.2 r a b)⟩
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

/-! ### From two powers to one -/

/-- It is certain that `a` commutes with `b^k` if it commutes with `b^m` and `b^n`, whatever the group (of the
universe `u`) and its elements `a` and `b` are. -/
def Certain.{u} (m n k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] (a b : G), Commute a (b ^ m) → Commute a (b ^ n) → Commute a (b ^ k)

/-- If `b` permutes `0, …, d - 1` in a circle and fixes `d`, and `a` exchanges `0` and `d`, then `b^d = e`, and
`a` does not commute with `b^k` for `1 ≤ k < d`. The points `1, …, d + 1` of the drill are `0, …, d`. -/
theorem circle_example (d : ℕ) (hd : 1 < d) :
    ∃ a b : Equiv.Perm (Fin (d + 1)), (∀ i : Fin (d + 1), (i : ℕ) < d → (b i : ℕ) = (i + 1) % d) ∧
      b (Fin.last d) = Fin.last d ∧ a 0 = Fin.last d ∧ a (Fin.last d) = 0 ∧ b ^ d = 1 ∧
      ∀ k, 1 ≤ k → k < d → ¬ Commute a (b ^ k) := by
  have hlt : ∀ i, i % d < d := fun i => Nat.mod_lt i (by omega)
  let f : Fin (d + 1) → Fin (d + 1) := fun i =>
    if (i : ℕ) < d then ⟨(i + 1) % d, by have := hlt (i + 1); omega⟩ else i
  have fv : ∀ i : Fin (d + 1), (i : ℕ) < d → (f i : ℕ) = (i + 1) % d := fun i hi => by simp [f, hi]
  have fl : f (Fin.last d) = Fin.last d := by simp [f]
  have it : ∀ (k : ℕ) (i : Fin (d + 1)), (i : ℕ) < d → ((f^[k]) i : ℕ) = (i + k) % d := by
    intro k i hi
    induction k with
    | zero => simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      rw [Function.iterate_succ_apply', fv _ (by rw [ih]; exact hlt _), ih, Nat.mod_add_mod, add_assoc]
  have itl : ∀ k : ℕ, (f^[k]) (Fin.last d) = Fin.last d := fun k => Function.iterate_fixed fl k
  have fd : ∀ i, (f^[d]) i = i := by
    intro i
    by_cases hi : (i : ℕ) < d
    · exact Fin.ext (by rw [it d i hi, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    · have : i = Fin.last d := Fin.ext (by have := i.2; simp; omega)
      rw [this, itl]
  have e1 : (d - 1).succ = d := by omega
  let b : Equiv.Perm (Fin (d + 1)) := ⟨f, f^[d - 1],
    fun i => (Function.iterate_succ_apply f (d - 1) i).symm.trans (by rw [e1, fd]),
    fun i => (Function.iterate_succ_apply' f (d - 1) i).symm.trans (by rw [e1, fd])⟩
  have bp : ∀ (k : ℕ) (i : Fin (d + 1)), (b ^ k) i = (f^[k]) i := fun k i => by
    rw [← Equiv.Perm.iterate_eq_pow]; rfl
  refine ⟨Equiv.swap 0 (Fin.last d), b, fv, fl, Equiv.swap_apply_left _ _, Equiv.swap_apply_right _ _,
    Equiv.ext fun i => by rw [bp, fd, Equiv.Perm.one_apply], fun k h1 hk hc => ?_⟩
  have e := Equiv.congr_fun hc.eq (Fin.last d)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, bp, itl, Equiv.swap_apply_right, bp] at e
  have e' := it k 0 (by simp; omega)
  rw [← e] at e'
  simp [Nat.mod_eq_of_lt hk] at e'
  omega

/-- For `m, n ≥ 1` it is certain that `a` commutes with `b^k` exactly when `gcd(m, n)` divides `k`. -/
theorem certain_iff.{u} (m n k : ℕ) (hm : 1 ≤ m) : Certain.{u} m n k ↔ m.gcd n ∣ k := by
  constructor
  · intro h
    by_contra hk
    have hpos : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
    have h1 : m.gcd n ≠ 1 := fun e => hk (e ▸ one_dvd k)
    obtain ⟨a, b, -, -, -, -, hb, hne⟩ := circle_example (m.gcd n) (by omega)
    have one : ∀ l, m.gcd n ∣ l → b ^ l = 1 := by
      rintro _ ⟨c, rfl⟩
      rw [pow_mul, hb, one_pow]
    have up : ∀ l, Commute a (b ^ l) → Commute (ULift.up.{u} a) (ULift.up.{u} b ^ l) :=
      fun l hl => congrArg ULift.up hl.eq
    have c := h (ULift.{u} (Equiv.Perm (Fin (m.gcd n + 1)))) ⟨a⟩ ⟨b⟩
      (up m (by rw [one m (Nat.gcd_dvd_left m n)]; exact Commute.one_right a))
      (up n (by rw [one n (Nat.gcd_dvd_right m n)]; exact Commute.one_right a))
    have c' : Commute a (b ^ k) := congrArg ULift.down c.eq
    refine hne (k % m.gcd n) ?_ (Nat.mod_lt _ hpos) ?_
    · exact Nat.pos_of_ne_zero fun e => hk (Nat.dvd_of_mod_eq_zero e)
    · rwa [← Nat.mod_add_div k (m.gcd n), pow_add, one _ ⟨_, rfl⟩, mul_one] at c'
  · rintro ⟨c, rfl⟩ G _ a b h1 h2
    rw [pow_mul]
    refine Commute.pow_right ?_ c
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact (h1.zpow_right _).mul_right (h2.zpow_right _)

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/least-power-that-commutes`. The least `k ≥ 1`
for which it is certain that `a` commutes with `b^k` is `1`, `2`, `4` and `3` in the four rows. For all `m, n ≥
1` the exponents for which it is certain are the multiples of `gcd(m, n)`, so the least one is `gcd(m, n)`. The
last part is the example of the explanation, with the points `0, …, d` in place of `1, …, d + 1`: `b` moves the
first `d` points in a circle, `a` exchanges the first and the last point, `b^d = e`, and `a` does not commute
with `b^k` for `1 ≤ k < d`. -/
theorem least_power_that_commutes.{u} :
    (IsLeast {k | 1 ≤ k ∧ Certain.{u} 3 5 k} 1 ∧ IsLeast {k | 1 ≤ k ∧ Certain.{u} 6 10 k} 2 ∧
      IsLeast {k | 1 ≤ k ∧ Certain.{u} 4 8 k} 4 ∧ IsLeast {k | 1 ≤ k ∧ Certain.{u} 9 6 k} 3) ∧
    (∀ m n k : ℕ, 1 ≤ m → (Certain.{u} m n k ↔ m.gcd n ∣ k)) ∧
    (∀ m n : ℕ, 1 ≤ m → IsLeast {k | 1 ≤ k ∧ Certain.{u} m n k} (m.gcd n)) ∧
    ((1 : ℤ) = 2 * 3 - 5 ∧ (2 : ℤ) = 2 * 6 - 10) ∧
    (∀ d : ℕ, 1 < d → ∃ a b : Equiv.Perm (Fin (d + 1)),
      (∀ i : Fin (d + 1), (i : ℕ) < d → (b i : ℕ) = (i + 1) % d) ∧
      b (Fin.last d) = Fin.last d ∧ a 0 = Fin.last d ∧ a (Fin.last d) = 0 ∧ b ^ d = 1 ∧
      ∀ k, 1 ≤ k → k < d → ¬ Commute a (b ^ k)) := by
  have g : ∀ m n : ℕ, 1 ≤ m → IsLeast {k | 1 ≤ k ∧ Certain.{u} m n k} (m.gcd n) := fun m n hm =>
    ⟨⟨Nat.gcd_pos_of_pos_left n hm, (certain_iff m n _ hm).2 dvd_rfl⟩,
      fun k hk => Nat.le_of_dvd hk.1 ((certain_iff m n k hm).1 hk.2)⟩
  exact ⟨⟨g 3 5 (by norm_num), g 6 10 (by norm_num), g 4 8 (by norm_num), g 9 6 (by norm_num)⟩,
    certain_iff, g, by norm_num, circle_example⟩

/-! ### Which sizes are possible? -/

/-- There is a finite group (of the universe `u`) with `n` elements in which `xx = e` for every `x`. -/
def Possible.{u} (n : ℕ) : Prop :=
  ∃ (G : Type u) (_ : Group G), Finite G ∧ (∀ x : G, x * x = 1) ∧ Nat.card G = n

/-- The sequences of `k` zeros and ones, added place by place modulo `2`. -/
abbrev Sequences (k : ℕ) := Multiplicative (Fin k → ZMod 2)

theorem sequences_square (k : ℕ) (x : Sequences k) : x * x = 1 := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  exact CharTwo.add_self_eq_zero (Multiplicative.toAdd x i)

theorem sequences_card (k : ℕ) : Nat.card (Sequences k) = 2 ^ k := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- If every square is `e`, a subgroup and one new element generate a subgroup that is twice as large. -/
theorem next_subgroup {G : Type*} [Group G] (h : ∀ x : G, x * x = 1) (H : Subgroup G) (a : G)
    (ha : a ∉ H) : Nat.card (H ⊔ Subgroup.zpowers a : Subgroup G) = 2 * Nat.card H := by
  have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h x)
  have comm : ∀ x y : G, x * y = y * x := fun x y => by
    rw [← inv (x * y), mul_inv_rev, inv, inv]
  have aa : ∀ x : G, a * (a * x) = x := fun x => by rw [← mul_assoc, h, one_mul]
  let K : Subgroup G :=
    { carrier := {x | x ∈ H ∨ a * x ∈ H}
      one_mem' := Or.inl H.one_mem
      inv_mem' := fun {x} hx => by rwa [inv x]
      mul_mem' := by
        rintro x y (hx | hx) (hy | hy)
        · exact Or.inl (H.mul_mem hx hy)
        · refine Or.inr ?_
          rw [← mul_assoc, comm a x, mul_assoc]
          exact H.mul_mem hx hy
        · refine Or.inr ?_
          rw [← mul_assoc]
          exact H.mul_mem hx hy
        · refine Or.inl ?_
          have := H.mul_mem hx hy
          rwa [comm a x, mul_assoc, aa] at this }
  have hHK : H ≤ K := fun x hx => Or.inl hx
  have haK : a ∈ K := Or.inr (by rw [h]; exact H.one_mem)
  have e : H ⊔ Subgroup.zpowers a = K := by
    refine le_antisymm (sup_le hHK (Subgroup.zpowers_le.2 haK)) ?_
    have ha' : a ∈ H ⊔ Subgroup.zpowers a :=
      (le_sup_right : _ ≤ H ⊔ Subgroup.zpowers a) (Subgroup.mem_zpowers a)
    rintro x (hx | hx)
    · exact (le_sup_left : H ≤ _) hx
    · rw [← aa x]
      exact Subgroup.mul_mem _ ha' ((le_sup_left : H ≤ _) hx)
  have i : (H.subgroupOf K).index = 2 := by
    rw [Subgroup.index_eq_two_iff]
    refine ⟨⟨a, haK⟩, fun x => ?_⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.coe_mul, comm]
    rcases x.2 with hx | hx
    · refine Or.inr ⟨hx, fun hn => ha ?_⟩
      simpa using H.mul_mem hn (H.inv_mem hx)
    · refine Or.inl ⟨hx, fun hn => ha ?_⟩
      simpa using H.mul_mem hx (H.inv_mem hn)
  rw [e, ← Subgroup.card_mul_index (H.subgroupOf K), i, mul_comm,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv]

/-- The possible numbers of elements are the powers of `2`. -/
theorem possible_iff.{u} (n : ℕ) : Possible.{u} n ↔ ∃ k, n = 2 ^ k := by
  constructor
  · rintro ⟨G, _, _, h, rfl⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact IsPGroup.iff_card.1 fun x => ⟨1, by rw [pow_one, sq, h]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨ULift.{u} (Sequences k), inferInstance, inferInstance,
      fun x => ULift.down_injective (sequences_square k x.down),
      by rw [Nat.card_congr Equiv.ulift, sequences_card]⟩

/-- Drill `dev.grp.foundations.exponent-two-abelian.which-rules/sizes-with-trivial-squares`. A finite group in
which `xx = e` for every `x` can have `1`, `8` or `16` elements, but not `6` or `12`. The possible numbers are
exactly the powers of `2`, and `2^k` is the number of the sequences of `k` zeros and ones, which form such a
group under addition modulo `2`. The last part answers the notes: in such a group a subgroup and one new element
generate a subgroup that is twice as large, so `8` comes after `4`, and `16` after `8`. -/
theorem sizes_with_trivial_squares.{u} :
    (Possible.{u} 1 ∧ ¬ Possible.{u} 6 ∧ Possible.{u} 8 ∧ ¬ Possible.{u} 12 ∧ Possible.{u} 16) ∧
    (∀ n : ℕ, Possible.{u} n ↔ ∃ k, n = 2 ^ k) ∧
    (∀ k : ℕ, (∀ x : Sequences k, x * x = 1) ∧ Nat.card (Sequences k) = 2 ^ k) ∧
    (3 ∣ 6 ∧ 3 ∣ 12 ∧ ∀ k : ℕ, ¬ 3 ∣ 2 ^ k) ∧
    (∀ (G : Type u) [Group G], (∀ x : G, x * x = 1) → ∀ (H : Subgroup G) (a : G), a ∉ H →
      Nat.card (H ⊔ Subgroup.zpowers a : Subgroup G) = 2 * Nat.card H) := by
  have three : ∀ k : ℕ, ¬ 3 ∣ 2 ^ k := fun k h =>
    absurd (Nat.prime_three.dvd_of_dvd_pow h) (by norm_num)
  have no : ∀ n, 3 ∣ n → ¬ Possible.{u} n := fun n hn h => by
    obtain ⟨k, rfl⟩ := (possible_iff n).1 h
    exact three k hn
  exact ⟨⟨(possible_iff 1).2 ⟨0, rfl⟩, no 6 (by norm_num), (possible_iff 8).2 ⟨3, rfl⟩,
    no 12 (by norm_num), (possible_iff 16).2 ⟨4, rfl⟩⟩, possible_iff,
    fun k => ⟨sequences_square k, sequences_card k⟩, ⟨by norm_num, by norm_num, three⟩,
    fun _ _ h H a ha => next_subgroup h H a ha⟩

/-! ### Which exponents make a group abelian -/

/-- The triples `(x, y, z)` of residues modulo `n`. -/
@[ext] structure TripleMod (n : ℕ) where
  /-- The first entry. -/
  x : ZMod n
  /-- The second entry. -/
  y : ZMod n
  /-- The third entry. -/
  z : ZMod n

namespace TripleMod

variable {n : ℕ}

/-- `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + xy')`. -/
instance : Mul (TripleMod n) := ⟨fun s t => ⟨s.x + t.x, s.y + t.y, s.z + t.z + s.x * t.y⟩⟩

/-- The neutral element is `(0, 0, 0)`. -/
instance : One (TripleMod n) := ⟨⟨0, 0, 0⟩⟩

/-- The inverse of `(x, y, z)` is `(-x, -y, -z + xy)`. -/
instance : Inv (TripleMod n) := ⟨fun s => ⟨-s.x, -s.y, -s.z + s.x * s.y⟩⟩

theorem mul_def (s t : TripleMod n) : s * t = ⟨s.x + t.x, s.y + t.y, s.z + t.z + s.x * t.y⟩ := rfl

theorem one_def : (1 : TripleMod n) = ⟨0, 0, 0⟩ := rfl

theorem inv_def (s : TripleMod n) : s⁻¹ = ⟨-s.x, -s.y, -s.z + s.x * s.y⟩ := rfl

/-- The triples form a group. -/
instance : Group (TripleMod n) :=
  Group.ofLeftAxioms
    (fun r s t => by simp only [mul_def, TripleMod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)
    (fun s => by simp [mul_def, one_def])
    (fun s => by simp only [mul_def, one_def, inv_def, TripleMod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring)

/-- The `k`-th power of `(x, y, z)` is `(kx, ky, kz + (0 + 1 + ⋯ + (k - 1))xy)`. -/
theorem pow_def (t : TripleMod n) (k : ℕ) :
    t ^ k = ⟨k * t.x, k * t.y, k * t.z + (∑ i ∈ Finset.range k, (i : ZMod n)) * (t.x * t.y)⟩ := by
  induction k with
  | zero => simp [one_def]
  | succ k ih =>
    rw [pow_succ, ih, mul_def, Finset.sum_range_succ, TripleMod.mk.injEq]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- If `n` is odd, every `n`-th power is the neutral element. -/
theorem pow_eq_one (hn : Odd n) (t : TripleMod n) : t ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have h : (∑ i ∈ Finset.range (2 * m + 1), (i : ZMod (2 * m + 1))) = 0 := by
    rw [← Nat.cast_sum, Finset.sum_range_id, show (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m by
      rw [Nat.add_sub_cancel, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)],
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [pow_def, h, ZMod.natCast_self, one_def]
  simp

/-- For `n > 1` two of the triples do not commute. -/
theorem not_comm (hn : 1 < n) : ∃ a b : TripleMod n, a * b ≠ b * a := by
  have : Fact (1 < n) := ⟨hn⟩
  exact ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, by simp [mul_def]⟩

end TripleMod

/-- Said on the page: the rule `(ab)ⁿ = aⁿbⁿ` for all `a` and `b` forces a group to be abelian exactly for `n = 2`
and `n = -1`. For every other integer `n` some group of triples modulo an odd number obeys the rule and is not
abelian. -/
theorem only_two_and_minus_one (n : ℤ) :
    (∀ (G : Type) [Group G], PowerRule G n → ∀ a b : G, a * b = b * a) ↔ n = 2 ∨ n = -1 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    -- one of `n` and `n - 1` is odd
    have key : ∃ q : ℕ, Odd q ∧ 1 < q ∧ ((q : ℤ) ∣ n ∨ (q : ℤ) ∣ n - 1) := by
      by_cases h0 : n = 0
      · exact ⟨3, by decide, by norm_num, Or.inl (h0 ▸ dvd_zero _)⟩
      by_cases h1 : n = 1
      · exact ⟨3, by decide, by norm_num, Or.inr (by rw [h1]; norm_num)⟩
      rcases Int.even_or_odd n with he | ho
      · exact ⟨(n - 1).natAbs, Int.natAbs_odd.2 (he.sub_odd odd_one), by omega,
          Or.inr (Int.natAbs_dvd.2 dvd_rfl)⟩
      · exact ⟨n.natAbs, Int.natAbs_odd.2 ho, by omega, Or.inl (Int.natAbs_dvd.2 dvd_rfl)⟩
    obtain ⟨q, hq, h1, hd⟩ := key
    obtain ⟨a, b, hab⟩ := TripleMod.not_comm h1
    refine hab (h (TripleMod q) ?_ a b)
    have e : ∀ m : ℤ, (q : ℤ) ∣ m → ∀ x : TripleMod q, x ^ m = 1 := by
      rintro _ ⟨c, rfl⟩ x
      rw [zpow_mul, zpow_natCast, TripleMod.pow_eq_one hq, one_zpow]
    intro x y
    rcases hd with hd | hd
    · rw [e n hd, e n hd, e n hd, one_mul]
    · have s : ∀ z : TripleMod q, z ^ n = z := fun z => by
        rw [show n = (n - 1) + 1 by ring, zpow_add, e _ hd, one_mul, zpow_one]
      rw [s, s, s]
  · rintro (rfl | rfl) G _ h
    · exact abelian_of_two h
    · exact abelian_of_neg_one h

end Arche.Drills.Items.WhichRules
