import Mathlib.Algebra.Quaternion
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Quaternions with coefficients modulo a prime. A sum of four squares vanishes there, so some
nonzero element has no inverse. -/

namespace Arche.Lessons.Next.N3Finite.NoFiniteQuaternions
open Quaternion

section Ring
variable {R : Type*} [CommRing R]

/-- The rules `i² = j² = k² = -1` and `ij = k = -ji`. -/
lemma rules : ((⟨0, 1, 0, 0⟩ : ℍ[R]) ^ 2 = -1 ∧ (⟨0, 0, 1, 0⟩ : ℍ[R]) ^ 2 = -1 ∧
    (⟨0, 0, 0, 1⟩ : ℍ[R]) ^ 2 = -1) ∧
    (⟨0, 1, 0, 0⟩ : ℍ[R]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ ∧
    (⟨0, 0, 0, 1⟩ : ℍ[R]) = -((⟨0, 0, 1, 0⟩ : ℍ[R]) * ⟨0, 1, 0, 0⟩) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> ext <;> simp [pow_two]

/-- `α ᾱ = x² + y² + z² + w²`. -/
lemma norm (x y z w : R) : (⟨x, y, z, w⟩ : ℍ[R]) * ⟨x, -y, -z, -w⟩ =
    ((x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 : R) : ℍ[R]) := by
  generalize hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = s
  ext <;> simp
  · linear_combination hs
  all_goals ring

lemma norm' (x y z w : R) : (⟨x, -y, -z, -w⟩ : ℍ[R]) * ⟨x, y, z, w⟩ =
    ((x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 : R) : ℍ[R]) := by
  generalize hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = s
  ext <;> simp
  · linear_combination hs
  all_goals ring

/-- If `α ᾱ = 0` and `ᾱ ≠ 0`, no `β` has `βα = 1`. -/
lemma no_inverse {a b : ℍ[R]} (h : a * b = 0) (hb : b ≠ 0) : ¬ ∃ c, c * a = 1 := by
  rintro ⟨c, hc⟩
  apply hb
  rw [← one_mul b, ← hc, mul_assoc, h, mul_zero]

end Ring

/-- If `α ᾱ` is not `0`, then `α` has an inverse. -/
lemma inverse {F : Type*} [Field F] (x y z w : F) (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≠ 0) :
    ∃ c : ℍ[F], (⟨x, y, z, w⟩ : ℍ[F]) * c = 1 ∧ c * (⟨x, y, z, w⟩ : ℍ[F]) = 1 := by
  set s := x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 with hs
  refine ⟨s⁻¹ • ⟨x, -y, -z, -w⟩, ?_, ?_⟩
  · rw [mul_smul_comm, norm, ← hs, Quaternion.smul_coe, inv_mul_cancel₀ h, Quaternion.coe_one]
  · rw [smul_mul_assoc, norm', ← hs, Quaternion.smul_coe, inv_mul_cancel₀ h, Quaternion.coe_one]

section Odd
variable {p : ℕ} [Fact p.Prime]

/-- There are `(p+1)/2` squares: `y` and `-y` have the same square and no other element has it. -/
lemma squares (hp : p ≠ 2) :
    2 * (Finset.univ.image fun y : ZMod p => y ^ 2).card = p + 1 := by
  classical
  let S := Finset.univ.image fun y : ZMod p => y ^ 2
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  have zero : (0 : ZMod p) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have fibre (s : ZMod p) (hs : s ∈ S.erase 0) :
      (Finset.univ.filter fun y : ZMod p => y ^ 2 = s).card = 2 := by
    obtain ⟨s0, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hs
    have y0 : y ≠ 0 := fun h => s0 (by simp [h])
    have : (Finset.univ.filter fun x : ZMod p => x ^ 2 = y ^ 2) = {y, -y} := by
      ext x; simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [this, Finset.card_pair]
    intro h
    have : 2 * y = 0 := by linear_combination h
    exact (mul_ne_zero two y0) this
  have fibre0 : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0).card = 1 := by
    have : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by ext x; simp
    rw [this, Finset.card_singleton]
  have count := Finset.card_eq_sum_card_image (fun y : ZMod p => y ^ 2) Finset.univ
  rw [Finset.card_univ, ZMod.card, ← Finset.add_sum_erase _ _ zero, fibre0,
    Finset.sum_congr rfl fibre, Finset.sum_const, Finset.card_erase_of_mem zero, smul_eq_mul]
    at count
  have pos : 0 < S.card := Finset.card_pos.mpr ⟨0, zero⟩
  change 2 * S.card = p + 1
  change p = 1 + (S.card - 1) * 2 at count
  omega

/-- The numbers `-1 - z²` take as many values. -/
lemma shifted (hp : p ≠ 2) :
    2 * (Finset.univ.image fun z : ZMod p => -1 - z ^ 2).card = p + 1 := by
  classical
  have : (Finset.univ.image fun z : ZMod p => -1 - z ^ 2) =
      (Finset.univ.image fun y : ZMod p => y ^ 2).image fun s => -1 - s := by
    rw [Finset.image_image]; rfl
  rw [this, Finset.card_image_of_injective _ sub_right_injective, squares hp]

/-- Together this is more than `p`, so some value occurs twice. -/
lemma meet (hp : p ≠ 2) : ∃ y z : ZMod p, y ^ 2 = -1 - z ^ 2 := by
  classical
  by_contra none
  push Not at none
  have disj : Disjoint (Finset.univ.image fun y : ZMod p => y ^ 2)
      (Finset.univ.image fun z : ZMod p => -1 - z ^ 2) := by
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨z, -, e⟩ := Finset.mem_image.mp hs'
    exact none y z e.symm
  have le := Finset.card_le_univ ((Finset.univ.image fun y : ZMod p => y ^ 2) ∪
      (Finset.univ.image fun z : ZMod p => -1 - z ^ 2))
  rw [Finset.card_union_of_disjoint disj, ZMod.card] at le
  have h1 := squares hp
  have h2 := shifted hp
  omega

end Odd

lemma one_ne {F : Type*} [Field F] (y z w : F) : (⟨1, y, z, w⟩ : ℍ[F]) ≠ 0 := fun h =>
  one_ne_zero (congrArg QuaternionAlgebra.re h)

/-- fld.power.eg-no-finite-quaternions: the quaternions with coefficients in the field with `p`
elements. (1) There are `p⁴` of them, with the usual rules, and `α ᾱ = x² + y² + z² + w²`; if this
is not `0`, then `α` has an inverse. (2) Modulo `3` it vanishes for `1 + i + j`, and modulo `7` for
`1 + 2i + 3j`. (3) For odd `p` there are `(p+1)/2` squares and as many values `-1 - z²`, so
`y² = -1 - z²` has a solution; for every solution `α = 1 + yi + zj` is not `0`, `α ᾱ = 0`, and no
`β` has `βα = 1`. (4) Modulo `2` the ring commutes, and `(1 + i)² = 0`, so `1 + i` has no inverse.
(5) So for every prime some nonzero element has no inverse. -/
theorem no_finite_quaternions :
    (∀ (p : ℕ) [Fact p.Prime], Nat.card ℍ[ZMod p] = p ^ 4 ∧
      (((⟨0, 1, 0, 0⟩ : ℍ[ZMod p]) ^ 2 = -1 ∧ (⟨0, 0, 1, 0⟩ : ℍ[ZMod p]) ^ 2 = -1 ∧
        (⟨0, 0, 0, 1⟩ : ℍ[ZMod p]) ^ 2 = -1) ∧
        (⟨0, 1, 0, 0⟩ : ℍ[ZMod p]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ ∧
        (⟨0, 0, 0, 1⟩ : ℍ[ZMod p]) = -((⟨0, 0, 1, 0⟩ : ℍ[ZMod p]) * ⟨0, 1, 0, 0⟩)) ∧
      ∀ x y z w : ZMod p,
        (⟨x, y, z, w⟩ : ℍ[ZMod p]) * ⟨x, -y, -z, -w⟩ =
          ((x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 : ZMod p) : ℍ[ZMod p]) ∧
        (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ≠ 0 →
          ∃ c : ℍ[ZMod p], (⟨x, y, z, w⟩ : ℍ[ZMod p]) * c = 1 ∧ c * ⟨x, y, z, w⟩ = 1)) ∧
    ((⟨1, 1, 1, 0⟩ : ℍ[ZMod 3]) * ⟨1, -1, -1, 0⟩ = 0 ∧
      (⟨1, 2, 3, 0⟩ : ℍ[ZMod 7]) * ⟨1, -2, -3, 0⟩ = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      2 * (Finset.univ.image fun y : ZMod p => y ^ 2).card = p + 1 ∧
      2 * (Finset.univ.image fun z : ZMod p => -1 - z ^ 2).card = p + 1 ∧
      (∃ y z : ZMod p, y ^ 2 = -1 - z ^ 2) ∧
      ∀ y z : ZMod p, y ^ 2 = -1 - z ^ 2 → (⟨1, y, z, 0⟩ : ℍ[ZMod p]) ≠ 0 ∧
        (⟨1, y, z, 0⟩ : ℍ[ZMod p]) * ⟨1, -y, -z, 0⟩ = 0 ∧
        ¬ ∃ b : ℍ[ZMod p], b * ⟨1, y, z, 0⟩ = 1) ∧
    ((∀ a b : ℍ[ZMod 2], a * b = b * a) ∧ (⟨1, 1, 0, 0⟩ : ℍ[ZMod 2]) ^ 2 = 0 ∧
      ¬ ∃ b : ℍ[ZMod 2], b * ⟨1, 1, 0, 0⟩ = 1) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ a : ℍ[ZMod p], a ≠ 0 ∧ ¬ ∃ b, b * a = 1 := by
  have odd (p : ℕ) [Fact p.Prime] (y z : ZMod p) (h : y ^ 2 = -1 - z ^ 2) :
      (⟨1, y, z, 0⟩ : ℍ[ZMod p]) ≠ 0 ∧ (⟨1, y, z, 0⟩ : ℍ[ZMod p]) * ⟨1, -y, -z, 0⟩ = 0 ∧
        ¬ ∃ b : ℍ[ZMod p], b * ⟨1, y, z, 0⟩ = 1 := by
    have zero : (⟨1, y, z, 0⟩ : ℍ[ZMod p]) * ⟨1, -y, -z, 0⟩ = 0 := by
      have := norm 1 y z (0 : ZMod p)
      rw [neg_zero] at this
      rw [this, show (1 : ZMod p) ^ 2 + y ^ 2 + z ^ 2 + 0 ^ 2 = 0 by linear_combination h,
        Quaternion.coe_zero]
    exact ⟨one_ne _ _ _, zero, no_inverse zero (one_ne _ _ _)⟩
  have two : (⟨1, 1, 0, 0⟩ : ℍ[ZMod 2]) ^ 2 = 0 := by
    ext <;> simp [pow_two] <;> decide
  have two' := no_inverse (a := (⟨1, 1, 0, 0⟩ : ℍ[ZMod 2])) (by rw [← pow_two, two]) (one_ne _ _ _)
  refine ⟨fun p _ => ⟨?_, rules, fun x y z w => ⟨norm x y z w, inverse x y z w⟩⟩, ⟨?_, ?_⟩,
    fun p _ hp => ⟨squares hp, shifted hp, meet hp, odd p⟩, ⟨fun a b => ?_, two, two'⟩,
    fun p _ => ?_⟩
  · rw [Nat.card_congr (Quaternion.equivTuple (ZMod p)), Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  · exact (odd 3 1 1 (by decide)).2.1
  · have h : (2 : ZMod 7) ^ 2 = -1 - 3 ^ 2 := by decide
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    exact (odd 7 2 3 h).2.1
  · -- `-1 = 1`, so the signs in the rules of multiplication do not matter
    have neg (t : ZMod 2) : -t = t := by revert t; decide
    ext <;> simp [sub_eq_add_neg, neg] <;> ring
  · by_cases hp : p = 2
    · subst hp; exact ⟨_, one_ne _ _ _, two'⟩
    · obtain ⟨y, z, h⟩ := meet hp
      exact ⟨_, (odd p y z h).1, (odd p y z h).2.2⟩

end Arche.Lessons.Next.N3Finite.NoFiniteQuaternions
