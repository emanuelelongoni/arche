import Arche.Lessons.Next.N6Middle.AdditionForced
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
The integers with their multiplication and two different additions, and the same in the words of
categories: one composition of arrows, two structures of a category with additive morphisms.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Middle.TwoAdditions

open CategoryTheory AdditionForced

/-- `φ` exchanges the primes 2 and 3 in every factorisation: the two displayed conditions. -/
structure Exchanges (φ : ℤ → ℤ) : Prop where
  zero : φ 0 = 0
  pos : ∀ (a b : ℕ) (k : ℤ), 1 ≤ k → ¬ 2 ∣ k → ¬ 3 ∣ k → φ (2 ^ a * 3 ^ b * k) = 3 ^ a * 2 ^ b * k
  neg : ∀ (a b : ℕ) (k : ℤ), 1 ≤ k → ¬ 2 ∣ k → ¬ 3 ∣ k →
    φ (-(2 ^ a * 3 ^ b * k)) = -(3 ^ a * 2 ^ b * k)

/-- The second addition `m ⊞ n = φ(φ(m) + φ(n))`. -/
def box (φ : ℤ → ℤ) (m n : ℤ) : ℤ := φ (φ m + φ n)

/-! ### The map exists and is determined -/

theorem two_prime : Prime (2 : ℤ) := Int.prime_two
theorem three_prime : Prime (3 : ℤ) := Int.prime_three

/-- For coprime primes, the exponent of `p` in `p ^ a * q ^ b * k` is `a`. -/
theorem exponent {p q : ℤ} (hp : Prime p) (hq : ¬ p ∣ q) (a b : ℕ) {k : ℤ} (hk : ¬ p ∣ k) :
    multiplicity p (p ^ a * q ^ b * k) = a := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · exact ⟨q ^ b * k, by ring⟩
  · rintro ⟨c, hc⟩
    have h : q ^ b * k = p * c :=
      mul_left_cancel₀ (pow_ne_zero a hp.ne_zero) (by rw [← mul_assoc, hc]; ring)
    rcases hp.dvd_or_dvd ⟨c, h⟩ with h | h
    · exact hq (hp.dvd_of_dvd_pow h)
    · exact hk h

/-- Every integer except 0 is `2 ^ a * 3 ^ b * k` with `k` divisible neither by 2 nor by 3. -/
theorem factor {m : ℤ} (hm : m ≠ 0) :
    ∃ (a b : ℕ) (k : ℤ), ¬ 2 ∣ k ∧ ¬ 3 ∣ k ∧ m = 2 ^ a * 3 ^ b * k := by
  obtain ⟨n, hmn, h2⟩ :=
    (Int.finiteMultiplicity_iff.2 ⟨by decide, hm⟩ : FiniteMultiplicity 2 m).exists_eq_pow_mul_and_not_dvd
  have hn : n ≠ 0 := by rintro rfl; simp at h2
  obtain ⟨k, hk, h3⟩ :=
    (Int.finiteMultiplicity_iff.2 ⟨by decide, hn⟩ : FiniteMultiplicity 3 n).exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity 2 m, multiplicity 3 n, k, fun h => h2 ?_, h3, ?_⟩
  · rw [hk]; exact h.mul_left _
  · rw [mul_assoc, ← hk]; exact hmn

/-- A formula for the map. -/
noncomputable def swap (m : ℤ) : ℤ :=
  3 ^ multiplicity 2 m * 2 ^ multiplicity 3 m * (m / (2 ^ multiplicity 2 m * 3 ^ multiplicity 3 m))

theorem swap_eq (a b : ℕ) {k : ℤ} (h2 : ¬ 2 ∣ k) (h3 : ¬ 3 ∣ k) :
    swap (2 ^ a * 3 ^ b * k) = 3 ^ a * 2 ^ b * k := by
  have e2 := exponent two_prime (q := 3) (by decide) a b h2
  have e3 := exponent three_prime (q := 2) (by decide) b a h3
  rw [mul_comm ((3 : ℤ) ^ b)] at e3
  rw [swap, e2, e3, Int.mul_ediv_cancel_left _ (by positivity)]

theorem swap_exchanges : Exchanges swap where
  zero := by simp [swap]
  pos a b k _ h2 h3 := swap_eq a b h2 h3
  neg a b k _ h2 h3 := by
    have := swap_eq a b (k := -k) (by rwa [dvd_neg]) (by rwa [dvd_neg])
    simpa only [mul_neg] using this

section

variable {φ : ℤ → ℤ} (h : Exchanges φ)
include h

/-- The two signs together. -/
theorem formula (a b : ℕ) {k : ℤ} (h2 : ¬ 2 ∣ k) (h3 : ¬ 3 ∣ k) :
    φ (2 ^ a * 3 ^ b * k) = 3 ^ a * 2 ^ b * k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have := h.neg a b (-k) (by omega) (by rwa [dvd_neg]) (by rwa [dvd_neg])
    simpa only [mul_neg, neg_neg] using this
  · simp at h2
  · exact h.pos a b k hk h2 h3

theorem unique : φ = swap := by
  funext m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [h.zero, swap_exchanges.zero]
  · obtain ⟨a, b, k, h2, h3, rfl⟩ := factor hm
    rw [formula h a b h2 h3, swap_eq a b h2 h3]

/-! ### The map respects products and is its own inverse -/

theorem map_mul (m n : ℤ) : φ (m * n) = φ m * φ n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, h.zero, zero_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [mul_zero, h.zero, mul_zero]
  obtain ⟨a, b, k, h2, h3, rfl⟩ := factor hm
  obtain ⟨a', b', k', h2', h3', rfl⟩ := factor hn
  have e : (2 ^ a * 3 ^ b * k * (2 ^ a' * 3 ^ b' * k') : ℤ)
      = 2 ^ (a + a') * 3 ^ (b + b') * (k * k') := by ring
  rw [e, formula h a b h2 h3, formula h a' b' h2' h3',
    formula h _ _ (fun d => (two_prime.dvd_or_dvd d).elim h2 h2')
      (fun d => (three_prime.dvd_or_dvd d).elim h3 h3')]
  ring

theorem involutive : Function.Involutive φ := by
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · rw [h.zero, h.zero]
  · obtain ⟨a, b, k, h2, h3, rfl⟩ := factor hm
    rw [formula h a b h2 h3, mul_comm ((3 : ℤ) ^ a), formula h b a h2 h3]
    ring

/-! ### The second addition -/

/-- `φ` carries `⊞` to the usual addition. -/
theorem carries (m n : ℤ) : φ (box φ m n) = φ m + φ n := involutive h _

/-- The integers as an abelian group under `⊞`, carried over from the usual one by `φ`. -/
theorem group : ∃ G : AddCommGroup ℤ, ∀ m n, G.add m n = box φ m n :=
  ⟨(involutive h).toPerm.addCommGroup, fun _ _ => rfl⟩

theorem mul_box (k m n : ℤ) :
    k * box φ m n = φ (φ k * φ m + φ k * φ n) ∧ k * box φ m n = box φ (k * m) (k * n) := by
  have e : k * box φ m n = φ (φ k * φ m + φ k * φ n) := by
    rw [← mul_add, map_mul h, involutive h k, box]
  exact ⟨e, by rw [e, box, map_mul h, map_mul h]⟩

theorem one_box_one : box φ 1 1 = 3 := by
  have h1 : φ 1 = 1 := by simpa using h.pos 0 0 1 le_rfl (by decide) (by decide)
  have h2 : φ 2 = 3 := by simpa using h.pos 1 0 1 le_rfl (by decide) (by decide)
  rw [box, h1, one_add_one_eq_two, h2]

end

/-! ### In the words of categories -/

/-- The integer `m` as an arrow of the category with one object. -/
def arrow (m : ℤ) : SingleObj.star ℤ ⟶ SingleObj.star ℤ := m

/-- An abelian group structure on the integers over which multiplication distributes makes the
category with one object and the integers as arrows a category with additive morphisms. -/
theorem preadditive (G : AddCommGroup ℤ) (hG : ∀ k m n : ℤ, k * G.add m n = G.add (k * m) (k * n)) :
    ∃ P : Preadditive (SingleObj ℤ), ∀ m n, sumIn P (arrow m) (arrow n) = arrow (G.add m n) :=
  ⟨{ homGroup := fun _ _ => G
     add_comp := fun _ _ _ f f' g => hG g f f'
     comp_add := fun _ _ _ f g g' => by
       have right (k m n : ℤ) : G.add m n * k = G.add (m * k) (n * k) := by
         rw [mul_comm, hG, mul_comm k, mul_comm k]
       exact right f g g' }, fun _ _ => rfl⟩

/-- `cat.middle.eg-two-additions`. Exactly one map exchanges the primes 2 and 3. It respects products
and is its own inverse. The integers form an abelian group under `⊞`, `φ` carries `⊞` to `+`,
multiplication distributes over `⊞`, and `1 ⊞ 1 = 3`. On the category with one object whose arrows are
the integers, composed by multiplication, both `+` and `⊞` are the sum of a structure of a category
with additive morphisms, and these two structures differ. -/
theorem twoAdditions :
    (∃! φ, Exchanges φ) ∧ ∀ φ, Exchanges φ →
      (∀ m n, φ (m * n) = φ m * φ n) ∧ (∀ m, φ (φ m) = m) ∧
      (∀ m n, φ (box φ m n) = φ m + φ n) ∧
      (∃ G : AddCommGroup ℤ, ∀ m n, G.add m n = box φ m n) ∧
      (∀ k m n, k * box φ m n = φ (φ k * φ m + φ k * φ n) ∧
        k * box φ m n = box φ (k * m) (k * n)) ∧
      box φ 1 1 = 3 ∧
      (Function.Bijective arrow ∧ ∀ m n, arrow n ≫ arrow m = arrow (m * n)) ∧
      ∃ P Q : Preadditive (SingleObj ℤ),
        (∀ m n, sumIn P (arrow m) (arrow n) = arrow (m + n)) ∧
        (∀ m n, sumIn Q (arrow m) (arrow n) = arrow (box φ m n)) ∧
        P ≠ Q := by
  refine ⟨⟨swap, swap_exchanges, fun φ h => unique h⟩, fun φ h => ?_⟩
  obtain ⟨G, hG⟩ := group h
  obtain ⟨P, hP⟩ := preadditive Int.instAddCommGroup mul_add
  obtain ⟨Q, hQ⟩ := preadditive G (fun k m n => by rw [hG, hG, (mul_box h k m n).2])
  refine ⟨map_mul h, involutive h, carries h, ⟨G, hG⟩, mul_box h, one_box_one h,
    ⟨Function.bijective_id, fun _ _ => rfl⟩, P, Q, hP,
    fun m n => (hQ m n).trans (congrArg arrow (hG m n)), ?_⟩
  rintro rfl
  have : (1 + 1 : ℤ) = 3 := (hP 1 1).symm.trans ((hQ 1 1).trans ((hG 1 1).trans (one_box_one h)))
  omega

end Arche.Lessons.Next.N6Middle.TwoAdditions
