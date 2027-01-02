import Arche.Lessons.QuadraticIdeals.Five
import Arche.Lessons.Next.N1Gaussian.Shared

/-!
# When a square plus `d` is a cube

The ring `ℤ[√-d]` is `R 0 d`: pairs `u + v√-d` of integers.
-/

namespace Arche.Lessons.Next.N5Equations.MordellFamily

open QuadraticAlgebra Arche.Lessons.Next.N1Gaussian.Shared
open scoped nonZeroDivisors

/-- The ring `ℤ[√-d]`. -/
abbrev S (d : ℤ) : Type := R 0 d

/-- The element `√-d`. -/
abbrev s (d : ℤ) : S d := theta 0 d

/-- The numbers `d` of the theorem: positive, without a square divisor, and `1` or `2` modulo `4`. -/
def Admissible (d : ℤ) : Prop := 1 ≤ d ∧ Squarefree d ∧ (d % 4 = 1 ∨ d % 4 = 2)

/-- Every nonzero ideal whose third power is principal is itself principal. -/
def CubeCondition (d : ℤ) : Prop :=
  ∀ I : Ideal (S d), I ≠ ⊥ → (I ^ 3).IsPrincipal → I.IsPrincipal

variable {d : ℤ}

theorem s_sq (d : ℤ) : s d ^ 2 = -(d : S d) := by
  ext <;> simp [sq]

theorem disc (hd : 1 ≤ d) : (0 : ℤ) ^ 2 < 4 * d := by omega

/-- The ring is the ring of integers of its field, and its ideals have unique factorisation. -/
theorem dedekind (hd : Admissible d) : IsDedekindDomain (S d) := by
  have := isDomain (disc hd.1)
  have : IsIntegrallyClosed (S d) := by
    refine Int.isIntegrallyClosed_iff.mpr ?_
    rw [show discr (-d) 0 = 4 * -d by simp [discr], Int.isFundamentalDiscr_four_mul]
    have := hd.2.2
    exact ⟨fun x hx => hd.2.1 x ((dvd_neg).1 hx), by omega⟩
  have : Ring.DimensionLEOne (S d) := Ring.DimensionLEOne.of_isIntegral ℤ _
  have : IsNoetherianRing (S d) := IsNoetherianRing.of_finite ℤ _
  exact {}

/-! ## Step 1 -/

theorem odd {x y : ℤ} (h4 : d % 4 = 1 ∨ d % 4 = 2) (h : y ^ 2 + d = x ^ 3) : ¬ 2 ∣ x := by
  rintro ⟨a, rfl⟩
  rw [show (2 * a) ^ 3 = 4 * (2 * a ^ 3) by ring] at h
  rcases Int.even_or_odd' y with ⟨k, rfl | rfl⟩
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring] at h
    omega
  · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring] at h
    omega

/-! ## Step 2 -/

theorem factors {x y : ℤ} (h : y ^ 2 + d = x ^ 3) :
    ((y : S d) + s d) * (y - s d) = (x : S d) ^ 3 := by
  have t : (y : S d) ^ 2 + d = (x : S d) ^ 3 := by exact_mod_cast h
  linear_combination t - s_sq d

theorem no_common_prime (hd : Admissible d) {x y : ℤ} (h : y ^ 2 + d = x ^ 3)
    (P : Ideal (S d)) (hP : P.IsPrime) (h1 : (y : S d) + s d ∈ P) (h2 : (y : S d) - s d ∈ P) :
    False := by
  have mx : (x : S d) ∈ P := hP.mem_of_pow_mem 3 (by rw [← factors h]; exact P.mul_mem_right _ h1)
  have m2 : (2 : S d) * s d ∈ P := by convert P.sub_mem h1 h2 using 1; ring
  have two : (2 : S d) ∉ P := by
    intro m
    obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by have := odd hd.2.2 h; omega⟩
    refine hP.ne_top ((Ideal.eq_top_iff_one P).2 ?_)
    convert P.sub_mem mx (P.mul_mem_right (k : S d) m) using 1
    rw [hk]; push_cast; ring
  have ms : s d ∈ P := (hP.mem_or_mem m2).resolve_left two
  have md : (d : S d) ∈ P := by
    convert P.neg_mem (P.mul_mem_right (s d) ms) using 1
    linear_combination s_sq d
  -- the prime number in `P`
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal (P.comap (Int.castRingHom (S d)))).principal
  have mem (n : ℤ) : (n : S d) ∈ P ↔ p ∣ n := by
    rw [← Ideal.mem_span_singleton]
    change _ ↔ n ∈ Submodule.span ℤ {p}
    rw [← hp]; simp
  have p0 : p ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.1 ((mem d).1 md)
    have := hd.1
    omega
  have prime : Prime p := by
    rw [← Ideal.span_singleton_prime p0]
    change Ideal.IsPrime (Submodule.span ℤ {p})
    rw [← hp]
    exact hP.comap _
  have pd := (mem d).1 md
  have px := (mem x).1 mx
  have py : p ∣ y := prime.dvd_of_dvd_pow (n := 2) (by
    rw [show y ^ 2 = x ^ 3 - d by linarith]
    exact dvd_sub (dvd_pow px (by norm_num)) pd)
  refine prime.not_isUnit (hd.2.1 p ?_)
  rw [show d = x ^ 3 - y ^ 2 by linarith, ← sq]
  exact dvd_sub ((pow_dvd_pow p (by norm_num)).trans (pow_dvd_pow_of_dvd px 3))
    (pow_dvd_pow_of_dvd py 2)

/-! ## Step 3 -/

/-- All units are cubes. -/
theorem units (hd : 1 ≤ d) {z : S d} (hz : IsUnit z) : ∃ w, z = w ^ 3 := by
  have n := (isUnit_iff (disc hd)).1 hz
  obtain ⟨a, b⟩ := z
  rw [norm_mk] at n
  by_cases hb : b = 0
  · subst hb
    have : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with k | k
    · obtain rfl : a = 1 := by omega
      exact ⟨1, by rw [one_pow]; rfl⟩
    · obtain rfl : a = -1 := by omega
      refine ⟨-1, ?_⟩
      rw [show (-1 : S d) ^ 3 = -1 by ring]
      ext <;> simp
  · -- only for `d = 1`, the units `±√-1`
    have hb' : 1 ≤ b ^ 2 := by have := sq_pos_of_ne_zero hb; omega
    have : d * b ^ 2 = 1 := by nlinarith [sq_nonneg a]
    have a0 : a = 0 := by
      have : a ^ 2 = 0 := by nlinarith [sq_nonneg a]
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    have d1 : d = 1 := by nlinarith
    subst a0 d1
    refine ⟨⟨0, -b⟩, ?_⟩
    have : b ^ 3 = b := by linear_combination b * this
    ext <;> simp [pow_succ]
    linear_combination -this

/-- The factor is the cube of a number. -/
theorem cube (hd : Admissible d) (hc : CubeCondition d) {x y : ℤ} (h : y ^ 2 + d = x ^ 3) :
    ∃ u v : ℤ, (y : S d) + s d = (u + v * s d) ^ 3 := by
  have := dedekind hd
  have cp : IsCoprime (Ideal.span {(y : S d) + s d}) (Ideal.span {(y : S d) - s d}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra ne
    obtain ⟨P, hP, le⟩ := Ideal.exists_le_maximal _ ne
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem] at le
    exact no_common_prime hd h P hP.isPrime le.1 le.2
  have prod : Ideal.span {(y : S d) + s d} * Ideal.span {(y : S d) - s d} =
      Ideal.span {(x : S d)} ^ 3 := by
    rw [Ideal.span_singleton_mul_span_singleton, factors h, Ideal.span_singleton_pow]
  obtain ⟨I, hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime cp prod
  have ne : I ≠ ⊥ := by
    rintro rfl
    rw [← Ideal.zero_eq_bot, zero_pow (by norm_num), Ideal.zero_eq_bot,
      Ideal.span_singleton_eq_bot] at hI
    simpa using congrArg im hI
  obtain ⟨w, hw⟩ := (hc I ne ⟨_, hI.symm⟩).principal
  change I = Ideal.span {w} at hw
  rw [hw, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hI
  obtain ⟨ε, hε⟩ := hI.symm
  obtain ⟨t, ht⟩ := units hd.1 ε.isUnit
  refine ⟨(w * t).re, (w * t).im, ?_⟩
  rw [← eq_add, ← hε, ht]
  ring

/-! ## Step 4 -/

/-- The form `3a² ± 1` of the number `d`. -/
def Form (d a : ℤ) : Prop := d = 3 * a ^ 2 + 1 ∨ d = 3 * a ^ 2 - 1

theorem form_unique {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : Form d a) (k : Form d c) : a = c := by
  have : a ^ 2 = c ^ 2 := by
    unfold Form at h k
    omega
  exact (pow_left_inj₀ ha hc (by norm_num)).1 this

/-- Coefficients may be compared. -/
theorem compare {a b c e : ℤ} (h : (a : S d) + b * s d = c + e * s d) : a = c ∧ b = e := by
  have r := congrArg re h
  have i := congrArg im h
  simp at r i
  exact ⟨r, i⟩

/-- The coefficients of a cube. -/
theorem coefficients {u v y : ℤ} (h : (y : S d) + s d = (u + v * s d) ^ 3) :
    1 = v * (3 * u ^ 2 - d * v ^ 2) ∧ y = u ^ 3 - 3 * d * u * v ^ 2 := by
  have E : (y : S d) + (1 : ℤ) * s d =
      ((u ^ 3 - 3 * d * u * v ^ 2 : ℤ) : S d) + ((v * (3 * u ^ 2 - d * v ^ 2) : ℤ) : S d) * s d := by
    push_cast
    linear_combination h + (3 * (u : S d) * v ^ 2 + v ^ 3 * s d) * s_sq d
  exact ⟨(compare E).2, (compare E).1⟩

theorem from_cube {x y u v : ℤ} (h : y ^ 2 + d = x ^ 3)
    (hu : (y : S d) + s d = (u + v * s d) ^ 3) :
    Form d |u| ∧ x = |u| ^ 2 + d ∧
      (y = |u| ^ 3 - 3 * |u| * d ∨ y = -(|u| ^ 3 - 3 * |u| * d)) := by
  obtain ⟨h1, h2⟩ := coefficients hu
  have hv : v = 1 ∨ v = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1.symm)
  have v2 : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> norm_num
  rw [v2] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · unfold Form
    rw [sq_abs]
    rcases hv with rfl | rfl
    · right; linarith
    · left; linarith
  · -- the norm
    have n := congrArg (QuadraticAlgebra.norm : S d →* ℤ) hu
    rw [map_pow, norm_eq, norm_eq] at n
    simp at n
    have : x ^ 3 = (u ^ 2 + d) ^ 3 := by
      rw [← h]
      linear_combination n + ((u ^ 2 + d * v ^ 2) ^ 2 + (u ^ 2 + d * v ^ 2) * (u ^ 2 + d) +
        (u ^ 2 + d) ^ 2) * d * v2
    rw [sq_abs]
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective this
  · rcases abs_choice u with e | e <;> rw [e]
    · left; linarith
    · right; linarith

/-! ## Step 5 -/

theorem formula {a : ℤ} (h : Form d a) : (a ^ 3 - 3 * a * d) ^ 2 + d = (a ^ 2 + d) ^ 3 := by
  have e : (a ^ 2 + d) ^ 3 = (a ^ 3 - 3 * a * d) ^ 2 + d * (3 * a ^ 2 - d) ^ 2 := by ring
  have one : (3 * a ^ 2 - d) ^ 2 = 1 := by
    rcases h with h | h
    · rw [show 3 * a ^ 2 - d = -1 by linarith]; norm_num
    · rw [show 3 * a ^ 2 - d = 1 by linarith]; norm_num
  rw [e, one, mul_one]

theorem formula' {a x y : ℤ} (h : Form d a) (hx : x = a ^ 2 + d)
    (hy : y = a ^ 3 - 3 * a * d ∨ y = -(a ^ 3 - 3 * a * d)) : y ^ 2 + d = x ^ 3 := by
  subst hx
  rcases hy with rfl | rfl
  · exact formula h
  · rw [neg_sq]; exact formula h

/-! ## The case `d = 5` -/

theorem admissible_five : Admissible 5 :=
  ⟨by norm_num, (show Prime (5 : ℤ) by norm_num).squarefree, by norm_num⟩

/-- There are two classes, so a class whose cube is trivial is trivial. -/
theorem condition_five : CubeCondition 5 := by
  open Arche.Lessons.QuadraticIdeals.Five in
  intro I ne hI
  change Ideal Arche.Lessons.QuadraticIdeals.Five.R at I
  let J : NZ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr ne⟩
  have c : cl J ^ 3 = 1 := by
    rw [← map_pow, principalClass]
    exact hI
  have b : cl J * cl J = 1 := by
    rcases five.1.2 (cl J) with a | a <;> rw [a]
    · simp
    · exact orderTwo.1
  rw [pow_succ, sq, b, one_mul] at c
  exact (principalClass J).mp c

theorem not_form_five (a : ℤ) : ¬ Form 5 a := by
  intro h
  have two : a ^ 2 = 2 := by unfold Form at h; omega
  have : a < 2 := by nlinarith
  have : -2 < a := by nlinarith
  interval_cases a <;> norm_num at two

/-- nt.equations.mordell-family.proof. For an admissible `d` with the condition on ideals: (a) when
`y² + d = x³` has a solution, (b) all solutions. Then: the formula gives solutions without the
condition; for `d = 26` there are others; and the cases `5`, `13`, `74` of the remarks. -/
theorem mordellFamily :
    (∀ d : ℤ, Admissible d → CubeCondition d →
      ((∃ x y : ℤ, y ^ 2 + d = x ^ 3) ↔
        ∃ a : ℤ, 0 ≤ a ∧ (d = 3 * a ^ 2 + 1 ∨ d = 3 * a ^ 2 - 1)) ∧
      ∀ a : ℤ, 0 ≤ a → (d = 3 * a ^ 2 + 1 ∨ d = 3 * a ^ 2 - 1) →
        (∀ c : ℤ, 0 ≤ c → (d = 3 * c ^ 2 + 1 ∨ d = 3 * c ^ 2 - 1) → c = a) ∧
        ∀ x y : ℤ, y ^ 2 + d = x ^ 3 ↔
          x = a ^ 2 + d ∧ (y = a ^ 3 - 3 * a * d ∨ y = -(a ^ 3 - 3 * a * d))) ∧
    (∀ d a x y : ℤ, (d = 3 * a ^ 2 + 1 ∨ d = 3 * a ^ 2 - 1) → x = a ^ 2 + d →
      (y = a ^ 3 - 3 * a * d ∨ y = -(a ^ 3 - 3 * a * d)) → y ^ 2 + d = x ^ 3) ∧
    (Admissible 26 ∧ (26 : ℤ) = 3 * 3 ^ 2 - 1 ∧ (1 : ℤ) ^ 2 + 26 = 3 ^ 3 ∧ (3 : ℤ) ≠ 3 ^ 2 + 26) ∧
    (Admissible 5 ∧ CubeCondition 5 ∧ ¬ ∃ x y : ℤ, y ^ 2 + 5 = x ^ 3) ∧
    (Admissible 13 ∧ (13 : ℤ) = 3 * 2 ^ 2 + 1 ∧ (17 : ℤ) = 2 ^ 2 + 13 ∧
      (70 : ℤ) = -(2 ^ 3 - 3 * 2 * 13) ∧ (70 : ℤ) ^ 2 + 13 = 17 ^ 3) ∧
    (Admissible 74 ∧ (74 : ℤ) = 3 * 5 ^ 2 - 1 ∧ (99 : ℤ) = 5 ^ 2 + 74 ∧
      (985 : ℤ) = -(5 ^ 3 - 3 * 5 * 74) ∧ (985 : ℤ) ^ 2 + 74 = 99 ^ 3) := by
  have main : ∀ d : ℤ, Admissible d → CubeCondition d → ∀ x y : ℤ, y ^ 2 + d = x ^ 3 →
      ∃ a : ℤ, 0 ≤ a ∧ Form d a ∧ x = a ^ 2 + d ∧
        (y = a ^ 3 - 3 * a * d ∨ y = -(a ^ 3 - 3 * a * d)) := by
    intro d hd hc x y h
    obtain ⟨u, v, e⟩ := cube hd hc h
    exact ⟨|u|, abs_nonneg u, from_cube h e⟩
  have sf (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
      Squarefree ((p * q : ℕ) : ℤ) := by
    rw [Int.squarefree_natCast, Nat.squarefree_mul ((Nat.coprime_primes hp hq).2 ne)]
    exact ⟨hp.squarefree, hq.squarefree⟩
  refine ⟨fun d hd hc => ⟨⟨?_, ?_⟩, fun a ha h => ⟨fun c c0 k => form_unique c0 ha k h, ?_⟩⟩,
    fun d a x y h => formula' h, ⟨⟨by norm_num, ?_, by norm_num⟩, by norm_num⟩,
    ⟨admissible_five, condition_five, ?_⟩, ⟨⟨by norm_num, ?_, by norm_num⟩, by norm_num⟩,
    ⟨⟨by norm_num, ?_, by norm_num⟩, by norm_num⟩⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨a, a0, f, -⟩ := main d hd hc x y h
    exact ⟨a, a0, f⟩
  · rintro ⟨a, -, f⟩
    exact ⟨_, _, formula f⟩
  · intro x y
    constructor
    · intro e
      obtain ⟨c, c0, f, r⟩ := main d hd hc x y e
      rwa [form_unique c0 ha f h] at r
    · rintro ⟨hx, hy⟩
      exact formula' h hx hy
  · exact sf 2 13 (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨x, y, h⟩
    obtain ⟨a, -, f, -⟩ := main 5 admissible_five condition_five x y h
    exact not_form_five a f
  · exact (show Prime (13 : ℤ) by norm_num).squarefree
  · exact sf 2 37 (by norm_num) (by norm_num) (by norm_num)

end Arche.Lessons.Next.N5Equations.MordellFamily
