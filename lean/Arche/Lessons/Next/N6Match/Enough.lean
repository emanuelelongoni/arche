import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

/-!
# Which remainders are enough?

`enough` certifies `x.cat.match.enough.solution`.
-/

namespace Arche.Lessons.Next.N6Match.Enough

/-- For `m ∣ n`, the class modulo `m` of a class modulo `n`. -/
def red {m n : ℕ+} (h : (m : ℕ) ∣ n) : ZMod n →+* ZMod m := ZMod.castHom h (ZMod m)

/-- A family of classes `x m ∈ ℤ/m`, for all `m ≥ 1`, is a list if `x m` is the class of `x n` whenever
`m` divides `n`. -/
def IsList (x : ∀ m : ℕ+, ZMod m) : Prop := ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), red h (x n) = x m

/-- `M` determines the lists. -/
def Determines (M : Set ℕ+) : Prop :=
  ∀ x y, IsList x → IsList y → (∀ m ∈ M, x m = y m) → x = y

/-- The powers of primes. The number `1` is one of them. -/
def primePowers : Set ℕ+ := {q | ∃ p a : ℕ, p.Prime ∧ (q : ℕ) = p ^ a}

theorem red_natCast {m n : ℕ+} (h : (m : ℕ) ∣ n) (z : ℕ) : red h (z : ZMod n) = z :=
  map_natCast (red h) z

/-! ## Step 1 -/

/-- The class modulo `m` is known from the classes modulo the powers of primes that divide `m`. -/
theorem step1 : Determines primePowers := by
  intro x y hx hy h
  funext m
  -- a number whose class is the difference
  obtain ⟨z, hz⟩ := ZMod.natCast_zmod_surjective (n := (m : ℕ)) (x m - y m)
  suffices hd : (m : ℕ) ∣ z by
    rw [← sub_eq_zero, ← hz]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  -- it is divisible by the powers of primes that divide `m`, and so by `m`
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk => ?_
  let q : ℕ+ := ⟨p ^ k, pow_pos hp.pos k⟩
  have hq : (q : ℕ) ∣ m := hk
  have : ((z : ℕ) : ZMod q) = 0 := by
    rw [← red_natCast hq, hz, map_sub, hx q m hq, hy q m hq, h q ⟨p, k, hp, rfl⟩, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

/-! ## Step 2 -/

theorem step2 {M : Set ℕ+} (hM : ∀ q ∈ primePowers, ∃ n ∈ M, (q : ℕ) ∣ n) : Determines M := by
  intro x y hx hy h
  refine step1 x y hx hy fun q hq => ?_
  obtain ⟨n, hn, hqn⟩ := hM q hq
  rw [← hx q n hqn, ← hy q n hqn, h n hn]

/-! ## Step 3 -/

section Step3

variable {p : ℕ} (hp : p.Prime) (a : ℕ)

include hp in
/-- For `m = p ^ b * n` with `p ∤ n` there is a number that is `p ^ (a - 1)` modulo `p ^ b` and `0`
modulo `n`. -/
theorem exists_value (m : ℕ+) : ∃ z : ℕ,
    z ≡ p ^ (a - 1) [MOD p ^ (m : ℕ).factorization p] ∧
      z ≡ 0 [MOD (m : ℕ) / p ^ (m : ℕ).factorization p] :=
  let c := Nat.chineseRemainder
    ((Nat.coprime_ordCompl hp m.ne_zero).pow_left ((m : ℕ).factorization p)) (p ^ (a - 1)) 0
  ⟨c.1, c.2⟩

/-- A number with these two remainders. -/
noncomputable def value (m : ℕ+) : ℕ := (exists_value hp a m).choose

theorem value_p (m : ℕ+) : value hp a m ≡ p ^ (a - 1) [MOD p ^ (m : ℕ).factorization p] :=
  (exists_value hp a m).choose_spec.1

theorem value_n (m : ℕ+) : value hp a m ≡ 0 [MOD (m : ℕ) / p ^ (m : ℕ).factorization p] :=
  (exists_value hp a m).choose_spec.2

/-- Two numbers with the same two remainders have the same class modulo `m`. -/
theorem modEq_of_two (m : ℕ+) {y z : ℕ} (h1 : y ≡ z [MOD p ^ (m : ℕ).factorization p])
    (h2 : y ≡ z [MOD (m : ℕ) / p ^ (m : ℕ).factorization p]) : y ≡ z [MOD m] := by
  by_cases hp : p.Prime
  · have := (Nat.modEq_and_modEq_iff_modEq_mul
      ((Nat.coprime_ordCompl hp m.ne_zero).pow_left ((m : ℕ).factorization p))).mp ⟨h1, h2⟩
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  · rwa [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero, Nat.div_one] at h2

/-- The family of the classes of these numbers. -/
noncomputable def special (m : ℕ+) : ZMod m := (value hp a m : ZMod m)

theorem special_isList : IsList (special hp a) := by
  intro m m' h
  unfold special
  rw [red_natCast, ZMod.natCast_eq_natCast_iff]
  -- the two conditions for `m'` imply those for `m`
  apply modEq_of_two (p := p)
  · exact ((value_p hp a m').of_dvd (Nat.ordProj_dvd_ordProj_of_dvd m'.ne_zero h p)).trans
      (value_p hp a m).symm
  · exact ((value_n hp a m').of_dvd (Nat.ordCompl_dvd_ordCompl_of_dvd h p)).trans
      (value_n hp a m).symm

theorem special_eq_zero (ha : 1 ≤ a) {m : ℕ+} (hm : ¬ p ^ a ∣ (m : ℕ)) : special hp a m = 0 := by
  have hb : (m : ℕ).factorization p ≤ a - 1 := by
    by_contra hlt
    exact hm ((pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (m : ℕ) p))
  unfold special
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd]
  exact modEq_of_two m ((value_p hp a m).trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p hb)))
    (value_n hp a m)

theorem special_ne_zero (ha : 1 ≤ a) {q : ℕ+} (hq : (q : ℕ) = p ^ a) : special hp a q ≠ 0 := by
  unfold special
  rw [Ne, ZMod.natCast_eq_zero_iff, ← Nat.modEq_zero_iff_dvd]
  intro h0
  have h := value_p hp a q
  rw [hq, hp.factorization_pow, Finsupp.single_eq_same] at h
  rw [hq] at h0
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (Nat.modEq_zero_iff_dvd.mp (h.symm.trans h0))
  omega

end Step3

theorem zero_isList : IsList fun _ => 0 := fun _ _ h => map_zero (red h)

/-- If the power `p ^ a`, `a ≥ 1`, divides no element of `M`, then there is a list that is `0` on `M`
and is not the list of zeros. -/
theorem step3 {M : Set ℕ+} {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hM : ∀ n ∈ M, ¬ p ^ a ∣ (n : ℕ)) :
    ∃ x, IsList x ∧ (∀ m ∈ M, x m = 0) ∧ x ≠ fun _ => 0 :=
  ⟨special hp a, special_isList hp a, fun m hm => special_eq_zero hp a ha (hM m hm), fun h =>
    special_ne_zero hp a ha (q := ⟨p ^ a, pow_pos hp.pos a⟩) rfl (congrFun h _)⟩

theorem not_determines {M : Set ℕ+} {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (hM : ∀ n ∈ M, ¬ p ^ a ∣ (n : ℕ)) : ¬ Determines M := by
  intro h
  obtain ⟨x, hx, h0, hne⟩ := step3 hp ha hM
  exact hne (h x _ hx zero_isList h0)

theorem part_c (M : Set ℕ+) :
    Determines M ↔ ∀ q ∈ primePowers, ∃ n ∈ M, (q : ℕ) ∣ n := by
  refine ⟨fun h => ?_, step2⟩
  -- the powers with a positive exponent
  have pos : ∀ p a : ℕ, p.Prime → 1 ≤ a → ∃ n ∈ M, p ^ a ∣ (n : ℕ) := by
    intro p a hp ha
    by_contra none
    push Not at none
    exact not_determines hp ha none h
  rintro q ⟨p, a, hp, hq⟩
  rw [hq]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨n, hn, _⟩ := pos 2 1 Nat.prime_two le_rfl
    exact ⟨n, hn, by simp⟩
  · exact pos p a hp ha

theorem part_b : ¬ Determines {q | ∃ a : ℕ, (q : ℕ) = 2 ^ a} := by
  refine not_determines Nat.prime_three (a := 1) le_rfl ?_
  rintro n ⟨a, ha⟩ h
  rw [ha, pow_one] at h
  have := Nat.prime_three.dvd_of_dvd_pow h
  omega

theorem six_not_dvd : ∀ q ∈ primePowers, ¬ 6 ∣ (q : ℕ) := by
  rintro q ⟨p, a, hp, hq⟩ h
  rw [hq] at h
  have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by norm_num) h))
  have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by norm_num) h))
  omega

/-! ## Step 4 -/

/-- The set of part (d): `6` and all powers of primes except `2` and `1`. -/
def M₆ : Set ℕ+ := {6} ∪ (primePowers \ {1, 2})

/-- The class of `3` at `6`, and `0` at all other places. -/
def x₆ (m : ℕ+) : ZMod m := if m = 6 then 3 else 0

/-- The elements of `M₆` that divide `6` are `3` and `6`. -/
theorem dvd_six {m : ℕ+} (hm : m ∈ M₆) (h : (m : ℕ) ∣ 6) : m = 3 ∨ m = 6 := by
  have mem : (m : ℕ) ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨h, by norm_num⟩
  have : (m : ℕ) = 1 ∨ (m : ℕ) = 2 ∨ (m : ℕ) = 3 ∨ (m : ℕ) = 6 := by
    have e : Nat.divisors 6 = {1, 2, 3, 6} := by decide
    simpa [e] using mem
  rcases hm with rfl | ⟨_, hm⟩
  · exact Or.inr rfl
  · rcases this with h | h | h | h
    · exact absurd (Or.inl (PNat.eq h)) hm
    · exact absurd (Or.inr (PNat.eq h)) hm
    · exact Or.inl (PNat.eq h)
    · exact Or.inr (PNat.eq h)

theorem x₆_compatible (m n : ℕ+) (hm : m ∈ M₆) (hn : n ∈ M₆) (h : (m : ℕ) ∣ n) :
    red h (x₆ n) = x₆ m := by
  by_cases h6 : n = 6
  · subst h6
    rcases dvd_six hm h with rfl | rfl
    · decide +revert
    · decide +revert
  · have : m ≠ 6 := by
      -- no other element of `M₆` is divisible by `6`
      rintro rfl
      rcases hn with rfl | ⟨hn, _⟩
      · exact h6 rfl
      · exact six_not_dvd n hn h
    rw [x₆, x₆, ite_eq_right h6, ite_eq_right this, map_zero]

theorem four_mem : (4 : ℕ+) ∈ M₆ :=
  Or.inr ⟨⟨2, 2, Nat.prime_two, rfl⟩, by decide⟩

theorem x₆_not_from_list : ¬ ∃ y, IsList y ∧ ∀ m ∈ M₆, y m = x₆ m := by
  rintro ⟨y, hy, h⟩
  have from4 : y 2 = 0 := by
    rw [← hy 2 4 (by decide), h 4 four_mem]
    decide
  have from6 : y 2 = 1 := by
    rw [← hy 2 6 (by decide), h 6 (Or.inl rfl)]
    decide
  rw [from4] at from6
  exact absurd from6 (by decide)

/-- `x.cat.match.enough.solution`: (a) the powers of primes determine the lists, although `6` divides none
of them; (b) the powers of `2` do not; (c) `M` determines the lists if and only if every power of a prime divides
some element of `M`; (d) the class of `3` at `6` and `0` at the other elements of `M₆` fit
together on `M₆` and do not come from a list. -/
theorem enough :
    (Determines primePowers ∧ ∀ q ∈ primePowers, ¬ 6 ∣ (q : ℕ)) ∧
    ¬ Determines {q | ∃ a : ℕ, (q : ℕ) = 2 ^ a} ∧
    (∀ M : Set ℕ+, Determines M ↔ ∀ q ∈ primePowers, ∃ n ∈ M, (q : ℕ) ∣ n) ∧
    ((∀ (m n : ℕ+), m ∈ M₆ → n ∈ M₆ → ∀ h : (m : ℕ) ∣ n, red h (x₆ n) = x₆ m) ∧
      ¬ ∃ y, IsList y ∧ ∀ m ∈ M₆, y m = x₆ m) :=
  ⟨⟨step1, six_not_dvd⟩, part_b, part_c, x₆_compatible, x₆_not_from_list⟩

end Arche.Lessons.Next.N6Match.Enough
