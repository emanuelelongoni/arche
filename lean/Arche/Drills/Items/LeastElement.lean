import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

set_option autoImplicit false

/-! Certificates for the fixed drills of `dev.grp.foundations.subgroups-of-z.least-element`. A set of integers is
a `Set ℤ`, and `multiples n` is the set of all multiples of `n`. An amount that can be paid with some coins, if
change is given, is a sum of integer multiples of the coins. -/

namespace Arche.Drills.Items.LeastElement

open Subgroup (zpowers closure)

/-! ### All multiples of one number -/

/-- The set of all multiples of `n`. -/
def multiples (n : ℤ) : Set ℤ := {x | n ∣ x}

/-- The set consists of all multiples of one number. -/
def OneNumber (S : Set ℤ) : Prop := ∃ n : ℤ, S = multiples n

/-- A set of integers consists of all multiples of one number exactly when it contains `0` and, with two numbers,
their difference. -/
theorem oneNumber_iff (S : Set ℤ) :
    OneNumber S ↔ 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨dvd_zero n, fun x hx y hy => dvd_sub hx hy⟩
  · rintro ⟨h0, hd⟩
    have neg : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa using hd 0 h0 x hx
    let L : AddSubgroup ℤ :=
      { carrier := S
        zero_mem' := h0
        add_mem' := fun {a b} ha hb => by simpa using hd a ha (-b) (neg b hb)
        neg_mem' := fun {a} ha => neg a ha }
    obtain ⟨n, hn⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).1 (inferInstance : IsAddCyclic L)
    refine ⟨n, Set.ext fun x => ?_⟩
    change x ∈ L ↔ n ∣ x
    rw [← hn, Int.mem_zmultiples_iff]

/-- Two numbers `m, n ≥ 0` with the same multiples are equal. -/
theorem multiples_inj (m n : ℕ) : multiples m = multiples n ↔ n = m := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 : (m : ℤ) ∣ n := by
    have : (n : ℤ) ∈ multiples n := dvd_refl _
    rwa [← h] at this
  have h2 : (n : ℤ) ∣ m := by
    have : (m : ℤ) ∈ multiples m := dvd_refl _
    rwa [h] at this
  exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/hidden-multiples`. Options 0, 1 and 4 are the sets of
all multiples of `4`, of `6` and of `3`. Option 2 is not the set of all multiples of one number: `4` and `6` are
in it, and `6 - 4 = 2` is not. Option 3 is not: `12` is in it, and `-12` is not. The last part is the criterion
of the note: a set consists of all multiples of one number exactly when it contains `0` and all differences. -/
theorem hidden_multiples :
    let A₀ : Set ℤ := {x | 8 ∣ 6 * x}
    let A₁ : Set ℤ := {x | 12 ∣ x ^ 2}
    let A₂ : Set ℤ := {x | 4 ∣ x ∨ 6 ∣ x}
    let A₃ : Set ℤ := {x | ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ x = 12 * a + 20 * b}
    let A₄ : Set ℤ := {x | x % 6 = 0 ∨ x % 6 = 3}
    (OneNumber A₀ ∧ OneNumber A₁ ∧ ¬ OneNumber A₂ ∧ ¬ OneNumber A₃ ∧ OneNumber A₄) ∧
    (A₀ = multiples 4 ∧ A₁ = multiples 6 ∧ A₄ = multiples 3) ∧
    (∀ x : ℤ, 12 ∣ x ^ 2 ↔ 2 ∣ x ∧ 3 ∣ x) ∧
    (4 ∈ A₂ ∧ 6 ∈ A₂ ∧ 2 ∉ A₂) ∧ (12 ∈ A₃ ∧ -12 ∉ A₃) ∧
    (∀ S : Set ℤ, OneNumber S ↔ 0 ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) := by
  intro A₀ A₁ A₂ A₃ A₄
  have sq : ∀ x : ℤ, 12 ∣ x ^ 2 ↔ 2 ∣ x ∧ 3 ∣ x := by
    intro x
    constructor
    · intro h
      exact ⟨Int.prime_two.dvd_of_dvd_pow ((by norm_num : (2 : ℤ) ∣ 12).trans h),
        Int.prime_three.dvd_of_dvd_pow ((by norm_num : (3 : ℤ) ∣ 12).trans h)⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨k, rfl⟩ : (6 : ℤ) ∣ x := by omega
      exact ⟨3 * k ^ 2, by ring⟩
  have e0 : A₀ = multiples 4 := by
    ext x; simp only [A₀, multiples, Set.mem_ofPred_eq]; omega
  have e1 : A₁ = multiples 6 := by
    ext x; simp only [A₁, multiples, Set.mem_ofPred_eq, sq]; omega
  have e4 : A₄ = multiples 3 := by
    ext x; simp only [A₄, multiples, Set.mem_ofPred_eq]; omega
  have h2 : 4 ∈ A₂ ∧ 6 ∈ A₂ ∧ 2 ∉ A₂ := by
    simp only [A₂, Set.mem_ofPred_eq]; omega
  have h3 : 12 ∈ A₃ ∧ -12 ∉ A₃ := by
    refine ⟨⟨1, 0, by norm_num, le_rfl, by norm_num⟩, ?_⟩
    rintro ⟨a, b, ha, hb, h⟩; omega
  refine ⟨⟨⟨4, e0⟩, ⟨6, e1⟩, fun h => ?_, fun h => ?_, ⟨3, e4⟩⟩, ⟨e0, e1, e4⟩, sq, h2, h3,
    oneNumber_iff⟩
  · exact h2.2.2 (((oneNumber_iff _).1 h).2 6 h2.2.1 4 h2.1)
  · have h' := (oneNumber_iff _).1 h
    exact h3.2 (by simpa using h'.2 0 h'.1 12 h3.1)

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/only-sums`. Let `H` contain the sum of any two of its
elements, and let it have a positive element. Then it has a least positive element `n` (line 0), every `m` can be
divided by `n` with remainder (line 1), and if the remainder is in `H`, then it is `0` and `m` is a multiple of `n`
(line 3). Line 2 is the first that does not follow. For the numbers that are sums of threes and fives, which are
`3`, `5`, `6` and all from `8` on, the least one is `3`; `5` is one of them, `5 = 1 · 3 + 2`, and neither `2` nor
`-3` is one of them, so line 2 and the claim fail. If `H` contains all differences as well, line 2 is right. -/
theorem only_sums :
    (∀ H : Set ℤ, (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → (∃ x ∈ H, 0 < x) →
      ∃ n, IsLeast {x | x ∈ H ∧ 0 < x} n ∧
        ∀ m ∈ H, ∃ q r : ℤ, (m = q * n + r ∧ 0 ≤ r ∧ r < n) ∧
          (r ∈ H → r = 0 ∧ n ∣ m) ∧
          ((∀ x ∈ H, ∀ y ∈ H, x - y ∈ H) → r = m - q * n ∧ r ∈ H)) ∧
    (let H : Set ℤ := {x | ∃ a b : ℕ, 0 < a + b ∧ x = 3 * a + 5 * b}
     (H = {x | x = 3 ∨ x = 5 ∨ x = 6 ∨ 8 ≤ x}) ∧ (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) ∧
      IsLeast {x | x ∈ H ∧ 0 < x} 3 ∧ 5 ∈ H ∧ (5 : ℤ) = 1 * 3 + 2 ∧ 2 ∉ H ∧ -(1 * 3) ∉ H ∧
      ¬ (3 : ℤ) ∣ 5) := by
  constructor
  · intro H _ hpos
    obtain ⟨x, hx, x0⟩ := hpos
    classical
    have ex : ∃ k : ℕ, 0 < k ∧ (k : ℤ) ∈ H :=
      ⟨x.toNat, by omega, by rwa [Int.toNat_of_nonneg x0.le]⟩
    obtain ⟨n0, nH⟩ := Nat.find_spec ex
    have least : IsLeast {x | x ∈ H ∧ 0 < x} ((Nat.find ex : ℕ) : ℤ) := by
      refine ⟨⟨nH, by exact_mod_cast n0⟩, ?_⟩
      rintro y ⟨hy, y0⟩
      have := Nat.find_min' ex (m := y.toNat) ⟨by omega, by rwa [Int.toNat_of_nonneg y0.le]⟩
      omega
    generalize ((Nat.find ex : ℕ) : ℤ) = n at least
    have npos : 0 < n := least.1.2
    refine ⟨n, least, fun m hm => ⟨m / n, m % n, ⟨?_, Int.emod_nonneg _ npos.ne',
      Int.emod_lt_of_pos _ npos⟩, fun hr => ?_, fun hd => ?_⟩⟩
    · rw [mul_comm]; exact (Int.mul_ediv_add_emod m n).symm
    · have r0 : m % n = 0 := by
        by_contra ne
        have p : 0 < m % n := lt_of_le_of_ne (Int.emod_nonneg _ npos.ne') (Ne.symm ne)
        exact absurd (least.2 ⟨hr, p⟩) (not_le.2 (Int.emod_lt_of_pos _ npos))
      exact ⟨r0, Int.dvd_of_emod_eq_zero r0⟩
    · have e : m % n = m - m / n * n := by
        have := Int.mul_ediv_add_emod m n
        linarith [mul_comm n (m / n)]
      refine ⟨e, ?_⟩
      have h0 : (0 : ℤ) ∈ H := by simpa using hd m hm m hm
      obtain ⟨d, hdd⟩ := (oneNumber_iff H).2 ⟨h0, hd⟩
      rw [hdd] at hm ⊢
      have hn : n ∈ multiples d := hdd ▸ least.1.1
      rw [e]
      exact dvd_sub hm (Dvd.dvd.mul_left hn _)
  · intro H
    have e : H = {x | x = 3 ∨ x = 5 ∨ x = 6 ∨ 8 ≤ x} := by
      ext x
      simp only [H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, h, rfl⟩; omega
      · intro h
        have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases this with r | r | r
        · exact ⟨(x / 3).toNat, 0, by omega, by omega⟩
        · exact ⟨((x - 10) / 3).toNat, 2, by omega, by omega⟩
        · exact ⟨((x - 5) / 3).toNat, 1, by omega, by omega⟩
    refine ⟨e, ?_, ?_, ?_, by norm_num, ?_, ?_, by norm_num⟩
    · rintro x ⟨a, b, h, rfl⟩ y ⟨c, d, h', rfl⟩
      exact ⟨a + c, b + d, by omega, by push_cast; ring⟩
    · rw [e]
      refine ⟨⟨.inl rfl, by norm_num⟩, ?_⟩
      rintro x ⟨h, -⟩
      simp only [Set.mem_ofPred_eq] at h; omega
    · rw [e]; exact .inr (.inl rfl)
    · rw [e]; simp only [Set.mem_ofPred_eq]; omega
    · rw [e]; simp only [Set.mem_ofPred_eq]; omega

/-! ### From divisors to subgroups -/

/-- All sums of a multiple of `a` and a multiple of `b`. -/
def sums (a b : ℤ) : Set ℤ := {x | ∃ u ∈ multiples a, ∃ v ∈ multiples b, x = u + v}

theorem sums_eq (a b : ℤ) : sums a b = multiples (a.gcd b) := by
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact dvd_add ((Int.gcd_dvd_left a b).trans hu) ((Int.gcd_dvd_right a b).trans hv)
  · rintro ⟨t, rfl⟩
    refine ⟨a * (a.gcdA b * t), Dvd.intro _ rfl, b * (a.gcdB b * t), Dvd.intro _ rfl, ?_⟩
    rw [Int.gcd_eq_gcd_ab]; ring

theorem inter_eq (a b : ℤ) : multiples a ∩ multiples b = multiples (a.lcm b) := by
  ext x; exact Int.coe_lcm_dvd_iff.symm

/-- To contain is to divide. -/
theorem multiples_subset (a b : ℤ) : multiples a ⊆ multiples b ↔ b ∣ a :=
  ⟨fun h => h (dvd_refl a), fun h _ hx => h.trans hx⟩

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/number-of-a-subgroup`. The only numbers `n ≥ 0` are
`45`, `3`, `2`, `7` and `0`. And `10x` is a multiple of `4` exactly when `5x` is even, and exactly when `x` is. -/
theorem number_of_a_subgroup :
    ((∀ n : ℕ, multiples 9 ∩ multiples 15 = multiples n ↔ n = 45) ∧
      (∀ n : ℕ, sums 9 15 = multiples n ↔ n = 3) ∧
      (∀ n : ℕ, {x : ℤ | 10 * x ∈ multiples 4} = multiples n ↔ n = 2) ∧
      (∀ n : ℕ, sums 0 7 = multiples n ↔ n = 7) ∧
      (∀ n : ℕ, multiples 0 ∩ multiples 7 = multiples n ↔ n = 0)) ∧
    (∀ x : ℤ, (4 ∣ 10 * x ↔ Even (5 * x)) ∧ (Even (5 * x) ↔ Even x)) ∧
    sums 0 7 = multiples 7 ∧ (∀ x, x ∈ multiples 0 ↔ x = 0) := by
  have h : ∀ x : ℤ, (4 ∣ 10 * x ↔ Even (5 * x)) ∧ (Even (5 * x) ↔ Even x) := by
    intro x; simp only [even_iff_two_dvd]; omega
  have e2 : {x : ℤ | 10 * x ∈ multiples 4} = multiples (2 : ℕ) := by
    ext x
    change 4 ∣ 10 * x ↔ (2 : ℤ) ∣ x
    omega
  have e3 : sums 0 7 = multiples (7 : ℕ) := by rw [sums_eq]; rfl
  refine ⟨⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩, h, e3,
    fun x => zero_dvd_iff⟩
  · rw [inter_eq]; exact multiples_inj 45 n
  · rw [sums_eq]; exact multiples_inj 3 n
  · rw [e2]; exact multiples_inj 2 n
  · rw [e3]; exact multiples_inj 7 n
  · rw [inter_eq]; exact multiples_inj 0 n

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/translate-containment`. For all positive `a`, `b`, `c`
the inclusion `aℤ ∩ bℤ ⊆ cℤ` holds exactly when `c` divides `lcm(a, b)`. None of the other three conditions is
necessary and sufficient: for `a = 4`, `b = 3`, `c = 6` the inclusion holds and all three fail. If `c` divides `a`
or `b`, the inclusion holds. That `c` divides `gcd(a, b)` is the condition for `aℤ + bℤ ⊆ cℤ`, and that `lcm(a, b)`
divides `c` is the condition for `cℤ ⊆ aℤ ∩ bℤ`. -/
theorem translate_containment :
    ((∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        (multiples a ∩ multiples b ⊆ multiples c ↔ c ∣ a.lcm b)) ∧
      (¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        (multiples a ∩ multiples b ⊆ multiples c ↔ c ∣ a ∨ c ∣ b)) ∧
      (¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        (multiples a ∩ multiples b ⊆ multiples c ↔ c ∣ a.gcd b)) ∧
      (¬ ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        (multiples a ∩ multiples b ⊆ multiples c ↔ a.lcm b ∣ c))) ∧
    (multiples 4 ∩ multiples 3 ⊆ multiples 6 ∧ ¬ ((6 : ℕ) ∣ 4 ∨ 6 ∣ 3) ∧ ¬ (6 : ℕ) ∣ Nat.gcd 4 3 ∧
      ¬ Nat.lcm 4 3 ∣ 6) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      multiples a ∩ multiples b = multiples (a.lcm b) ∧
      (c ∣ a ∨ c ∣ b → multiples a ∩ multiples b ⊆ multiples c) ∧
      (sums a b ⊆ multiples c ↔ c ∣ a.gcd b) ∧
      (multiples c ⊆ multiples a ∩ multiples b ↔ a.lcm b ∣ c)) := by
  have eq : ∀ a b : ℕ, multiples a ∩ multiples b = multiples (a.lcm b) := fun a b => by
    rw [inter_eq]; rfl
  have key : ∀ a b c : ℕ, multiples a ∩ multiples b ⊆ multiples c ↔ c ∣ a.lcm b := fun a b c => by
    rw [eq, multiples_subset]; exact Int.natCast_dvd_natCast
  have ex : multiples 4 ∩ multiples 3 ⊆ multiples 6 := (key 4 3 6).2 (by decide)
  refine ⟨⟨fun a b c _ _ _ => key a b c, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨ex, by decide, by decide, by decide⟩, fun a b c _ _ _ => ⟨eq a b, fun h => ?_, ?_, ?_⟩⟩
  · exact absurd ((h 4 3 6 (by decide) (by decide) (by decide)).1 ex) (by decide)
  · exact absurd ((h 4 3 6 (by decide) (by decide) (by decide)).1 ex) (by decide)
  · exact absurd ((h 4 3 6 (by decide) (by decide) (by decide)).1 ex) (by decide)
  · exact (key a b c).2 (h.elim (fun h => h.trans (Nat.dvd_lcm_left a b))
      fun h => h.trans (Nat.dvd_lcm_right a b))
  · rw [sums_eq, multiples_subset]; exact Int.natCast_dvd_natCast
  · rw [eq, multiples_subset]; exact Int.natCast_dvd_natCast

/-! ### One more coin -/

/-- The amounts that can be paid with coins of `12`, `18` and `c` units, if change is given. -/
def pay (c : ℤ) : Set ℤ := {x | ∃ i j k : ℤ, x = 12 * i + 18 * j + c * k}

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/one-more-coin`. With coins of `12` and `18` one can pay
exactly the multiples of `6`, and with a further coin of `c` units exactly the multiples of `gcd(6, c)`. With `8`
and with `10` one can pay `2` and not `1`. With `9` and with `24` one cannot pay `2`. With `25` one can pay `2`, but
also `1 = 25 - 24`. The greatest common divisors are `2, 3, 2, 6, 1`. -/
theorem one_more_coin :
    ((2 ∈ pay 8 ∧ 1 ∉ pay 8) ∧ ¬ (2 ∈ pay 9 ∧ 1 ∉ pay 9) ∧ (2 ∈ pay 10 ∧ 1 ∉ pay 10) ∧
      ¬ (2 ∈ pay 24 ∧ 1 ∉ pay 24) ∧ ¬ (2 ∈ pay 25 ∧ 1 ∉ pay 25)) ∧
    {x : ℤ | ∃ i j : ℤ, x = 12 * i + 18 * j} = multiples 6 ∧
    (∀ c : ℤ, pay c = multiples (Int.gcd 6 c)) ∧
    (Int.gcd 6 8 = 2 ∧ Int.gcd 6 9 = 3 ∧ Int.gcd 6 10 = 2 ∧ Int.gcd 6 24 = 6 ∧ Int.gcd 6 25 = 1) ∧
    (2 ∉ pay 9 ∧ 2 ∉ pay 24 ∧ 2 ∈ pay 25 ∧ 1 ∈ pay 25) ∧
    ((3 : ℤ) ∣ 12 ∧ (3 : ℤ) ∣ 18 ∧ (3 : ℤ) ∣ 9) ∧ (24 : ℤ) = 12 + 12 ∧ (1 : ℤ) = 25 - 24 := by
  have two : {x : ℤ | ∃ i j : ℤ, x = 12 * i + 18 * j} = multiples 6 := by
    ext x
    constructor
    · rintro ⟨i, j, rfl⟩; change (6 : ℤ) ∣ _; omega
    · rintro ⟨t, rfl⟩; exact ⟨-t, t, by ring⟩
  have h : ∀ c : ℤ, pay c = multiples (Int.gcd 6 c) := by
    intro c
    rw [← sums_eq]
    ext x
    constructor
    · rintro ⟨i, j, k, rfl⟩
      exact ⟨12 * i + 18 * j, ⟨2 * i + 3 * j, by ring⟩, c * k, Dvd.intro _ rfl, rfl⟩
    · rintro ⟨u, ⟨t, rfl⟩, v, ⟨k, rfl⟩, rfl⟩
      exact ⟨-t, t, k, by ring⟩
  have g : Int.gcd 6 8 = 2 ∧ Int.gcd 6 9 = 3 ∧ Int.gcd 6 10 = 2 ∧ Int.gcd 6 24 = 6 ∧
    Int.gcd 6 25 = 1 := by decide
  obtain ⟨g1, g2, g3, g4, g5⟩ := g
  simp only [h, g1, g2, g3, g4, g5, two, multiples, Set.mem_ofPred_eq]
  norm_num

/-! ### Exponents instead of elements -/

/-- If all powers of `g` are different, then `g ^ k` is a power of `g ^ m` exactly when `m` divides `k`. -/
theorem mem_powers {G : Type*} [Group G] {g : G} (hg : ¬ IsOfFinOrder g) (m k : ℤ) :
    g ^ k ∈ zpowers (g ^ m) ↔ m ∣ k := by
  have inj := injective_zpow_iff_not_isOfFinOrder.2 hg
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, inj ?_⟩
    simpa only [zpow_mul] using hj.symm
  · rintro ⟨j, rfl⟩
    exact ⟨j, (zpow_mul g m j).symm⟩

/-- `g ^ a` and `g ^ b` generate the powers of `g ^ gcd(a, b)`. -/
theorem closure_powers {G : Type*} [Group G] (g : G) (a b : ℤ) :
    closure {g ^ a, g ^ b} = zpowers (g ^ (a.gcd b : ℤ)) := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_left a b
      exact ⟨t, by simp only [← zpow_mul]; rw [← ht]⟩
    · obtain ⟨t, ht⟩ := Int.gcd_dvd_right a b
      exact ⟨t, by simp only [← zpow_mul]; rw [← ht]⟩
  · rw [Subgroup.zpowers_le, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (by simp)) _)
      (zpow_mem (Subgroup.subset_closure (by simp)) _)

/-- The six exponents of the drill, written as integers. -/
theorem six {G : Type*} [Group G] {g : G} (hg : ¬ IsOfFinOrder g) :
    (zpowers (g ^ (-6 : ℤ)) = zpowers (g ^ (6 : ℤ)) ∧
      closure {g ^ (12 : ℤ), g ^ (18 : ℤ)} = zpowers (g ^ (6 : ℤ)) ∧
      closure {g ^ (2 : ℤ), g ^ (3 : ℤ)} ≠ zpowers (g ^ (6 : ℤ)) ∧
      {x | x ∈ zpowers g ∧ x ^ 2 ∈ zpowers (g ^ (12 : ℤ))} = (zpowers (g ^ (6 : ℤ)) : Set G) ∧
      zpowers (g ^ (6 : ℤ)) ⊓ zpowers (g ^ (9 : ℤ)) ≠ zpowers (g ^ (6 : ℤ))) ∧
    (g ^ (3 : ℤ) * g ^ (-2 : ℤ) = g ∧ closure {g ^ (2 : ℤ), g ^ (3 : ℤ)} = zpowers g) ∧
    (g ^ (6 : ℤ) ∉ zpowers (g ^ (9 : ℤ)) ∧
      zpowers (g ^ (6 : ℤ)) ⊓ zpowers (g ^ (9 : ℤ)) = zpowers (g ^ (18 : ℤ))) := by
  have mem := mem_powers hg
  have sub : ∀ (m : ℤ) (x : G), x ∈ zpowers (g ^ m) → ∃ k : ℤ, g ^ k = x := by
    rintro m x ⟨j, rfl⟩; exact ⟨m * j, zpow_mul g m j⟩
  have c23 : closure {g ^ (2 : ℤ), g ^ (3 : ℤ)} = zpowers g := by
    have := closure_powers g 2 3
    rwa [show ((Int.gcd 2 3 : ℕ) : ℤ) = 1 by decide, zpow_one] at this
  have c12 : closure {g ^ (12 : ℤ), g ^ (18 : ℤ)} = zpowers (g ^ (6 : ℤ)) := by
    have := closure_powers g 12 18
    rwa [show ((Int.gcd 12 18 : ℕ) : ℤ) = 6 by decide] at this
  have n69 : g ^ (6 : ℤ) ∉ zpowers (g ^ (9 : ℤ)) := by
    rw [mem]; norm_num
  refine ⟨⟨?_, c12, fun h => ?_, ?_, fun h => ?_⟩, ⟨?_, c23⟩, n69, ?_⟩
  · rw [zpow_neg, Subgroup.zpowers_inv]
  · have h1 : g ∈ zpowers (g ^ (6 : ℤ)) := by rw [← h, c23]; exact Subgroup.mem_zpowers g
    have h1 := (mem 6 1).1 (by rwa [zpow_one])
    norm_num at h1
  · ext x
    rw [SetLike.mem_coe, Set.mem_ofPred_eq]
    have two : ∀ k : ℤ, (g ^ k) ^ 2 = g ^ (k * 2) := fun k => by rw [zpow_mul]; norm_cast
    constructor
    · rintro ⟨hx, hk⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [two, mem] at hk
      exact (mem 6 k).2 (by omega)
    · intro hx
      obtain ⟨k, rfl⟩ := sub 6 x hx
      have hk := (mem 6 k).1 hx
      refine ⟨Subgroup.zpow_mem_zpowers g k, ?_⟩
      rw [two, mem]; omega
  · have h6 := Subgroup.mem_zpowers (g ^ (6 : ℤ))
    rw [← h, Subgroup.mem_inf] at h6
    exact n69 h6.2
  · rw [← zpow_add]; norm_num
  · ext x
    rw [Subgroup.mem_inf]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨k, rfl⟩ := sub 6 x h1
      rw [mem] at h1 h2 ⊢; omega
    · intro hx
      obtain ⟨k, rfl⟩ := sub 18 x hx
      rw [mem] at hx; rw [mem, mem]; omega

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/which-are-g-to-the-six`, for every group and every `g`
of infinite order. Options 0, 1 and 3 are `⟨g⁶⟩`. Option 2 is not: `g³g⁻² = g`, so it is all of `⟨g⟩`. Option 4 is
not: it is `⟨g¹⁸⟩`, and `g⁶` is not a power of `g⁹`. In the exponents: `g^k` is in `⟨g^m⟩` exactly when `m`
divides `k`, and `12` divides `2k` exactly when `6` divides `k`. There is such an element, in the integers. -/
theorem which_are_g_to_the_six :
    (∀ (G : Type*) [Group G] (g : G), ¬ IsOfFinOrder g →
      (zpowers (g ^ (-6 : ℤ)) = zpowers (g ^ 6) ∧
        closure {g ^ 12, g ^ 18} = zpowers (g ^ 6) ∧
        closure {g ^ 2, g ^ 3} ≠ zpowers (g ^ 6) ∧
        {x | x ∈ zpowers g ∧ x ^ 2 ∈ zpowers (g ^ 12)} = (zpowers (g ^ 6) : Set G) ∧
        zpowers (g ^ 6) ⊓ zpowers (g ^ 9) ≠ zpowers (g ^ 6)) ∧
      (∀ m k : ℤ, g ^ k ∈ zpowers (g ^ m) ↔ m ∣ k) ∧
      (g ^ 3 * g ^ (-2 : ℤ) = g ∧ closure {g ^ 2, g ^ 3} = zpowers g) ∧
      (g ^ 6 ∉ zpowers (g ^ 9) ∧ zpowers (g ^ 6) ⊓ zpowers (g ^ 9) = zpowers (g ^ 18))) ∧
    (∀ k : ℤ, 12 ∣ 2 * k ↔ 6 ∣ k) ∧
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) := by
  refine ⟨fun G _ g hg => ?_, fun k => by omega, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := six hg
    simp only [zpow_ofNat] at h1 h2 h3
    exact ⟨h1, mem_powers hg, h2, h3⟩
  · rw [← injective_zpow_iff_not_isOfFinOrder]
    intro a b h
    have h := congrArg Multiplicative.toAdd h
    simpa using h

/-- All infinite rows of residues modulo `2`, added place by place. (`Multiplicative` only says that the addition is
written as the operation of a group.) -/
abbrev Rows : Type := Multiplicative (ℕ → ZMod 2)

/-- The rows that begin with `0`. -/
def beginWithZero : Subgroup Rows where
  carrier := {x | x.toAdd 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.toAdd 0 + b.toAdd 0 = 0
    rw [show a.toAdd 0 = 0 from ha, show b.toAdd 0 = 0 from hb, add_zero]
  inv_mem' {a} ha := by
    change -(a.toAdd 0) = 0
    rw [show a.toAdd 0 = 0 from ha, neg_zero]

/-- Drill `dev.grp.foundations.subgroups-of-z.least-element/infinite-but-no-infinite-order`. In every infinite group
without an element of infinite order there are infinitely many finite cyclic subgroups (option 0), and infinitely
many subgroups (option 2); every element lies in the finite subgroup that it generates, and finitely many finite
subgroups never fill the group. The infinite rows of residues modulo `2` are an infinite group in which every
element except the identity has order `2`, so there are no elements of large order (option 1), and the rows that
begin with `0` are an infinite subgroup that is not the whole group (option 3). -/
theorem infinite_but_no_infinite_order :
    (∀ (G : Type*) [Group G], Infinite G → (∀ x : G, IsOfFinOrder x) →
      {H : Subgroup G | Finite H ∧ IsCyclic H}.Infinite ∧ Infinite (Subgroup G) ∧
      (∀ x : G, x ∈ zpowers x ∧ Finite (zpowers x)) ∧
      (∀ F : Set (Subgroup G), F.Finite → (∀ H ∈ F, Finite H) → ∃ x : G, ∀ H ∈ F, x ∉ H)) ∧
    (Infinite Rows ∧ (∀ x : Rows, IsOfFinOrder x) ∧ (∀ x : Rows, x ≠ 1 → orderOf x = 2) ∧
      (¬ ∀ N : ℕ, ∃ x : Rows, N ≤ orderOf x) ∧
      Infinite beginWithZero ∧ beginWithZero ≠ ⊤ ∧
      ¬ ∀ H : Subgroup Rows, H ≠ ⊤ → Finite H) := by
  constructor
  · intro G _ inf fin
    have fill : ∀ F : Set (Subgroup G), F.Finite → (∀ H ∈ F, Finite H) → ∃ x : G, ∀ H ∈ F, x ∉ H := by
      intro F hF hH
      by_contra no
      push Not at no
      have : (⋃ H ∈ F, (H : Set G)).Finite := hF.biUnion fun H h => @Set.toFinite _ _ (hH H h)
      refine Set.infinite_univ (this.subset fun x _ => ?_)
      obtain ⟨H, h, hx⟩ := no x
      exact Set.mem_biUnion h hx
    have each : ∀ x : G, x ∈ zpowers x ∧ Finite (zpowers x) := fun x =>
      ⟨Subgroup.mem_zpowers x, finite_zpowers.2 (fin x)⟩
    have many : {H : Subgroup G | Finite H ∧ IsCyclic H}.Infinite := by
      intro h
      obtain ⟨x, hx⟩ := fill _ h fun H hH => hH.1
      exact hx (zpowers x) ⟨(each x).2, inferInstance⟩ (each x).1
    exact ⟨many, Set.infinite_univ_iff.1 (many.mono (Set.subset_univ _)), each, fill⟩
  · have sq : ∀ x : Rows, x ^ 2 = 1 := fun x => by
      apply Multiplicative.toAdd.injective
      funext i
      change (2 : ℕ) • (x.toAdd i) = 0
      generalize x.toAdd i = r
      revert r; decide
    have two : ∀ x : Rows, x ≠ 1 → orderOf x = 2 := fun x hx => orderOf_eq_prime (sq x) hx
    have inj : Function.Injective fun n : ℕ =>
        (⟨Multiplicative.ofAdd (Pi.single (n + 1) 1), by
          change (Pi.single (n + 1) (1 : ZMod 2) : ℕ → ZMod 2) 0 = 0
          simp⟩ : beginWithZero) := by
      intro m n h
      have h : (Pi.single (m + 1) (1 : ZMod 2) : ℕ → ZMod 2) = Pi.single (n + 1) 1 :=
        congrArg (fun x : beginWithZero => x.1.toAdd) h
      by_contra ne
      have := congrFun h (m + 1)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega)] at this
      exact absurd this (by decide)
    have infS : Infinite beginWithZero := Infinite.of_injective _ inj
    have ne : beginWithZero ≠ ⊤ := fun h => by
      have : Multiplicative.ofAdd (fun _ : ℕ => (1 : ZMod 2)) ∈ beginWithZero := h ▸ Subgroup.mem_top _
      exact absurd (show (1 : ZMod 2) = 0 from this) (by decide)
    refine ⟨Infinite.of_injective _ (Subtype.val_injective (p := (· ∈ beginWithZero))),
      fun x => isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, sq x⟩, two, fun h => ?_, infS, ne,
      fun h => ?_⟩
    · obtain ⟨x, hx⟩ := h 3
      have := orderOf_le_of_pow_eq_one (by norm_num) (sq x)
      omega
    · exact (not_finite_iff_infinite.2 infS) (h _ ne)

end Arche.Drills.Items.LeastElement
