import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic
import Arche.Lessons.Next.N14Orbits.TailAndCycle

/-! Doubling a fraction (`top.orbits.fractions`). -/

namespace Arche.Lessons.Next.N14Orbits.Fractions

open Arche.Lessons.Next.N14Orbits.Shared Arche.Lessons.Next.N14Orbits.TailAndCycle

/-- Doubling on the circle `ℝ / ℤ`. -/
def D (y : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := 2 • y

theorem iterate_D (x : ℝ) (n : ℕ) :
    D^[n] (x : AddCircle (1 : ℝ)) = ((2 ^ n * x : ℝ) : AddCircle (1 : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, D, ← AddCircle.coe_nsmul]
    congr 1
    rw [nsmul_eq_mul]
    push_cast
    ring

/-- Two real numbers are the same point of the circle if they differ by an integer. -/
theorem coe_eq_coe (a b : ℝ) :
    (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) ↔ ∃ z : ℤ, b - a = z := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

/-- Step 1. -/
theorem step1 (x : ℝ) {i j : ℕ} (hij : i < j) :
    D^[i] (x : AddCircle (1 : ℝ)) = D^[j] (x : AddCircle (1 : ℝ)) ↔
      ∃ z : ℤ, 2 ^ i * (2 ^ (j - i) - 1) * x = z := by
  rw [iterate_D, iterate_D, coe_eq_coe]
  have : (2 : ℝ) ^ j * x - 2 ^ i * x = 2 ^ i * (2 ^ (j - i) - 1) * x := by
    rw [mul_sub, ← pow_add, show i + (j - i) = j by omega]
    ring
  rw [this]

/-- Step 2: an eventually periodic point is rational. -/
theorem step2 (x : ℝ) (h : EventuallyPeriodic D (x : AddCircle (1 : ℝ))) :
    ∃ r : ℚ, (r : ℝ) = x := by
  obtain ⟨t, p, htp⟩ := ((tail_and_cycle D).2.2.1 _).1 h
  have hp := htp.1
  obtain ⟨z, hz⟩ := (step1 x (show t < t + p by omega)).1
    ((htp.2 t (t + p) (by omega)).2 ⟨le_rfl, by simp⟩)
  rw [show t + p - t = p by omega] at hz
  have h1 : (1 : ℝ) < 2 ^ p := one_lt_pow₀ (by norm_num) (by omega)
  have h0 : (2 : ℝ) ^ t * (2 ^ p - 1) ≠ 0 :=
    mul_ne_zero (by positivity) (by linarith)
  refine ⟨z / (2 ^ t * (2 ^ p - 1)), ?_⟩
  push_cast
  rw [← hz]
  field_simp

/-- Step 3: for `x = k / m` in lowest terms, `m = 2 ^ s * q` with `q` odd, the times `i < j` show
the same point exactly if `i ≥ s` and `q ∣ 2 ^ (j - i) - 1`. -/
theorem step3 {k : ℤ} {m s q : ℕ} (hk : IsCoprime k (m : ℤ)) (hm : m = 2 ^ s * q) (hq : Odd q)
    {i j : ℕ} (hij : i < j) :
    D^[i] (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) = D^[j] (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) ↔
      s ≤ i ∧ q ∣ 2 ^ (j - i) - 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := by rw [hm]; exact Nat.mul_pos (by positivity) hq.pos
    exact_mod_cast this.ne'
  have hone : 1 ≤ 2 ^ (j - i) := Nat.one_le_two_pow
  -- the condition is that `m` divides `2 ^ i * (2 ^ (j - i) - 1) * k`
  have e1 : (∃ z : ℤ, (2 : ℝ) ^ i * (2 ^ (j - i) - 1) * ((k : ℝ) / m) = z) ↔
      (m : ℤ) ∣ ((2 ^ i * (2 ^ (j - i) - 1) : ℕ) : ℤ) * k := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have : (2 : ℝ) ^ i * (2 ^ (j - i) - 1) * k = m * z := by
        rw [← hz]; field_simp
      push_cast [Nat.cast_sub hone]
      exact_mod_cast this
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      push_cast [Nat.cast_sub hone] at hz
      have : (2 : ℝ) ^ i * (2 ^ (j - i) - 1) * k = m * z := by exact_mod_cast hz
      rw [← mul_div_assoc, this]
      field_simp
  -- `k` and `m` have no common factor
  have e2 : (m : ℤ) ∣ ((2 ^ i * (2 ^ (j - i) - 1) : ℕ) : ℤ) * k ↔
      m ∣ 2 ^ i * (2 ^ (j - i) - 1) :=
    ⟨fun h => Int.natCast_dvd_natCast.1 (hk.symm.dvd_of_dvd_mul_right h),
      fun h => (Int.natCast_dvd_natCast.2 h).mul_right k⟩
  -- `2 ^ s` and `q` have no common factor
  have hcop : ∀ n, Nat.Coprime (2 ^ n) q := fun n => (Nat.coprime_two_left.2 hq).pow_left n
  have e3 : m ∣ 2 ^ i * (2 ^ (j - i) - 1) ↔
      2 ^ s ∣ 2 ^ i * (2 ^ (j - i) - 1) ∧ q ∣ 2 ^ i * (2 ^ (j - i) - 1) := by
    rw [hm]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => (hcop s).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  -- `2 ^ (j - i) - 1` is odd
  have hodd : Odd (2 ^ (j - i) - 1) := by
    obtain ⟨l, hl⟩ : ∃ l, j - i = l + 1 := ⟨j - i - 1, by omega⟩
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    exact ⟨2 ^ l - 1, by rw [hl, pow_succ]; omega⟩
  have e4 : 2 ^ s ∣ 2 ^ i * (2 ^ (j - i) - 1) ↔ s ≤ i :=
    ⟨fun h => (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1
        (((Nat.coprime_two_left.2 hodd).pow_left s).dvd_of_dvd_mul_right h),
      fun h => (pow_dvd_pow 2 h).mul_right _⟩
  have e5 : q ∣ 2 ^ i * (2 ^ (j - i) - 1) ↔ q ∣ 2 ^ (j - i) - 1 :=
    ⟨fun h => (hcop i).symm.dvd_of_dvd_mul_left h, fun h => h.mul_left _⟩
  rw [step1 _ hij, e1, e2, e3, e4, e5]

/-- Step 4, existence: `q` divides some `2 ^ n - 1`, because two of `2 ^ 0, …, 2 ^ q` have the same
remainder. -/
theorem step4_exists {q : ℕ} (hq : Odd q) : ∃ n, 1 ≤ n ∧ q ∣ 2 ^ n - 1 := by
  have key : ∀ a b, a < b → 2 ^ a % q = 2 ^ b % q → ∃ n, 1 ≤ n ∧ q ∣ 2 ^ n - 1 := by
    intro a b hab e
    refine ⟨b - a, by omega, ?_⟩
    have hd : q ∣ 2 ^ b - 2 ^ a :=
      (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by norm_num) hab.le)).1 e
    have hs : 2 ^ b - 2 ^ a = 2 ^ a * (2 ^ (b - a) - 1) := by
      rw [Nat.mul_sub, ← pow_add, show a + (b - a) = b by omega, mul_one]
    rw [hs] at hd
    exact ((Nat.coprime_two_left.2 hq).pow_left a).symm.dvd_of_dvd_mul_left hd
  obtain ⟨a, -, b, -, hne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (q + 1)) (t := Finset.range q) (f := fun a => 2 ^ a % q) (by simp)
    (fun a _ => by simpa using Nat.mod_lt _ hq.pos)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h e
  · exact key b a h e.symm

/-- Step 4, the multiples: if `p` is the least exponent, then `q ∣ 2 ^ n - 1` exactly if
`p ∣ n`. -/
theorem step4_iff {q p : ℕ} (hp : IsLeast {n | 1 ≤ n ∧ q ∣ 2 ^ n - 1} p) (n : ℕ) :
    q ∣ 2 ^ n - 1 ↔ p ∣ n := by
  have hmod : ∀ n, q ∣ 2 ^ n - 1 ↔ 1 ≡ 2 ^ n [MOD q] := fun n =>
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).symm
  have hred : 2 ^ n ≡ 2 ^ (n % p) [MOD q] := by
    have h1 : (2 ^ p) ^ (n / p) * 2 ^ (n % p) ≡ 1 ^ (n / p) * 2 ^ (n % p) [MOD q] :=
      (((hmod p).1 hp.1.2).symm.pow _).mul_right _
    rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h1
  have hiff : q ∣ 2 ^ n - 1 ↔ q ∣ 2 ^ (n % p) - 1 := by
    rw [hmod, hmod]
    exact ⟨fun h => h.trans hred, fun h => h.trans hred.symm⟩
  rw [hiff]
  constructor
  · intro h
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra h0
    have := hp.2 ⟨Nat.one_le_iff_ne_zero.2 h0, h⟩
    have := Nat.mod_lt n hp.1.1
    omega
  · intro h
    simp [Nat.mod_eq_zero_of_dvd h]

/-- Step 5, part (b). -/
theorem step5 {k : ℤ} {m s q : ℕ} (hk : IsCoprime k (m : ℤ)) (hm : m = 2 ^ s * q) (hq : Odd q) :
    ∃ p, IsLeast {n | 1 ≤ n ∧ q ∣ 2 ^ n - 1} p ∧
      TailCycle D (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) s p := by
  classical
  have hex := step4_exists hq
  have hp : IsLeast {n | 1 ≤ n ∧ q ∣ 2 ^ n - 1} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun n hn => Nat.find_min' hex hn⟩
  exact ⟨_, hp, hp.1.1, fun i j hij => by rw [step3 hk hm hq hij, step4_iff hp]⟩

/-- Every rational number has a form as in (b). -/
theorem exists_form (r : ℚ) : ∃ (k : ℤ) (m s q : ℕ), IsCoprime k (m : ℤ) ∧ m = 2 ^ s * q ∧
    Odd q ∧ (r : ℝ) = (k : ℝ) / m := by
  obtain ⟨s, q, hq, hm⟩ := Nat.exists_eq_two_pow_mul_odd r.den_nz
  refine ⟨r.num, r.den, s, q, ?_, hm, hq, by exact_mod_cast (Rat.num_div_den r).symm⟩
  exact Int.isCoprime_iff_gcd_eq_one.2 r.reduced

/-- `top.orbits.fractions.proof`. (a) The point of the circle given by a real number `x` is
eventually periodic under doubling exactly if `x` is rational. (b) If `x = k / m` in lowest terms
and `m = 2 ^ s * q` with `q` odd, there is a least `p ≥ 1` with `q ∣ 2 ^ p - 1`, the tail of `x`
has the length `s`, and the cycle has the length `p`. -/
theorem fractions :
    (∀ x : ℝ, EventuallyPeriodic D (x : AddCircle (1 : ℝ)) ↔ ∃ r : ℚ, (r : ℝ) = x) ∧
    (∀ (k : ℤ) (m s q : ℕ), IsCoprime k (m : ℤ) → m = 2 ^ s * q → Odd q →
      ∃ p, IsLeast {n | 1 ≤ n ∧ q ∣ 2 ^ n - 1} p ∧
        TailCycle D (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) s p) := by
  refine ⟨fun x => ⟨step2 x, ?_⟩, fun k m s q hk hm hq => step5 hk hm hq⟩
  rintro ⟨r, rfl⟩
  obtain ⟨k, m, s, q, hk, hm, hq, e⟩ := exists_form r
  obtain ⟨p, -, h⟩ := step5 hk hm hq
  rw [e]
  exact ((tail_and_cycle D).2.2.1 _).2 ⟨s, p, h⟩

end Arche.Lessons.Next.N14Orbits.Fractions
