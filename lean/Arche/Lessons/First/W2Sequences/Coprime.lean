import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! # When does a cyclic group come apart?

The sequence `0 → ℤ/m → ℤ/mn → ℤ/n → 0` for `m, n ≥ 1`. Classes are written as images of integers. -/

namespace Arche.Lessons.First.W2Sequences.Coprime

open Function

/-- The linear map `ℤ/k → M` that sends the class of `a` to `a • x`, if `k • x = 0`. -/
def multiples {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) (h : (k : ℤ) • x = 0) :
    ZMod k →ₗ[ℤ] M :=
  (ZMod.lift k ⟨zmultiplesHom M x, by simpa using h⟩).toIntLinearMap

theorem multiples_coe {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) (h : (k : ℤ) • x = 0) (a : ℤ) :
    multiples k x h (a : ZMod k) = a • x := by
  simp [multiples]

/-- `f(a) = na`. It is well defined: `n` times a multiple of `m` is a multiple of `mn`. -/
def f (m n : ℕ) : ZMod m →ₗ[ℤ] ZMod (m * n) :=
  multiples m ((n : ℤ) : ZMod (m * n)) (by
    rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact dvd_rfl)

/-- `g(b) = b mod n`. It is well defined: `n` divides `mn`. -/
def g (m n : ℕ) : ZMod (m * n) →ₗ[ℤ] ZMod n :=
  multiples (m * n) ((1 : ℤ) : ZMod n) (by
    rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact ⟨m, by ring⟩)

theorem f_coe (m n : ℕ) (a : ℤ) : f m n (a : ZMod m) = ((n * a : ℤ) : ZMod (m * n)) := by
  rw [f, multiples_coe, zsmul_eq_mul, ← Int.cast_mul, mul_comm a]

theorem g_coe (m n : ℕ) (b : ℤ) : g m n (b : ZMod (m * n)) = (b : ZMod n) := by
  rw [g, multiples_coe, zsmul_eq_mul, ← Int.cast_mul, mul_one]

/-- If `mn` divides `na`, then `m` divides `a`. -/
theorem cancel {m n : ℕ} (hn : 0 < n) {a : ℤ} (h : ((m * n : ℕ) : ℤ) ∣ n * a) : (m : ℤ) ∣ a := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_mul, mul_comm (m : ℤ)] at h
  exact (mul_dvd_mul_iff_left hn').mp h

/-- Step 1: the sequence is exact. -/
theorem exact_sequence (m n : ℕ) (hn : 0 < n) :
    Injective (f m n) ∧ Exact (f m n) (g m n) ∧ Surjective (g m n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    rw [f_coe, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (cancel hn hx)
  · intro y
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    rw [g_coe, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(a : ZMod m), f_coe m n a⟩
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      rw [f_coe, ZMod.intCast_eq_intCast_iff_dvd_sub] at hx
      have h1 : (n : ℤ) ∣ b - n * a :=
        dvd_trans ⟨m, by push_cast; ring⟩ hx
      exact (dvd_sub_left (dvd_mul_right (n : ℤ) a)).mp h1
  · intro z
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(c : ZMod (m * n)), g_coe m n c⟩

/-- Step 2: a section exists exactly if some `b ≡ 1 (mod n)` is divisible by `m`. -/
theorem section_iff (m n : ℕ) (hn : 0 < n) :
    (∃ s : ZMod n →ₗ[ℤ] ZMod (m * n), g m n ∘ₗ s = LinearMap.id) ↔
      ∃ b : ℤ, b ≡ 1 [ZMOD n] ∧ (m : ℤ) ∣ b := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective (s ((1 : ℤ) : ZMod n))
    refine ⟨b, ?_, cancel hn ?_⟩
    · have h : g m n (s ((1 : ℤ) : ZMod n)) = ((1 : ℤ) : ZMod n) := LinearMap.congr_fun hs _
      rw [← hb, g_coe] at h
      exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h
    · -- `n · 1 = 0` in `ℤ/n`, so `nb` is divisible by `mn`.
      have h0 : (n : ℤ) • ((1 : ℤ) : ZMod n) = 0 := by simp
      have h1 : (n : ℤ) • s ((1 : ℤ) : ZMod n) = 0 := by rw [← map_smul, h0, map_zero]
      rwa [← hb, zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  · rintro ⟨b, hb, k, rfl⟩
    -- `s(c) = cb`
    have hw : (n : ℤ) • ((m * k : ℤ) : ZMod (m * n)) = 0 := by
      rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨k, by push_cast; ring⟩
    refine ⟨multiples n _ hw, LinearMap.ext fun z => ?_⟩
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    have h1 : ((m * k : ℤ) : ZMod n) = ((1 : ℤ) : ZMod n) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hb
    rw [LinearMap.comp_apply, multiples_coe, map_smul, g_coe, h1, LinearMap.id_apply,
      zsmul_eq_mul, ← Int.cast_mul, mul_one]

/-- Step 3: such a `b` exists exactly if `gcd(m, n) = 1`. -/
theorem number_iff (m n : ℕ) :
    (∃ b : ℤ, b ≡ 1 [ZMOD n] ∧ (m : ℤ) ∣ b) ↔ Nat.gcd m n = 1 := by
  constructor
  · rintro ⟨b, hb, k, rfl⟩
    obtain ⟨l, hl⟩ := hb.symm.dvd
    have h1 : (m : ℤ) * k - n * l = 1 := by linarith
    -- A common divisor of `m` and `n` divides `1`.
    have hm : ((Nat.gcd m n : ℕ) : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
    have hn : ((Nat.gcd m n : ℕ) : ℤ) ∣ n := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right m n)
    have h2 : ((Nat.gcd m n : ℕ) : ℤ) ∣ 1 := by
      rw [← h1]
      exact dvd_sub (hm.mul_right k) (hn.mul_right l)
    exact Nat.dvd_one.mp (by exact_mod_cast h2)
  · intro h
    have bez : (m : ℤ) * Nat.gcdA m n + n * Nat.gcdB m n = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, h, Nat.cast_one]
    exact ⟨m * Nat.gcdA m n,
      Int.modEq_iff_dvd.mpr ⟨Nat.gcdB m n, by linarith⟩, dvd_mul_right _ _⟩

/-- `mod.sequences.coprime.proof`. For `m, n ≥ 1` the maps `f(a) = na` and `g(b) = b mod n` form a
short exact sequence, and it has a section exactly if `gcd(m, n) = 1`. -/
theorem coprime (m n : ℕ) (_hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((∀ a : ℤ, f m n (a : ZMod m) = ((n * a : ℤ) : ZMod (m * n))) ∧
      ∀ b : ℤ, g m n (b : ZMod (m * n)) = (b : ZMod n)) ∧
    (Injective (f m n) ∧ Exact (f m n) (g m n) ∧ Surjective (g m n)) ∧
    ((∃ s : ZMod n →ₗ[ℤ] ZMod (m * n), g m n ∘ₗ s = LinearMap.id) ↔ Nat.gcd m n = 1) :=
  ⟨⟨f_coe m n, g_coe m n⟩, exact_sequence m n hn, (section_iff m n hn).trans (number_iff m n)⟩

end Arche.Lessons.First.W2Sequences.Coprime
