import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-!
# Gluing an element from fractions

Certificate for `ring.spec.glue.proof`.  The ring `R_f` is `Localization.Away f`.  The two maps from
`R_{f_i}` and `R_{f_j}` to `R_{f_i f_j}` are Mathlib's `awayToAwayRight` and `awayToAwayLeft`, the only
ring maps that respect the maps from `R`.  The sheaf property is not used.
-/

open PrimeSpectrum

namespace Arche.Lessons.Next.N1Shape.Glue

universe u

variable {R : Type u} [CommRing R] {m : ℕ}

/-- Step 1: the powers `f_i ^ K` with `K ≥ 1` have a combination that is `1`, because no prime ideal
contains them all. -/
theorem one_as_sum (f : Fin m → R)
    (hf : ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ) (K : ℕ) :
    ∃ c : Fin m → R, ∑ i, c i * f i ^ K = 1 := by
  have h : Ideal.span (Set.range fun i => f i ^ K) = ⊤ := by
    rw [← zeroLocus_empty_iff_eq_top, zeroLocus_span, Set.eq_empty_iff_forall_notMem]
    intro P hP
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hf ▸ Set.mem_univ P : P ∈ ⋃ i, (basicOpen (f i) : Set _))
    exact hi (P.isPrime.mem_of_pow_mem K (hP ⟨i, rfl⟩))
  exact Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 h)

/-- The first part of Step 2: `s_i = a_i / f_i ^ N` with one exponent `N ≥ 1` for all `i`. -/
theorem one_exponent (f : Fin m → R) (s : ∀ i, Localization.Away (f i)) :
    ∃ N ≥ 1, ∃ a : Fin m → R, ∀ i,
      s i * algebraMap R (Localization.Away (f i)) (f i ^ N) = algebraMap R _ (a i) := by
  have h : ∀ i, ∃ n : ℕ, ∃ a : R,
      s i * algebraMap R (Localization.Away (f i)) (f i ^ n) = algebraMap R _ a := by
    intro i
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (f i)) (s i)
    exact ⟨n, a, h⟩
  choose n a h using h
  refine ⟨∑ i, n i + 1, by omega, fun i => a i * f i ^ (∑ i, n i + 1 - n i), fun i => ?_⟩
  have hn : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [map_mul, ← h i, mul_assoc, ← map_mul, ← pow_add, show n i + (∑ i, n i + 1 - n i) =
    ∑ i, n i + 1 by omega]

/-- The condition that `s_i` and `s_j` have the same image in `R_{f_i f_j}`. -/
def Agree (f : Fin m → R) (s : ∀ i, Localization.Away (f i)) : Prop :=
  ∀ i j, IsLocalization.Away.awayToAwayRight (P := Localization.Away (f i * f j)) (f i) (f j) (s i) =
    IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f i * f j)) (f j) (f i) (s j)

/-- Step 2: `s_i = b_i / g_i` with `g_i = f_i ^ K` and `b_i g_j = b_j g_i`. -/
theorem good_numerators (f : Fin m → R) (s : ∀ i, Localization.Away (f i)) (hs : Agree f s) :
    ∃ K ≥ 1, ∃ b : Fin m → R,
      (∀ i, s i * algebraMap R (Localization.Away (f i)) (f i ^ K) = algebraMap R _ (b i)) ∧
      ∀ i j, b i * f j ^ K = b j * f i ^ K := by
  obtain ⟨N, hN, a, ha⟩ := one_exponent f s
  -- equality in `R_{f_i f_j}` is an equation in `R`
  have h : ∀ q : Fin m × Fin m, ∃ M : ℕ,
      (f q.1 * f q.2) ^ M * (a q.1 * f q.2 ^ N - a q.2 * f q.1 ^ N) = 0 := by
    rintro ⟨i, j⟩
    have hi := congrArg (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (f i * f j)) (f i) (f j)) (ha i)
    have hj := congrArg (IsLocalization.Away.awayToAwayLeft
      (P := Localization.Away (f i * f j)) (f j) (f i)) (ha j)
    rw [map_mul, IsLocalization.Away.awayToAwayRight_eq, IsLocalization.Away.awayToAwayRight_eq] at hi
    rw [map_mul, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.awayToAwayLeft_eq,
      ← hs i j] at hj
    have e : algebraMap R (Localization.Away (f i * f j)) (a i * f j ^ N) =
        algebraMap R _ (a j * f i ^ N) := by
      rw [map_mul, map_mul, ← hi, ← hj]
      ring
    obtain ⟨⟨_, M, rfl⟩, hM⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (f i * f j)) (Localization.Away (f i * f j))).1 e
    refine ⟨M, ?_⟩
    rw [mul_sub]
    exact sub_eq_zero.2 hM
  -- one `M` serves all pairs
  choose M0 hM0 using h
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ i j, (f i * f j) ^ M * (a i * f j ^ N - a j * f i ^ N) = 0 := by
    refine ⟨∑ q, M0 q, fun i j => ?_⟩
    have hle : M0 (i, j) ≤ ∑ q, M0 q :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hM0 (i, j), mul_zero]
  refine ⟨N + M, by omega, fun i => a i * f i ^ M, fun i => ?_, fun i j => ?_⟩
  · rw [pow_add, map_mul, ← mul_assoc, ha i, ← map_mul]
  · have : a i * f i ^ M * f j ^ (N + M) - a j * f j ^ M * f i ^ (N + M) =
        (f i * f j) ^ M * (a i * f j ^ N - a j * f i ^ N) := by
      rw [mul_pow, pow_add, pow_add]
      ring
    exact sub_eq_zero.1 (this.trans (hM i j))

/-- Step 3: the element `s = ∑ c_i b_i`. -/
theorem exists_glued (f : Fin m → R)
    (hf : ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ)
    (s : ∀ i, Localization.Away (f i)) (hs : Agree f s) :
    ∃ t : R, ∀ i, algebraMap R (Localization.Away (f i)) t = s i := by
  obtain ⟨K, -, b, hb, hbg⟩ := good_numerators f s hs
  obtain ⟨c, hc⟩ := one_as_sum f hf K
  refine ⟨∑ i, c i * b i, fun j => ?_⟩
  have h : (∑ i, c i * b i) * f j ^ K = b j := by
    calc (∑ i, c i * b i) * f j ^ K = ∑ i, c i * (b i * f j ^ K) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      _ = ∑ i, c i * f i ^ K * b j := Finset.sum_congr rfl fun i _ => by rw [hbg i j]; ring
      _ = b j := by rw [← Finset.sum_mul, hc, one_mul]
  have hu : IsUnit (algebraMap R (Localization.Away (f j)) (f j ^ K)) :=
    IsLocalization.map_units _ (⟨_, K, rfl⟩ : Submonoid.powers (f j))
  refine hu.mul_right_cancel ?_
  rw [hb j, ← map_mul, h]

/-- Step 4: two elements with the same images are equal. -/
theorem glued_unique (f : Fin m → R)
    (hf : ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ) (x y : R)
    (h : ∀ i, algebraMap R (Localization.Away (f i)) x = algebraMap R _ y) : x = y := by
  have h1 : ∀ i, ∃ n : ℕ, f i ^ n * (x - y) = 0 := by
    intro i
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (f i)) (Localization.Away (f i))).1 (h i)
    exact ⟨n, by rw [mul_sub]; exact sub_eq_zero.2 hn⟩
  choose n hn using h1
  have h2 : ∀ i, f i ^ (∑ i, n i + 1) * (x - y) = 0 := by
    intro i
    have hle : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [show ∑ i, n i + 1 = (∑ i, n i + 1 - n i) + n i by omega, pow_add, mul_assoc, hn i, mul_zero]
  obtain ⟨c, hc⟩ := one_as_sum f hf (∑ i, n i + 1)
  refine sub_eq_zero.1 ?_
  calc x - y = (∑ i, c i * f i ^ (∑ i, n i + 1)) * (x - y) := by rw [hc, one_mul]
    _ = ∑ i, c i * (f i ^ (∑ i, n i + 1) * (x - y)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [h2 i, mul_zero]

/-- `ring.spec.glue.proof`.  The gluing theorem and the example with `36`, `100`, `225`. -/
theorem glue :
    (∀ (R : Type u) [CommRing R] (m : ℕ) (f : Fin m → R),
      ⋃ i, (basicOpen (f i) : Set (PrimeSpectrum R)) = Set.univ →
      ∀ s : ∀ i, Localization.Away (f i),
        (∀ i j, IsLocalization.Away.awayToAwayRight
            (P := Localization.Away (f i * f j)) (f i) (f j) (s i) =
          IsLocalization.Away.awayToAwayLeft
            (P := Localization.Away (f i * f j)) (f j) (f i) (s j)) →
        ∃! t : R, ∀ i, algebraMap R (Localization.Away (f i)) t = s i) ∧
    ((1 : ℤ) = 225 + 100 - 9 * 36 ∧
      ∀ r : ℚ, (∃ a : ℤ, 36 * r = a) → (∃ b : ℤ, 100 * r = b) → (∃ c : ℤ, 225 * r = c) →
        ∃ n : ℤ, r = n) := by
  refine ⟨fun R _ m f hf s hs => ?_, by norm_num, ?_⟩
  · obtain ⟨t, ht⟩ := exists_glued f hf s hs
    exact ⟨t, ht, fun y hy => glued_unique f hf y t fun i => (hy i).trans (ht i).symm⟩
  · rintro r ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨c + b - 9 * a, by push_cast; linarith⟩

end Arche.Lessons.Next.N1Shape.Glue
