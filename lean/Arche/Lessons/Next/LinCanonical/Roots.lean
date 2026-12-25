import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Nilpotent.Basic

set_option autoImplicit false

/-!
# Roots of high order

The problem `x.lin.canonical.late-roots`. The rank of an operator is the dimension of its image.
-/

namespace Arche.Lessons.Next.LinCanonical.Roots

open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of an operator. -/
noncomputable abbrev rk (S : End K V) : ℕ := finrank K (range S)

/-- The images of the powers become smaller. -/
lemma image_succ_le (S : End K V) (j : ℕ) : range (S ^ (j + 1)) ≤ range (S ^ j) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨S x, by rw [pow_succ]; rfl⟩

/-- The next image is the image under `S`. -/
lemma image_succ (S : End K V) (j : ℕ) : range (S ^ (j + 1)) = (range (S ^ j)).map S := by
  rw [pow_succ', ← LinearMap.range_comp]
  rfl

/-- Step 1. Once two neighbours are equal, all later images are equal too. -/
lemma image_const (S : End K V) {i : ℕ} (h : range (S ^ i) = range (S ^ (i + 1))) (k : ℕ) :
    range (S ^ (i + k)) = range (S ^ i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, image_succ, ih, ← image_succ, ← h]

/-- Step 1. As long as no two neighbours are equal, the dimension falls by at least `1` each time. -/
lemma falls [FiniteDimensional K V] (S : End K V) (k : ℕ)
    (h : ∀ i < k, range (S ^ i) ≠ range (S ^ (i + 1))) : rk (S ^ k) + k ≤ finrank K V := by
  induction k with
  | zero => exact (range (S ^ 0)).finrank_le
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 : rk (S ^ (k + 1)) < rk (S ^ k) :=
      Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne (image_succ_le S k) (h k (by omega)).symm)
    omega

/-- Step 1. The images do not change after `S ^ n`. -/
theorem images_rest [FiniteDimensional K V] (S : End K V) {j : ℕ} (hj : finrank K V ≤ j) :
    range (S ^ j) = range (S ^ finrank K V) := by
  obtain ⟨i, hi, h⟩ : ∃ i ≤ finrank K V, range (S ^ i) = range (S ^ (i + 1)) := by
    by_contra! hn
    have := falls S (finrank K V + 1) fun i hi => hn i (by omega)
    omega
  have key (l : ℕ) (hl : i ≤ l) : range (S ^ l) = range (S ^ i) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact image_const S h k
  rw [key j (hi.trans hj), key _ hi]

/-- Step 2, part (a). A power of high order and its square have the same rank. -/
theorem rank_square [FiniteDimensional K V] (S : End K V) {m : ℕ} (hm : finrank K V ≤ m) :
    rk (S ^ m) = rk ((S ^ m) ^ 2) := by
  rw [← pow_mul, rk, rk, images_rest S hm, images_rest S (show finrank K V ≤ m * 2 by omega)]

/-- Step 3, part (b). If `N` and `N ^ 2` have the same rank and `N` is not zero, then all powers of
`N` have the same image, and `N` is not nilpotent. -/
theorem not_nilpotent [FiniteDimensional K V] (N : End K V) (h0 : N ≠ 0)
    (h : rk N = rk (N ^ 2)) :
    (∀ j, 1 ≤ j → range (N ^ j) = range N) ∧ ¬ IsNilpotent N := by
  have e : range (N ^ 1) = range (N ^ (1 + 1)) :=
    (Submodule.eq_of_le_of_finrank_eq (image_succ_le N 1) (by rw [pow_one]; exact h.symm)).symm
  have key (j : ℕ) (hj : 1 ≤ j) : range (N ^ j) = range N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [image_const N e k, pow_one]
  refine ⟨key, ?_⟩
  rintro ⟨k, hk⟩
  have h1 := key (k + 1) (by omega)
  rw [pow_succ, hk, zero_mul, range_zero] at h1
  exact h0 (range_eq_bot.mp h1.symm)

/-- `S` moves the members of the basis along one chain of length `n`. -/
def OneChain {n : ℕ} (b : Basis (Fin n) K V) (S : End K V) : Prop :=
  ∀ i : Fin n, S (b i) = if h : i.val + 1 < n then b ⟨i.val + 1, h⟩ else 0

lemma OneChain.pow {n : ℕ} {b : Basis (Fin n) K V} {S : End K V} (h : OneChain b S) (k : ℕ)
    (i : Fin n) : (S ^ k) (b i) = if h : i.val + k < n then b ⟨i.val + k, h⟩ else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases h1 : i.val + k < n
    · rw [dite_eq_left h1, h]
      rfl
    · rw [dite_eq_right h1, map_zero, dite_eq_right (by omega)]

/-- Step 4, part (c). The power `S ^ (n - 1)` sends the first member of the basis to the last one,
so it is not zero, and its square is zero. -/
theorem chain_root {n : ℕ} (hn : 2 ≤ n) {b : Basis (Fin n) K V} {S : End K V} (h : OneChain b S) :
    (S ^ (n - 1)) (b ⟨0, by omega⟩) = b ⟨n - 1, by omega⟩ ∧ S ^ (n - 1) ≠ 0 ∧
      (S ^ (n - 1)) ^ 2 = 0 := by
  have h1 : (S ^ (n - 1)) (b ⟨0, by omega⟩) = b ⟨n - 1, by omega⟩ := by
    rw [h.pow, dite_eq_left (by simp; omega)]
    congr 1
    simp
  refine ⟨h1, fun h0 => b.ne_zero ⟨n - 1, by omega⟩ ?_, b.ext fun i => ?_⟩
  · rw [← h1, h0, LinearMap.zero_apply]
  · rw [← pow_mul, h.pow, dite_eq_right (by omega), LinearMap.zero_apply]

/-- x.lin.canonical.late-roots.solution. -/
theorem solution [FiniteDimensional K V] {n : ℕ} (hV : finrank K V = n) :
    -- Step 1
    (∀ (S : End K V) (j : ℕ), n ≤ j → rk (S ^ j) = rk (S ^ n)) ∧
    -- (a)
    (∀ m, n ≤ m → ∀ S T : End K V, T = S ^ m → rk T = rk (T ^ 2)) ∧
    -- (b)
    (∀ m, n ≤ m → ∀ N : End K V, IsNilpotent N → N ≠ 0 → ¬ ∃ S : End K V, N = S ^ m) ∧
    -- (c), with the operator of the text
    (2 ≤ n → ∃ (b : Basis (Fin n) K V) (S : End K V), OneChain b S ∧
      IsNilpotent (S ^ (n - 1)) ∧ S ^ (n - 1) ≠ 0) := by
  subst hV
  refine ⟨fun S j hj => by rw [rk, rk, images_rest S hj], ?_, ?_, fun hn => ?_⟩
  · rintro m hm S _ rfl
    exact rank_square S hm
  · rintro m hm N hN h0 ⟨S, rfl⟩
    exact (not_nilpotent _ h0 (rank_square S hm)).2 hN
  · let b := Module.finBasis K V
    let S : End K V := b.constr K fun i =>
      if h : i.val + 1 < finrank K V then b ⟨i.val + 1, h⟩ else 0
    have hS : OneChain b S := fun i => b.constr_basis K _ i
    exact ⟨b, S, hS, ⟨2, (chain_root hn hS).2.2⟩, (chain_root hn hS).2.1⟩

end Arche.Lessons.Next.LinCanonical.Roots
