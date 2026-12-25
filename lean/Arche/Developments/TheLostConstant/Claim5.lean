import Arche.Lessons.Next.N1Cancel.OneShift

set_option autoImplicit false

namespace Arche.Developments.TheLostConstant.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.cancel.one-shift.the-lost-constant`, stated in
the section "Not among square matrices".
-/

open Matrix Arche.Lessons.Next.N1Cancel Arche.Lessons.Next.N1Cancel.OneSided

/-- The corner of size `n` of the matrix of `D`: entries `1` at `(i, i + 1)`. -/
def cornerD (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if j.1 = i.1 + 1 then 1 else 0

/-- The corner of size `n` of the matrix of `J`: entries `1` at `(i + 1, i)`. -/
def cornerJ (K : Type*) [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun i j => if i.1 = j.1 + 1 then 1 else 0

/-- The product of the corners in the order `D J` lacks the last `1`. -/
theorem corner_D_mul_J (K : Type*) [Field K] (n : ℕ) :
    cornerD K n * cornerJ K n = diagonal fun i => if i.1 + 1 = n then 0 else 1 := by
  ext i j
  change ∑ k : Fin n, (if k.1 = i.1 + 1 then (1 : K) else 0) *
    (if k.1 = j.1 + 1 then 1 else 0) = _
  simp only [diagonal_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : i.1 + 1 = n
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), ite_eq_left hi, ite_self]
  · rw [Finset.sum_eq_single_of_mem (⟨i.1 + 1, by omega⟩ : Fin n) (Finset.mem_univ _)
      fun k _ hk => ite_eq_right fun h => hk (Fin.ext h), ite_eq_left rfl, ite_eq_right hi]
    exact if_congr (by rw [Fin.ext_iff]; simp) rfl rfl

/-- The product of the corners in the order `J D` lacks the first `1`. -/
theorem corner_J_mul_D (K : Type*) [Field K] (n : ℕ) :
    cornerJ K n * cornerD K n = diagonal fun i => if i.1 = 0 then 0 else 1 := by
  ext i j
  change ∑ k : Fin n, (if i.1 = k.1 + 1 then (1 : K) else 0) *
    (if j.1 = k.1 + 1 then 1 else 0) = _
  simp only [diagonal_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : i.1 = 0
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), ite_eq_left hi, ite_self]
  · have h1 : i.1 = i.1 - 1 + 1 := by omega
    rw [Finset.sum_eq_single_of_mem (⟨i.1 - 1, by omega⟩ : Fin n) (Finset.mem_univ _)
      fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp only; omega)), ite_eq_left h1,
      ite_eq_right hi]
    exact if_congr (by rw [Fin.ext_iff]; simp only; omega) rfl rfl

/-- The elements `e a ^ n` are linearly independent. In a sum that is `0` look at the last term and
multiply by `b ^ N` on the right. -/
theorem independent {K A : Type*} [Field K] [Ring A] [Algebra K A] {a b : A} (hab : a * b = 1)
    (hba : b * a ≠ 1) : LinearIndependent K fun n : ℕ => (1 - b * a) * a ^ n := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  by_contra! hex
  obtain ⟨p, hp, hcp⟩ := hex
  obtain ⟨N, hN, hmax⟩ := (s.filter fun n => c n ≠ 0).exists_max_image id
    ⟨p, Finset.mem_filter.mpr ⟨hp, hcp⟩⟩
  obtain ⟨hNs, hcN⟩ := Finset.mem_filter.mp hN
  have h := congrArg (· * b ^ N) hsum
  simp only [Finset.sum_mul, zero_mul, smul_mul_assoc, mul_assoc] at h
  rw [Finset.sum_eq_single_of_mem N hNs, pow_mul_pow_eq_one N hab, mul_one] at h
  · exact (smul_eq_zero.mp h).elim hcN (defect_ne_zero hba)
  · intro n hn hne
    by_cases hc : c n = 0
    · rw [hc, zero_smul]
    · have hle : n ≤ N := hmax n (Finset.mem_filter.mpr ⟨hn, hc⟩)
      obtain ⟨k, rfl⟩ : ∃ k, N = n + (k + 1) := ⟨N - n - 1, by omega⟩
      rw [pow_mul_pow_add hab, OneShift.defect_mul_pow_succ hab, smul_zero]

/-- The claim `m5`. The places in a matrix of size `n` are `0, …, n - 1`. -/
theorem certificate :
    -- the `e a ^ n` are linearly independent
    (∀ (K A : Type*) [Field K] [Ring A] [Algebra K A] (a b e : A), a * b = 1 → b * a ≠ 1 →
      e = 1 - b * a → LinearIndependent K fun n : ℕ => e * a ^ n) ∧
    -- one side is enough in finite dimension, in particular for square matrices
    (∀ (K A : Type*) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
      ∀ a b : A, a * b = 1 → b * a = 1) ∧
    (∀ (K : Type*) [Field K] (n : ℕ) (a b : Matrix (Fin n) (Fin n) K), a * b = 1 → b * a = 1) ∧
    -- the products of the two corners
    (∀ (K : Type*) [Field K] (n : ℕ),
      cornerD K n * cornerJ K n = diagonal (fun i => if i.1 + 1 = n then 0 else 1) ∧
      cornerJ K n * cornerD K n = diagonal (fun i => if i.1 = 0 then 0 else 1)) := by
  refine ⟨?_, fun K A _ _ _ h a b hab => ?_, fun K _ n a b hab => ?_,
    fun K _ n => ⟨corner_D_mul_J K n, corner_J_mul_D K n⟩⟩
  · rintro K A _ _ _ a b e hab hba rfl
    exact independent hab hba
  · by_contra hba
    have := (independent (K := K) hab hba).finite_of_isNoetherian
    exact not_finite ℕ
  · by_contra hba
    have := (independent (K := K) hab hba).finite_of_isNoetherian
    exact not_finite ℕ

end Arche.Developments.TheLostConstant.Claim5
