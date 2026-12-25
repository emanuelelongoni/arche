import Arche.Lessons.First.W2Sequences.Splice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace Arche.Developments.LockAndCounter.Claim4

open Arche.Lessons.First.W2Sequences.Ends Arche.Lessons.First.W2Sequences.Splice Finset Module

/-!
Certificate for the claim `m4` of `dev.mod.sequences.short.lock-and-counter`, stated in the section
"Long sequences are chains of short ones", after the words "For vector spaces the same is true with
dimensions". That sentence is proved too. The indices of a long sequence are as in `Claim3`.
-/

/-- `dim V - dim W = dim ker f - dim W/f(V)`. -/
theorem index {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W) :
    (finrank K V : ℤ) - finrank K W =
      finrank K (LinearMap.ker f) - finrank K (W ⧸ LinearMap.range f) := by
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range f).finrank_quotient_add_finrank
  omega

/-- The dimensions at the odd places and at the even places have the same sum. -/
theorem dimensions {K : Type*} [Field K] (M : ℕ → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K (M i)] (f : ∀ i, M i →ₗ[K] M (i + 1)) (n : ℕ) [Subsingleton (M 0)]
    [Subsingleton (M (n + 1))] (h : ExactSeq M f n)
    (fin : ∀ i, 1 ≤ i → i ≤ n → FiniteDimensional K (M i)) :
    ∑ i ∈ Icc 1 n with Odd i, finrank K (M i) = ∑ i ∈ Icc 1 n with Even i, finrank K (M i) := by
  -- the alternating sum up to `k` is, up to sign, the dimension of the image of `f k`
  have key : ∀ k ≤ n, ((∑ i ∈ Icc 1 k with Odd i, finrank K (M i) : ℕ) : ℤ) -
      (∑ i ∈ Icc 1 k with Even i, finrank K (M i) : ℕ) =
        (if Odd k then 1 else -1) * (finrank K (LinearMap.range (f k)) : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : LinearMap.range (f 0) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x 0, map_zero]
      simp [this]
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      have := fin (k + 1) (by omega) hk
      have r := (f (k + 1)).finrank_range_add_finrank_ker
      have e : LinearMap.range (f k) = LinearMap.ker (f (k + 1)) := h k (by omega)
      rw [← e] at r
      have ins : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) :=
        (insert_Icc_right_eq_Icc_add_one (by omega)).symm
      have new : ∀ p : ℕ → Prop, ∀ [DecidablePred p], k + 1 ∉ (Icc 1 k).filter p := by simp
      rw [ins, filter_insert, filter_insert]
      by_cases o : Odd k
      · have h1 : ¬ Odd (k + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr o
        have h2 : Even (k + 1) := Nat.not_odd_iff_even.mp h1
        simp only [o, h1, h2, ite_true, ite_false, sum_insert (new _)] at ih ⊢
        omega
      · have h1 : Odd (k + 1) := Nat.odd_add_one.mpr o
        have h2 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr h1
        simp only [o, h1, h2, ite_true, ite_false, sum_insert (new _)] at ih ⊢
        omega
  have last : LinearMap.range (f n) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ _ => Subsingleton.elim _ _
  have := key n le_rfl
  rw [last, finrank_bot] at this
  simp only [Nat.cast_zero, mul_zero] at this
  omega

/-- The claim `m4`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      [FiniteDimensional K V] [FiniteDimensional K W] (f : V →ₗ[K] W),
      -- `0 → ker f → V → W → W/f(V) → 0` is exact at all four places
      (ExactAt (fromZero K (LinearMap.ker f)) (LinearMap.ker f).subtype ∧
        ExactAt (LinearMap.ker f).subtype f ∧ ExactAt f (LinearMap.range f).mkQ ∧
        ExactAt (LinearMap.range f).mkQ (toZero K (W ⧸ LinearMap.range f))) ∧
      -- `dim V - dim W = dim ker f - dim W/f(V)`
      (finrank K V : ℤ) - finrank K W =
        finrank K (LinearMap.ker f) - finrank K (W ⧸ LinearMap.range f)) ∧
    -- in an exact sequence `0 → M_1 → ⋯ → M_n → 0` of spaces of finite dimension the dimensions at
    -- the odd places and at the even places have the same sum
    (∀ (M : ℕ → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
      (f : ∀ i, M i →ₗ[K] M (i + 1)) (n : ℕ), Subsingleton (M 0) → Subsingleton (M (n + 1)) →
      ExactSeq M f n → (∀ i, 1 ≤ i → i ≤ n → FiniteDimensional K (M i)) →
      ∑ i ∈ Icc 1 n with Odd i, finrank K (M i) =
        ∑ i ∈ Icc 1 n with Even i, finrank K (M i)) :=
  ⟨fun _ _ _ _ _ _ _ _ f => ⟨kernel_cokernel f, index f⟩,
    fun M _ _ f n _ _ h fin => dimensions M f n h fin⟩

end Arche.Developments.LockAndCounter.Claim4
