import Arche.Lessons.Next.N3Finite.SharedA

/-!
# Two descriptions of nine elements
-/

namespace Arche.Lessons.Next.N3Finite.Nine

open Polynomial Arche.Lessons.Next.N3Finite.SharedA

instance three_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The numbers `a + b i` with residues `a`, `b` modulo `3` and `i ^ 2 = -1`. -/
abbrev K : Type := AdjoinRoot (X ^ 2 + 1 : (ZMod 3)[X])

/-- `𝔽₃[Y]/(Y ^ 2 - Y - 1)`. -/
abbrev E : Type := AdjoinRoot (X ^ 2 - X - 1 : (ZMod 3)[X])

/-- The number `i`. -/
noncomputable abbrev i : K := AdjoinRoot.root _

/-- The class of `Y`. -/
noncomputable abbrev y : E := AdjoinRoot.root _

lemma degK : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!

lemma degE : (X ^ 2 - X - 1 : (ZMod 3)[X]).natDegree = 2 := by compute_degree!

lemma squares : ∀ x : ZMod 3, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide

/-- Step 1. The squares are `0` and `1`, so `X ^ 2 + 1` has no root. -/
lemma irreducibleK : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  refine irreducible_of_no_root (by rw [degK]) (by rw [degK]; norm_num) fun x => ?_
  simp only [eval_add, eval_pow, eval_X, eval_one]
  rcases squares x with h | h <;> rw [h] <;> decide

noncomputable instance fieldK : Field K :=
  haveI : Fact (Irreducible (X ^ 2 + 1 : (ZMod 3)[X])) := ⟨irreducibleK⟩
  AdjoinRoot.instField

lemma three : (3 : K) = 0 := by
  have := congrArg (AdjoinRoot.of (X ^ 2 + 1 : (ZMod 3)[X])) (show (3 : ZMod 3) = 0 by decide)
  simpa only [map_ofNat, map_zero] using this

lemma i_sq : i ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : (ZMod 3)[X])
  simp only [eval₂_add, eval₂_X_pow, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Step 2. Add `1` to `y ^ 2 + 2 y = 1` to get `(y + 1) ^ 2 = -1 = i ^ 2`. -/
lemma solutions (z : K) : z ^ 2 = z + 1 ↔ z = 2 + i ∨ z = 2 + 2 * i := by
  have square : z ^ 2 = z + 1 ↔ (z + 1) ^ 2 = i ^ 2 := by
    rw [i_sq]
    constructor <;> intro h
    · linear_combination h + (z + 1) * three
    · linear_combination h - (z + 1) * three
  rw [square, sq_eq_sq_iff_eq_or_eq_neg]
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · linear_combination h - three
  · linear_combination h + three
  · linear_combination h - (1 + i) * three
  · linear_combination h + (1 + i) * three

lemma one_ne_neg : (1 : K) ≠ -1 := fun h => one_ne_zero (α := K) (by linear_combination three - h)

lemma different : (2 + i : K) ≠ 2 + 2 * i := fun h => by
  have h0 : i = 0 := by linear_combination -h
  have := i_sq
  rw [h0] at this
  exact one_ne_zero (α := K) (by linear_combination this)

/-- Neither solution lies in `𝔽₃`. -/
lemma outside (c : ZMod 3) : ¬ (AdjoinRoot.of _ c : K) ^ 2 = AdjoinRoot.of _ c + 1 := fun h => by
  have unique {d : ZMod 3 × ZMod 3} := (coordinates degK (AdjoinRoot.of _ c : K)).unique
    (y₁ := (c, 0)) (y₂ := d) (by simp)
  have two : AdjoinRoot.of (X ^ 2 + 1 : (ZMod 3)[X]) 2 = 2 := map_ofNat _ 2
  rcases (solutions _).mp h with h | h
  · exact absurd (congrArg Prod.snd (unique (d := (2, 1)) (by simpa [two] using h)))
      (show (0 : ZMod 3) ≠ 1 by decide)
  · exact absurd (congrArg Prod.snd (unique (d := (2, 2)) (by simpa [two] using h)))
      (show (0 : ZMod 3) ≠ 2 by decide)

/-- So `Y ^ 2 - Y - 1` has no root in `𝔽₃`. -/
lemma irreducibleE : Irreducible (X ^ 2 - X - 1 : (ZMod 3)[X]) := by
  refine irreducible_of_no_root (by rw [degE]) (by rw [degE]; norm_num) fun x h => outside x ?_
  simp only [eval_sub, eval_pow, eval_X, eval_one] at h
  have h' : x ^ 2 = x + 1 := by linear_combination h
  rw [← map_pow, h', map_add, map_one]

/-- Step 3. Each of the two solutions belongs to exactly one isomorphism. -/
lemma isomorphism {z : K} (hz : z ^ 2 = z + 1) : ∃! e : E ≃+* K, e y = z :=
  iso irreducibleE irreducibleK (degE.trans degK.symm) z (by
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]; linear_combination hz)

lemma image (e : E ≃+* K) : e y ^ 2 = e y + 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - X - 1 : (ZMod 3)[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one] at h
  have h' : y ^ 2 = y + 1 := by linear_combination h
  rw [← map_pow, h', map_add, map_one]

/-- Step 4. `y ^ 4 = (y + 1) ^ 2 = -1`, so the order divides `8` but not `4`. -/
lemma order_eight {z : K} (hz : z ^ 2 = z + 1) : orderOf z = 8 := by
  have h4 : z ^ 4 = -1 := by
    linear_combination (z ^ 2 + z + 1) * hz + hz + (z + 1) * three
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 2)
    (by norm_num; rw [h4]; exact one_ne_neg.symm)
    (by norm_num; linear_combination (z ^ 4 - 1) * h4)

lemma order_four : orderOf i = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1)
    (by rw [pow_one, i_sq]; exact one_ne_neg.symm)
    (by norm_num; linear_combination (i ^ 2 - 1) * i_sq)

lemma least {z : K} {k : ℕ} (hk : 0 < k) (h : orderOf z = k) :
    IsLeast {k : ℕ | 1 ≤ k ∧ z ^ k = 1} k :=
  ⟨⟨hk, h ▸ pow_orderOf_eq_one z⟩, fun _ hm => h ▸ orderOf_le_of_pow_eq_one hm.1 hm.2⟩

/-- `x.fld.power.nine.solution`. All four parts. -/
theorem solution :
    -- (a) `X ^ 2 + 1` has no root; the `a + b i` form a field with `9` elements
    ((∀ x : ZMod 3, x ^ 2 + 1 ≠ 0) ∧ i ^ 2 = -1 ∧
      (∀ z : K, ∃! c : ZMod 3 × ZMod 3, z = AdjoinRoot.of _ c.1 + AdjoinRoot.of _ c.2 * i) ∧
      IsField K ∧ Nat.card K = 9) ∧
    -- (b) the solutions of `y ^ 2 = y + 1`
    ((∀ z : K, z ^ 2 = z + 1 ↔ z = 2 + i ∨ z = 2 + 2 * i) ∧ (2 + i : K) ≠ 2 + 2 * i) ∧
    -- (c) `E` is a field with `9` elements, and there are exactly two isomorphisms
    (IsField E ∧ Nat.card E = 9 ∧
      ∃ σ τ : E ≃+* K, σ y = 2 + i ∧ τ y = 2 + 2 * i ∧ σ ≠ τ ∧ ∀ e : E ≃+* K, e = σ ∨ e = τ) ∧
    -- (d) the smallest exponents
    ((∀ z : K, z ^ 2 = z + 1 → IsLeast {k : ℕ | 1 ≤ k ∧ z ^ k = 1} 8) ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ i ^ k = 1} 4) := by
  have : Fact (Irreducible (X ^ 2 - X - 1 : (ZMod 3)[X])) := ⟨irreducibleE⟩
  refine ⟨⟨fun x => ?_, i_sq, coordinates degK, Field.toIsField K, ?_⟩, ⟨solutions, different⟩,
    ⟨Field.toIsField E, ?_, ?_⟩,
    fun z hz => least (by norm_num) (order_eight hz), least (by norm_num) order_four⟩
  · rcases squares x with h | h <;> rw [h] <;> decide
  · rw [card irreducibleK, degK]; norm_num
  · rw [card irreducibleE, degE]; norm_num
  · obtain ⟨σ, hσ, uσ⟩ := isomorphism ((solutions _).mpr (Or.inl rfl))
    obtain ⟨τ, hτ, uτ⟩ := isomorphism ((solutions _).mpr (Or.inr rfl))
    refine ⟨σ, τ, hσ, hτ, fun h => different ?_, fun e => ?_⟩
    · rw [← hσ, ← hτ, h]
    · exact ((solutions _).mp (image e)).imp (uσ e) (uτ e)

end Arche.Lessons.Next.N3Finite.Nine
