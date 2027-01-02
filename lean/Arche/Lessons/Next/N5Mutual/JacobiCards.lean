import Arche.Lessons.Next.N5Mutual.PerfectShuffle

/-! `nt.reciprocity.jacobi`, the proof by dealing `mn` cards in three ways. -/

namespace Arche.Lessons.Next.N5Mutual.JacobiCards

open Equiv Equiv.Perm Finset Shuffle PerfectShuffle

/-- Step 1: `x ↦ -x` fixes only the class `0` and exchanges the members of `(n - 1)/2` pairs. -/
lemma minus_one (n : ℕ) (o : Odd n) : jacobiSym (-1) n = (-1) ^ ((n - 1) / 2) := by
  have : NeZero n := ⟨by rintro rfl; exact absurd o (by decide)⟩
  have u : IsUnit ((-1 : ℤ) : ZMod n) := by simp
  let σ := mulBy n (-1) u
  have act (x : ZMod n) : σ x = -x := by simp [σ, mulBy_apply]
  have twice : σ ^ 2 = 1 := by
    ext x
    rw [pow_two, Perm.mul_apply, act, act, neg_neg, Perm.one_apply]
  have fixed : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, by simp [Function.mem_fixedPoints, Function.IsFixedPt, act]⟩, ?_⟩
    rintro ⟨x, hx⟩
    apply Subtype.ext
    by_contra ne
    have e : -x = x := (act x).symm.trans hx
    exact ZMod.ne_neg_self o ne e.symm
  have s := sign_of_pow_two_eq_one twice
  rw [fixed, ZMod.card] at s
  rw [← sign_mulBy n o (-1) u]
  change ((sign σ : ℤˣ) : ℤ) = _
  rw [s]
  push_cast
  rfl

section three_ways

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- `R(i, j) = ni + j`. -/
def R : ZMod m × ZMod n ≃ Fin (m * n) := place m n

/-- `C(i, j) = i + mj`. -/
def C : ZMod m × ZMod n ≃ Fin (m * n) :=
  ((prodComm _ _).trans (place n m)).trans (finCongr (Nat.mul_comm n m))

/-- `D(i, j)` is the number that has the remainders `i` modulo `m` and `j` modulo `n`. -/
def D (co : m.Coprime n) : ZMod m × ZMod n ≃ Fin (m * n) :=
  (ZMod.chineseRemainder co).symm.toEquiv.trans (ZMod.finEquiv (m * n)).symm.toEquiv

lemma R_val (x : ZMod m × ZMod n) : (R m n x).val = n * x.1.val + x.2.val :=
  (place_val m n x).trans (add_comm _ _)

lemma C_val (x : ZMod m × ZMod n) : (C m n x).val = x.1.val + m * x.2.val :=
  place_val n m x.swap

lemma D_symm (co : m.Coprime n) (k : Fin (m * n)) :
    (D m n co).symm k = ((k.val : ZMod m), (k.val : ZMod n)) := by
  change ZMod.chineseRemainder co (ZMod.finEquiv (m * n) k) = _
  rw [finEquiv_eq_cast, map_natCast]
  rfl

/-- Step 4: on the column of `j` the permutation `D⁻¹R` is `i ↦ ni + j` modulo `m`. -/
lemma columns (co : m.Coprime n) (u : IsUnit ((n : ℤ) : ZMod m)) :
    ((R m n).trans (D m n co).symm : Perm _) =
      prodCongrLeft (fun j : ZMod n => affine m n u (j.val : ZMod m)) := by
  apply Equiv.ext
  rintro ⟨i, j⟩
  change (D m n co).symm (R m n (i, j)) = (affine m n u (j.val : ZMod m) i, j)
  rw [D_symm, R_val, affine_apply]
  ext1
  · simp [add_comm]
  · simp

/-- Step 4: on the row of `i` the permutation `D⁻¹C` is `j ↦ i + mj` modulo `n`. -/
lemma rows (co : m.Coprime n) (u : IsUnit ((m : ℤ) : ZMod n)) :
    ((C m n).trans (D m n co).symm : Perm _) =
      prodCongrRight (fun i : ZMod m => affine n m u (i.val : ZMod n)) := by
  apply Equiv.ext
  rintro ⟨i, j⟩
  change (D m n co).symm (C m n (i, j)) = (i, affine n m u (i.val : ZMod n) j)
  rw [D_symm, C_val, affine_apply]
  ext1
  · simp
  · simp

lemma sign_columns (om : Odd m) (on : Odd n) (co : m.Coprime n) :
    (sign ((R m n).trans (D m n co).symm : Perm _) : ℤ) = jacobiSym n m := by
  have u := unit_of_coprime (Nat.isCoprime_iff_coprime.mpr co.symm)
  rw [columns m n co u, sign_prodCongrLeft]
  simp_rw [affine_sign om]
  rw [prod_const, card_univ, ZMod.card, sign_pow_odd on, sign_mulBy m om]

lemma sign_rows (om : Odd m) (on : Odd n) (co : m.Coprime n) :
    (sign ((C m n).trans (D m n co).symm : Perm _) : ℤ) = jacobiSym m n := by
  have u := unit_of_coprime (Nat.isCoprime_iff_coprime.mpr co)
  rw [rows m n co u, sign_prodCongrRight]
  simp_rw [affine_sign on]
  rw [prod_const, card_univ, ZMod.card, sign_pow_odd om, sign_mulBy n on]

/-- Numbers `bi + j` with `j < b` are ordered first by `i` and then by `j`. -/
lemma order {b i i' j j' : ℕ} (hj : j < b) (hj' : j' < b) :
    b * i + j < b * i' + j' ↔ i < i' ∨ i = i' ∧ j < j' := by
  rcases lt_trichotomy i i' with h | rfl | h
  · have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact ⟨fun _ => Or.inl h, fun _ => by omega⟩
  · simp
  · have := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- Step 5: the inversions are the pairs of places with `i < i'` and `j > j'`. -/
lemma inversion_iff (x y : ZMod m × ZMod n) :
    (R m n x < R m n y ∧ C m n y < C m n x) ↔ x.1.val < y.1.val ∧ y.2.val < x.2.val := by
  rw [Fin.lt_def, Fin.lt_def, R_val, R_val, C_val, C_val, add_comm y.1.val, add_comm x.1.val,
    order x.2.val_lt y.2.val_lt, order y.1.val_lt x.1.val_lt]
  omega

lemma inversion_count :
    #{x : (ZMod m × ZMod n) × (ZMod m × ZMod n) |
      R m n x.1 < R m n x.2 ∧ C m n x.2 < C m n x.1} =
      (m * (m - 1) / 2) * (n * (n - 1) / 2) := by
  rw [← pairs m, ← pairs n, ← card_product]
  let e := (ZMod.finEquiv m).symm.toEquiv
  let f := (ZMod.finEquiv n).symm.toEquiv
  refine card_equiv ((prodProdProdComm _ _ _ _).trans
    ((e.prodCongr e).prodCongr ((prodComm _ _).trans (f.prodCongr f)))) ?_
  rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩
  rw [mem_filter, mem_product, mem_filter, mem_filter, inversion_iff]
  simp only [mem_univ, true_and]
  change _ ↔ ((ZMod.finEquiv m).symm i).val < ((ZMod.finEquiv m).symm i').val ∧
    ((ZMod.finEquiv n).symm j').val < ((ZMod.finEquiv n).symm j).val
  simp only [finEquiv_symm_val]

omit [NeZero m] in
lemma half_pairs (o : Odd m) : m * (m - 1) / 2 = m * ((m - 1) / 2) := by
  have := Nat.odd_iff.mp o
  exact Nat.mul_div_assoc _ (by omega)

/-- Step 5: the sign of `R⁻¹C`. -/
lemma sign_swap (om : Odd m) (on : Odd n) :
    (sign ((C m n).trans (R m n).symm : Perm _) : ℤ) = (-1) ^ ((m - 1) / 2 * ((n - 1) / 2)) := by
  rw [sign_by_inversions, inversion_count, half_pairs m om, half_pairs n on, mul_mul_mul_comm,
    pow_mul, (om.mul on).neg_one_pow]
  push_cast
  rfl

end three_ways

/-- Step 6: take signs in `D⁻¹C = (D⁻¹R)(R⁻¹C)`. -/
lemma exchange (m n : ℕ) (om : Odd m) (on : Odd n) (co : m.Coprime n) :
    jacobiSym m n * jacobiSym n m = (-1) ^ ((m - 1) / 2 * ((n - 1) / 2)) := by
  have : NeZero m := ⟨by rintro rfl; exact absurd om (by decide)⟩
  have : NeZero n := ⟨by rintro rfl; exact absurd on (by decide)⟩
  have comp : ((C m n).trans (D m n co).symm : Perm _) =
      ((R m n).trans (D m n co).symm : Perm _) * ((C m n).trans (R m n).symm : Perm _) := by
    ext1 x
    simp
  have s := congrArg (fun σ => ((sign σ : ℤˣ) : ℤ)) comp
  simp only [map_mul, Units.val_mul] at s
  rw [sign_rows m n om on co, sign_columns m n om on co, sign_swap m n om on] at s
  have square : jacobiSym n m * jacobiSym n m = 1 := by
    rw [← sign_columns m n om on co, ← Units.val_mul, Int.units_mul_self]
    rfl
  rw [s, mul_right_comm, square, one_mul]

/-- The two values of `(-1)^((n²-1)/8)`. -/
lemma eighth (n : ℕ) :
    (n % 8 = 1 ∨ n % 8 = 7 → (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) = 1) ∧
    (n % 8 = 3 ∨ n % 8 = 5 → (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) = -1) := by
  have split (r : ℕ) (h : n % 8 = r) : n ^ 2 = 8 * (2 * (4 * (n / 8) ^ 2 + n / 8 * r)) + r ^ 2 := by
    conv_lhs => rw [← Nat.div_add_mod n 8, h]
    ring
  constructor
  · rintro (h | h) <;> have e := split _ h <;> apply Even.neg_one_pow <;>
      rw [Nat.even_iff] <;> omega
  · rintro (h | h) <;> have e := split _ h <;> apply Odd.neg_one_pow <;>
      rw [Nat.odd_iff] <;> omega

/-- nt.reciprocity.jacobi.proof-dealing-cards. The two supplements and the law of reciprocity for
the Jacobi symbol, from the signs of permutations. -/
theorem laws (m n : ℕ) (om : Odd m) (on : Odd n) :
    -- (a)
    jacobiSym (-1) n = (-1) ^ ((n - 1) / 2) ∧
    -- (b)
    (jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8) ∧
      (n % 8 = 1 ∨ n % 8 = 7 → jacobiSym 2 n = 1) ∧
      (n % 8 = 3 ∨ n % 8 = 5 → jacobiSym 2 n = -1)) ∧
    -- (c)
    (m.Coprime n →
      jacobiSym m n * jacobiSym n m = (-1) ^ ((m - 1) / 2 * ((n - 1) / 2))) ∧
    -- the modulus 1 and the symbols of 1
    (∀ a : ℤ, jacobiSym a 1 = 1) ∧ jacobiSym 1 n = 1 := by
  have two := perfectShuffle.2 n on
  exact ⟨minus_one n on, ⟨two, fun h => two.trans ((eighth n).1 h),
    fun h => two.trans ((eighth n).2 h)⟩, exchange m n om on, jacobiSym.one_right,
    jacobiSym.one_left n⟩

end Arche.Lessons.Next.N5Mutual.JacobiCards
