import Mathlib

set_option autoImplicit false

open Pointwise MulOpposite

namespace Arche.Drills.Items.ReadingShare

/-!
Certificates for the drills with purpose `what-a-coset-shares` of
`library/drills/dev.grp.cosets.lagrange.equal-cosets.yaml` and
`library/drills/grp.cosets.coset-equality.yaml`.

The left coset `aH` is `a • (H : Set G)`, in additive writing `a +ᵥ (H : Set G)`, and the right coset
`Ha` is `op a • (H : Set G)`. A wrong option is refuted as an equivalent of the equality of cosets.
-/

section determinant

/-- Invertible `2 × 2` real matrices. -/
abbrev GL2 := GL (Fin 2) ℝ

/-- The matrices of determinant 1. -/
def SL : Subgroup GL2 where
  carrier := {A | (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Units.val_mul, Matrix.det_mul, hA, hB, one_mul]
  inv_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hA, Ring.inverse_one]

theorem mem_SL (A : GL2) : A ∈ SL ↔ (A : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := Iff.rfl

theorem det_inv_mul (A B : GL2) :
    ((A⁻¹ * B : GL2) : Matrix (Fin 2) (Fin 2) ℝ).det =
      (B : Matrix (Fin 2) (Fin 2) ℝ).det / (A : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [Units.val_mul, Matrix.det_mul, Matrix.coe_units_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', div_eq_inv_mul]

theorem det_ne (A : GL2) : (A : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero

theorem SL_iff (A B : GL2) : A • (SL : Set GL2) = B • (SL : Set GL2) ↔
    (A : Matrix (Fin 2) (Fin 2) ℝ).det = (B : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [leftCoset_eq_iff, mem_SL, det_inv_mul, div_eq_one_iff_eq (det_ne A), eq_comm]

/-- `diag(-1, 1)`, `diag(2, 1)`, the exchange of the two columns, and a shear. -/
noncomputable def D₁ : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by simp)
noncomputable def D₂ : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1] (by simp)
noncomputable def P : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp)
noncomputable def U : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by simp)
noncomputable def V : GL2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp)

theorem D₁_val : (D₁ : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] := rfl
theorem D₂_val : (D₂ : Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1] := rfl
theorem P_val : (P : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] := rfl
theorem U_val : (U : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 1; 0, 1] := rfl
theorem V_val : (V : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 1, 1] := rfl

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/share-determinant`. `AH = BH` exactly when the
determinants agree. Commuting is neither necessary nor sufficient; having the same columns up to
order, and `det A = ± det B`, are not sufficient. Exchanging the columns changes the sign of the
determinant, `-A` has the determinant of `A`, and negating one column negates the determinant. -/
theorem share_determinant :
    (∀ A B : GL2, A • (SL : Set GL2) = B • (SL : Set GL2) ↔
      (A : Matrix (Fin 2) (Fin 2) ℝ).det = (B : Matrix (Fin 2) (Fin 2) ℝ).det) ∧
    (∀ A B : GL2, ((A⁻¹ * B : GL2) : Matrix (Fin 2) (Fin 2) ℝ).det =
      (B : Matrix (Fin 2) (Fin 2) ℝ).det / (A : Matrix (Fin 2) (Fin 2) ℝ).det) ∧
    (∃ A B : GL2, A * B = B * A ∧ A • (SL : Set GL2) ≠ B • (SL : Set GL2)) ∧
    (∃ A B : GL2, A * B ≠ B * A ∧ A • (SL : Set GL2) = B • (SL : Set GL2)) ∧
    (∃ A B : GL2, (∃ σ : Equiv.Perm (Fin 2), ∀ i j,
        (B : Matrix (Fin 2) (Fin 2) ℝ) i j = (A : Matrix (Fin 2) (Fin 2) ℝ) i (σ j)) ∧
      A • (SL : Set GL2) ≠ B • (SL : Set GL2)) ∧
    (∃ A B : GL2, ((A : Matrix (Fin 2) (Fin 2) ℝ).det = (B : Matrix (Fin 2) (Fin 2) ℝ).det ∨
        (A : Matrix (Fin 2) (Fin 2) ℝ).det = -(B : Matrix (Fin 2) (Fin 2) ℝ).det) ∧
      A • (SL : Set GL2) ≠ B • (SL : Set GL2)) ∧
    (∀ a b c d : ℝ, (!![b, a; d, c] : Matrix (Fin 2) (Fin 2) ℝ).det = -(!![a, b; c, d]).det ∧
      (-!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = (!![a, b; c, d]).det ∧
      (!![-a, b; -c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = -(!![a, b; c, d]).det ∧
      (!![a, -b; c, -d] : Matrix (Fin 2) (Fin 2) ℝ).det = -(!![a, b; c, d]).det) := by
  refine ⟨SL_iff, det_inv_mul, ⟨1, D₂, by simp, ?_⟩, ⟨U, V, ?_, ?_⟩,
    ⟨1, P, ⟨Equiv.swap 0 1, ?_⟩, ?_⟩, ⟨1, D₁, Or.inr ?_, ?_⟩, ?_⟩
  · rw [Ne, SL_iff, D₂_val]; norm_num
  · intro h
    have := congrArg (fun A : GL2 => (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp [U_val, V_val] at this
  · rw [SL_iff, U_val, V_val]; norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [P_val]
  · rw [Ne, SL_iff, P_val]; norm_num
  · rw [D₁_val]; norm_num
  · rw [Ne, SL_iff, D₁_val]; norm_num
  · intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two] <;> ring

end determinant

section fraction

/-- `ℤ` and `ℚ` as subgroups of `ℝ`. -/
noncomputable abbrev Zr : AddSubgroup ℝ := (Int.castAddHom ℝ).range
noncomputable abbrev Qr : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

theorem Zr_iff (x y : ℝ) : x +ᵥ (Zr : Set ℝ) = y +ᵥ (Zr : Set ℝ) ↔ ∃ n : ℤ, (n : ℝ) = -x + y := by
  rw [leftAddCoset_eq_iff]; rfl

/-- The digit number `k` (from 0) after the point of a positive real number, in the expansion that
does not end in nines. -/
noncomputable def digit (x : ℝ) (k : ℕ) : ℤ := ⌊x * 10 ^ (k + 1)⌋ % 10

theorem floor_step (x : ℝ) (k : ℕ) :
    ⌊x * 10 ^ (k + 1)⌋ = 10 * ⌊x * 10 ^ k⌋ + digit x k := by
  have h : ⌊x * 10 ^ k⌋ = ⌊x * 10 ^ (k + 1)⌋ / 10 := by
    have := Int.floor_div_natCast (x * 10 ^ (k + 1)) 10
    rw [show x * 10 ^ (k + 1) / ((10 : ℕ) : ℝ) = x * 10 ^ k by push_cast; rw [pow_succ]; ring] at this
    exact_mod_cast this
  rw [h, digit]; omega

theorem digits_iff (x y : ℝ) : (∀ k, digit x k = digit y k) ↔ ∃ n : ℤ, (n : ℝ) = -x + y := by
  constructor
  · intro h
    refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
    have hk : ∀ k : ℕ, ⌊y * 10 ^ k⌋ - ⌊x * 10 ^ k⌋ = 10 ^ k * (⌊y⌋ - ⌊x⌋) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [floor_step, floor_step, h k, pow_succ]; linarith
    by_contra hne
    set d : ℝ := -x + y - ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) with hd
    have hd0 : 0 < |d| := abs_pos.2 (fun e => hne (by linarith))
    obtain ⟨k, hk1⟩ := pow_unbounded_of_one_lt (1 / |d|) (by norm_num : (1 : ℝ) < 10)
    have hc : ((⌊y * 10 ^ k⌋ : ℤ) : ℝ) - ⌊x * 10 ^ k⌋ = 10 ^ k * ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by
      exact_mod_cast hk k
    have b1 := Int.floor_le (x * 10 ^ k)
    have b2 := Int.lt_floor_add_one (x * 10 ^ k)
    have b3 := Int.floor_le (y * 10 ^ k)
    have b4 := Int.lt_floor_add_one (y * 10 ^ k)
    have hlt : |d * 10 ^ k| < 1 := by
      have e : d * 10 ^ k = y * 10 ^ k - x * 10 ^ k - 10 ^ k * ((⌊y⌋ - ⌊x⌋ : ℤ) : ℝ) := by
        rw [hd]; ring
      rw [abs_lt, e]; constructor <;> linarith
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ k)] at hlt
    rw [div_lt_iff₀ hd0] at hk1
    linarith
  · rintro ⟨n, hn⟩ k
    have : y * 10 ^ (k + 1) = x * 10 ^ (k + 1) + ((n * 10 ^ (k + 1) : ℤ) : ℝ) := by
      push_cast; rw [hn]; ring
    rw [digit, digit, this, Int.floor_add_intCast,
      show n * 10 ^ (k + 1) = n * 10 ^ k * 10 by rw [pow_succ]; ring]
    omega

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/share-fraction`. `x + ℤ = y + ℤ` exactly when `y - x`
is a whole number, that is when the fractional parts agree; and for positive `x`, `y` exactly when
all the digits after the point agree. `0.2, 0.7` and `0.9, 1.1` refute the first two options, and a
rational difference is the criterion for `ℚ` and not for `ℤ`. -/
theorem share_fraction :
    (∀ x y : ℝ, x +ᵥ (Zr : Set ℝ) = y +ᵥ (Zr : Set ℝ) ↔ ∃ n : ℤ, (n : ℝ) = -x + y) ∧
    (∀ x y : ℝ, x +ᵥ (Zr : Set ℝ) = y +ᵥ (Zr : Set ℝ) ↔ Int.fract x = Int.fract y) ∧
    (∀ x y : ℝ, 0 < x → 0 < y →
      (x +ᵥ (Zr : Set ℝ) = y +ᵥ (Zr : Set ℝ) ↔ ∀ k, digit x k = digit y k)) ∧
    ((∃ n : ℤ, (n : ℝ) < 0.2 ∧ (0.2 : ℝ) < n + 1 ∧ (n : ℝ) < 0.7 ∧ (0.7 : ℝ) < n + 1) ∧
      (0.2 : ℝ) +ᵥ (Zr : Set ℝ) ≠ (0.7 : ℝ) +ᵥ (Zr : Set ℝ)) ∧
    (round (0.9 : ℝ) = round (1.1 : ℝ) ∧
      (0.9 : ℝ) +ᵥ (Zr : Set ℝ) ≠ (1.1 : ℝ) +ᵥ (Zr : Set ℝ)) ∧
    (∀ x y : ℝ, x +ᵥ (Qr : Set ℝ) = y +ᵥ (Qr : Set ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x - y) ∧
    ((∃ q : ℚ, (q : ℝ) = 0.2 - 0.7) ∧
      (0.2 : ℝ) +ᵥ (Zr : Set ℝ) ≠ (0.7 : ℝ) +ᵥ (Zr : Set ℝ)) := by
  have n1 : (0.2 : ℝ) +ᵥ (Zr : Set ℝ) ≠ (0.7 : ℝ) +ᵥ (Zr : Set ℝ) := by
    rw [Ne, Zr_iff]
    rintro ⟨n, hn⟩
    have h1 : (0 : ℝ) < n := by rw [hn]; norm_num
    have h2 : (n : ℝ) < 1 := by rw [hn]; norm_num
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  refine ⟨Zr_iff, fun x y => ?_, fun x y _ _ => by rw [Zr_iff, digits_iff],
    ⟨⟨0, by norm_num, by norm_num, by norm_num, by norm_num⟩, n1⟩, ⟨?_, ?_⟩, fun x y => ?_,
    ⟨-1 / 2, by norm_num⟩, n1⟩
  · rw [Zr_iff, eq_comm (a := Int.fract x), Int.fract_eq_fract]
    exact exists_congr fun n => by constructor <;> intro h <;> linarith
  · have r1 : round (0.9 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
    have r2 : round (1.1 : ℝ) = 1 := by rw [round_eq, Int.floor_eq_iff]; norm_num
    rw [r1, r2]
  · rw [Ne, Zr_iff]
    rintro ⟨n, hn⟩
    have h1 : (0 : ℝ) < n := by rw [hn]; norm_num
    have h2 : (n : ℝ) < 1 := by rw [hn]; norm_num
    have h1' : 0 < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega
  · rw [leftAddCoset_eq_iff]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      have : (q : ℝ) = -x + y := hq
      push_cast; linarith
    · rintro ⟨q, hq⟩
      refine ⟨-q, ?_⟩
      show ((-q : ℚ) : ℝ) = -x + y
      push_cast; linarith

end fraction

section four

/-- `S₄`; the point 4 is `3`. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- The permutations with `h(4) = 4`. -/
abbrev Fix4 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

theorem mem_Fix4 (h : S4) : h ∈ Fix4 ↔ h 3 = 3 := Iff.rfl

theorem Fix4_iff (a b : S4) : a • (Fix4 : Set S4) = b • (Fix4 : Set S4) ↔ a 3 = b 3 := by
  rw [leftCoset_eq_iff, mem_Fix4, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm]

theorem Fix4_right_iff (a b : S4) :
    op a • (Fix4 : Set S4) = op b • (Fix4 : Set S4) ↔ a⁻¹ 3 = b⁻¹ 3 := by
  rw [rightCoset_eq_iff, mem_Fix4, Equiv.Perm.mul_apply, ← Equiv.Perm.eq_inv_iff_eq]

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/share-where-four-goes`. `aH = bH` exactly when
`a(4) = b(4)`. That `a` and `b` send the same number to 4 is the test `ab⁻¹ ∈ H`, which describes the
right cosets, and is not equivalent. Moving the same numbers does not suffice, and is not needed.
Having the same parity is the criterion for `A₄`, and is not equivalent. There are four cosets, and
every number is `a(4)` for some `a`. -/
theorem share_where_four_goes :
    (∀ a b : S4, a • (Fix4 : Set S4) = b • (Fix4 : Set S4) ↔ a 3 = b 3) ∧
    (∀ a b : S4, (a⁻¹ * b) 3 = 3 ↔ b 3 = a 3) ∧
    (∀ a b : S4, ((∃ i, a i = 3 ∧ b i = 3) ↔ a⁻¹ 3 = b⁻¹ 3) ∧ (a⁻¹ 3 = b⁻¹ 3 ↔ a * b⁻¹ ∈ Fix4) ∧
      (a⁻¹ 3 = b⁻¹ 3 ↔ op a • (Fix4 : Set S4) = op b • (Fix4 : Set S4))) ∧
    (∃ a b : S4, (∃ i, a i = 3 ∧ b i = 3) ∧ a • (Fix4 : Set S4) ≠ b • (Fix4 : Set S4)) ∧
    (∃ a b : S4, (∀ i, a i ≠ i ↔ b i ≠ i) ∧ a • (Fix4 : Set S4) ≠ b • (Fix4 : Set S4)) ∧
    (∃ a b : S4, (¬ ∀ i, a i ≠ i ↔ b i ≠ i) ∧ a • (Fix4 : Set S4) = b • (Fix4 : Set S4)) ∧
    (∀ a b : S4, a • (alternatingGroup (Fin 4) : Set S4) = b • (alternatingGroup (Fin 4) : Set S4) ↔
      Equiv.Perm.sign a = Equiv.Perm.sign b) ∧
    (∃ a b : S4, Equiv.Perm.sign a = Equiv.Perm.sign b ∧
      a • (Fix4 : Set S4) ≠ b • (Fix4 : Set S4)) ∧
    Fix4.index = 4 ∧ (∀ i : Fin 4, ∃ a : S4, a 3 = i) := by
  have sur : ∀ i : Fin 4, ∃ a : S4, a 3 = i := fun i => ⟨Equiv.swap 3 i, by simp⟩
  refine ⟨Fix4_iff, fun a b => ?_, fun a b => ⟨?_, ?_, (Fix4_right_iff a b).symm⟩,
    ⟨c[2, 3], c[2, 3, 1], ⟨2, by decide⟩, ?_⟩, ⟨c[0, 1, 2, 3], c[0, 2, 3, 1], by decide, ?_⟩,
    ⟨1, c[0, 1], by decide, ?_⟩, fun a b => ?_, ⟨1, c[1, 2, 3], by decide, ?_⟩, ?_, sur⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  · constructor
    · rintro ⟨i, ha, hb⟩
      rw [Equiv.Perm.inv_eq_iff_eq.2 ha.symm, Equiv.Perm.inv_eq_iff_eq.2 hb.symm]
    · intro h
      exact ⟨a⁻¹ 3, by simp, by rw [h]; simp⟩
  · rw [mem_Fix4, Equiv.Perm.mul_apply]
    constructor
    · intro h; rw [← h]; simp
    · intro h; exact Equiv.Perm.inv_eq_iff_eq.2 h.symm
  · rw [Ne, Fix4_iff]; decide
  · rw [Ne, Fix4_iff]; decide
  · rw [Fix4_iff]; decide
  · rw [leftCoset_eq_iff, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, inv_mul_eq_one]
  · rw [Ne, Fix4_iff]; decide
  · rw [MulAction.index_stabilizer_of_transitive]; simp

end four

section plane

/-- The line `y = 2x` in the plane. -/
def Line : AddSubgroup (ℝ × ℝ) where
  carrier := {v | v.2 = 2 * v.1}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at hv hw ⊢
    linarith
  neg_mem' := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at hv ⊢
    linarith

theorem mem_Line (v : ℝ × ℝ) : v ∈ Line ↔ v.2 = 2 * v.1 := Iff.rfl

theorem Line_iff (v w : ℝ × ℝ) : v +ᵥ (Line : Set (ℝ × ℝ)) = w +ᵥ (Line : Set (ℝ × ℝ)) ↔
    v.2 - 2 * v.1 = w.2 - 2 * w.1 := by
  rw [leftAddCoset_eq_iff, mem_Line]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  constructor <;> intro h <;> linarith

/-- Drill `dev.grp.cosets.lagrange.equal-cosets/share-parallel-lines`. `v + H = w + H` exactly when
`y - 2x` takes the same value at `v` and `w`, and `v + H` is the line through `v` parallel to `H`.
Equal length does not suffice (and is not needed); if both are on `H`, both cosets are `H`, but two
points off `H` may give equal cosets; `(1, 0)` and its multiple `(2, 0)` give different ones. -/
theorem share_parallel_lines :
    (∀ v w : ℝ × ℝ, v +ᵥ (Line : Set (ℝ × ℝ)) = w +ᵥ (Line : Set (ℝ × ℝ)) ↔
      v.2 - 2 * v.1 = w.2 - 2 * w.1) ∧
    (∀ v w : ℝ × ℝ, w - v ∈ Line ↔ v.2 - 2 * v.1 = w.2 - 2 * w.1) ∧
    (∀ v : ℝ × ℝ, v +ᵥ (Line : Set (ℝ × ℝ)) = {p | p.2 = 2 * p.1 + (v.2 - 2 * v.1)}) ∧
    (∃ v w : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) = √(w.1 ^ 2 + w.2 ^ 2) ∧
      v +ᵥ (Line : Set (ℝ × ℝ)) ≠ w +ᵥ (Line : Set (ℝ × ℝ))) ∧
    (∃ v w : ℝ × ℝ, √(v.1 ^ 2 + v.2 ^ 2) ≠ √(w.1 ^ 2 + w.2 ^ 2) ∧
      v +ᵥ (Line : Set (ℝ × ℝ)) = w +ᵥ (Line : Set (ℝ × ℝ))) ∧
    (∀ v ∈ Line, v +ᵥ (Line : Set (ℝ × ℝ)) = Line) ∧
    (∃ v w : ℝ × ℝ, v ∉ Line ∧ w ∉ Line ∧ v ≠ w ∧
      v +ᵥ (Line : Set (ℝ × ℝ)) = w +ᵥ (Line : Set (ℝ × ℝ))) ∧
    ((2, 0) = (2 : ℝ) • ((1, 0) : ℝ × ℝ) ∧ ((2, 0) : ℝ × ℝ) - (1, 0) = (1, 0) ∧
      ((1, 0) : ℝ × ℝ) +ᵥ (Line : Set (ℝ × ℝ)) ≠ ((2, 0) : ℝ × ℝ) +ᵥ (Line : Set (ℝ × ℝ))) := by
  refine ⟨Line_iff, fun v w => ?_, fun v => ?_, ⟨(1, 0), (-1, 0), by norm_num, ?_⟩,
    ⟨(0, 0), (1, 2), ?_, ?_⟩, fun v hv => ?_, ⟨(1, 0), (2, 2), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_Line]; simp only [Prod.fst_sub, Prod.snd_sub]
    constructor <;> intro h <;> linarith
  · ext p
    rw [mem_leftAddCoset_iff, SetLike.mem_coe, mem_Line]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  · rw [Ne, Line_iff]; norm_num
  · norm_num
    exact (Real.sqrt_pos.2 (by norm_num)).ne
  · rw [Line_iff]; norm_num
  · have := (Line_iff v 0).2 (by rw [mem_Line] at hv; simp [hv])
    simpa using this
  · rw [mem_Line]; norm_num
  · rw [mem_Line]; norm_num
  · norm_num
  · rw [Line_iff]; norm_num
  · simp
  · norm_num
  · rw [Ne, Line_iff]; norm_num

end plane

section circle

/-- The circle `|z| = 1`, and the positive real numbers, in the non-zero complex numbers. -/
def Circ : Subgroup ℂˣ where
  carrier := {z | ‖(z : ℂ)‖ = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    simp [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    simp [ha]

def Pos : Subgroup ℂˣ where
  carrier := {z | ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r}
  one_mem' := ⟨1, one_pos, by simp⟩
  mul_mem' := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    exact ⟨r * s, mul_pos hr hs, by rw [Units.val_mul, ha, hb]; push_cast; rfl⟩
  inv_mem' := by
    rintro a ⟨r, hr, ha⟩
    exact ⟨r⁻¹, inv_pos.2 hr, by rw [Units.val_inv_eq_inv_val, ha]; push_cast; rfl⟩

theorem mem_Circ (z : ℂˣ) : z ∈ Circ ↔ ‖(z : ℂ)‖ = 1 := Iff.rfl
theorem mem_Pos (z : ℂˣ) : z ∈ Pos ↔ ∃ r : ℝ, 0 < r ∧ (z : ℂ) = r := Iff.rfl

theorem norm_inv_mul (z w : ℂˣ) : ‖((z⁻¹ * w : ℂˣ) : ℂ)‖ = ‖(w : ℂ)‖ / ‖(z : ℂ)‖ := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, div_eq_inv_mul]

theorem Circ_iff (z w : ℂˣ) : z • (Circ : Set ℂˣ) = w • (Circ : Set ℂˣ) ↔ ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
  rw [leftCoset_eq_iff, mem_Circ, norm_inv_mul,
    div_eq_one_iff_eq (norm_ne_zero_iff.2 z.ne_zero), eq_comm]

/-- `i` and `2` as non-zero complex numbers. -/
noncomputable def iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
noncomputable def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- Drill `grp.cosets.coset-equality/share-circle`. `zH = wH` exactly when `|z| = |w|`, and `zH` is the
circle around 0 through `z`. Pointing in the same direction (`w = r z` with `r > 0`) is the criterion
for the positive real numbers, and is neither sufficient nor necessary here. `z = ±w` gives equal
cosets, but `z` and `iz` have equal cosets too. `z + w` on the circle is neither sufficient nor
necessary. -/
theorem share_circle :
    (∀ z w : ℂˣ, z • (Circ : Set ℂˣ) = w • (Circ : Set ℂˣ) ↔ ‖(z : ℂ)‖ = ‖(w : ℂ)‖) ∧
    (∀ z w : ℂˣ, z⁻¹ * w ∈ Circ ↔ ‖(w : ℂ)‖ / ‖(z : ℂ)‖ = 1) ∧
    (∀ z : ℂˣ, z • (Circ : Set ℂˣ) = {w : ℂˣ | ‖(w : ℂ)‖ = ‖(z : ℂ)‖}) ∧
    (∀ z w : ℂˣ, z • (Pos : Set ℂˣ) = w • (Pos : Set ℂˣ) ↔
      ∃ r : ℝ, 0 < r ∧ (w : ℂ) = r * (z : ℂ)) ∧
    ((∃ r : ℝ, 0 < r ∧ (two : ℂ) = r * ((1 : ℂˣ) : ℂ)) ∧
      (1 : ℂˣ) • (Circ : Set ℂˣ) ≠ two • (Circ : Set ℂˣ)) ∧
    (∀ z w : ℂˣ, z = w ∨ z = -w → z • (Circ : Set ℂˣ) = w • (Circ : Set ℂˣ)) ∧
    (∀ z : ℂˣ, z • (Circ : Set ℂˣ) = (iu * z) • (Circ : Set ℂˣ) ∧ z ≠ iu * z ∧ z ≠ -(iu * z) ∧
      ¬ ∃ r : ℝ, 0 < r ∧ ((iu * z : ℂˣ) : ℂ) = r * (z : ℂ)) ∧
    (∃ z w : ℂˣ, ‖(z : ℂ) + w‖ = 1 ∧ z • (Circ : Set ℂˣ) ≠ w • (Circ : Set ℂˣ)) ∧
    (∃ z w : ℂˣ, ‖(z : ℂ) + w‖ ≠ 1 ∧ z • (Circ : Set ℂˣ) = w • (Circ : Set ℂˣ)) := by
  have hI : ∀ z : ℂˣ, ∀ r : ℝ, ((iu * z : ℂˣ) : ℂ) ≠ r * (z : ℂ) := by
    intro z r h
    have h1 : Complex.I = r := mul_right_cancel₀ z.ne_zero (by simpa [iu] using h)
    have := congrArg Complex.im h1
    simp at this
  refine ⟨Circ_iff, fun z w => by rw [mem_Circ, norm_inv_mul], fun z => ?_, fun z w => ?_,
    ⟨⟨2, two_pos, by simp [two]⟩, ?_⟩, ?_, fun z => ⟨?_, ?_, ?_, ?_⟩,
    ⟨two, -1, ?_, ?_⟩, ⟨1, 1, ?_, rfl⟩⟩
  · ext w
    rw [mem_leftCoset_iff, SetLike.mem_coe, mem_Circ, norm_inv_mul,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 z.ne_zero)]; rfl
  · rw [leftCoset_eq_iff, mem_Pos]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_mul_eq_iff_eq_mul₀ z.ne_zero, mul_comm]
  · rw [Ne, Circ_iff]; simp [two]
  · rintro z w (rfl | rfl)
    · rfl
    · rw [Circ_iff]; simp
  · rw [Circ_iff]; simp [iu]
  · intro h
    exact hI z 1 (by rw [← h]; simp)
  · intro h
    refine hI z (-1) ?_
    have := congrArg (fun u : ℂˣ => (u : ℂ)) h
    simp only [Units.val_neg] at this
    rw [Complex.ofReal_neg, Complex.ofReal_one]
    linear_combination this
  · rintro ⟨r, _, h⟩; exact hI z r h
  · simp [two]; norm_num
  · rw [Ne, Circ_iff]; simp [two]
  · simp; norm_num

end circle

section derivative

/-- The differentiable functions on `ℝ` under addition. -/
def Diff : AddSubgroup (ℝ → ℝ) where
  carrier := {F | Differentiable ℝ F}
  zero_mem' := differentiable_const 0
  add_mem' := fun hF hK => Differentiable.add hF hK
  neg_mem' := fun hF => Differentiable.neg hF

/-- The constant functions, as a subgroup of the differentiable functions. -/
def Const : AddSubgroup Diff where
  carrier := {F | ∃ c : ℝ, ∀ x, F.1 x = c}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro F K ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun x => by simp [hc, hd]⟩
  neg_mem' := by
    rintro F ⟨c, hc⟩
    exact ⟨-c, fun x => by simp [hc]⟩

theorem Const_iff (F K : Diff) : F +ᵥ (Const : Set Diff) = K +ᵥ (Const : Set Diff) ↔
    ∃ c : ℝ, ∀ x, -F.1 x + K.1 x = c := by
  rw [leftAddCoset_eq_iff]; rfl

theorem const_iff_deriv (F : Diff) : (∃ c : ℝ, ∀ x, F.1 x = c) ↔ ∀ x, deriv F.1 x = 0 := by
  constructor
  · rintro ⟨c, hc⟩ x
    rw [show F.1 = fun _ => c from funext hc]; simp
  · intro h
    exact ⟨F.1 0, fun x => is_const_of_deriv_eq_zero F.2 h x 0⟩

/-- `x`, `x²`, `0` and `1` as differentiable functions. -/
def idD : Diff := ⟨fun x => x, differentiable_id⟩
def sqD : Diff := ⟨fun x => x ^ 2, differentiable_fun_id.fun_pow 2⟩
def cD (c : ℝ) : Diff := ⟨fun _ => c, differentiable_const c⟩

/-- Drill `grp.cosets.coset-equality/share-derivative`. `F + H = K + H` exactly when `F' = K'`, and the
coset `F + H` is the set of the functions `F(x) + C`. Equal values at 0, or somewhere, do not suffice
(`x` and `x²`) and are not needed (the constants 0 and 1). If both are constant, both cosets are `H`,
but `x` and `x + 1` are not constant and have equal cosets. -/
theorem share_derivative :
    (∀ F K : Diff, F +ᵥ (Const : Set Diff) = K +ᵥ (Const : Set Diff) ↔ deriv F.1 = deriv K.1) ∧
    (∀ F K : Diff, (∃ c : ℝ, ∀ x, F.1 x - K.1 x = c) ↔ ∀ x, deriv (fun t => F.1 t - K.1 t) x = 0) ∧
    (∀ F K : Diff, K ∈ F +ᵥ (Const : Set Diff) ↔ ∃ C : ℝ, ∀ x, K.1 x = F.1 x + C) ∧
    ((idD.1 0 = sqD.1 0 ∧ ∃ x, idD.1 x = sqD.1 x) ∧ (¬ ∃ c : ℝ, ∀ x, idD.1 x - sqD.1 x = c) ∧
      idD +ᵥ (Const : Set Diff) ≠ sqD +ᵥ (Const : Set Diff)) ∧
    (((cD 0).1 0 ≠ (cD 1).1 0 ∧ ¬ ∃ x, (cD 0).1 x = (cD 1).1 x) ∧
      cD 0 +ᵥ (Const : Set Diff) = cD 1 +ᵥ (Const : Set Diff)) ∧
    (∀ F ∈ Const, F +ᵥ (Const : Set Diff) = Const) ∧
    (∃ F K : Diff, F ∉ Const ∧ K ∉ Const ∧ F ≠ K ∧
      F +ᵥ (Const : Set Diff) = K +ᵥ (Const : Set Diff)) := by
  have sub : ∀ F K : Diff,
      (∃ c : ℝ, ∀ x, F.1 x - K.1 x = c) ↔ ∀ x, deriv (fun t => F.1 t - K.1 t) x = 0 :=
    fun F K => const_iff_deriv (F - K)
  have nc : ¬ ∃ c : ℝ, ∀ x, idD.1 x - sqD.1 x = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h2 := hc 2
    simp only [idD, sqD] at h0 h2
    linarith
  have flip : ∀ F K : Diff, F +ᵥ (Const : Set Diff) = K +ᵥ (Const : Set Diff) ↔
      ∃ c : ℝ, ∀ x, F.1 x - K.1 x = c := by
    intro F K
    rw [Const_iff]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨-c, fun x => by rw [← hc x]; ring⟩
    · rintro ⟨c, hc⟩; exact ⟨-c, fun x => by rw [← hc x]; ring⟩
  have idn : ∀ c : ℝ, idD + cD c ∉ Const := by
    rintro c ⟨d, hd⟩
    have h0 : (0 : ℝ) + c = d := hd 0
    have h1 : (1 : ℝ) + c = d := hd 1
    linarith
  refine ⟨fun F K => ?_, sub, fun F K => ?_, ⟨⟨?_, 0, ?_⟩, nc, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, fun F hF => ?_,
    ⟨idD + cD 0, idD + cD 1, idn 0, idn 1, ?_, ?_⟩⟩
  · rw [flip, sub, funext_iff]
    refine forall_congr' fun x => ?_
    rw [deriv_fun_sub (F.2 x) (K.2 x), sub_eq_zero]
  · rw [mem_leftAddCoset_iff]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, fun x => ?_⟩
      have : -F.1 x + K.1 x = c := hc x
      linarith
    · rintro ⟨c, hc⟩
      refine ⟨c, fun x => ?_⟩
      show -F.1 x + K.1 x = c
      rw [hc x]; ring
  · simp [idD, sqD]
  · simp [idD, sqD]
  · rw [Ne, flip]; exact nc
  · simp [cD]
  · simp [cD]
  · rw [flip]; exact ⟨0 - 1, fun _ => rfl⟩
  · have := (leftAddCoset_eq_iff Const (x := F) (y := 0)).2 (by simpa using hF)
    simpa using this
  · intro h
    have : (0 : ℝ) + 0 = 0 + 1 := congrFun (congrArg Subtype.val h) 0
    norm_num at this
  · rw [flip]
    refine ⟨-1, fun x => ?_⟩
    show (x + 0) - (x + 1) = -1
    ring

end derivative

end Arche.Drills.Items.ReadingShare
