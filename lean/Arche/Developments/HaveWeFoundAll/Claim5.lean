import Arche.Developments.HaveWeFoundAll.Claim1

set_option autoImplicit false

namespace Arche.Developments.HaveWeFoundAll.Claim5

/-!
Certificate for the claim `m5` of `dev.nt.whole.discriminant.have-we-found-all`, stated in "When a
square divides".

The fields `ℚ(√3)` and `ℚ(t)` are the subfields `ℚ⟮√3⟯` and `ℚ⟮t⟯` of the real numbers, and
`AdjoinSimple.gen ℚ t` is the number `t` as an element of `ℚ⟮t⟯`. `disc` is the discriminant of a
list, the determinant of the traces of the products, and `Algebra.norm ℚ` is the norm over the
rationals. `IsIntegral ℤ α` says that `α` is an algebraic integer.
-/

open Polynomial IntermediateField Arche.Lessons.First.W8Whole
open TraceForm IntegralBasis Index CubicFields Claim1

theorem sq_three : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- `√3` is an algebraic integer. -/
theorem root_three_whole : IsIntegral ℤ √(3 : ℝ) :=
  ⟨X ^ 2 - C 3, by monicity!, by simp⟩

instance : NumberField ℚ⟮√(3 : ℝ)⟯ := numberField root_three_whole.tower_top

/-- The number `√3` as an element of `ℚ(√3)`. -/
noncomputable def r : ℚ⟮√(3 : ℝ)⟯ := AdjoinSimple.gen ℚ √3

theorem r_sq : r ^ 2 = 3 := Subtype.ext sq_three

/-- `X² - 3` is irreducible over the rationals. -/
theorem irreducible : Irreducible (X ^ 2 - C 3 : ℚ[X]) := by
  have deg : (X ^ 2 - C 3 : ℚ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [deg]) fun q hq => ?_
  have hq : q ^ 2 = 3 := by simpa [sub_eq_zero] using hq
  have irr : Irrational √3 := by simpa using Nat.Prime.irrational_sqrt (p := 3) (by norm_num)
  refine irr ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs]
  exact congrArg Real.sqrt (by exact_mod_cast hq)

theorem powers_eq : (fun j : Fin 2 => r ^ (j : ℕ)) = ![1, r] := by
  funext i; fin_cases i <;> simp

theorem isBasis : IsBasis ![1, r] :=
  powers_eq ▸ (generator (n := 2) (gen_top √3) (by monicity!) irreducible
    (by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_ofNat]; exact sub_eq_zero.mpr r_sq) (by compute_degree!)).2.2

/-- The norm of `x + y√3` is `x² - 3y²`. -/
theorem norm (x y : ℚ) : Algebra.norm ℚ ((x : ℚ⟮√(3 : ℝ)⟯) + y * r) = x ^ 2 - 3 * y ^ 2 := by
  let B : Module.Basis (Fin 2) ℚ ℚ⟮√(3 : ℝ)⟯ := .mk isBasis.1 isBasis.2.ge
  have hB : ∀ i, B i = ![1, r] i := fun i => by simp [B]
  have hM : Algebra.leftMulMatrix B ((x : ℚ⟮√(3 : ℝ)⟯) + y * r) = !![x, 3 * y; y, x] := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have : ((x : ℚ⟮√(3 : ℝ)⟯) + y * r) * B j =
        ∑ i, (!![x, 3 * y; y, x] : Matrix _ _ ℚ) i j • B i := by
      fin_cases j <;> simp [Fin.sum_univ_two, hB, Algebra.smul_def]
      linear_combination (y : ℚ⟮√(3 : ℝ)⟯) * r_sq
    rw [this, B.repr_sum_self]
  rw [Algebra.norm_eq_matrix_det B, hM, Matrix.det_fin_two_of]
  ring

/-- The algebraic integers among the numbers `x + y√3`. -/
theorem whole_iff (x y : ℚ) : IsIntegral ℤ ((x : ℚ⟮√(3 : ℝ)⟯) + y * r) ↔
    ∃ a b : ℤ, x = a ∧ y = b := by
  have hB : IsIntegralBasis ![1, r] := powers_eq ▸ (root_three (gen_top √3) r_sq).2
  constructor
  · intro hw
    obtain ⟨a, ha, -⟩ := hB.2 _ hw
    have key := Fintype.linearIndependent_iff.mp isBasis.1 (fun i => ![x, y] i - a i) (by
      simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul, ← ha]
      simp [Fin.sum_univ_two, Algebra.smul_def])
    have k0 := key 0
    have k1 := key 1
    simp only [Matrix.cons_val] at k0 k1
    exact ⟨a 0, a 1, sub_eq_zero.mp k0, sub_eq_zero.mp k1⟩
  · rintro ⟨a, b, rfl, rfl⟩
    have h1 := (hB.1 0).smul a
    have h2 := (hB.1 1).smul b
    simpa using h1.add h2

/-- The claim `m5`. -/
theorem certificate :
    -- the discriminant of `1, √3` in `ℚ(√3)` is `12`; here `r` is the number `√3`
    ((r : ℝ) = √3 ∧ disc ![1, r] = 12) ∧
    -- the norms of the three candidates
    Algebra.norm ℚ (1 / 2 : ℚ⟮√(3 : ℝ)⟯) = 1 / 4 ∧
    Algebra.norm ℚ (r / 2) = -3 / 4 ∧
    Algebra.norm ℚ ((1 + r) / 2) = -1 / 2 ∧
    -- none of them is an algebraic integer
    ¬ IsIntegral ℤ (1 / 2 : ℚ⟮√(3 : ℝ)⟯) ∧ ¬ IsIntegral ℤ (r / 2) ∧
    ¬ IsIntegral ℤ ((1 + r) / 2) ∧
    -- for rational `x, y` the number `x + y√3` is an algebraic integer if and only if `x` and `y`
    -- are integers
    (∀ x y : ℚ, IsIntegral ℤ ((x : ℚ⟮√(3 : ℝ)⟯) + y * r) ↔ ∃ a b : ℤ, x = a ∧ y = b) ∧
    -- for the real cube root `t` of `10`, the discriminant of `1, t, t²` in `ℚ(t)`
    (∃! t : ℝ, t ^ 3 = 10) ∧
    (∀ t : ℝ, t ^ 3 = 10 → ∃ _ : NumberField ℚ⟮t⟯,
      disc ![1, AdjoinSimple.gen ℚ t, AdjoinSimple.gen ℚ t ^ 2] = -2700) ∧
    (-2700 : ℤ) = -2 ^ 2 * 3 ^ 3 * 5 ^ 2 ∧
    -- every natural number `f` with `f²` dividing `2700` divides `30`
    (∀ f : ℕ, f ^ 2 ∣ 2700 → f ∣ 30) := by
  have e1 : (1 / 2 : ℚ⟮√(3 : ℝ)⟯) = ((1 / 2 : ℚ) : ℚ⟮√(3 : ℝ)⟯) + (0 : ℚ) * r := by
    push_cast; ring
  have e2 : r / 2 = ((0 : ℚ) : ℚ⟮√(3 : ℝ)⟯) + (1 / 2 : ℚ) * r := by push_cast; ring
  have e3 : (1 + r) / 2 = ((1 / 2 : ℚ) : ℚ⟮√(3 : ℝ)⟯) + (1 / 2 : ℚ) * r := by push_cast; ring
  have half : ¬ ∃ a : ℤ, (1 / 2 : ℚ) = a := by
    rintro ⟨a, ha⟩
    have : (1 : ℚ) = 2 * a := by linarith
    have : (1 : ℤ) = 2 * a := by exact_mod_cast this
    omega
  refine ⟨⟨rfl, powers_eq ▸ (root_three (gen_top √3) r_sq).1⟩, ?_, ?_, ?_, ?_, ?_, ?_, whole_iff,
    Claim1.certificate.2.2.2.2.2.1, fun t h => ?_, by norm_num, fun f hf => ?_⟩
  · rw [e1, norm]; norm_num
  · rw [e2, norm]; norm_num
  · rw [e3, norm]; norm_num
  · rw [e1, whole_iff]; rintro ⟨a, -, ha, -⟩; exact half ⟨a, ha⟩
  · rw [e2, whole_iff]; rintro ⟨-, b, -, hb⟩; exact half ⟨b, hb⟩
  · rw [e3, whole_iff]; rintro ⟨a, -, ha, -⟩; exact half ⟨a, ha⟩
  · have ht : IsIntegral ℤ t := ⟨X ^ 3 - C 10, by monicity!, by simp [h]⟩
    have nf := numberField ht.tower_top
    refine ⟨nf, ?_⟩
    have hd := (something_missing (gen_top t) (Subtype.ext h)).2.1
    have e : powers (AdjoinSimple.gen ℚ t) =
        ![1, AdjoinSimple.gen ℚ t, AdjoinSimple.gen ℚ t ^ 2] := by
      funext i; fin_cases i <;> simp [powers]
    rw [← e, hd]; norm_num
  · have : f ≤ 51 := by have := Nat.le_of_dvd (by norm_num) hf; nlinarith
    interval_cases f <;> revert hf <;> decide

end Arche.Developments.HaveWeFoundAll.Claim5
