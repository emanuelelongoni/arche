import Arche.Lessons.First.W7Extensions.FiniteDomain
import Arche.Lessons.First.W7Extensions.Quadratic
import Arche.Lessons.TowerBasis
import Mathlib.Tactic.NormNum.IsSquare

/-! The field `L = ℚ(√2, √3)` inside `ℝ`: its basis `1, √2, √3, √6`, and the inverse of
`1 + √2 + √3` from four linear equations. -/

namespace Arche.Lessons.First.W7Extensions.FourNumbers

open Module IntermediateField

noncomputable section

/-- The field `ℚ(√2)`. -/
abbrev Q2 : IntermediateField ℚ ℝ := ℚ⟮√(2 : ℝ)⟯

theorem sq2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem root6 : √(6 : ℝ) = √2 * √3 := by
  rw [← Real.sqrt_mul (by norm_num)]
  norm_num

theorem ns2 : ¬ IsSquare (2 : ℚ) := by norm_num
theorem ns3 : ¬ IsSquare (3 : ℚ) := by norm_num
theorem ns6 : ¬ IsSquare (6 : ℚ) := by norm_num

theorem sq2' : √(2 : ℝ) ^ 2 = algebraMap ℚ ℝ 2 := by rw [sq2, map_ofNat]

/-- `1, √2` is a basis of `ℚ(√2)` over `ℚ`. -/
theorem lower : ∃ b : Basis (Fin 2) ℚ Q2, (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2 :=
  Quadratic.step2 ns2 sq2'

/-- `3 = (a + b√2)²` has no rational solution. -/
theorem no_solution (a b : ℚ) : ((a : ℝ) + b * √2) ^ 2 ≠ 3 := by
  intro h
  have expand : algebraMap ℚ ℝ (a ^ 2 + 2 * b ^ 2 - 3) + algebraMap ℚ ℝ (2 * (a * b)) * √2 = 0 := by
    simp only [eq_ratCast]
    push_cast
    linear_combination h - (b : ℝ) ^ 2 * sq2
  obtain ⟨h1, h2⟩ := Quadratic.coords_zero (Quadratic.not_mem ns2 sq2') expand
  have hab : a * b = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rcases mul_eq_zero.mp hab with ha | hb
  · exact ns6 ⟨2 * b, by rw [ha] at h1; linear_combination -2 * h1⟩
  · exact ns3 ⟨a, by rw [hb] at h1; linear_combination -h1⟩

/-- `√3` is not in `ℚ(√2)`. -/
theorem not_mem : √(3 : ℝ) ∉ Q2 := by
  intro h
  obtain ⟨a, b, hab⟩ := (Quadratic.mem_iff ns2 sq2' _).mp h
  refine no_solution a b ?_
  rw [← sq3, hab]
  simp

/-- So `3` is not a square in `ℚ(√2)`. -/
theorem ns3' : ¬ IsSquare (3 : Q2) := by
  rintro ⟨z, hz⟩
  have hz' : √(3 : ℝ) ^ 2 = (z : ℝ) ^ 2 := by
    rw [sq3, sq (z : ℝ)]
    exact congrArg Subtype.val hz
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz' with h | h
  · exact not_mem (h ▸ z.2)
  · exact not_mem (h ▸ neg_mem z.2)

/-- `1, √3` is a basis of `ℚ(√2)(√3)` over `ℚ(√2)`. -/
theorem upper : ∃ b : Basis (Fin 2) Q2 Q2⟮√(3 : ℝ)⟯, (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √3 :=
  Quadratic.step2 ns3' (by rw [sq3, map_ofNat])

/-- The field `L = ℚ(√2, √3)`. -/
abbrev L : IntermediateField ℚ ℝ := adjoin ℚ {√(2 : ℝ), √3}

theorem tower : (Q2⟮√(3 : ℝ)⟯).restrictScalars ℚ = L := adjoin_simple_adjoin_simple ℚ _ _

theorem mem_tower (x : ℝ) : x ∈ Q2⟮√(3 : ℝ)⟯ ↔ x ∈ L := by
  rw [← tower]
  rfl

/-- The two-step field and `L` have the same elements. -/
def same : Q2⟮√(3 : ℝ)⟯ ≃ₗ[ℚ] L where
  toFun x := ⟨x, (mem_tower x).mp x.2⟩
  invFun x := ⟨x, (mem_tower x).mpr x.2⟩
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (by simp [Algebra.smul_def])
  left_inv _ := rfl
  right_inv _ := rfl

/-- The four products are a basis of `L` over `ℚ`. -/
theorem basis : ∃ b : Basis (Fin 4) ℚ L,
    (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2 ∧ (b 2 : ℝ) = √3 ∧ (b 3 : ℝ) = √6 := by
  obtain ⟨a, a0, a1⟩ := upper
  obtain ⟨b, b0, b1⟩ := lower
  let B : Basis (Fin 4) ℚ L :=
    ((Arche.TowerBasis.key a b).map same).reindex (finProdFinEquiv (m := 2) (n := 2))
  have val (i j : Fin 2) : (B (finProdFinEquiv (i, j)) : ℝ) = (b j : ℝ) * (a i : ℝ) := by
    simp only [B, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
      Arche.TowerBasis.key_apply]
    rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : Fin 4) = finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) from rfl, val, a0, b0, one_mul]
  · rw [show (1 : Fin 4) = finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) from rfl, val, a0, b1, mul_one]
  · rw [show (2 : Fin 4) = finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) from rfl, val, a1, b0, one_mul]
  · rw [show (3 : Fin 4) = finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) from rfl, val, a1, b1, root6]

/-- The number with the coordinates `w, x, y, z`. -/
def num (w x y z : ℚ) : ℝ := w + x * √2 + y * √3 + z * √6

/-- Coordinates may be compared. -/
theorem compare {w x y z : ℚ} (h : num w x y z = 0) : w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  obtain ⟨b, h0, h1, h2, h3⟩ := basis
  have := Fintype.linearIndependent_iff.mp b.linearIndependent ![w, x, y, z] (by
    apply Subtype.ext
    simpa [Fin.sum_univ_four, h0, h1, h2, h3, Algebra.smul_def, num] using h)
  exact ⟨this 0, this 1, this 2, this 3⟩

/-- The four products of `u = 1 + √2 + √3` with the basis. -/
theorem products :
    (1 + √2 + √3) * 1 = 1 + √2 + √3 ∧ (1 + √2 + √3) * √2 = 2 + √2 + √6 ∧
    (1 + √2 + √3) * √3 = 3 + √3 + √6 ∧ (1 + √2 + √3) * √6 = 3 * √2 + 2 * √3 + √(6 : ℝ) := by
  rw [root6]
  refine ⟨mul_one _, ?_, ?_, ?_⟩
  · linear_combination sq2
  · linear_combination sq3
  · linear_combination √3 * sq2 + √2 * sq3

/-- The equation `u v = 1` in coordinates. -/
theorem system (w x y z : ℚ) : (1 + √2 + √3) * num w x y z = 1 ↔
    w + 2 * x + 3 * y = 1 ∧ w + x + 3 * z = 0 ∧ w + y + 2 * z = 0 ∧ x + y + z = 0 := by
  obtain ⟨p0, p1, p2, p3⟩ := products
  have expand : (1 + √2 + √3) * num w x y z - 1 =
      num (w + 2 * x + 3 * y - 1) (w + x + 3 * z) (w + y + 2 * z) (x + y + z) := by
    unfold num
    push_cast
    linear_combination (w : ℝ) * p0 + (x : ℝ) * p1 + (y : ℝ) * p2 + (z : ℝ) * p3
  rw [← sub_eq_zero, expand]
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := compare h
    exact ⟨sub_eq_zero.mp h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    simp [num]

/-- The solution of the four equations. -/
theorem solution (w x y z : ℚ) :
    (w + 2 * x + 3 * y = 1 ∧ w + x + 3 * z = 0 ∧ w + y + 2 * z = 0 ∧ x + y + z = 0) ↔
      w = 1 / 2 ∧ x = 1 / 4 ∧ y = 0 ∧ z = -1 / 4 := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

/-- The numbers with four rational coordinates form a ring. -/
def ring : Subalgebra ℚ ℝ where
  carrier := {r | ∃ w x y z, r = num w x y z}
  mul_mem' := by
    rintro _ _ ⟨w, x, y, z, rfl⟩ ⟨w', x', y', z', rfl⟩
    refine ⟨w * w' + 2 * (x * x') + 3 * (y * y') + 6 * (z * z'),
      w * x' + x * w' + 3 * (y * z') + 3 * (z * y'),
      w * y' + y * w' + 2 * (x * z') + 2 * (z * x'),
      w * z' + z * w' + x * y' + y * x', ?_⟩
    simp only [num, root6]
    push_cast
    linear_combination ((x : ℝ) * x' + (x * z' + z * x') * √3 + z * z' * √3 ^ 2) * sq2 +
      ((y : ℝ) * y' + (y * z' + z * y') * √2 + 2 * (z * z')) * sq3
  add_mem' := by
    rintro _ _ ⟨w, x, y, z, rfl⟩ ⟨w', x', y', z', rfl⟩
    refine ⟨w + w', x + x', y + y', z + z', ?_⟩
    simp only [num]
    push_cast
    ring
  algebraMap_mem' q := ⟨q, 0, 0, 0, by simp [num]⟩

/-- Four coordinates give the whole ring, so its dimension is finite. -/
def coordinates : (Fin 4 → ℚ) →ₗ[ℚ] ring where
  toFun v := ⟨num (v 0) (v 1) (v 2) (v 3), _, _, _, _, rfl⟩
  map_add' v v' := Subtype.ext (by simp [num]; ring)
  map_smul' c v := Subtype.ext (by simp [num, Algebra.smul_def]; ring)

instance : FiniteDimensional ℚ ring := by
  refine Module.Finite.of_surjective coordinates ?_
  rintro ⟨_, w, x, y, z, rfl⟩
  exact ⟨![w, x, y, z], rfl⟩

/-- By `fld.extensions.finite-domain` every nonzero number of this kind has an inverse of this
kind. -/
theorem known_before (w x y z : ℚ) (h : num w x y z ≠ 0) :
    ∃ w' x' y' z' : ℚ, num w x y z * num w' x' y' z' = 1 := by
  have field : IsField ring := FiniteDomain.proof_by_multiplication (K := ℚ)
    (algebraMap ℚ ring).injective (fun a b => mul_eq_zero.mp)
  obtain ⟨⟨_, w', x', y', z', rfl⟩, hb⟩ := field.mul_inv_cancel
    (a := ⟨num w x y z, w, x, y, z, rfl⟩) (fun h0 => h (congrArg Subtype.val h0))
  exact ⟨w', x', y', z', congrArg Subtype.val hb⟩

/-- `fld.extensions.eg-four-numbers`. -/
theorem four_numbers :
    -- the space
    (∃ b : Basis (Fin 2) ℚ Q2, (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2) ∧
    √(3 : ℝ) ∉ Q2 ∧
    (∃ b : Basis (Fin 2) Q2 Q2⟮√(3 : ℝ)⟯, (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √3) ∧
    (∃ b : Basis (Fin 4) ℚ L,
      (b 0 : ℝ) = 1 ∧ (b 1 : ℝ) = √2 ∧ (b 2 : ℝ) = √3 ∧ (b 3 : ℝ) = √6) ∧
    finrank ℚ L = 4 ∧
    -- an inverse
    ((1 + √2 + √3) * 1 = 1 + √2 + √3 ∧ (1 + √2 + √3) * √2 = 2 + √2 + √6 ∧
      (1 + √2 + √3) * √3 = 3 + √3 + √6 ∧ (1 + √2 + √3) * √6 = 3 * √2 + 2 * √3 + √(6 : ℝ)) ∧
    (∀ w x y z : ℚ, (1 + √2 + √3) * (w + x * √2 + y * √3 + z * √6) = (1 : ℝ) ↔
      w + 2 * x + 3 * y = 1 ∧ w + x + 3 * z = 0 ∧ w + y + 2 * z = 0 ∧ x + y + z = 0) ∧
    (∀ w x y z : ℚ,
      (w + 2 * x + 3 * y = 1 ∧ w + x + 3 * z = 0 ∧ w + y + 2 * z = 0 ∧ x + y + z = 0) ↔
        w = 1 / 2 ∧ x = 1 / 4 ∧ y = 0 ∧ z = -1 / 4) ∧
    1 / (1 + √2 + √3) = (2 + √2 - √(6 : ℝ)) / 4 ∧
    -- what was known before
    (∀ w x y z : ℚ, (w + x * √2 + y * √3 + z * √6 : ℝ) ≠ 0 → ∃ w' x' y' z' : ℚ,
      (w + x * √2 + y * √3 + z * √6) * (w' + x' * √2 + y' * √3 + z' * √6) = (1 : ℝ)) := by
  refine ⟨lower, not_mem, upper, basis, ?_, products, system, solution, ?_, known_before⟩
  · obtain ⟨b, -⟩ := basis
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  · have h := (system _ _ _ _).mpr ((solution _ _ _ _).mpr ⟨rfl, rfl, rfl, rfl⟩)
    rw [one_div, inv_eq_of_mul_eq_one_right h]
    simp only [num]
    push_cast
    ring

end

end Arche.Lessons.First.W7Extensions.FourNumbers
