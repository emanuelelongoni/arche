import Arche.Lessons.Next.N11Invertible.Commuting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # What commutes with a shift round a circle?

Certificate for `x.grp.invertible.round-shift.solution`: a vector is cyclic for the shift exactly if
a cubic form does not vanish at it, and the vectors with this property are counted. -/

namespace Arche.Lessons.Next.N11Invertible.RoundShift

open Matrix Commuting

variable {F : Type*} [Field F]

/-- The shift. -/
def P : Matrix (Fin 3) (Fin 3) F := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem P_apply (x y z : F) : P *ᵥ ![x, y, z] = ![z, x, y] := by
  ext i; fin_cases i <;> simp [P, mulVec, dotProduct, Fin.sum_univ_three]

theorem P_cube : (P : Matrix (Fin 3) (Fin 3) F) ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- The cubic form. -/
def N (x y z : F) : F := x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z

/-- The matrix with the columns `v`, `P v`, `P² v`. -/
def cols (x y z : F) : Matrix (Fin 3) (Fin 3) F := !![x, z, y; y, x, z; z, y, x]

theorem det_cols (x y z : F) : (cols x y z).det = N x y z := by
  rw [Matrix.det_fin_three]; simp [cols, N]; ring

theorem P_pow (x y z : F) (i : Fin 3) : (P ^ (i : ℕ)) *ᵥ ![x, y, z] = (cols x y z).col i := by
  fin_cases i
  · ext j; fin_cases j <;> simp [cols]
  · ext j; fin_cases j <;> simp [cols, P_apply]
  · ext j; fin_cases j <;> simp [cols, pow_two, ← mulVec_mulVec, P_apply]

/-- Since `P³ = 1`, the vectors `v, P v, P² v, …` are the three columns. -/
theorem images (x y z : F) :
    (Set.range fun i : ℕ => (P ^ i) *ᵥ ![x, y, z]) = Set.range (cols x y z).col := by
  ext w
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i % 3, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
    rw [← P_pow]
    dsimp only
    conv_rhs => rw [← Nat.div_add_mod i 3, pow_add, pow_mul, P_cube, one_pow, one_mul]
  · rintro ⟨i, rfl⟩
    exact ⟨i, P_pow x y z i⟩

/-- A vector is cyclic exactly if the cubic form does not vanish. -/
theorem cyclic_iff (x y z : F) : Cyclic P ![x, y, z] ↔ N x y z ≠ 0 := by
  unfold Cyclic
  rw [images, ← Matrix.range_mulVecLin, LinearMap.range_eq_top, ← det_cols, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  rfl

theorem N_one : N (1 : F) 0 0 = 1 := by simp [N]

theorem cyclic_one : Cyclic (P : Matrix (Fin 3) (Fin 3) F) ![1, 0, 0] := by
  rw [cyclic_iff, N_one]; exact one_ne_zero

/-- The number asked for is the number of vectors at which the form does not vanish. -/
theorem card_C :
    Nat.card (C (P : Matrix (Fin 3) (Fin 3) F)) =
      Nat.card {v : F × F × F // N v.1 v.2.1 v.2.2 ≠ 0} := by
  rw [card_eq cyclic_one]
  symm
  refine Nat.card_congr ⟨fun v => ⟨![v.1.1, v.1.2.1, v.1.2.2], (cyclic_iff _ _ _).2 v.2⟩,
    fun w => ⟨(w.1 0, w.1 1, w.1 2), (cyclic_iff _ _ _).1 ?_⟩, fun v => rfl, fun w => ?_⟩
  · have e : ![w.1 0, w.1 1, w.1 2] = w.1 := by ext i; fin_cases i <;> rfl
    rw [e]; exact w.2
  · apply Subtype.ext; ext i; fin_cases i <;> rfl

/-- Over two elements every element is `0` or `1`. -/
theorem two_elements [Finite F] (hF : Nat.card F = 2) (x : F) : x = 0 ∨ x = 1 := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  have h := FiniteField.pow_card x
  rw [hF] at h
  have : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact .inl h
  · exact .inr (sub_eq_zero.1 h)

theorem two_zero [Finite F] (hF : Nat.card F = 2) : (2 : F) = 0 := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  have := Nat.cast_card_eq_zero F
  rw [hF] at this
  exact_mod_cast this

/-- Part (a): for `q = 2` the form is `x + y + z + xyz`. -/
theorem N_two [Finite F] (hF : Nat.card F = 2) (x y z : F) : N x y z = x + y + z + x * y * z := by
  have h2 := two_zero hF
  have cube : ∀ a : F, a ^ 3 = a := by
    intro a; rcases two_elements hF a with rfl | rfl <;> simp
  rw [N, cube, cube, cube]
  linear_combination (-2 * x * y * z) * h2

/-- Part (a): the form does not vanish exactly at the vectors with a single `1`. -/
theorem N_two_ne [Finite F] (hF : Nat.card F = 2) (x y z : F) :
    N x y z ≠ 0 ↔ ![x, y, z] = ![1, 0, 0] ∨ ![x, y, z] = ![0, 1, 0] ∨ ![x, y, z] = ![0, 0, 1] := by
  have h2 := two_zero hF
  have h11 : (1 : F) + 1 = 0 := by linear_combination h2
  rw [N_two hF]
  rcases two_elements hF x with rfl | rfl <;> rcases two_elements hF y with rfl | rfl <;>
    rcases two_elements hF z with rfl | rfl <;> simp [h11]

/-- Part (a): only `1`, `P` and `P²` commute with `P`, and these three are different. -/
theorem partA [Finite F] (hF : Nat.card F = 2) :
    (∀ h : GL (Fin 3) F, h ∈ C P ↔ h.1 = 1 ∨ h.1 = P ∨ h.1 = P ^ 2) ∧
    (1 : Matrix (Fin 3) (Fin 3) F) ≠ P ∧ (1 : Matrix (Fin 3) (Fin 3) F) ≠ P ^ 2 ∧
    (P : Matrix (Fin 3) (Fin 3) F) ≠ P ^ 2 := by
  have e0 : (1 : Matrix (Fin 3) (Fin 3) F) *ᵥ ![1, 0, 0] = ![1, 0, 0] := one_mulVec _
  have e1 : P *ᵥ ![(1 : F), 0, 0] = ![0, 1, 0] := P_apply _ _ _
  have e2 : (P ^ 2) *ᵥ ![(1 : F), 0, 0] = ![0, 0, 1] := by
    rw [pow_two, ← mulVec_mulVec, P_apply, P_apply]
  refine ⟨fun h => ⟨fun hh => ?_, ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have hc := cyclic_image cyclic_one hh
    have ew : h.1 *ᵥ ![1, 0, 0] = ![(h.1 *ᵥ ![1, 0, 0]) 0, (h.1 *ᵥ ![1, 0, 0]) 1,
        (h.1 *ᵥ ![1, 0, 0]) 2] := by ext i; fin_cases i <;> rfl
    rw [ew, cyclic_iff, N_two_ne hF, ← ew] at hc
    rcases hc with hc | hc | hc
    · exact .inl (unique cyclic_one hh (by simp) (hc.trans e0.symm))
    · exact .inr (.inl (unique cyclic_one hh rfl (hc.trans e1.symm)))
    · exact .inr (.inr (unique cyclic_one hh (pow_mul_comm' P 2) (hc.trans e2.symm)))
  · intro hh
    rw [mem_C]
    rcases hh with hh | hh | hh <;> rw [hh]
    · simp
    · exact pow_mul_comm' P 2
  · rw [← e, e0] at e1; simpa using congrFun e1 0
  · rw [← e, e0] at e2; simpa using congrFun e2 0
  · rw [← e, e1] at e2; simpa using congrFun e2 1

/-- Part (b): for `q = 3` the form is `x + y + z`. -/
theorem N_three [Finite F] (hF : Nat.card F = 3) (x y z : F) : N x y z = x + y + z := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  have cube : ∀ a : F, a ^ 3 = a := fun a => by
    have := FiniteField.pow_card a
    rwa [hF] at this
  have h3 : (3 : F) = 0 := by
    have := Nat.cast_card_eq_zero F
    rw [hF] at this
    exact_mod_cast this
  rw [N, cube, cube, cube]
  linear_combination (-x * y * z) * h3

/-- Part (b): the form vanishes for `9` of the `27` vectors, and `18` matrices commute with `P`. -/
theorem partB [Finite F] (hF : Nat.card F = 3) :
    Nat.card {v : F × F × F // N v.1 v.2.1 v.2.2 = 0} = 9 ∧ Nat.card (F × F × F) = 27 ∧
    Nat.card (C (P : Matrix (Fin 3) (Fin 3) F)) = 18 := by
  classical
  have h9 : Nat.card {v : F × F × F // N v.1 v.2.1 v.2.2 = 0} = 9 := by
    have e : {v : F × F × F // N v.1 v.2.1 v.2.2 = 0} ≃ F × F :=
      ⟨fun v => (v.1.1, v.1.2.1), fun p => ⟨(p.1, p.2, -p.1 - p.2), by rw [N_three hF]; ring⟩,
        fun v => by
          obtain ⟨⟨x, y, z⟩, h⟩ := v
          rw [N_three hF] at h
          simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and]
          linear_combination -h,
        fun p => rfl⟩
    rw [Nat.card_congr e, Nat.card_prod, hF]
  have h27 : Nat.card (F × F × F) = 27 := by rw [Nat.card_prod, Nat.card_prod, hF]
  refine ⟨h9, h27, ?_⟩
  have s := Nat.card_congr (Equiv.sumCompl fun v : F × F × F => N v.1 v.2.1 v.2.2 = 0)
  rw [Nat.card_sum, h9, h27] at s
  rw [card_C]
  change 9 + Nat.card {v : F × F × F // N v.1 v.2.1 v.2.2 ≠ 0} = 27 at s
  omega

/-- Part (c): `1 + ω + ω² = 0`. -/
theorem root_sum {w : F} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) : 1 + w + w ^ 2 = 0 := by
  have : (w - 1) * (1 + w + w ^ 2) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h1)

/-- Part (c): the form is a product of three linear factors. -/
theorem N_split {w : F} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) (x y z : F) :
    N x y z = (x + y + z) * (x + w * y + w ^ 2 * z) * (x + w ^ 2 * y + w * z) := by
  have h := root_sum h1 h3
  have e : (x + w * y + w ^ 2 * z) * (x + w ^ 2 * y + w * z) =
      x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - x * z := by
    linear_combination (y ^ 2 + z ^ 2 + y * z * w) * h3 + (x * y + x * z + y * z) * h
  rw [mul_assoc, e, N]; ring

/-- Part (c): here `3 ≠ 0`, since otherwise `(ω - 1)³ = ω³ - 1 = 0`. -/
theorem three_ne {w : F} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) : (3 : F) ≠ 0 := by
  intro h
  have : (w - 1) ^ 3 = 0 := by linear_combination h3 + (-w ^ 2 + w) * h
  exact h1 (sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this))

/-- Part (c): the linear map `(x, y, z) ↦ (r, s, t)`. -/
def rst (w : F) : (F × F × F) →ₗ[F] (F × F × F) where
  toFun v := (v.1 + v.2.1 + v.2.2, v.1 + w * v.2.1 + w ^ 2 * v.2.2, v.1 + w ^ 2 * v.2.1 + w * v.2.2)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp <;> ring

/-- It is one to one, because `3x`, `3y` and `3z` are known from `(r, s, t)`. -/
theorem rst_injective {w : F} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) : Function.Injective (rst w) := by
  have h := root_sum h1 h3
  have key : ∀ x y z : F,
      (x + y + z) + (x + w * y + w ^ 2 * z) + (x + w ^ 2 * y + w * z) = 3 * x ∧
      (x + y + z) + w ^ 2 * (x + w * y + w ^ 2 * z) + w * (x + w ^ 2 * y + w * z) = 3 * y ∧
      (x + y + z) + w * (x + w * y + w ^ 2 * z) + w ^ 2 * (x + w ^ 2 * y + w * z) = 3 * z := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (y + z) * h
    · linear_combination (x + z) * h + (2 * y + w * z) * h3
    · linear_combination (x + y) * h + (w * y + 2 * z) * h3
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
  simp only [rst, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq] at e
  obtain ⟨er, es, et⟩ := e
  obtain ⟨a, b, c⟩ := key x y z
  obtain ⟨a', b', c'⟩ := key x' y' z'
  rw [er, es, et] at a b c
  have n := three_ne h1 h3
  rw [mul_left_cancel₀ n (a.symm.trans a'), mul_left_cancel₀ n (b.symm.trans b'),
    mul_left_cancel₀ n (c.symm.trans c')]

/-- Part (c): there are `(q - 1)³`. -/
theorem partC [Finite F] {w : F} (h1 : w ≠ 1) (h3 : w ^ 3 = 1) :
    Nat.card (C (P : Matrix (Fin 3) (Fin 3) F)) = (Nat.card F - 1) ^ 3 := by
  have inj := rst_injective h1 h3
  have bij : Function.Bijective (rst w) := ⟨inj, Finite.surjective_of_injective inj⟩
  have e : {v : F × F × F // N v.1 v.2.1 v.2.2 ≠ 0} ≃
      {p : F × F × F // p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0} :=
    (Equiv.ofBijective _ bij).subtypeEquiv fun v => by
      rw [N_split h1 h3, mul_ne_zero_iff, mul_ne_zero_iff, and_assoc]; rfl
  have e' : {p : F × F × F // p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0} ≃
      {a : F // a ≠ 0} × {a : F // a ≠ 0} × {a : F // a ≠ 0} :=
    ⟨fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩, ⟨p.1.2.2, p.2.2.2⟩),
      fun p => ⟨(p.1, p.2.1, p.2.2), p.1.2, p.2.1.2, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have u : Nat.card {a : F // a ≠ 0} = Nat.card F - 1 := by
    rw [← Nat.card_congr unitsEquivNeZero, Nat.card_units]
  rw [card_C, Nat.card_congr e, Nat.card_congr e', Nat.card_prod, Nat.card_prod, u]
  ring

/-- `x.grp.invertible.round-shift.solution`: the criterion and the parts (a), (b) and (c). -/
theorem solution [Finite F] :
    (∀ x y z : F, P *ᵥ ![x, y, z] = ![z, x, y]) ∧
    (∀ x y z : F, Cyclic P ![x, y, z] ↔ x ^ 3 + y ^ 3 + z ^ 3 - 3 * x * y * z ≠ 0) ∧
    (Nat.card F = 2 →
      (∀ h : GL (Fin 3) F, h ∈ C P ↔ h.1 = 1 ∨ h.1 = P ∨ h.1 = P ^ 2) ∧
      (1 : Matrix (Fin 3) (Fin 3) F) ≠ P ∧ (1 : Matrix (Fin 3) (Fin 3) F) ≠ P ^ 2 ∧
      (P : Matrix (Fin 3) (Fin 3) F) ≠ P ^ 2) ∧
    (Nat.card F = 3 → Nat.card (C (P : Matrix (Fin 3) (Fin 3) F)) = 18) ∧
    ((∃ w : F, w ≠ 1 ∧ w ^ 3 = 1) →
      Nat.card (C (P : Matrix (Fin 3) (Fin 3) F)) = (Nat.card F - 1) ^ 3) :=
  ⟨P_apply, cyclic_iff, partA, fun h => (partB h).2.2, fun ⟨_, h1, h3⟩ => partC h1 h3⟩

end Arche.Lessons.Next.N11Invertible.RoundShift
