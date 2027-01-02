import Arche.Lessons.Next.N9Scalars.OneModule
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# What commutes with everything that commutes

Certificate for `mod.scalars.eg-five-dimensions`.  Rows and columns are numbered `0, 1, 2` here.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Scalars.FiveDimensions

open Matrix

section matrix

variable (K : Type*) [Field K]

/-- The `3 × 3` matrices. -/
abbrev Mat : Type _ := Matrix (Fin 3) (Fin 3) K

/-- `E₁₂`. -/
def E12 : Mat K := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
/-- `E₁₃`. -/
def E13 : Mat K := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
/-- `E₃₃`. -/
def E33 : Mat K := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

/-- The matrix of the example. -/
def A : Mat K := !![1, 1, 0; 0, 1, 0; 0, 0, 1]

theorem A_eq : A K = 1 + E12 K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, E12]

/-- The matrix with the five free entries `p, q, x, y, z`. -/
def five (v : Fin 5 → K) : Mat K := !![v 0, v 1, v 2; 0, v 0, 0; 0, v 3, v 4]

variable {K}

theorem commute_A_iff (B : Mat K) : B * A K = A K * B ↔ B * E12 K = E12 K * B := by
  rw [A_eq, mul_add, add_mul, mul_one, one_mul, add_right_inj]

/-- `B E₁₂` has the first column of `B` as its second column. -/
theorem mul_E12 (B : Mat K) : B * E12 K = !![0, B 0 0, 0; 0, B 1 0, 0; 0, B 2 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_three]

/-- `E₁₂ B` has the second row of `B` as its first row. -/
theorem E12_mul (B : Mat K) : E12 K * B = !![B 1 0, B 1 1, B 1 2; 0, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_three]

/-- The condition on the entries. -/
theorem condition (B : Mat K) : B * A K = A K * B ↔
    B 0 0 = B 1 1 ∧ B 1 0 = 0 ∧ B 2 0 = 0 ∧ B 1 2 = 0 := by
  rw [commute_A_iff, mul_E12, E12_mul]
  constructor
  · intro h
    have e := fun i j => congrFun (congrFun h i) j
    have h1 := e 0 0; have h2 := e 0 1; have h3 := e 0 2; have h4 := e 2 1
    simp at h1 h2 h3 h4
    exact ⟨h2, h1.symm, h4, h3.symm⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [h1, h2, h3, h4]

theorem solutions (B : Mat K) : B * A K = A K * B ↔ ∃ v, B = five K v := by
  rw [condition]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨![B 0 0, B 0 1, B 0 2, B 2 1, B 2 2], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [five, h1, h2, h3, h4]
  · rintro ⟨v, rfl⟩
    simp [five]

/-- `C` commutes with all matrices that commute with `A`.  Then it commutes with `E₃₃`, `E₁₂` and
`E₁₃`, and this gives `C = c₁₁ + c₁₂ E₁₂`. -/
theorem twice (C : Mat K) (h : ∀ B : Mat K, B * A K = A K * B → C * B = B * C) :
    C = C 0 0 • 1 + C 0 1 • E12 K := by
  have h33 := h (E33 K) ((condition _).2 (by simp [E33]))
  have h12 := h (E12 K) ((condition _).2 (by simp [E12]))
  have h13 := h (E13 K) ((condition _).2 (by simp [E13]))
  have c02 : C 0 2 = 0 := by
    simpa [E33, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h33 0) 2
  have c12 : C 1 2 = 0 := by
    simpa [E33, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h33 1) 2
  have c20 : C 2 0 = 0 := by
    simpa [E33, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h33 2) 0).symm
  have c21 : C 2 1 = 0 := by
    simpa [E33, Matrix.mul_apply, Fin.sum_univ_three] using (congrFun (congrFun h33 2) 1).symm
  have c10 : C 1 0 = 0 := by
    simpa [E12, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h12 1) 1
  have c11 : C 0 0 = C 1 1 := by
    simpa [E12, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h12 0) 1
  have c22 : C 0 0 = C 2 2 := by
    simpa [E13, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h13 0) 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, c02, c12, c20, c21, c10, ← c11, ← c22]

variable (K)

/-- The matrices that commute with `A`. -/
abbrev comm : Subalgebra K (Mat K) := Subalgebra.centralizer K {A K}

/-- The matrices that commute with all matrices that commute with `A`. -/
abbrev comm2 : Subalgebra K (Mat K) := Subalgebra.centralizer K (comm K : Set (Mat K))

/-- The polynomials in `A`. -/
abbrev poly : Subalgebra K (Mat K) := Algebra.adjoin K {A K}

variable {K}

theorem mem_comm {B : Mat K} : B ∈ comm K ↔ B * A K = A K * B := by
  rw [Subalgebra.mem_centralizer_iff]
  exact ⟨fun h => (h _ rfl).symm, fun h g hg => by rw [Set.mem_singleton_iff.1 hg, h]⟩

theorem E12_mem : E12 K ∈ poly K := by
  have : E12 K = A K - 1 := by rw [A_eq, add_sub_cancel_left]
  rw [this]
  exact sub_mem (Algebra.subset_adjoin rfl) (one_mem _)

/-- A polynomial in `A` commutes with everything that commutes with `A`. -/
theorem poly_le : poly K ≤ comm2 K := by
  rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    Subalgebra.mem_centralizer_iff]
  exact fun B hB => mem_comm.1 hB

theorem mem_poly {C : Mat K} : C ∈ poly K ↔ ∃ a b : K, C = a • 1 + b • E12 K := by
  constructor
  · intro h
    refine ⟨_, _, twice C fun B hB => ?_⟩
    exact ((Subalgebra.mem_centralizer_iff K).1 (poly_le h) B (mem_comm.2 hB)).symm
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Subalgebra.smul_mem _ (one_mem _) a) (Subalgebra.smul_mem _ E12_mem b)

theorem comm2_eq : comm2 K = poly K := by
  refine le_antisymm (fun C hC => mem_poly.2 ⟨_, _, twice C fun B hB => ?_⟩) poly_le
  exact ((Subalgebra.mem_centralizer_iff K).1 hC B (mem_comm.2 hB)).symm

variable (K)

/-- The five entries are coordinates on the matrices that commute with `A`. -/
def coord5 : (Fin 5 → K) ≃ₗ[K] comm K where
  toFun v := ⟨five K v, mem_comm.2 ((solutions _).2 ⟨v, rfl⟩)⟩
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [five]
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [five]
  invFun B := ![B.1 0 0, B.1 0 1, B.1 0 2, B.1 2 1, B.1 2 2]
  left_inv v := by
    ext i; fin_cases i <;> simp [five]
  right_inv B := by
    obtain ⟨v, hv⟩ := (solutions B.1).1 (mem_comm.1 B.2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [five, hv]

/-- `a` and `b` are coordinates on the matrices `a + b E₁₂`. -/
def coord2 : (Fin 2 → K) ≃ₗ[K] poly K where
  toFun v := ⟨v 0 • 1 + v 1 • E12 K, mem_poly.2 ⟨_, _, rfl⟩⟩
  map_add' v w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
  map_smul' c v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E12]
  invFun B := ![B.1 0 0, B.1 0 1]
  left_inv v := by
    ext i; fin_cases i <;> simp [E12]
  right_inv B := by
    obtain ⟨a, b, h⟩ := mem_poly.1 B.2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E12, h]

theorem finrank_comm : Module.finrank K (comm K) = 5 := by
  rw [← (coord5 K).finrank_eq, Module.finrank_fin_fun]

theorem finrank_poly : Module.finrank K (poly K) = 2 := by
  rw [← (coord2 K).finrank_eq, Module.finrank_fin_fun]

end matrix

/-! ### The group `ℤ/2 ⊕ ℤ/4` -/

/-- `ℤ/2 ⊕ ℤ/4`. -/
abbrev M : Type := ZMod 2 × ZMod 4

theorem four_kills (x : M) : 4 • x = 0 := by revert x; decide

/-- The group is a module over `ℤ/4`. -/
instance : Module (ZMod 4) M := AddCommGroup.zmodModule four_kills

theorem M_smul (c : ZMod 4) (x : M) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod 4) _ _

/-- The map with the images `x` of `(1,0)` and `y` of `(0,1)`. -/
def mapOf (x : {x : M // 2 • x = 0}) (y : M) : M →+ M :=
  (ZMod.lift 2 ⟨(zmultiplesHom M) x.1, by simpa using x.2⟩).coprod
    (ZMod.lift 4 ⟨(zmultiplesHom M) y, by simpa using four_kills y⟩)

theorem mapOf_left (x : {x : M // 2 • x = 0}) (y : M) : mapOf x y (1, 0) = x.1 := by
  have h := ZMod.lift_coe 2 ⟨(zmultiplesHom M) x.1, by simpa using x.2⟩ 1
  simp only [Int.cast_one] at h
  simpa [mapOf] using h

theorem mapOf_right (x : {x : M // 2 • x = 0}) (y : M) : mapOf x y (0, 1) = y := by
  have h := ZMod.lift_coe 4 ⟨(zmultiplesHom M) y, by simpa using four_kills y⟩ 1
  simp only [Int.cast_one] at h
  simpa [mapOf] using h

theorem generated : ∀ x : M, x = x.1.val • ((1, 0) : M) + x.2.val • ((0, 1) : M) := by decide

/-- An additive map is given by the image of `(1,0)`, any element killed by `2`, and by the image of
`(0,1)`, any element. -/
def images : (M →+ M) ≃ {x : M // 2 • x = 0} × M where
  toFun f := (⟨f (1, 0), by rw [← map_nsmul, show 2 • ((1, 0) : M) = 0 by decide, map_zero]⟩,
    f (0, 1))
  invFun z := mapOf z.1 z.2
  left_inv f := by
    refine AddMonoidHom.ext fun x => ?_
    rw [generated x, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, mapOf_left,
      mapOf_right]
  right_inv z := Prod.ext (Subtype.ext (mapOf_left z.1 z.2)) (mapOf_right z.1 z.2)

theorem card_killed : Nat.card {x : M // 2 • x = 0} = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_M : Nat.card M = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem card_maps : Nat.card (M →+ M) = 32 := by
  rw [Nat.card_congr images, Nat.card_prod, card_killed, card_M]

/-- By `mod.scalars.one-module` for `R = ℤ/4` and the projection to `ℤ/4`. -/
theorem commuting (t : M →+ M) : (∀ (f : M →+ M) (x : M), t (f x) = f (t x)) ↔
    ∃ c : ℕ, c < 4 ∧ ∀ x, t x = c • x := by
  constructor
  · intro ht
    obtain ⟨r, hr, -⟩ := OneModule.zmod_value (AddMonoidHom.snd (ZMod 2) (ZMod 4)) (0, 1) rfl t ht
    exact ⟨r.val, ZMod.val_lt r, fun x => by rw [hr x, M_smul]⟩
  · rintro ⟨c, -, hc⟩ f x
    rw [hc, hc, map_nsmul]

/-- The four multiplications are different. -/
theorem different (c d : ℕ) (hc : c < 4) (hd : d < 4) (h : ∀ x : M, c • x = d • x) : c = d := by
  have := h (0, 1)
  interval_cases c <;> interval_cases d <;> first | rfl | exact absurd this (by decide)

/-- **`mod.scalars.eg-five-dimensions`.**  For `A = 1 + E₁₂` over a field `K`: the condition on `B`
to commute with `A`, the general solution, its dimension `5`; the polynomials in `A` are the matrices
`a + b E₁₂`, of dimension `2`, and they are exactly the matrices that commute with everything that
commutes with `A`.  Over the field with three elements the numbers are `19683`, `243` and `9`.  The
group `ℤ/2 ⊕ ℤ/4` has `4 · 8 = 32` additive maps to itself, and exactly the four multiplications by
`0, 1, 2, 3` commute with all of them. -/
theorem five_dimensions :
    (∀ (K : Type) [Field K],
      A K = 1 + E12 K ∧
      (∀ B : Mat K, B * A K = A K * B ↔ B * E12 K = E12 K * B) ∧
      (∀ B : Mat K, B * A K = A K * B ↔ B 0 0 = B 1 1 ∧ B 1 0 = 0 ∧ B 2 0 = 0 ∧ B 1 2 = 0) ∧
      (∀ B : Mat K, B * A K = A K * B ↔
        ∃ p q x y z : K, B = !![p, q, x; 0, p, 0; 0, y, z]) ∧
      Module.finrank K (comm K) = 5 ∧
      (∀ C : Mat K, C ∈ poly K ↔ ∃ a b : K, C = a • 1 + b • E12 K) ∧
      Module.finrank K (poly K) = 2 ∧
      (∀ C : Mat K, (∀ B : Mat K, B * A K = A K * B → C * B = B * C) ↔ C ∈ poly K)) ∧
    (Nat.card (Mat (ZMod 3)) = 19683 ∧
      Nat.card {B : Mat (ZMod 3) // B * A (ZMod 3) = A (ZMod 3) * B} = 243 ∧
      Nat.card {C : Mat (ZMod 3) // ∀ B : Mat (ZMod 3), B * A (ZMod 3) = A (ZMod 3) * B →
        C * B = B * C} = 9) ∧
    (Nat.card {x : M // 2 • x = 0} = 4 ∧ Nat.card M = 8 ∧ Nat.card (M →+ M) = 32 ∧
      (∀ t : M →+ M, (∀ (f : M →+ M) (x : M), t (f x) = f (t x)) ↔
        ∃ c : ℕ, c < 4 ∧ ∀ x, t x = c • x) ∧
      ∀ c d : ℕ, c < 4 → d < 4 → (∀ x : M, c • x = d • x) → c = d) := by
  have double : ∀ (K : Type) [Field K] (C : Mat K),
      (∀ B : Mat K, B * A K = A K * B → C * B = B * C) ↔ C ∈ poly K := by
    intro K _ C
    rw [← comm2_eq, Subalgebra.mem_centralizer_iff]
    exact ⟨fun h B hB => (h B (mem_comm.1 hB)).symm, fun h B hB => (h B (mem_comm.2 hB)).symm⟩
  refine ⟨fun K _ => ⟨A_eq K, commute_A_iff, condition, fun B => ?_, finrank_comm K,
    fun C => mem_poly, finrank_poly K, double K⟩, ⟨?_, ?_, ?_⟩,
    card_killed, card_M, card_maps, commuting, different⟩
  · rw [solutions]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v 0, v 1, v 2, v 3, v 4, rfl⟩
    · rintro ⟨p, q, x, y, z, rfl⟩
      exact ⟨![p, q, x, y, z], rfl⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Module.natCard_eq_pow_finrank (K := ZMod 3), Module.finrank_matrix, Nat.card_zmod]
    simp
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [← Nat.card_congr (Equiv.subtypeEquivRight fun B => mem_comm)]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 3) (V := comm (ZMod 3))).trans
      (by rw [finrank_comm, Nat.card_zmod]; norm_num)
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight (double (ZMod 3)))]
    exact (Module.natCard_eq_pow_finrank (K := ZMod 3) (V := poly (ZMod 3))).trans
      (by rw [finrank_poly, Nat.card_zmod]; norm_num)

end Arche.Lessons.Next.N9Scalars.FiveDimensions
