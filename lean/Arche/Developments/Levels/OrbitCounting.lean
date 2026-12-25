import Mathlib

/-!
Certificates for the essay `docs/proposals/narrative/pages/orbit-counting.md`, one theorem for each
entry of `docs/proposals/narrative/mathematics/orbit-counting.yaml`.
-/

namespace Arche.Developments.Levels.OrbitCounting

open MulAction Equiv Subgroup

/-! ### The objects -/

/-- The corners `0, 1, 2, 3` stand in order round the square, so two corners are the ends of one side
exactly when one is the next after the other. -/
def Side (i j : Fin 4) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel Side := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The symmetries of the square, as permutations of its corners: a permutation of the corners comes
from a symmetry of the square exactly when it carries sides to sides and diagonals to diagonals. -/
def D : Subgroup (Perm (Fin 4)) where
  carrier := {σ | ∀ i j, Side (σ i) (σ j) ↔ Side i j}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun ha hb i j => (ha _ _).trans (hb i j)
  inv_mem' := fun {σ} h i j => by simpa using (h (σ⁻¹ i) (σ⁻¹ j)).symm

instance : DecidablePred (· ∈ D) := fun σ =>
  inferInstanceAs (Decidable (∀ i j, Side (σ i) (σ j) ↔ Side i j))

/-- The rotations of the square: the permutations of the corners that keep the cyclic order. -/
def Turns : Subgroup (Perm (Fin 4)) where
  carrier := {σ | ∀ i, σ (i + 1) = σ i + 1}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb i => by
    change a (b (i + 1)) = a (b i) + 1
    rw [hb i, ha]
  inv_mem' := fun {σ} h i => by
    apply σ.injective
    rw [h]
    exact (σ.apply_symm_apply _).trans (congrArg (· + 1) (σ.apply_symm_apply i).symm)

instance : DecidablePred (· ∈ Turns) := fun σ =>
  inferInstanceAs (Decidable (∀ i, σ (i + 1) = σ i + 1))

/-- The turn by one quarter: each corner goes to the place of the next one. -/
def quarter : Perm (Fin 4) := finRotate 4

/-- The colourings of the things in `I` (corners or faces) by the colours in `C`. -/
def Colouring (I C : Type) := I → C

instance {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] : Fintype (Colouring I C) :=
  inferInstanceAs (Fintype (I → C))

instance {I C : Type} [Fintype I] [DecidableEq C] : DecidableEq (Colouring I C) :=
  inferInstanceAs (DecidableEq (I → C))

/-- A permutation carries the colours along: afterwards the thing at the place `σ i` has the colour
that was at the place `i`. -/
instance {I C : Type} : MulAction (Perm I) (Colouring I C) where
  smul σ c := fun i => c (σ⁻¹ i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The outward directions of the six faces of a cube. -/
def direction : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- `σ` is what the rotation with the matrix `A` does to the faces. A rotation of space that carries
the cube to itself carries the three axis directions to face directions, so its matrix has integer
entries, and nothing is lost by taking `A` over the integers. -/
def Induces (A : Matrix (Fin 3) (Fin 3) ℤ) (σ : Perm (Fin 6)) : Prop :=
  A * A.transpose = 1 ∧ A.det = 1 ∧ ∀ i, A.mulVec (direction i) = direction (σ i)

/-- The rotations of the cube, as permutations of its six faces: those that come from an orthogonal
matrix of determinant one. -/
def CubeTurns : Subgroup (Perm (Fin 6)) where
  carrier := {σ | ∃ A, Induces A σ}
  one_mem' := ⟨1, by simp, by simp, fun i => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨A, a1, a2, a3⟩ ⟨B, b1, b2, b3⟩
    refine ⟨A * B, ?_, by rw [Matrix.det_mul, a2, b2, one_mul], fun i => ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, b1, Matrix.one_mul, a1]
    · rw [← Matrix.mulVec_mulVec, b3, a3]; rfl
  inv_mem' := by
    rintro σ ⟨A, a1, a2, a3⟩
    have a1' : A.transpose * A = 1 := mul_eq_one_comm.mp a1
    refine ⟨A.transpose, by rw [Matrix.transpose_transpose, a1'], by rw [Matrix.det_transpose, a2],
      fun i => ?_⟩
    have h := a3 (σ⁻¹ i)
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h
    rw [← h, Matrix.mulVec_mulVec, a1', Matrix.one_mulVec]

/-- The columns of the only matrix that can induce `σ`: the images of the three axis directions. -/
def columns (σ : Perm (Fin 6)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => direction (σ (![0, 2, 4] j)) i

/-- A form of membership that can be computed. -/
def Turning (σ : Perm (Fin 6)) : Prop :=
  (∀ j : Fin 3, ∀ i, direction (σ (![1, 3, 5] j)) i = - direction (σ (![0, 2, 4] j)) i) ∧
  (let M := columns σ
   M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0
    + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = 1) ∧
  ∀ i j, ∑ k, columns σ i k * columns σ j k = if i = j then 1 else 0

instance : DecidablePred Turning := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem mem_cubeTurns (σ : Perm (Fin 6)) : σ ∈ CubeTurns ↔ Turning σ := by
  constructor
  · rintro ⟨A, a1, a2, a3⟩
    have e : columns σ = A := by
      ext i j
      have h := congrFun (a3 (![0, 2, 4] j)) i
      change direction (σ (![0, 2, 4] j)) i = _
      rw [← h]
      fin_cases j <;> simp [direction, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨fun j i => ?_, ?_, fun i j => ?_⟩
    · rw [← a3, ← a3]
      fin_cases j <;> simp [direction, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [e]; rw [Matrix.det_fin_three] at a2; exact a2
    · rw [e]
      have h := congrFun (congrFun a1 i) j
      rw [Matrix.one_apply] at h
      exact h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨columns σ, ?_, by rw [Matrix.det_fin_three]; exact h2, fun k => ?_⟩
    · ext i j
      rw [Matrix.one_apply]
      exact h3 i j
    · ext i
      have o0 := h1 0 i
      have o1 := h1 1 i
      have o2 := h1 2 i
      simp at o0 o1 o2
      fin_cases k <;>
        simp [columns, direction, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        (simp [direction] at o0 o1 o2; simp [o0, o1, o2])

instance : DecidablePred (· ∈ CubeTurns) := fun σ => decidable_of_iff _ (mem_cubeTurns σ).symm

/-! ### The count -/

/-- The number of families is the average of the rows: if the fixed points of all elements are
together `n` times the order of the group, there are `n` orbits. -/
theorem orbits_of_marks {G X : Type} [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [DecidableEq X] {n : ℕ}
    (marks : ∑ g : G, Nat.card (fixedBy X g) = n * Nat.card G) :
    Nat.card (orbitRel.Quotient G X) = n := by
  classical
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simp only [Nat.card_eq_fintype_card] at marks ⊢
  rw [marks] at h
  exact (Nat.eq_of_mul_eq_mul_right Fintype.card_pos h).symm

/-- The marks in one row, as a number that can be computed. -/
theorem row {G X : Type} [Group G] [MulAction G X] [Fintype X] [DecidableEq X] (g : G) :
    Nat.card (fixedBy X g) = (Finset.univ.filter fun x : X => g • x = x).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; rfl

/-- "Opening" and "Marks", first passage: the square pane with corners of two colours. -/
theorem m1 :
    -- the eight ways: four turns, two reflections in diagonals, two in lines through middles of sides
    (∀ σ, σ ∈ D ↔ σ ∈ ({1, quarter, quarter ^ 2, quarter ^ 3, swap 1 3, swap 0 2,
      swap 0 1 * swap 2 3, swap 0 3 * swap 1 2} : Finset (Perm (Fin 4)))) ∧
    Nat.card D = 8 ∧
    Nat.card (Colouring (Fin 4) (Fin 2)) = 16 ∧
    -- the rows of the table
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (1 : Perm (Fin 4))) = 16 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) quarter) = 2 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (quarter ^ 2)) = 4 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (quarter ^ 3)) = 2 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (swap 1 3 : Perm (Fin 4))) = 8 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (swap 0 2 : Perm (Fin 4))) = 8 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (swap 0 1 * swap 2 3 : Perm (Fin 4))) = 4 ∧
    Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) (swap 0 3 * swap 1 2 : Perm (Fin 4))) = 4 ∧
    ∑ σ : D, Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) σ) = 48 ∧
    Nat.card (orbitRel.Quotient D (Colouring (Fin 4) (Fin 2))) = 6 ∧
    -- turned only
    (∀ σ, σ ∈ Turns ↔ σ ∈ ({1, quarter, quarter ^ 2, quarter ^ 3} : Finset (Perm (Fin 4)))) ∧
    Nat.card Turns = 4 ∧
    Nat.card (orbitRel.Quotient Turns (Colouring (Fin 4) (Fin 2))) = 6 := by
  have cD : Nat.card D = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have cT : Nat.card Turns = 4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have sum : ∑ σ : D, Nat.card (fixedBy (Colouring (Fin 4) (Fin 2)) σ) = 48 := by
    simp only [row]; decide +kernel
  refine ⟨by decide +kernel, cD, by rw [Nat.card_eq_fintype_card]; decide +kernel,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sum, orbits_of_marks (by rw [sum, cD]), by decide +kernel, cT,
    orbits_of_marks (by rw [cT]; simp only [row]; decide +kernel)⟩ <;>
  · rw [row]; decide +kernel

/-- "Marks", passage `colourings`: three colours on the square, and the cube with black and white
faces. -/
theorem m2 :
    ∑ σ : D, Nat.card (fixedBy (Colouring (Fin 4) (Fin 3)) σ) = 168 ∧
    Nat.card (orbitRel.Quotient D (Colouring (Fin 4) (Fin 3))) = 21 ∧
    Nat.card CubeTurns = 24 ∧
    Nat.card (orbitRel.Quotient CubeTurns (Colouring (Fin 6) (Fin 2))) = 10 := by
  have cD : Nat.card D = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have cC : Nat.card CubeTurns = 24 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have sum : ∑ σ : D, Nat.card (fixedBy (Colouring (Fin 4) (Fin 3)) σ) = 168 := by
    simp only [row]; decide +kernel
  exact ⟨sum, orbits_of_marks (by rw [sum, cD]), cC,
    orbits_of_marks (by rw [cC]; simp only [row]; decide +kernel)⟩

/-- "The corners": the eight ways move the corners themselves. -/
theorem m3 :
    IsPretransitive D (Fin 4) ∧
    Nat.card {σ : D // ∃ i : Fin 4, σ • i = i} = 3 ∧
    (∀ i, quarter i ≠ i) ∧ (∀ i, quarter⁻¹ i ≠ i) ∧
    ∀ i : Fin 4, Nat.card (stabilizer D i) = 2 := by
  refine ⟨⟨by decide +kernel⟩, by rw [Nat.card_eq_fintype_card]; decide +kernel, by decide,
    by decide, fun i => ?_⟩
  change Nat.card {σ : D // σ • i = i} = 2
  rw [Nat.card_eq_fintype_card]
  revert i
  decide +kernel

/-- "The eight ways themselves": the eight ways move one another by conjugation, and the four turns
do so among themselves. -/
theorem m4 :
    Nat.card (ConjClasses D) = 5 ∧
    Nat.card (D × D) = 64 ∧
    Nat.card {p : D × D // p.1 * p.2 = p.2 * p.1} = 40 ∧
    (∃ g ∈ D, g * quarter * g⁻¹ = quarter⁻¹) ∧
    Nat.card Turns = 4 ∧
    ∀ x : Turns, {y | ∃ g : Turns, g * x * g⁻¹ = y} = {x} := by
  have cD : Nat.card D = 8 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have pairs : Nat.card {p : D × D // p.1 * p.2 = p.2 * p.1} = 40 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨?_, by rw [Nat.card_prod, cD], pairs, by decide +kernel,
    by rw [Nat.card_eq_fintype_card]; decide +kernel, fun x => ?_⟩
  · have h : Nat.card {p : D × D // p.1 * p.2 = p.2 * p.1} = _ :=
      card_comm_eq_card_conjClasses_mul_card D
    rw [pairs, cD] at h
    omega
  · have h : ∀ g x : Turns, g * x * g⁻¹ = x := by decide +kernel
    ext y
    simp only [h, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_const, eq_comm]

/-! ### Five eighths

The atom is `grp.cosets.commuting-probability`, certified by
`Arche.Lessons.Cosets.Statements.CommutingProbability.commutingProbability`. That file is not imported
here; the steps below are shortened from `Arche.Drills.Items.Commuting` (`card_row_other`,
`card_center`, `five_eighths`). -/

/-- At most a quarter of the rows are full: the centre of a non-abelian group has index at least 4. -/
theorem full_rows {G : Type*} [Group G] [Finite G] (h : ∃ a b : G, a * b ≠ b * a) :
    4 * Nat.card (center G) ≤ Nat.card G := by
  have not_cyclic : ¬ IsCyclic (G ⧸ center G) := fun _ => by
    obtain ⟨a, b, hab⟩ := h
    exact hab ((isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm a b)
  have four : 4 ≤ (center G).index := by
    by_contra hlt
    have pos : 0 < (center G).index := Nat.card_pos
    apply not_cyclic
    have hc : Nat.card (G ⧸ center G) = (center G).index := rfl
    have : (center G).index = 1 ∨ (center G).index = 2 ∨ (center G).index = 3 := by omega
    rcases this with e | e | e
    · have := (Nat.card_eq_one_iff_unique.mp (hc.trans e)).1
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact isCyclic_of_prime_card (hc.trans e)
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact isCyclic_of_prime_card (hc.trans e)
  rw [← card_mul_index (center G), mul_comm]
  exact Nat.mul_le_mul_left _ four

/-- "The eight ways themselves", the sentence on five eighths: if not all pairs commute, at most five
eighths of them do, in any finite group. -/
theorem m5 {G : Type*} [Group G] [Finite G] (h : ∃ a b : G, a * b ≠ b * a) :
    (Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) ≤ 5 / 8 * Nat.card (G × G) := by
  classical
  have := Fintype.ofFinite G
  have rows : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} =
      ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun p => ⟨p.1.1, p.1.2, mem_centralizer_singleton_iff.mpr p.2.symm⟩
        invFun := fun q => ⟨(q.1, q.2.1), (mem_centralizer_singleton_iff.mp q.2.2).symm⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have bound : 2 * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤
      Nat.card G * Nat.card G + Nat.card (center G) * Nat.card G := by
    rw [rows, Finset.mul_sum]
    calc ∑ x : G, 2 * Nat.card (centralizer ({x} : Set G))
        ≤ ∑ x : G, (Nat.card G + if x ∈ center G then Nat.card G else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ center G
          · have := Subgroup.card_le_card_group (centralizer ({x} : Set G))
            simp only [hx, ite_true]
            omega
          · have ne : centralizer ({x} : Set G) ≠ ⊤ := fun e => hx (mem_center_iff.mpr fun g =>
              mem_centralizer_singleton_iff.mp (e ▸ mem_top g))
            simp only [hx, ite_false, add_zero]
            have := one_lt_index_of_ne_top ne
            rw [← card_mul_index (centralizer ({x} : Set G)), mul_comm]
            exact Nat.mul_le_mul_left _ this
      _ = Nat.card G * Nat.card G + Nat.card (center G) * Nat.card G := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Nat.card_eq_fintype_card,
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have quarter := Nat.mul_le_mul_right (Nat.card G) (full_rows h)
  have final : 8 * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤ 5 * Nat.card (G × G) := by
    rw [Nat.card_prod]
    rw [mul_assoc] at quarter
    omega
  have : (8 : ℚ) * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤ 5 * Nat.card (G × G) := by
    exact_mod_cast final
  linarith

end Arche.Developments.Levels.OrbitCounting
