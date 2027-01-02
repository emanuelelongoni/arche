import Arche.Lessons.Next.N11Portraits.Relabelling
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Can a tetrahedron be told from its mirror image?

The corners are called `0, 1, 2, 3` instead of `1, 2, 3, 4`. The list is the group of the twelve
even permutations of the names.
-/

namespace Arche.Lessons.Next.N11Portraits.LeftAndRight

open Equiv MulAction Relabelling

/-- The list: the twelve even permutations of the four names. -/
abbrev A4 : Subgroup (Perm (Fin 4)) := alternatingGroup (Fin 4)

/-- For an even `g` the permutation `π g π⁻¹` is even again. -/
lemma conj_even (π g : Perm (Fin 4)) (hg : g ∈ A4) : π * g * π⁻¹ ∈ A4 := by
  rw [Perm.mem_alternatingGroup] at *
  rw [Perm.sign_mul, Perm.sign_mul, hg, mul_one, ← Perm.sign_mul, mul_inv_cancel, Perm.sign_one]

/-- Part (a): every permutation of the names leaves the list as a whole unchanged. -/
theorem partA (π : Perm (Fin 4)) : IsRelabelling A4 π := by
  ext k
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact conj_even π g hg
  · intro hk
    refine ⟨π⁻¹ * k * π, by simpa using conj_even π⁻¹ k hk, ?_⟩
    change π * (π⁻¹ * k * π) * π⁻¹ = k
    group

/-- There are twenty-four of them. -/
theorem card_names : Nat.card (Perm (Fin 4)) = 24 := by
  rw [Nat.card_eq_fintype_card]; decide

/-! ### Every automorphism of `A₄` is conjugation by an element of `S₄`

This is the cited theorem `grp.zoo.a4-automorphisms`. The proof counts the images of two
generators. -/

/-- A permutation of order three. -/
def x : Perm (Fin 4) := swap 0 1 * swap 1 2

/-- A double transposition. -/
def y : Perm (Fin 4) := swap 0 1 * swap 2 3

/-- Every even permutation is `xⁱ` or `xⁱ y xʲ`. -/
lemma words : ∀ g : Perm (Fin 4), Perm.sign g = 1 →
    ∃ i j : Fin 3, g = x ^ (i : ℕ) ∨ g = x ^ (i : ℕ) * y * x ^ (j : ℕ) := by decide

/-- The possible images of `x` and `y` are reached by conjugations. -/
lemma images : ∀ a : Perm (Fin 4), a ^ 3 = 1 ∧ a ≠ 1 → ∀ b : Perm (Fin 4),
    b ^ 2 = 1 ∧ b ≠ 1 ∧ Perm.sign b = 1 → ∃ π : Perm (Fin 4), π * x * π⁻¹ = a ∧ π * y * π⁻¹ = b := by
  decide

theorem automorphisms (α : MulAut A4) :
    ∃ π : Perm (Fin 4), ∀ g : A4, π * (g : Perm (Fin 4)) * π⁻¹ = (α g : Perm (Fin 4)) := by
  let X : A4 := ⟨x, by rw [Perm.mem_alternatingGroup]; decide⟩
  let Y : A4 := ⟨y, by rw [Perm.mem_alternatingGroup]; decide⟩
  have hX : X ^ 3 = 1 := Subtype.ext (by change x ^ 3 = 1; decide)
  have hX1 : X ≠ 1 := fun h => (by decide : x ≠ 1) (congrArg Subtype.val h)
  have hY : Y ^ 2 = 1 := Subtype.ext (by change y ^ 2 = 1; decide)
  have hY1 : Y ≠ 1 := fun h => (by decide : y ≠ 1) (congrArg Subtype.val h)
  have ne : ∀ g : A4, g ≠ 1 → (α g : Perm (Fin 4)) ≠ 1 := fun g hg h =>
    hg (α.injective ((Subtype.ext h : α g = 1).trans (map_one α).symm))
  have pw : ∀ (g : A4) (n : ℕ), g ^ n = 1 → (α g : Perm (Fin 4)) ^ n = 1 := fun g n h => by
    rw [← Subgroup.coe_pow, ← map_pow, h, map_one, Subgroup.coe_one]
  obtain ⟨π, h1, h2⟩ := images _ ⟨pw X 3 hX, ne X hX1⟩ _ ⟨pw Y 2 hY, ne Y hY1,
    Perm.mem_alternatingGroup.1 (α Y).2⟩
  refine ⟨π, fun g => ?_⟩
  -- two homomorphisms that agree on `x` and `y` agree on all words
  have agree : ∀ g : A4, (autOf π (partA π)) g = α g := by
    have e1 : autOf π (partA π) X = α X := Subtype.ext h1
    have e2 : autOf π (partA π) Y = α Y := Subtype.ext h2
    intro g
    obtain ⟨i, j, h | h⟩ := words g (Perm.mem_alternatingGroup.1 g.2)
    · have : g = X ^ (i : ℕ) := Subtype.ext h
      rw [this, map_pow, map_pow, e1]
    · have : g = X ^ (i : ℕ) * Y * X ^ (j : ℕ) := Subtype.ext h
      rw [this]
      simp only [map_mul, map_pow, e1, e2]
  exact congrArg Subtype.val (agree g)

/-- Part (b): every automorphism of the group is visible on the corners. -/
theorem partB (α : MulAut A4) : Visible α := by
  obtain ⟨π, h⟩ := automorphisms α
  exact ⟨π, partA π, MulEquiv.ext fun g => Subtype.ext (h g)⟩

/-- The corners are not lost: every automorphism carries stabilisers of corners to stabilisers
of corners. -/
theorem corners_kept (α : MulAut A4) (c : Fin 4) : ∃ d : Fin 4, image α c = stabilizer A4 d := by
  obtain ⟨π, h⟩ := partB α
  exact ⟨π c, step1 h c⟩

/-! ### Clockwise or anticlockwise -/

/-- The corners of a regular tetrahedron with centre `0`: alternate corners of a cube. -/
def corner : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- All edges have the same length. -/
theorem regular : ∀ i j : Fin 4, i ≠ j →
    ∑ k, (corner i k - corner j k) ^ 2 = 8 := by decide

/-- A naming `n` puts the name `i` at the corner `n i`. The sense of the first three names is the
sign of the determinant of the edges from the last named corner to the first three. It is the
sense in which these stand when one looks with the last corner away from the eye. -/
def sense (n : Perm (Fin 4)) : ℤ :=
  (Matrix.of fun i : Fin 3 => fun k => corner (n i.castSucc) k - corner (n 3) k).det

/-- An even change of the names keeps the sense, an odd one reverses it. -/
theorem sense_mul : ∀ n π : Perm (Fin 4), sense (n * π) = Perm.sign π * sense n := by
  have h : ∀ n : Perm (Fin 4), sense n = Perm.sign n * sense 1 := by
    simp only [sense, Matrix.det_fin_three, Matrix.of_apply]
    decide
  intro n π
  rw [h, h n, Perm.sign_mul]
  push_cast
  ring

theorem sense_ne_zero (n : Perm (Fin 4)) : sense n ≠ 0 := by
  revert n
  simp only [sense, Matrix.det_fin_three, Matrix.of_apply]
  decide

/-- The list that belongs to a naming `n`: a turn `t` of the corners, an even permutation, is
written in the names as `n⁻¹ t n`. -/
def list (n : Perm (Fin 4)) : Set (Perm (Fin 4)) := {g | ∃ t ∈ A4, g = n⁻¹ * t * n}

/-- Every naming gives the same list. -/
theorem list_eq (n : Perm (Fin 4)) : list n = A4 := by
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using conj_even n⁻¹ t ht
  · intro hg
    exact ⟨n * g * n⁻¹, conj_even n g hg, by group⟩

/-- Part (c): the transposition of the first two names keeps the list and reverses the sense, so
the sense is no function of the list. -/
theorem partC :
    (∀ n, list (n * swap 0 1) = list n ∧ sense (n * swap 0 1) = - sense n) ∧
    ¬ ∃ F : Set (Perm (Fin 4)) → Prop, ∀ n, F (list n) ↔ 0 < sense n := by
  have h : ∀ n, list (n * swap 0 1) = list n ∧ sense (n * swap 0 1) = - sense n := fun n =>
    ⟨by rw [list_eq, list_eq], by
      rw [sense_mul, Perm.sign_swap (by decide)]; simp⟩
  refine ⟨h, ?_⟩
  rintro ⟨F, hF⟩
  have h1 := hF 1
  have h2 := hF (1 * swap 0 1)
  rw [(h 1).1, (h 1).2, h1] at h2
  have := sense_ne_zero 1
  omega

/-- What the motions of the tetrahedron keep and a relabelling changes: the sense. -/
theorem sense_lost :
    (∀ n, ∀ t ∈ A4, sense (t * n) = sense n) ∧
      ∃ π, IsRelabelling A4 π ∧ ∀ n, sense (π * n) = - sense n := by
  have left : ∀ π n : Perm (Fin 4), sense (π * n) = Perm.sign π * sense n := fun π n => by
    have : π * n = n * (n⁻¹ * π * n) := by group
    rw [this, sense_mul]
    congr 2
    rw [Perm.sign_mul, Perm.sign_mul, Perm.sign_inv, mul_right_comm, Int.units_mul_self, one_mul]
  refine ⟨fun n t ht => ?_, swap 0 1, partA _, fun n => ?_⟩
  · rw [left, Perm.mem_alternatingGroup.1 ht]; simp
  · rw [left, Perm.sign_swap (by decide)]; simp

/-- For the triangle the six motions are all permutations of the corners. So every relabelling is
one of the motions, and what the motions keep, every relabelling keeps. -/
theorem triangle (G : Subgroup (Perm (Fin 3))) (hG : Nat.card G = 6) :
    (∀ π, IsRelabelling G π → π ∈ G) ∧
    ∀ {S : Type} (P : Perm (Fin 3) → S), (∀ t ∈ G, ∀ n, P (t * n) = P n) →
      ∀ π, IsRelabelling G π → ∀ n, P (π * n) = P n := by
  have top : G = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [hG, Nat.card_eq_fintype_card]; decide
  have h : ∀ π, IsRelabelling G π → π ∈ G := fun π _ => top ▸ Subgroup.mem_top π
  exact ⟨h, fun P hP π hπ n => hP π (h π hπ) n⟩

/-- **`x.grp.portrait.left-and-right.solution`.** (a) All twenty-four permutations of the names
are relabellings. (b) All automorphisms are visible. (c) The sense cannot be found from the
list, the corners are kept, and for the triangle nothing is lost. -/
theorem solution :
    ((∀ π, IsRelabelling A4 π) ∧ Nat.card (Perm (Fin 4)) = 24) ∧
    (∀ α : MulAut A4, Visible α) ∧
    ((∀ n, list (n * swap 0 1) = list n ∧ sense (n * swap 0 1) = - sense n) ∧
      (¬ ∃ F : Set (Perm (Fin 4)) → Prop, ∀ n, F (list n) ↔ 0 < sense n) ∧
      (∀ (α : MulAut A4) (c : Fin 4), ∃ d : Fin 4, image α c = stabilizer A4 d) ∧
      ((∀ n, ∀ t ∈ A4, sense (t * n) = sense n) ∧
        ∃ π, IsRelabelling A4 π ∧ ∀ n, sense (π * n) = - sense n) ∧
      ∀ G : Subgroup (Perm (Fin 3)), Nat.card G = 6 →
        (∀ π, IsRelabelling G π → π ∈ G) ∧
        ∀ {S : Type} (P : Perm (Fin 3) → S), (∀ t ∈ G, ∀ n, P (t * n) = P n) →
          ∀ π, IsRelabelling G π → ∀ n, P (π * n) = P n) :=
  ⟨⟨partA, card_names⟩, partB, partC.1, partC.2, corners_kept, sense_lost, triangle⟩

end Arche.Lessons.Next.N11Portraits.LeftAndRight
