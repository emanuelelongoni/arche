import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Braidings and the Yang–Baxter equation

`BraidedCategory` has the two hexagon equations of the atom: `hexagon_reverse` is the equation for
`c_{X ⊗ Y, Z}` and `hexagon_forward` the one for `c_{X, Y ⊗ Z}`. Compositions are written from left
to right.
-/

namespace Arche.Lessons.Monoidal.Braided

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Step 1. The naturality of `c_{-,Z}` for the arrow `c_{X,Y}`. -/
theorem braiding_through (X Y Z : C) :
    (β_ X Y).hom ▷ Z ≫ (β_ (Y ⊗ X) Z).hom = (β_ (X ⊗ Y) Z).hom ≫ Z ◁ (β_ X Y).hom :=
  BraidedCategory.braiding_naturality_left _ _

/-- The first hexagon equation, solved for the braiding of a product. -/
theorem hexagon (X Y Z : C) :
    (β_ (X ⊗ Y) Z).hom = (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫
      (β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom := by
  rw [← BraidedCategory.hexagon_reverse]; simp

/-- Part (a). The two ways to reverse the order of three factors agree. -/
theorem partA (X Y Z : C) :
    (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
        Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv := by
  have h := braiding_through X Y Z
  rw [hexagon Y X Z, hexagon X Y Z] at h
  rw [← cancel_mono (α_ Z Y X).hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h

omit [BraidedCategory C] in
/-- The power `X ⊗ (X ⊗ (⋯ ⊗ 1))` with `n` factors. -/
def pow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ pow X n

/-- The exchange of the first two factors. It is the identity if there are no two factors. -/
def crossing (X : C) : (n : ℕ) → (pow X n ≅ pow X n)
  | 0 => Iso.refl _
  | 1 => Iso.refl _
  | n + 2 => (α_ X X (pow X n)).symm ≪≫ whiskerRightIso (β_ X X) (pow X n) ≪≫ α_ X X (pow X n)

/-- The exchange of the factors with the numbers `i` and `i + 1`, where the first factor has the
number `0`. It is the identity if there are no such factors. -/
def sigma (X : C) : (n i : ℕ) → (pow X n ≅ pow X n)
  | 0, _ => Iso.refl _
  | n + 1, 0 => crossing X (n + 1)
  | n + 1, i + 1 => whiskerLeftIso X (sigma X n i)

omit [BraidedCategory C] in
/-- The arrow that moves the brackets: `X^i ⊗ X^m ≅ X^(m+i)`. -/
def split (X : C) (m : ℕ) : (i : ℕ) → (pow X i ⊗ pow X m ≅ pow X (m + i))
  | 0 => λ_ _
  | i + 1 => α_ X (pow X i) (pow X m) ≪≫ whiskerLeftIso X (split X m i)

omit [BraidedCategory C] in
/-- One more factor on the left of `1 ⊗ g`. -/
theorem conj_left (X A : C) {R Q : C} (s : A ⊗ R ≅ Q) (g : R ⟶ R) :
    X ◁ (s.inv ≫ A ◁ g ≫ s.hom) =
      (X ◁ s.inv ≫ (α_ X A R).inv) ≫ (X ⊗ A) ◁ g ≫ (α_ X A R).hom ≫ X ◁ s.hom := by
  simp

/-- With `i` factors before and `m` factors after the two that are exchanged, `sigma` is
`1 ⊗ c ⊗ 1`, up to the movement of brackets. -/
theorem sigma_eq (X : C) (m i : ℕ) :
    (sigma X (m + 2 + i) i).hom = (split X (m + 2) i).inv ≫
      pow X i ◁ ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) ≫
        (split X (m + 2) i).hom := by
  induction i with
  | zero => simp [sigma, crossing, split, pow]
  | succ i ih =>
    change X ◁ (sigma X (m + 2 + i) i).hom = _
    rw [ih]
    exact conj_left X (pow X i) (split X (m + 2) i) _

/-- Step 2. The first equation: part (a) for three equal objects, multiplied by identities. -/
theorem sigma_braid (X : C) (n i : ℕ) (h : i + 2 < n) :
    (sigma X n i).hom ≫ (sigma X n (i + 1)).hom ≫ (sigma X n i).hom =
      (sigma X n (i + 1)).hom ≫ (sigma X n i).hom ≫ (sigma X n (i + 1)).hom := by
  induction i generalizing n with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    change ((α_ X X (X ⊗ pow X m)).inv ≫ (β_ X X).hom ▷ (X ⊗ pow X m) ≫
        (α_ X X (X ⊗ pow X m)).hom) ≫
      X ◁ ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) ≫
      ((α_ X X (X ⊗ pow X m)).inv ≫ (β_ X X).hom ▷ (X ⊗ pow X m) ≫
        (α_ X X (X ⊗ pow X m)).hom) =
      X ◁ ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) ≫
      ((α_ X X (X ⊗ pow X m)).inv ≫ (β_ X X).hom ▷ (X ⊗ pow X m) ≫
        (α_ X X (X ⊗ pow X m)).hom) ≫
      X ◁ ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom)
    calc _ = 𝟙 _ ⊗≫ ((β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
          (β_ X X).hom ▷ X) ▷ pow X m ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [partA]; monoidal
  | succ i ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := ih m (by omega)
    change X ◁ _ ≫ X ◁ _ ≫ X ◁ _ = X ◁ _ ≫ X ◁ _ ≫ X ◁ _
    rw [← whiskerLeft_comp, ← whiskerLeft_comp, this, whiskerLeft_comp, whiskerLeft_comp]

/-- Step 2. The second equation: the interchange law for exchanges that are far apart. -/
theorem sigma_comm (X : C) (n i j : ℕ) (hij : i + 2 ≤ j) (hj : j + 1 < n) :
    (sigma X n i).hom ≫ (sigma X n j).hom = (sigma X n j).hom ≫ (sigma X n i).hom := by
  induction i generalizing n j with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 2 := ⟨j - 2, by omega⟩
    change ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) ≫
      X ◁ X ◁ (sigma X m l).hom = X ◁ X ◁ (sigma X m l).hom ≫
        ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom)
    calc _ = 𝟙 _ ⊗≫ ((β_ X X).hom ▷ pow X m ≫ (X ⊗ X) ◁ (sigma X m l).hom) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  | succ i ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    have := ih m l (by omega) (by omega)
    change X ◁ _ ≫ X ◁ _ = X ◁ _ ≫ X ◁ _
    rw [← whiskerLeft_comp, this, whiskerLeft_comp]

/-- For a symmetric braiding the square of each exchange is the identity. -/
theorem sigma_sq {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    (X : D) (n i : ℕ) : (sigma X n i).hom ≫ (sigma X n i).hom = 𝟙 (pow X n) := by
  induction i generalizing n with
  | zero =>
    match n with
    | 0 => simp [sigma]
    | 1 => simp [sigma, crossing]
    | m + 2 =>
      calc _ = (α_ X X (pow X m)).inv ≫ ((β_ X X).hom ≫ (β_ X X).hom) ▷ pow X m ≫
            (α_ X X (pow X m)).hom := by
              change ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) ≫
                ((α_ X X (pow X m)).inv ≫ (β_ X X).hom ▷ pow X m ≫ (α_ X X (pow X m)).hom) = _
              simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
        _ = _ := by rw [SymmetricCategory.symmetry]; simp [pow]
  | succ i ih =>
    match n with
    | 0 => simp [sigma]
    | m + 1 =>
      change X ◁ _ ≫ X ◁ _ = 𝟙 (X ⊗ pow X m)
      rw [← whiskerLeft_comp, ih, whiskerLeft_id]

/-- Artin's braid group with `n` strings acts on the power with `n` factors. -/
theorem braid_action (X : C) (n : ℕ) : ∃ F : TauCeti.BraidGroup n →* Aut (pow X n),
    ∀ i : Fin (n - 1), F (TauCeti.BraidGroup.sigma i) = Aut.of (sigma X n i) := by
  refine ⟨TauCeti.BraidGroup.lift (fun i => Aut.of (sigma X n i)) ?_ ?_,
    fun i => TauCeti.BraidGroup.lift_sigma _ _ _ i⟩
  · intro i j h
    apply Aut.ext
    apply Iso.ext
    change (sigma X n j).hom ≫ (sigma X n i).hom = (sigma X n i).hom ≫ (sigma X n j).hom
    rcases h with h | h
    · exact (sigma_comm X n i j h (by omega)).symm
    · exact sigma_comm X n j i h (by omega)
  · intro i j h
    apply Aut.ext
    apply Iso.ext
    change (sigma X n i).hom ≫ (sigma X n j).hom ≫ (sigma X n i).hom =
      (sigma X n j).hom ≫ (sigma X n i).hom ≫ (sigma X n j).hom
    rcases h with h | h
    · rw [← h]; exact sigma_braid X n i (by omega)
    · rw [← h]; exact (sigma_braid X n j (by omega)).symm

/-- For a symmetric braiding the symmetric group acts, and the exchange of the letters `i` and
`i + 1` acts by `sigma`. -/
theorem symmetric_action {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    (X : D) (n : ℕ) : ∃ F : Equiv.Perm (Fin n) →* Aut (pow X n),
      ∀ i : Fin (n - 1), F (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) =
        Aut.of (sigma X n i) := by
  have sq : ∀ i, Aut.of (sigma X n i) * Aut.of (sigma X n i) = 1 := fun i =>
    Aut.ext (Iso.ext (sigma_sq X n i))
  obtain ⟨B, hB⟩ := braid_action X n
  have lift : (CoxeterMatrix.A (n - 1)).IsLiftable
      (fun i : Fin (n - 1) => Aut.of (sigma X n i)) := by
    intro i j
    change _ ^ (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 1
    split_ifs with h1 h2
    · rw [h1, pow_one, sq]
    · have b := congrArg B (TauCeti.BraidGroup.sigma_braid (i := i) (j := j) h2.symm)
      simp only [map_mul, hB] at b
      rw [pow_three]
      calc _ = (Aut.of (sigma X n i) * Aut.of (sigma X n j) * Aut.of (sigma X n i)) *
            (Aut.of (sigma X n j) * Aut.of (sigma X n i) * Aut.of (sigma X n j)) := by group
        _ = 1 := by
          rw [← b]
          calc _ = Aut.of (sigma X n i) * (Aut.of (sigma X n j) * (Aut.of (sigma X n i) * Aut.of (sigma X n i)) *
                Aut.of (sigma X n j)) * Aut.of (sigma X n i) := by group
            _ = 1 := by rw [sq, mul_one, sq, mul_one, sq]
    · have b := congrArg B (TauCeti.BraidGroup.sigma_mul_sigma_comm (i := i) (j := j) (by
        have : (i : ℕ) ≠ j := fun h => h1 (Fin.ext h)
        omega))
      simp only [map_mul, hB] at b
      rw [pow_two]
      nth_rewrite 2 [b]
      calc _ = Aut.of (sigma X n i) * (Aut.of (sigma X n j) * Aut.of (sigma X n j)) * Aut.of (sigma X n i) := by group
        _ = 1 := by rw [sq, mul_one, sq]
  refine ⟨(TauCeti.permCoxeterSystem n).lift ⟨_, lift⟩, fun i => ?_⟩
  have := (TauCeti.permCoxeterSystem n).lift_apply_simple lift i
  rwa [TauCeti.permCoxeterSystem_simple] at this

/-- **cat.monoidal.braided.proof**, both parts: the Yang–Baxter equation, and the relations of the
braid group for the exchanges of neighbours in a power, with the actions of the braid group and, for
a symmetric braiding, of the symmetric group. The factors are numbered from `0`. -/
theorem braided :
    (∀ X Y Z : C,
      (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X =
      (α_ X Y Z).hom ≫ X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫
        Z ◁ (β_ X Y).hom ≫ (α_ Z Y X).inv) ∧
    (∀ (X : C) (n : ℕ),
      (∀ i, i + 2 < n → (sigma X n i).hom ≫ (sigma X n (i + 1)).hom ≫ (sigma X n i).hom =
        (sigma X n (i + 1)).hom ≫ (sigma X n i).hom ≫ (sigma X n (i + 1)).hom) ∧
      (∀ i j, i + 1 < n → j + 1 < n → i + 2 ≤ j ∨ j + 2 ≤ i →
        (sigma X n i).hom ≫ (sigma X n j).hom = (sigma X n j).hom ≫ (sigma X n i).hom) ∧
      ∃ F : TauCeti.BraidGroup n →* Aut (pow X n),
        ∀ i : Fin (n - 1), F (TauCeti.BraidGroup.sigma i) = Aut.of (sigma X n i)) ∧
    (∀ {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] (X : D) (n : ℕ),
      (∀ i, (sigma X n i).hom ≫ (sigma X n i).hom = 𝟙 (pow X n)) ∧
      ∃ F : Equiv.Perm (Fin n) →* Aut (pow X n),
        ∀ i : Fin (n - 1), F (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩) =
          Aut.of (sigma X n i)) := by
  refine ⟨partA, fun X n => ⟨sigma_braid X n, fun i j hi hj h => ?_, braid_action X n⟩,
    fun X n => ⟨sigma_sq X n, symmetric_action X n⟩⟩
  rcases h with h | h
  · exact sigma_comm X n i j h hj
  · exact (sigma_comm X n j i h hi).symm

end Arche.Lessons.Monoidal.Braided
