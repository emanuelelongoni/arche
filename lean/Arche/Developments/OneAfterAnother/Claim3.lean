import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.OneAfterAnother.Claim3

/-!
Certificate for the claim `m3` of `dev.cat.products.arrows.one-after-another`, stated in the answers to
"Trips of ten roads". A directed graph has a type `V` of vertices, and for `j` and `i` a type `E j i` of
arrows from `j` to `i`. Loops and parallel arrows are allowed.
-/

/-- `Walk E n j i` is the type of walks of `n` arrows from `j` to `i`: nothing at all from `j` to `j`, or
a walk of `n` arrows from `j` to some `k` and then an arrow from `k` to `i`. -/
inductive Walk {V : Type*} (E : V → V → Type*) : ℕ → V → V → Type _
  | nil (j : V) : Walk E 0 j j
  | snoc {n : ℕ} {j k i : V} (w : Walk E n j k) (e : E k i) : Walk E (n + 1) j i

/-- The table whose entry in row `i` and column `j` is the number of arrows from `j` to `i`. -/
noncomputable def table {V : Type*} (E : V → V → Type*) : Matrix V V ℕ :=
  Matrix.of fun i j => Nat.card (E j i)

section

variable {V : Type*} {E : V → V → Type*}

/-- A walk of `n + 1` arrows is a walk of `n` arrows to some `k`, and then an arrow. -/
def split (n : ℕ) (j i : V) : Walk E (n + 1) j i ≃ Σ k, E k i × Walk E n j k where
  toFun | .snoc w e => ⟨_, e, w⟩
  invFun x := .snoc x.2.2 x.2.1
  left_inv := by rintro ⟨w, e⟩; rfl
  right_inv _ := rfl

theorem walk_finite [Finite V] [∀ j i, Finite (E j i)] (n : ℕ) :
    ∀ j i, Finite (Walk E n j i) := by
  induction n with
  | zero =>
    intro j i
    have : Subsingleton (Walk E 0 j i) := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
    infer_instance
  | succ n ih => exact fun j i => Finite.of_equiv _ (split n j i).symm

/-- The entries of the powers count the walks. -/
theorem count [Fintype V] [DecidableEq V] [∀ j i, Finite (E j i)] (n : ℕ) (i j : V) :
    (table E ^ n) i j = Nat.card (Walk E n j i) := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      have : Unique (Walk E 0 i i) := ⟨⟨.nil i⟩, by rintro ⟨⟩; rfl⟩
      exact Nat.card_unique.symm
    · have : IsEmpty (Walk E 0 j i) := ⟨by rintro ⟨⟩; exact h rfl⟩
      exact Nat.card_of_isEmpty.symm
  | succ n ih =>
    have := walk_finite (E := E) n
    rw [pow_succ', Matrix.mul_apply, Nat.card_congr (split n j i), Nat.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.card_prod, ih]
    rfl

end

/-- The roads of the problem, with the town `X = 0` and the town `Y = 1`: one round the lake from `X`
to `X`, one from `X` to `Y`, and one from `Y` to `X`. -/
inductive Road : Fin 2 → Fin 2 → Type
  | lake : Road 0 0
  | there : Road 0 1
  | back : Road 1 0

instance (j i : Fin 2) : Subsingleton (Road j i) := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩

/-- The table of the roads. -/
theorem road_table : table Road = !![1, 1; 1, 0] := by
  have one : ∀ {j i}, Road j i → Nat.card (Road j i) = 1 := fun r =>
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨r⟩⟩
  have none : IsEmpty (Road 1 1) := ⟨by rintro ⟨⟩⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact one .lake
  · exact one .back
  · exact one .there
  · exact @Nat.card_of_isEmpty _ none

/-- Claim `m3`. For every directed graph with finitely many vertices, and finitely many arrows from any
vertex to any other, the entry of `Aⁿ` in row `i` and column `j` is the number of walks of `n` arrows
from `j` to `i`, for every `n`, also for `n = 0`. For the three roads the table has the rows `(1, 1)` and
`(1, 0)`, its powers are as the answer says, `A¹⁰ = A⁵A⁵` has `8 · 8 + 5 · 5 = 89` at the top left, and
there are `89` trips of ten roads from `X` to `X`. -/
theorem certificate :
    (∀ (V : Type*) [Fintype V] [DecidableEq V] (E : V → V → Type*) [∀ j i, Finite (E j i)]
      (n : ℕ) (i j : V), Finite (Walk E n j i) ∧ (table E ^ n) i j = Nat.card (Walk E n j i)) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0];
      table Road = A ∧ A ^ 2 = !![2, 1; 1, 1] ∧ A ^ 4 = !![5, 3; 3, 2] ∧ A ^ 5 = !![8, 5; 5, 3] ∧
      A ^ 10 = A ^ 5 * A ^ 5 ∧ (A ^ 10) 0 0 = 8 * 8 + 5 * 5 ∧ (A ^ 10) 0 0 = 89) ∧
    Nat.card (Walk Road 10 0 0) = 89 := by
  have h10 : ((!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ 10) 0 0 = 89 := by decide +kernel
  refine ⟨fun V _ _ E _ n i j => ⟨walk_finite n j i, count n i j⟩,
    ⟨road_table, by decide +kernel, by decide +kernel, by decide +kernel, pow_add _ 5 5, h10, h10⟩,
    ?_⟩
  rw [← count, road_table, h10]

end Arche.Developments.OneAfterAnother.Claim3
