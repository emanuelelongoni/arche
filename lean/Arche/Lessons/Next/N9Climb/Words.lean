import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-!
# Words are matrices, and two words test infinitely many

Certificates for `ring.climb.words-as-matrices.proof` and `ring.climb.powers-of-two-letters.proof`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Climb.Words

/-- The two letters. -/
inductive Letter
  | a
  | b
  deriving DecidableEq

open Letter

/-! ### Words as matrices -/

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

/-- The matrices of the letters. -/
def letter : Letter → Mat
  | a => !![1, 1; 0, 1]
  | b => !![1, 0; 1, 1]

/-- The matrix of a word: the product of the matrices of its letters. -/
def mat (w : List Letter) : Mat := (w.map letter).prod

theorem mat_nil : mat [] = 1 := rfl

theorem mat_cons (l : Letter) (w : List Letter) : mat (l :: w) = letter l * mat w := by
  simp [mat]

theorem mat_append (v w : List Letter) : mat (v ++ w) = mat v * mat w := by
  simp [mat]

/-- `A N` has the rows `p + q` and `q`. -/
theorem rows_a (N : Mat) (j : Fin 2) :
    (letter a * N) 0 j = N 0 j + N 1 j ∧ (letter a * N) 1 j = N 1 j := by
  simp [letter, Matrix.mul_apply, Fin.sum_univ_two]

/-- `B N` has the rows `p` and `p + q`. -/
theorem rows_b (N : Mat) (j : Fin 2) :
    (letter b * N) 0 j = N 0 j ∧ (letter b * N) 1 j = N 0 j + N 1 j := by
  simp [letter, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_letter (l : Letter) : (letter l).det = 1 := by
  cases l <;> simp [letter, Matrix.det_fin_two]

theorem det_mat (w : List Letter) : (mat w).det = 1 := by
  induction w with
  | nil => simp [mat_nil]
  | cons l w ih => rw [mat_cons, Matrix.det_mul, det_letter, ih, one_mul]

theorem nonneg (w : List Letter) (i j : Fin 2) : 0 ≤ mat w i j := by
  induction w generalizing i j with
  | nil => rw [mat_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons l w ih =>
    have h0 := ih 0 j
    have h1 := ih 1 j
    rw [mat_cons]
    cases l <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [(rows_a _ j).1]; omega
    · rw [(rows_a _ j).2]; omega
    · rw [(rows_b _ j).1]; omega
    · rw [(rows_b _ j).2]; omega

/-- Each entry of the first row is at least the entry below it. -/
def Upper (N : Mat) : Prop := ∀ j, N 1 j ≤ N 0 j

/-- Each entry of the second row is at least the entry above it. -/
def Lower (N : Mat) : Prop := ∀ j, N 0 j ≤ N 1 j

theorem upper_a (w : List Letter) : Upper (mat (a :: w)) := fun j => by
  have := nonneg w 0 j
  rw [mat_cons, (rows_a _ j).1, (rows_a _ j).2]
  omega

theorem lower_b (w : List Letter) : Lower (mat (b :: w)) := fun j => by
  have := nonneg w 1 j
  rw [mat_cons, (rows_b _ j).1, (rows_b _ j).2]
  omega

/-- If both held, the rows would be equal and the determinant would be `0`. -/
theorem not_both (w : List Letter) (h : Upper (mat w)) (h' : Lower (mat w)) : False := by
  have d := det_mat w
  rw [Matrix.det_fin_two, le_antisymm (h 0) (h' 0), le_antisymm (h 1) (h' 1)] at d
  linarith [mul_comm (mat w 0 0) (mat w 0 1)]

/-- For the identity matrix neither holds. -/
theorem neither : ¬ Upper (1 : Mat) ∧ ¬ Lower (1 : Mat) :=
  ⟨fun h => by simpa using h 1, fun h => by simpa using h 0⟩

/-- Step 1.  The matrix of a word shows whether the word is empty or which is its first letter. -/
theorem first_letter {v w : List Letter} (h : mat v = mat w) : v.head? = w.head? := by
  match v, w with
  | [], [] => rfl
  | [], a :: w => exact (neither.1 (by rw [← mat_nil, h]; exact upper_a w)).elim
  | [], b :: w => exact (neither.2 (by rw [← mat_nil, h]; exact lower_b w)).elim
  | a :: v, [] => exact (neither.1 (by rw [← mat_nil, ← h]; exact upper_a v)).elim
  | b :: v, [] => exact (neither.2 (by rw [← mat_nil, ← h]; exact lower_b v)).elim
  | a :: v, a :: w => rfl
  | b :: v, b :: w => rfl
  | a :: v, b :: w => exact (not_both _ (upper_a v) (h ▸ lower_b w)).elim
  | b :: v, a :: w => exact (not_both _ (h ▸ upper_a w) (lower_b v)).elim

/-- The matrix of a letter can be cancelled, because it has an inverse. -/
theorem cancel (l : Letter) {M N : Mat} (h : letter l * M = letter l * N) : M = N := by
  have hu : IsUnit (letter l) := (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [det_letter])
  exact hu.mul_left_cancel h

/-- Step 2.  Words with the same matrix are equal. -/
theorem injective : Function.Injective mat := by
  intro v
  induction v with
  | nil =>
    intro w h
    have := first_letter h
    cases w with
    | nil => rfl
    | cons => simp at this
  | cons l v ih =>
    intro w h
    have hl := first_letter h
    cases w with
    | nil => simp at hl
    | cons k w =>
      obtain rfl : l = k := by simpa using hl
      rw [mat_cons, mat_cons] at h
      rw [ih (cancel l h)]

/-- The word `aⁱ b`. -/
def piece (i : ℕ) : List Letter := List.replicate i a ++ [b]

/-- The first piece can be read off, since it ends with its only `b`. -/
theorem read_piece (i k : ℕ) (v w : List Letter) (h : piece i ++ v = piece k ++ w) :
    i = k ∧ v = w := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl, by simpa [piece] using h⟩
    | succ k => simp [piece, List.replicate_succ] at h
  | succ i ih =>
    cases k with
    | zero => simp [piece, List.replicate_succ] at h
    | succ k =>
      obtain ⟨h1, h2⟩ := ih k (by simpa [piece, List.replicate_succ] using h)
      exact ⟨by rw [h1], h2⟩

theorem pieces_injective {C : Type*} (e : C → ℕ) (he : Function.Injective e) :
    Function.Injective fun w : List C => w.flatMap fun c => piece (e c) := by
  intro v
  induction v with
  | nil =>
    intro w h
    cases w with
    | nil => rfl
    | cons c w => simp [piece] at h
  | cons c v ih =>
    intro w h
    cases w with
    | nil => simp [piece] at h
    | cons d w =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := read_piece _ _ _ _ h
      rw [he h1, ih h2]

/-- `ring.climb.words-as-matrices.proof`.  (a) Different words in `a` and `b` have different matrices.
(b) For a finite set `C` of letters there is an injective map from the words over `C` to the integer
`2 × 2` matrices that sends `v w` to the product and the empty word to the identity matrix. -/
theorem words_as_matrices :
    (∀ v w : List Letter, v ≠ w → (v.map letter).prod ≠ (w.map letter).prod) ∧
    ∀ (C : Type*) [Finite C], ∃ F : List C → Matrix (Fin 2) (Fin 2) ℤ, Function.Injective F ∧
      (∀ v w, F (v ++ w) = F v * F w) ∧ F [] = 1 := by
  refine ⟨fun v w hne h => hne (injective h), fun C _ => ?_⟩
  -- number the letters `c_0, …, c_{k-1}`
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  refine ⟨fun w => mat (w.flatMap fun c => piece (e c)), ?_, fun v w => ?_, rfl⟩
  · exact injective.comp (pieces_injective (fun c => (e c : ℕ)) (Fin.val_injective.comp e.injective))
  · simp only [List.flatMap_append, mat_append]

/-! ### Two codes -/

variable {α : Type*}

/-- Step 1.  If `x y = u v` and `u` is not longer than `x`, then `x = u z` and `v = z y`. -/
theorem surplus {x y u v : FreeMonoid α} (h : x * y = u * v) (hl : u.toList.length ≤ x.toList.length) :
    ∃ z, x = u * z ∧ v = z * y := by
  have hp : u.toList <+: x.toList :=
    List.prefix_of_prefix_length_le (l₃ := (x * y).toList) ⟨v.toList, by rw [h]; rfl⟩
      ⟨y.toList, rfl⟩ hl
  obtain ⟨z, hz⟩ := hp
  have hx : x = u * FreeMonoid.ofList z := FreeMonoid.ext hz.symm
  refine ⟨FreeMonoid.ofList z, hx, ?_⟩
  rw [hx, mul_assoc] at h
  exact (mul_left_cancel h).symm

/-- Step 2.  From `x x y y = u u v v` it follows that `z` commutes with `u` and with `y`. -/
theorem commutes {y u z : FreeMonoid α}
    (h : u * z * (u * z) * (y * y) = u * u * (z * y * (z * y))) : z * u = u * z ∧ z * y = y * z := by
  -- cancel `u` at the beginning and `y` at the end
  have h1 : z * u * (z * y) = u * z * (y * z) := by
    apply mul_left_cancel (a := u)
    apply mul_right_cancel (b := y)
    simpa only [mul_assoc] using h
  -- the beginnings have the same length
  have h2 := List.append_inj (show (z * u).toList ++ (z * y).toList =
    (u * z).toList ++ (y * z).toList from congrArg FreeMonoid.toList h1) (by
      change (z.toList ++ u.toList).length = (u.toList ++ z.toList).length
      simp [add_comm])
  exact ⟨FreeMonoid.ext h2.1, FreeMonoid.ext h2.2⟩

/-- Step 3, for `x` at least as long as `u`. -/
theorem powers_of_le {x y u v : FreeMonoid α} (hl : u.toList.length ≤ x.toList.length) (h1 : x * y = u * v)
    (h2 : x * x * (y * y) = u * u * (v * v)) (n : ℕ) : x ^ n * y ^ n = u ^ n * v ^ n := by
  obtain ⟨z, rfl, rfl⟩ := surplus h1 hl
  obtain ⟨hu, hy⟩ := commutes h2
  have hu' : Commute u z := hu.symm
  have hy' : Commute z y := hy
  rw [hu'.mul_pow, hy'.mul_pow, mul_assoc]

theorem powers {x y u v : FreeMonoid α} (h1 : x * y = u * v)
    (h2 : x * x * (y * y) = u * u * (v * v)) (n : ℕ) : x ^ n * y ^ n = u ^ n * v ^ n := by
  rcases le_total u.toList.length x.toList.length with h | h
  · exact powers_of_le h h1 h2 n
  · exact (powers_of_le h h1.symm h2.symm n).symm

/-- A code replaces each letter of a word by a word, one after the other. -/
def code (g : Letter → List α) (w : List Letter) : List α := w.flatMap g

theorem flatMap_replicate (g : Letter → List α) (l : Letter) (n : ℕ) :
    FreeMonoid.ofList ((List.replicate n l).flatMap g) = FreeMonoid.ofList (g l) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, FreeMonoid.ofList_append, ih, pow_succ']

/-- `ring.climb.powers-of-two-letters.proof`.  Two codes that agree on `ab` and on `aabb` agree on all
`aⁿbⁿ`.  The word `ab` alone is not enough: the codes `a ↦ 0, b ↦ 10` and `a ↦ 01, b ↦ 0` have the
value `010` at `ab`, but the values `001010` and `010100` at `aabb`. -/
theorem powers_of_two_letters :
    (∀ (α : Type*) (g h : Letter → List α), code g [a, b] = code h [a, b] →
      code g [a, a, b, b] = code h [a, a, b, b] → ∀ n : ℕ,
        code g (List.replicate n a ++ List.replicate n b) =
          code h (List.replicate n a ++ List.replicate n b)) ∧
    ∃ g h : Letter → List (Fin 2), g a = [0] ∧ g b = [1, 0] ∧ h a = [0, 1] ∧ h b = [0] ∧
      code g [a, b] = [0, 1, 0] ∧ code h [a, b] = [0, 1, 0] ∧
      code g [a, a, b, b] = [0, 0, 1, 0, 1, 0] ∧ code h [a, a, b, b] = [0, 1, 0, 1, 0, 0] := by
  constructor
  · intro α g h h1 h2 n
    have key : ∀ k : Letter → List α, FreeMonoid.ofList
        (code k (List.replicate n a ++ List.replicate n b)) =
          FreeMonoid.ofList (k a) ^ n * FreeMonoid.ofList (k b) ^ n := by
      intro k
      rw [code, List.flatMap_append, FreeMonoid.ofList_append, flatMap_replicate, flatMap_replicate]
    refine congrArg FreeMonoid.toList (((key g).trans (powers ?_ ?_ n)).trans (key h).symm)
    · simpa [code, FreeMonoid.ofList_append] using congrArg FreeMonoid.ofList h1
    · simpa [code, FreeMonoid.ofList_append, mul_assoc] using congrArg FreeMonoid.ofList h2
  · refine ⟨fun l => match l with | a => [0] | b => [1, 0],
      fun l => match l with | a => [0, 1] | b => [0], ?_⟩
    decide

end Arche.Lessons.Next.N9Climb.Words
