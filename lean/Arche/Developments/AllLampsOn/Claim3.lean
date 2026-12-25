import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

namespace Arche.Developments.AllLampsOn.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.dual.transpose.all-lamps-on`, stated in the section
"The lamps". The field with two elements is `ZMod 2`.
-/

open Matrix

/-- `A x = b` has a solution exactly when `y b = 0` for every row `y` with `y A = 0`. -/
theorem solvable_iff {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x, A *ᵥ x = b) ↔ ∀ y : m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0 := by
  classical
  constructor
  · rintro ⟨x, rfl⟩ y hy
    rw [dotProduct_mulVec, hy, zero_dotProduct]
  · intro h
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
      (LinearMap.range A.mulVecLin) b).1 fun φ hφ => ?_
    obtain ⟨y, rfl⟩ := (dotProductEquiv K m).surjective φ
    refine h y (dotProduct_eq_zero_iff.1 fun x => ?_)
    rw [← dotProduct_mulVec]
    exact (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨x, rfl⟩

/-- Press the button of the lamp `j`: it switches the lamp `j` and all neighbours of `j`. Here
`N j i` says that `i` is a neighbour of `j`, and `true` means "on". -/
def press {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N]
    (s : ι → Bool) (j : ι) : ι → Bool :=
  fun i => if i = j ∨ N j i then !s i else s i

/-- The state after pressing the buttons of a list one after the other, from "all lamps off". -/
def after {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N] (l : List ι) :
    ι → Bool :=
  l.foldl (press N) fun _ => false

/-- There is no obstruction: `y A = 0` implies that the sum of the `y_i` is 0. -/
theorem no_obstruction {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 2))
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1) (y : ι → ZMod 2) (hy : y ᵥ* A = 0) :
    y ⬝ᵥ (fun _ => 1) = 0 := by
  classical
  have h2 : ∀ z : ZMod 2, z * z = z := by decide
  -- the terms with `i ≠ j` cancel in pairs
  have hoff : ∑ p : ι × ι, (if p.1 = p.2 then 0 else y p.1 * A p.1 p.2 * y p.2) = 0 := by
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
    · rintro ⟨i, j⟩ -
      by_cases h : i = j
      · simp [h]
      · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
        rw [hs j i, show y j * A i j * y i = y i * A i j * y j by ring]
        exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ - h h'
      simp only [Prod.mk.injEq] at h'
      exact h (ite_eq_left h'.2)
  have hall : ∑ p : ι × ι, y p.1 * A p.1 p.2 * y p.2 = 0 := by
    have h0 : (y ᵥ* A) ⬝ᵥ y = 0 := by rw [hy, zero_dotProduct]
    rw [Fintype.sum_prod_type_right]
    simpa [dotProduct, vecMul, Finset.sum_mul] using h0
  have hdiag : ∑ p : ι × ι, (if p.1 = p.2 then y p.1 * A p.1 p.2 * y p.2 else 0)
      = ∑ i, y i := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hd, h2]
  have hsplit : ∑ p : ι × ι, y p.1 * A p.1 p.2 * y p.2
      = ∑ p : ι × ι, (if p.1 = p.2 then y p.1 * A p.1 p.2 * y p.2 else 0)
        + ∑ p : ι × ι, (if p.1 = p.2 then 0 else y p.1 * A p.1 p.2 * y p.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hall, hdiag, hoff, add_zero] at hsplit
  simpa [dotProduct] using hsplit.symm

/-- A symmetric matrix over the field with two elements with only 1 on the diagonal reaches the
list `(1, ..., 1)`. -/
theorem exists_plan {ι : Type*} [Fintype ι] (A : Matrix ι ι (ZMod 2))
    (hs : ∀ i j, A i j = A j i) (hd : ∀ i, A i i = 1) : ∃ x, A *ᵥ x = fun _ => 1 :=
  (solvable_iff A _).2 (no_obstruction A hs hd)

/-- The matrix of an arrangement: 1 at `(i, j)` if the button `j` switches the lamp `i`. -/
def lampMatrix {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N] :
    Matrix ι ι (ZMod 2) :=
  fun i j => if i = j ∨ N j i then 1 else 0

/-- The number for a state of a lamp: 1 for on, 0 for off. -/
def num (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Pressing the buttons of a list adds the columns of these buttons. -/
theorem num_foldl {ι : Type*} [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N]
    (l : List ι) (s : ι → Bool) (i : ι) :
    num (l.foldl (press N) s i) = num (s i) + (l.map (lampMatrix N i)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons j l ih =>
    have hnot : ∀ b : Bool, num (!b) = num b + 1 := by decide
    have hp : num (press N s j i) = num (s i) + lampMatrix N i j := by
      unfold press lampMatrix
      split_ifs
      · exact hnot _
      · simp
    rw [List.foldl_cons, ih, hp, List.map_cons, List.sum_cons, add_assoc]

/-- The claim `m3`, for matrices and in words. -/
theorem certificate {ι : Type*} [Fintype ι] :
    (∀ A : Matrix ι ι (ZMod 2), (∀ i j, A i j = A j i) → (∀ i, A i i = 1) →
      ∃ x, A *ᵥ x = fun _ => 1) ∧
    -- for every symmetric relation `N` some list of buttons leads from "all off" to "all on"
    (∀ [DecidableEq ι] (N : ι → ι → Prop) [DecidableRel N], (∀ i j, N i j → N j i) →
      ∃ l : List ι, ∀ i, after N l i = true) := by
  refine ⟨exists_plan, fun N _ hN => ?_⟩
  obtain ⟨x, hx⟩ := exists_plan (lampMatrix N)
    (fun i j => by
      unfold lampMatrix
      exact if_congr (or_congr eq_comm ⟨hN _ _, hN _ _⟩) rfl rfl)
    (fun i => by simp [lampMatrix])
  refine ⟨(Finset.univ.filter fun j => x j = 1).toList, fun i => ?_⟩
  have h01 : ∀ a z : ZMod 2, (if z = 1 then a else 0) = a * z := by decide
  have hon : ∀ b : Bool, num b = 1 → b = true := by decide
  apply hon
  unfold after
  rw [num_foldl, Finset.sum_map_toList, Finset.sum_filter]
  simp only [h01]
  have := congrFun hx i
  simpa [num, mulVec, dotProduct] using this

end Arche.Developments.AllLampsOn.Claim3
