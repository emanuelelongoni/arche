import Mathlib.Data.Matrix.Mul
import Mathlib.GroupTheory.GroupAction.Defs

set_option autoImplicit false

namespace Arche.Developments.OrbitMapFibres.Claim2

/-!
Certificate for the claim `m2` of the reading `dev.grp.actions.orbit-map.fibres-are-cosets`
(the note on linear equations in "One solution gives them all").

`A` is a matrix over a field `K` with rows indexed by a finite type `m` and columns by a finite
type `n`. The group is `n → K` under addition, the set is `m → K`, and `v` moves `w` to `A v + w`.

The solutions of `A v = b` are the vectors that carry `0` to `b`, and the stabiliser of `0` is the
null space. That all solutions are `v₀ + k` with `A k = 0` is then deduced from `transporter`, the
statement "one solution gives them all" for an arbitrary action, and not by a computation with `A`.
-/

/-- For any action of an additive group: if `h` carries `x` to `y`, then the elements that carry `x`
to `y` are the elements `h + k` with `k` in the stabiliser of `x`. Go to `y` by `g` and come back by
`-h`: this leaves `x` where it is. -/
theorem transporter {G X : Type*} [AddGroup G] [AddAction G X] {x y : X} {h : G}
    (hy : h +ᵥ x = y) :
    {g : G | g +ᵥ x = y} = {g : G | ∃ k ∈ AddAction.stabilizer G x, g = h + k} := by
  ext g
  constructor
  · intro hg
    refine ⟨-h + g, ?_, (add_neg_cancel_left h g).symm⟩
    rw [AddAction.mem_stabilizer_iff, add_vadd, show g +ᵥ x = y from hg, ← hy, neg_vadd_vadd]
  · rintro ⟨k, hk, rfl⟩
    change (h + k) +ᵥ x = y
    rw [add_vadd, AddAction.mem_stabilizer_iff.1 hk, hy]

section
variable {K m n : Type*} [Field K] [Fintype n]

open Matrix

/-- The rule `v · w = A v + w`. -/
def move (A : Matrix m n K) (v : n → K) (w : m → K) : m → K := A *ᵥ v + w

theorem move_zero (A : Matrix m n K) (w : m → K) : move A 0 w = w := by
  rw [move, mulVec_zero, zero_add]

theorem move_add (A : Matrix m n K) (u v : n → K) (w : m → K) :
    move A (u + v) w = move A u (move A v w) := by
  rw [move, move, move, mulVec_add, add_assoc]

/-- The rule `v · w = A v + w` as an action of the additive group `K^n` on the set `K^m`. It is not
declared as an instance, since it depends on `A`. -/
abbrev action (A : Matrix m n K) : AddAction (n → K) (m → K) where
  vadd := move A
  zero_vadd := move_zero A
  add_vadd := move_add A

/-- What carries `0` to `b` is a solution of `A v = b`, and conversely. -/
theorem carries_zero (A : Matrix m n K) (b : m → K) :
    {v : n → K | move A v 0 = b} = {v | A *ᵥ v = b} := by
  simp only [move, add_zero]

/-- The stabiliser of `0` is the null space of `A`. -/
theorem stabiliser_zero (A : Matrix m n K) :
    ((@AddAction.stabilizer (n → K) (m → K) _ (action A) 0 : AddSubgroup (n → K)) : Set (n → K))
      = {k | A *ᵥ k = 0} :=
  carries_zero A 0

/-- All solutions from one, by `transporter` for the action of `K^n` on `K^m`. -/
theorem solutions (A : Matrix m n K) (b : m → K) (v₀ : n → K) (h₀ : A *ᵥ v₀ = b) :
    {v : n → K | A *ᵥ v = b} = {v | ∃ k, A *ᵥ k = 0 ∧ v = v₀ + k} := by
  let _ := action A
  have h : v₀ ∈ {v : n → K | move A v 0 = b} := by rw [carries_zero]; exact h₀
  have key : {v : n → K | move A v 0 = b} =
      {v | ∃ k ∈ ((AddAction.stabilizer (n → K) (0 : m → K) : AddSubgroup (n → K)) :
        Set (n → K)), v = v₀ + k} := transporter h
  rw [carries_zero, stabiliser_zero] at key
  exact key

/-- The claim `m2`, with the statement of the note. For a matrix `A` over a field: `v · w = A v + w`
satisfies the two laws of an action of the additive group `K^n` on `K^m`, and `action A` is that
action; the vectors that carry `0` to `b` are the solutions of `A v = b`, for every `b`; the
stabiliser of `0` is the set of all `k` with `A k = 0`; and if `A v₀ = b`, the solutions of
`A v = b` are the vectors `v₀ + k` with `A k = 0`. -/
theorem certificate {K m n : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K) :
    ((∀ w : m → K, A *ᵥ (0 : n → K) + w = w) ∧
      ∀ (u v : n → K) (w : m → K), A *ᵥ (u + v) + w = A *ᵥ u + (A *ᵥ v + w)) ∧
    (∀ (v : n → K) (w : m → K), (action A).vadd v w = A *ᵥ v + w) ∧
    (∀ b : m → K, {v : n → K | (action A).vadd v 0 = b} = {v | A *ᵥ v = b}) ∧
    ((@AddAction.stabilizer (n → K) (m → K) _ (action A) 0 : AddSubgroup (n → K)) : Set (n → K))
      = {k | A *ᵥ k = 0} ∧
    ∀ (b : m → K) (v₀ : n → K), A *ᵥ v₀ = b →
      {v : n → K | A *ᵥ v = b} = {v | ∃ k, A *ᵥ k = 0 ∧ v = v₀ + k} :=
  ⟨⟨move_zero A, move_add A⟩, fun _ _ => rfl, carries_zero A, stabiliser_zero A, solutions A⟩

end

end Arche.Developments.OrbitMapFibres.Claim2
