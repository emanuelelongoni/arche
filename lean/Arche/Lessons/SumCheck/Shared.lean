import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic

/-!
# Counting operations

`Cost α` is a result together with the number of operations that it has cost. A procedure of this
folder is written for an arbitrary type `E` of elements and gets its operations from `Ops E`. As it
knows nothing else about `E`, it can form a new element or compare two elements only by a call of
one of these operations, and each call is counted.
-/

namespace Arche.Lessons.SumCheck.Shared

/-- A result and the number of operations that it has cost. -/
structure Cost (α : Type) where
  val : α
  ops : ℕ

instance : Monad Cost where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.ops + (f x.val).ops⟩

variable {α β : Type}

@[simp] lemma pure_val (a : α) : (pure a : Cost α).val = a := rfl
@[simp] lemma pure_ops (a : α) : (pure a : Cost α).ops = 0 := rfl
@[simp] lemma bind_val (x : Cost α) (f : α → Cost β) : (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_ops (x : Cost α) (f : α → Cost β) :
    (x >>= f).ops = x.ops + (f x.val).ops := rfl

/-- Additions, subtractions, multiplications and comparisons of elements of `E`. -/
structure Ops (E : Type) where
  add : E → E → Cost E
  sub : E → E → Cost E
  mul : E → E → Cost E
  eq : E → E → Cost Bool

/-- The operations of a commutative ring. Each costs 1. -/
@[simps] def ringOps (F : Type) [CommRing F] [DecidableEq F] : Ops F where
  add x y := ⟨x + y, 1⟩
  sub x y := ⟨x - y, 1⟩
  mul x y := ⟨x * y, 1⟩
  eq x y := ⟨decide (x = y), 1⟩

end Arche.Lessons.SumCheck.Shared
