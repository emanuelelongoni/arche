import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Intervals

namespace Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared
noncomputable section
open _root_.Set Function Module


/-! The free module of finitely supported sequences, with the indicated,
ordered basis. Multiplication in the endomorphism ring is composition. -/

abbrev K (m : ℕ) := ZMod (m-1)
abbrev V (m : ℕ) := ℕ →₀ K m
abbrev E (m : ℕ) := Module.End (K m) (V m)
abbrev Word (m : ℕ) := List (Fin m)

def e (m : ℕ) : Basis ℕ (K m) (V m) := Finsupp.basisSingleOne

variable {m : ℕ}

def s (i : Fin m) : E m :=
  (e m).constr (K m) fun j => e m (m*j+i)

def p (i : Fin m) : E m :=
  (e m).constr (K m) fun n => if n%m = (i:ℕ) then e m (n/m) else 0

@[simp] theorem s_apply (i : Fin m) (j : ℕ) : s i (e m j) = e m (m*j+i) :=
  (e m).constr_basis (K m) _ _

@[simp] theorem p_apply (i : Fin m) (n : ℕ) :
    p i (e m n) = if n%m = (i:ℕ) then e m (n/m) else 0 :=
  (e m).constr_basis (K m) _ _

def gens (m : ℕ) := Set.range (@s m) ∪ Set.range (@p m)
def R (m : ℕ) : Subring (E m) := Subring.closure (gens m)

def S (i : Fin m) : R m := ⟨s i, Subring.subset_closure (.inl ⟨i,rfl⟩)⟩
def P (i : Fin m) : R m := ⟨p i, Subring.subset_closure (.inr ⟨i,rfl⟩)⟩

@[simp] lemma coe_S (i : Fin m) : (S i : E m) = s i := rfl
@[simp] lemma coe_P (i : Fin m) : (P i : E m) = p i := rfl

def ins : Word m → R m
  | [] => 1
  | i :: a => S i * ins a

def del : Word m → R m
  | [] => 1
  | i :: a => del a * P i

def term (a b : Word m) : R m := ins a * del b

/-- An actual sum of normal terms, with repetitions and no minus signs. -/
inductive SumForm : R m → Prop
  | zero : SumForm 0
  | single (a b : Word m) : SumForm (term a b)
  | add {x y : R m} : SumForm x → SumForm y → SumForm (x+y)

def entry (f : R m) (n : ℕ) : K m := (e m).repr ((f : E m) (e m n)) n

def block (f : R m) (N u : ℕ) : K m :=
  ∑ n ∈ Finset.Ico (u*m^N) ((u+1)*m^N), entry f n

def Stable (f : R m) (v : K m) : Prop :=
  ∃ L, ∀ N ≥ L, ∀ u ≥ 1, block f N u = v

def HasSize (m n : ℕ) := Nonempty (Basis (Fin n) (R m) (R m))

lemma cast_m (hm : 3 ≤ m) : (m : K m) = 1 := by
  have t := ZMod.natCast_self (m-1)
  rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at t
  exact sub_eq_zero.mp t

lemma one_ne (hm : 3 ≤ m) : (1 : K m) ≠ 0 := by
  let : Fact (1 < m-1) := ⟨by omega⟩
  exact one_ne_zero

lemma multiples (k : K m) (f : R m) :
    ∃ z : ℤ, k • (f : E m) = ((z • f : R m) : E m) := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective k
  exact ⟨z,Int.cast_smul_eq_zsmul (K m) z (f : E m)⟩
end
end Arche.Lessons.Astra.ModFirstSmallGapsAlgebra2.Shared
