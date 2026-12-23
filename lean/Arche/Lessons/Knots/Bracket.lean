import Mathlib
import Arche.Lessons.Knots.Diagram

namespace Arche.Lessons.Knots.Bracket
open Diagram

/- Code forgets the cyclic order at a crossing. Store the smoothing data
separately. A leaf records the number of circles beyond the first. -/
inductive Resolution where
  | leaf (extra : ℕ)
  | fork (a b : Resolution)
open Resolution

def extra : Resolution → Resolution
  | leaf n => leaf (n+1)
  | fork a b => fork (extra a) (extra b)

variable {K : Type} [Field K]
def δ (x : K) := -(x^2) - (x⁻¹)^2

def states : Resolution → List (ℤ × ℕ)
  | leaf n => [(0,n)]
  | fork a b => (states a).map (fun p => (p.1+1,p.2)) ++
      (states b).map (fun p => (p.1-1,p.2))

def eval (x : K) : Resolution → K
  | leaf n => δ x ^ n
  | fork a b => x * eval x a + x⁻¹ * eval x b

variable {x : K}

private theorem distribute (c : K) (f : ℤ × ℕ → K) (l : List (ℤ × ℕ)) :
    c * (l.map f).sum = (l.map (fun p => c * f p)).sum := by
  induction l <;> simp_all [mul_add]

/-- top.knots.bracket.proof s1. Splitting the state sum at the root. -/
theorem stateSum (hx : x ≠ 0) (t : Resolution) :
    eval x t = ((states t).map (fun p => x^p.1 * δ x ^ p.2)).sum := by
  induction t with
  | leaf => simp [eval,states]
  | fork a b i j =>
    simp only [eval,states,List.map_append,List.sum_append,List.map_map,i,j,
      distribute,Function.comp_def,zpow_add₀ hx,zpow_sub₀ hx,zpow_one]
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

@[simp] theorem circle (x : K) : eval x (leaf 0) = 1 := by simp [eval]

theorem loop (x : K) (t : Resolution) : eval x (extra t) = δ x * eval x t := by
  induction t with
  | leaf => simp [extra,eval,pow_succ,mul_comm]
  | fork a b i j => simp only [extra,eval,i,j]; ring

def kink (s : Bool) (t : Resolution) :=
  if s then fork (extra t) t else fork t (extra t)

def sign (s : Bool) : ℤ := if s then 1 else -1

/-- top.knots.bracket.proof s2. The two possible positions of the loop. -/
theorem one (hx : x ≠ 0) (s : Bool) (t : Resolution) :
    eval x (kink s t) = (-(x^3)) ^ sign s * eval x t := by
  cases s <;> simp [kink,sign,eval,loop,δ] <;> field_simp <;> ring

def bigon (p q : Resolution) := fork (fork q p) (fork (extra q) q)

/-- top.knots.bracket.proof s3. The four resolutions of a bigon. -/
theorem two (hx : x ≠ 0) (p q : Resolution) : eval x (bigon p q) = eval x p := by
  have expansion : eval x (bigon p q) =
      eval x p + (x^2 + (x⁻¹)^2 + δ x) * eval x q := by
    simp only [bigon,eval,loop]
    field_simp
    ring
  rw [expansion]
  unfold δ
  ring

def slide (s : Bool) (a b c : Resolution) :=
  if s then fork a (bigon b c) else fork (bigon b c) a

/-- top.knots.bracket.proof s4. Keep the straight smoothing and
remove a bigon on each bent smoothing. -/
theorem three (hx : x ≠ 0) (s : Bool) (a b c d : Resolution) :
    eval x (slide s a b c) = eval x (slide s a b d) := by
  cases s <;> simp [slide,eval,two hx]

/-- Writhe of the signed patches before resolving. -/
def weight {A : Type} : Patch A → ℤ
  | .straight .. => 0
  | .cross s .. | .curl s .. => sign s
  | .pair s .. => sign s + sign (!s)
  | .slide _ s t .. => sign s + sign s + sign t

def writhe {A : Type} (D : Code A) := (D.map weight).sum

end Arche.Lessons.Knots.Bracket
