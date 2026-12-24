import Mathlib

noncomputable section
open Real
namespace Arche.Lessons.Surfaces.FalseIsometric

abbrev V := ℝ × ℝ × ℝ
def dot (a b : V) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def cross (a b : V) : V :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def du (f : ℝ → ℝ → V) (u v : ℝ) := deriv (fun s => f s v) u
def dv (f : ℝ → ℝ → V) (u v : ℝ) := deriv (f u) v

def plane (u v : ℝ) : V := (u,v,0)
def roll (u v : ℝ) : V := (cos u,sin u,v)
def first (X : ℝ → ℝ → V) (u v : ℝ) : V :=
  let a := du X u v
  let b := dv X u v
  (dot a a,dot a b,dot b b)
def normal (X : ℝ → ℝ → V) (u v : ℝ) : V :=
  let c := cross (du X u v) (dv X u v)
  (√(dot c c))⁻¹ • c
def second (X : ℝ → ℝ → V) (u v : ℝ) : V :=
  let n := normal X u v
  (dot (du (du X) u v) n,dot (du (dv X) u v) n,dot (dv (dv X) u v) n)
def mean (a b : V) :=
  (a.1*b.2.2 - 2*a.2.1*b.2.1 + a.2.2*b.1)/(2*(a.1*a.2.2-a.2.1^2))
def gauss (a b : V) := (b.1*b.2.2-b.2.1^2)/(a.1*a.2.2-a.2.1^2)

lemma pu : du plane = fun _ _ => (1,0,0) := by
  funext u v
  exact ((hasDerivAt_id' u).prodMk ((hasDerivAt_const u v).prodMk
    (hasDerivAt_const u (0:ℝ)))).deriv

lemma pv : dv plane = fun _ _ => (0,1,0) := by
  funext u v
  exact ((hasDerivAt_const v u).prodMk ((hasDerivAt_id' v).prodMk
    (hasDerivAt_const v (0:ℝ)))).deriv

lemma ru : du roll = fun u _ => (-sin u,cos u,0) := by
  funext u v
  exact ((hasDerivAt_cos u).prodMk ((hasDerivAt_sin u).prodMk
    (hasDerivAt_const u v))).deriv

lemma rv : dv roll = fun _ _ => (0,0,1) := by
  funext u v
  exact ((hasDerivAt_const v (cos u)).prodMk ((hasDerivAt_const v (sin u)).prodMk
    (hasDerivAt_id' v))).deriv

lemma ruu (u v : ℝ) : du (du roll) u v = (-cos u,-sin u,0) := by
  rw [ru]
  exact ((hasDerivAt_sin u).neg.prodMk ((hasDerivAt_cos u).prodMk
    (hasDerivAt_const u (0:ℝ)))).deriv

variable (u v : ℝ)

lemma forms : first plane u v = (1,0,1) ∧ first roll u v = (1,0,1) := by
  simp [first,pu,pv,ru,rv,dot,← sq,sin_sq_add_cos_sq]

lemma flat : second plane u v = (0,0,0) := by
  unfold second
  rw [pu,pv]
  simp [du,dv,dot]

lemma bent : second roll u v = (-1,0,0) := by
  have n : normal roll u v = (cos u,sin u,0) := by
    simp [normal,ru,rv,cross,dot,← sq,cos_sq_add_sin_sq]
  unfold second
  rw [ruu,rv,n]
  simp [du,dv,dot]
  linear_combination -cos_sq_add_sin_sq u

/-- geo.surfaces.false-isometric.witness. Both Gram determinants are one. -/
theorem witness :
    first plane u v = first roll u v ∧
    |mean (first plane u v) (second plane u v)| ≠
      |mean (first roll u v) (second roll u v)| ∧
    gauss (first plane u v) (second plane u v) = 0 ∧
    gauss (first roll u v) (second roll u v) = 0 := by
  obtain ⟨p,c⟩ := forms u v
  rw [p,c,flat,bent]
  norm_num [mean,gauss]

end Arche.Lessons.Surfaces.FalseIsometric
