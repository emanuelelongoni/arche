import Mathlib

open Set Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Plane
abbrev P := ℝ × ℝ
def Q (k : ℝ) (p : P) := p.1^2 + k*p.1*p.2 + p.2^2
def E (p : P) := exp (p.1+p.2)
def B (p : P) := p.1^2*p.2^2

def second (f : P → ℝ) (x y s t : ℝ) :=
  deriv (deriv (fun u => f (x+u*s,y+u*t))) 0

private lemma line (x s u : ℝ) : HasDerivAt (fun v => x+v*s) s u := by
  simpa using ((hasDerivAt_id' u).mul_const s).const_add x

private lemma qSecond (k x y s t : ℝ) :
    second (Q k) x y s t = 2*s^2 + 2*k*s*t + 2*t^2 := by
  have dx := line x s
  have dy := line y t
  have eq : deriv (fun u => Q k (x+u*s,y+u*t)) =
      fun u => 2*s*(x+u*s) + k*s*(y+u*t) + k*t*(x+u*s) + 2*t*(y+u*t) := by
    funext u
    refine HasDerivAt.deriv ?_
    convert! (((dx u).pow 2).add (((dx u).const_mul k).mul (dy u))).add ((dy u).pow 2) using 1
    norm_num
    ring
  rw [second,eq]
  refine HasDerivAt.deriv ?_
  convert! ((((dx 0).const_mul (2*s)).add ((dy 0).const_mul (k*s))).add
    ((dx 0).const_mul (k*t))).add ((dy 0).const_mul (2*t)) using 1
  ring

private lemma expSecond (x y s t : ℝ) :
    second E x y s t = exp (x+y)*(s+t)^2 := by
  have d (u) := (line x s u).add (line y t u)
  have eq : deriv (fun u => E (x+u*s,y+u*t)) = fun u => exp (x+u*s+(y+u*t))*(s+t) :=
    funext fun u => (d u).exp.deriv
  rw [second,eq]
  convert! ((d 0).exp.mul_const (s+t)).deriv using 1
  simp [sq,mul_assoc]

private lemma bSecond (s t : ℝ) : second B 1 1 s t = 2*s^2 + 2*4*s*t + 2*t^2 := by
  have dx := line 1 s
  have dy := line 1 t
  have eq : deriv (fun u => B (1+u*s,1+u*t)) =
      fun u => 2*(1+u*s)*s*(1+u*t)^2 + (1+u*s)^2*(2*(1+u*t)*t) := by
    funext u
    refine HasDerivAt.deriv ?_
    convert! (((dx u).pow 2).mul ((dy u).pow 2)) using 1
    norm_num
  rw [second,eq]
  refine HasDerivAt.deriv ?_
  convert! ((((dx 0).const_mul 2).mul_const s).mul ((dy 0).pow 2)).add
    (((dx 0).pow 2).mul (((dy 0).const_mul 2).mul_const t)) using 1
  norm_num
  ring

theorem certificate :
    ConvexOn ℝ univ (Q 1) ∧ ¬ ConvexOn ℝ univ (Q 3) ∧ ConvexOn ℝ univ E ∧
    ¬ ConvexOn ℝ univ B ∧
    (∀ k x y s t, second (Q k) x y s t = 2*s^2 + 2*k*s*t + 2*t^2) ∧
    (0 < (2:ℝ)*2-1^2 ∧ (2:ℝ)*2-3^2 < 0) ∧
    (∀ x y s t, second E x y s t = exp (x+y)*(s+t)^2 ∧ 0 ≤ second E x y s t) ∧
    (∀ s t, second B 1 1 s t = 2*s^2 + 2*4*s*t + 2*t^2) ∧
    second B 1 1 1 (-1) < 0 ∧ 0 < second B 1 1 1 1 := by
  refine ⟨⟨convex_univ,?_⟩,?_,⟨convex_univ,?_⟩,?_,qSecond,by norm_num,?_,bSecond,
    by norm_num [bSecond],by norm_num [bSecond]⟩
  · intro p _ q _ a b ha hb ab
    have h : 0 ≤ a*b*Q 1 (p-q) := by
      apply mul_nonneg (mul_nonneg ha hb)
      simp [Q]
      nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2-q.2),sq_nonneg (p.1-q.1+(p.2-q.2))]
    rw [show b = 1-a by linarith] at h ⊢
    simp [Q] at h ⊢
    linarith
  · intro h
    have k := h.2 (mem_univ ((1,-1):P)) (mem_univ ((-1,1):P))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [Q] at k
  · intro p _ q _ a b ha hb ab
    have h := convexOn_exp.2 (mem_univ (p.1+p.2)) (mem_univ (q.1+q.2)) ha hb ab
    simp [E, mul_add] at h ⊢
    convert h using 2
    ring_nf
  · intro h
    have k := h.2 (mem_univ ((0,2):P)) (mem_univ ((2,0):P))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [B] at k
  · intro x y s t
    rw [expSecond]
    exact ⟨rfl,by positivity⟩

end Arche.Lessons.Astra.ClaimsDevAnaOptimisationConvexRoadAndLand2.Plane
