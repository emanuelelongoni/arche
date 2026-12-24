import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Morley
open Complex Real
open scoped ComplexConjugate

def E (x : ℝ) := Complex.exp (x * I)
lemma addE (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

lemma cube (x : ℝ) : E x ^ 3 = E (3*x) := by
  rw [show 3*x = x+x+x by ring, addE, addE]; ring

lemma turn {x : ℝ} (h : 0 < x) (k : x < 2*π) : E x ≠ 1 := by
  intro e
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp e
  have t := congrArg Complex.im hn
  simp at t
  rcases le_or_gt n 0 with l|l
  · have u : (n : ℝ) ≤ 0 := by exact_mod_cast l
    nlinarith [Real.pi_pos]
  · have u : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.pi_pos]

-- L is the doubled-direction coefficient of the side reflection.
def mirror (L a x : ℂ) := a + L * conj (x-a)
def rot (A a x : ℂ) := a + A*(x-a)
structure Side (L a b : ℂ) : Prop where
  unit : L * conj L = 1
  axis : mirror L a b = b

lemma shift {L a b : ℂ} (s : Side L a b) (x : ℂ) :
    mirror L a x = mirror L b x := by
  have h := s.axis
  simp only [mirror, map_sub] at *
  linear_combination h

-- The two lines have doubled directions A L and L/B.
def meets (A B L a b p : ℂ) :=
  mirror (A*L) a p = p ∧ B*(p-b) = L*conj (p-b) ∧ p ≠ a ∧ p ≠ b

lemma fixed {A B L a b p : ℂ} (s : Side L a b) (m : meets A B L a b p)
    (h : A*B ≠ 1) : ∀ x, rot A a (rot B b x) = x ↔ x = p := by
  have f : rot B b p = mirror L b p := by unfold rot mirror; rw [m.2.1]
  have g : rot A a (rot B b p) = p := by
    rw [f, ← shift s]
    convert m.1 using 1
    simp only [rot, mirror, add_sub_cancel_left]
    ring
  intro x
  refine ⟨fun e => ?_, by rintro rfl; exact g⟩
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  unfold rot at e g
  linear_combination e - g

lemma triple {L M A a b : ℂ} (s : Side L a b) (e : A^3*L=M) (x : ℂ) :
    rot A a (rot A a (rot A a x)) = mirror M a (mirror L a x) := by
  rw [← e]
  simp only [rot, mirror, add_sub_cancel_left, map_mul, starRingEnd_self_apply]
  linear_combination -A^3*(x-a)*s.unit

lemma cancel {L a b : ℂ} (s : Side L a b) (x : ℂ) :
    mirror L a (mirror L b x) = x := by
  rw [← shift s]
  simp only [mirror, add_sub_cancel_left, map_mul, starRingEnd_self_apply]
  linear_combination (x-a)*s.unit

lemma algebra (A B C d e p q r j : ℂ) (prod : A*B*C=j)
    (root : j^2+j+1=0) (j3 : j^3=1) (nb : B^3 ≠ 1)
    (ab : A*B ≠ 1) (bc : B*C ≠ 1) (ca : C*A ≠ 1)
    (zero : (B^2+B+1)*d+B^3*(C^2+C+1)*e=0)
    (hp : A*(B*p+d)=p) (hq : B*(C*q+e)+d=q) (hr : C*(A*r)+e=r) :
    p+j*q+j^2*r=0 := by
  have nz : B^2+B+1 ≠ 0 := by
    intro h; apply nb; linear_combination (B-1)*h
  let t := -e/(B^2+B+1)
  have he : e = -t*(B^2+B+1) := by unfold t; rw [← neg_div, neg_neg, div_mul_cancel₀ _ nz]
  have hd : d = t*B^3*(C^2+C+1) := by
    apply mul_left_cancel₀ nz
    linear_combination zero - B^3*(C^2+C+1)*he
  have fac (x : ℂ) : x^2+x+1=(x-j)*(x-j^2) := by
    linear_combination x*root - j3
  have ep : p=t*j*B^2*(C-j^2) := by
    rw [hd, fac] at hp
    apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
    linear_combination hp - t*B^2*(C-j^2)*prod
  have er : r= -t*B*(B-j^2) := by
    rw [he, fac] at hr
    apply mul_left_cancel₀ (sub_ne_zero.mpr ca)
    linear_combination hr + t*(B-j^2)*prod
  have eq : q= -t*B*(B*C+B+1) := by
    rw [he, hd] at hq
    apply mul_left_cancel₀ (sub_ne_zero.mpr bc)
    linear_combination hq
  rw [ep, er, eq]
  linear_combination -t*B^2*root + t*B*(j-B)*j3

lemma pair {x y : ℝ} (hx : 0<x) (hy : 0<y) (h : x+y<2*π) :
    E x * E y ≠ 1 := by rw [← addE]; exact turn (by linarith) h

/-- geo.plane.morley.proof. Angles x,y,z are twice the third angles.
The side directions are recorded modulo π by their doubled phases.
The conclusion uses the positive 120 degree turn from pq to qr. -/
theorem morley (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (sum : x+y+z=2*π/3) (b c L M N p q r : ℂ)
    (l : Side L 0 b) (m : Side M b c) (n : Side N c 0)
    (a1 : E (3*x)*L=N) (a2 : E (3*y)*M=L) (a3 : E (3*z)*N=M)
    (u : meets (E x) (E y) L 0 b p) (v : meets (E y) (E z) M b c q)
    (w : meets (E z) (E x) N c 0 r) :
    p ≠ r ∧ r-q = E (2*π/3)*(q-p) := by
  have ab := pair hx hy (by linarith)
  have bc := pair hy hz (by linarith)
  have ca := pair hz hx (by linarith)
  have hp := (fixed l u ab p).2 rfl
  have hq := (fixed m v bc q).2 rfl
  have hr := (fixed n w ca r).2 rfl
  have ident : rot (E x) 0 (rot (E x) 0 (rot (E x) 0
      (rot (E y) b (rot (E y) b (rot (E y) b
      (rot (E z) c (rot (E z) c (rot (E z) c 0)))))))) = 0 := by
    rw [← cube] at a1 a2 a3
    rw [triple l a1, triple m a2, triple n a3, cancel l, cancel m, shift n]; simp [mirror]
  let j := E (2*π/3)
  have prod : E x*E y*E z=j := by rw [← addE, ← addE, sum]
  have j3 : j^3=1 := by
    unfold j; rw [cube, show 3*(2*π/3)=2*π by ring]
    simp [E]
  have root : j^2+j+1=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show j ≠ 1 from turn (by linarith) (by linarith)))
    linear_combination j3
  have nb : E y^3 ≠ 1 := by rw [cube]; exact turn (by linarith) (by linarith)
  have nx : E x ≠ 0 := Complex.exp_ne_zero _
  unfold rot at hp hq hr ident
  have rel := algebra (E x) (E y) (E z) (b-E y*b) (c-E z*c) p q r j prod root j3 nb ab bc ca
    (by apply mul_left_cancel₀ (pow_ne_zero 3 nx); linear_combination ident)
    (by linear_combination hp) (by linear_combination hq) (by linear_combination hr)
  constructor
  · intro eq
    have h := u.1
    have k := w.2.1
    rw [← eq, ← a1, ← cube] at k
    simp only [mirror, zero_add, sub_zero] at h k
    apply turn hx (by linarith)
    apply mul_left_cancel₀ nx
    apply mul_left_cancel₀ u.2.2.1
    linear_combination -k - E x^2*h
  · change r-q = j*(q-p)
    linear_combination j*rel - q*root - r*j3
end Arche.Lessons.PlaneGeometry.Morley
