import Mathlib

namespace Arche.Lessons.PlaneGeometry.Pascal
variable {K : Type*} [Field K]

def chord {R : Type*} [CommRing R] (a b x y : R) := y-(a+b)*x+a*b

lemma roots {R : Type*} [CommRing R] (a b x : R) :
    chord a b x (x^2) = (x-a)*(x-b) := by unfold chord; ring

def cubic {R : Type*} [CommRing R] (a b c d e f x y : R) :=
  chord a b x y * chord c d x y * chord e f x y

lemma step1 {R : Type*} [CommRing R] (a b c d e f x : R) :
    cubic a b c d e f x (x^2) = cubic b c d e f a x (x^2) := by
  simp only [cubic, roots]
  ring

-- Synthetic division, replacing one y by x² at a time.
def quotient {R : Type*} [CommRing R] (a b c d e f x y : R) :=
  chord c d x y * chord e f x y + chord a b x (x^2) * chord e f x y +
    chord a b x (x^2) * chord c d x (x^2)

lemma divide {R : Type*} [CommRing R] (a b c d e f x y : R) :
    cubic a b c d e f x y - cubic a b c d e f x (x^2) =
      (y-x^2)*quotient a b c d e f x y := by
  unfold cubic quotient
  rw [show chord a b x y = chord a b x (x^2)+(y-x^2) by unfold chord; ring,
    show chord c d x y = chord c d x (x^2)+(y-x^2) by unfold chord; ring,
    show chord e f x y = chord e f x (x^2)+(y-x^2) by unfold chord; ring]
  ring

def coeff {R : Type*} [CommRing R] (a b c d e f : R) :=
  -((a+b)*(c*d+e*f)+(c+d)*(a*b+e*f)+(e+f)*(a*b+c*d))
def beta {R : Type*} [CommRing R] (a b c d e f : R) := a*b+c*d+e*f
def gamma {R : Type*} [CommRing R] (a b c d e f : R) := a*b*c*d+c*d*e*f+e*f*a*b

set_option maxHeartbeats 800000 in
lemma division {R : Type*} [CommRing R] (a b c d e f x y : R) :
    cubic a b c d e f x y - cubic b c d e f a x y = (y-x^2) *
      ((coeff a b c d e f - coeff b c d e f a)*x +
      (beta a b c d e f - beta b c d e f a)*y +
      (gamma a b c d e f - gamma b c d e f a)) := by
  have degree : quotient a b c d e f x y - quotient b c d e f a x y =
      (coeff a b c d e f - coeff b c d e f a)*x +
      (beta a b c d e f - beta b c d e f a)*y +
      (gamma a b c d e f - gamma b c d e f a) := by
    unfold quotient chord coeff beta gamma
    ring
  rw [← degree,mul_sub,← divide,← divide,step1 a b c d e f x]
  ring

open Polynomial

-- Restriction to chord ab tests divisibility by its prime linear equation.
lemma other {a b c d t : K} (ht : t = a ∨ t = b) (hc : t ≠ c) (hd : t ≠ d) :
    chord (C c) (C d) X ((C a+C b)*X-C a*C b) ≠ 0 := by
  intro h
  have k := congrArg (eval t) h
  simp [chord] at k
  have eq : (a+b)*t-a*b = t^2 := by rcases ht with rfl|rfl <;> ring
  rw [eq] at k
  exact mul_ne_zero (sub_ne_zero.mpr hc) (sub_ne_zero.mpr hd)
    ((roots c d t).symm.trans k)

lemma step2 (a b c d e f : K) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbf : b ≠ f) :
    ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧ ∀ x y,
    cubic a b c d e f x y - cubic b c d e f a x y = (y-x^2)*(u*x+v*y+w) := by
  refine ⟨_,_,_,?_,division a b c d e f⟩
  by_contra! h
  obtain ⟨hu,hv,hw⟩ := h
  let Y : K[X] := (C a+C b)*X-C a*C b
  have H := division (C a) (C b) (C c) (C d) (C e) (C f) X Y
  have U := congrArg (C : K →+* K[X]) hu
  have V := congrArg (C : K →+* K[X]) hv
  have W := congrArg (C : K →+* K[X]) hw
  simp only [coeff,beta,gamma,map_sub,map_add,map_neg,map_mul,map_zero] at U V W H
  have zero : chord (C a) (C b) X Y = 0 := by unfold chord Y; ring
  simp only [U,V,W,cubic,zero,zero_mul,add_zero,mul_zero,zero_sub,neg_eq_zero] at H
  exact mul_ne_zero (mul_ne_zero (other (Or.inl rfl) hab hac)
    (other (Or.inl rfl) had hae)) (other (Or.inr rfl) hbf hab.symm) H

def hit (a b c d : K) (p : K × K) :=
  chord a b p.1 p.2 = 0 ∧ chord c d p.1 p.2 = 0

lemma off {a b c d : K} {p : K × K} (h : hit a b c d p)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    p.2-p.1^2 ≠ 0 := by
  intro e
  unfold hit at h
  rw [sub_eq_zero.mp e,roots,roots] at h
  simp only [mul_eq_zero,sub_eq_zero] at h
  grind

/-- geo.plane.pascal.proof. Opposite chord intersections lie on one affine line. -/
theorem pascal (a b c d e f : K) (distinct : [a,b,c,d,e,f].Nodup)
    (p q r : K × K) (hp : hit a b d e p) (hq : hit b c e f q) (hr : hit c d f a r) :
    ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0) ∧ u*p.1+v*p.2+w = 0 ∧
      u*q.1+v*q.2+w = 0 ∧ u*r.1+v*r.2+w = 0 := by
  simp at distinct
  obtain ⟨u,v,w,hn,H⟩ := step2 a b c d e f (by tauto) (by tauto) (by tauto)
    (by tauto) (by tauto)
  have step3 (s : K × K) (hs : s.2-s.1^2 ≠ 0)
      (hz : cubic a b c d e f s.1 s.2 - cubic b c d e f a s.1 s.2 = 0) :
      u*s.1+v*s.2+w = 0 :=
    (mul_eq_zero.mp ((H _ _).symm.trans hz)).resolve_left hs
  have P := step3 p (off hp (by grind) (by grind) (by grind) (by grind))
    (by simp [cubic,hp.1,hp.2])
  have Q := step3 q (off hq (by grind) (by grind) (by grind) (by grind))
    (by simp [cubic,hq.1,hq.2])
  have R := step3 r (off hr (by grind) (by grind) (by grind) (by grind))
    (by simp [cubic,hr.1,hr.2])
  refine ⟨u,v,w,?_,P,Q,R⟩
  by_contra! h
  simp [h.1,h.2] at P
  simp [h.1,h.2,P] at hn

end Arche.Lessons.PlaneGeometry.Pascal
