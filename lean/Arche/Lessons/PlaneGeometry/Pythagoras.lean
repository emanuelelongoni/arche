import Mathlib

noncomputable section
namespace Arche.Lessons.PlaneGeometry.Pythagoras
open Complex
open scoped ComplexConjugate

-- Signed parallelogram area. A positively oriented triangle has half this area.
def D (x y : ℂ) := x.re*y.im-x.im*y.re

lemma scale (k x y : ℂ) :
    D (k*conj x) (k*conj y) = -(‖k‖^2)*D x y := by
  rw [Complex.sq_norm]; simp [D, normSq_apply]; ring

lemma square (x : ℂ) : D x (I*x) = ‖x‖^2 := by
  rw [Complex.sq_norm]; simp [D, normSq_apply]

-- The two reflected similarities centred at the acute vertices send
-- the opposite endpoint to zero and the right vertex to the same foot.
def foot (p q : ℂ) := p - p / conj (p-q) * conj p

lemma common (p q : ℂ) (right : (p*conj q).re = 0) (h : p ≠ q) :
    foot p q = foot q p := by
  have cross : p*conj q+q*conj p=0 := by
    simp at right
    apply Complex.ext <;> simp <;> nlinarith
  unfold foot
  rw [show q-p = -(p-q) by ring, map_neg]
  have nz : conj (p-q) ≠ 0 := by exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h)
  field_simp
  rw [map_sub]
  linear_combination -cross

lemma projection (p q : ℂ) (h : p ≠ q) :
    p-foot p q = ((normSq p / normSq (p-q) : ℝ) : ℂ)*(p-q) := by
  unfold foot
  rw [sub_sub_cancel, ofReal_div, ← mul_conj, ← mul_conj]
  have nz := sub_ne_zero.mpr h
  have nz' : conj (p-q) ≠ 0 := by exact (map_ne_zero (starRingEnd ℂ)).mpr nz
  field_simp

lemma split (p q : ℂ) (h : p ≠ q) :
    D p q = -D (p-foot p q) (-foot p q) - D (-foot p q) (q-foot p q) := by
  have e := projection p q h
  have s := congrArg Complex.re e
  have t := congrArg Complex.im e
  simp at s t
  unfold D; simp
  linear_combination (p.re-q.re)*t - (p.im-q.im)*s

lemma small (p q : ℂ) (h : p ≠ q) :
    D (p-foot p q) (-foot p q) = -(‖p‖/‖p-q‖)^2*D p q := by
  let k := p / conj (p-q)
  have e : p-foot p q = k * conj p := by simp [foot,k]
  have f : -foot p q = k * conj q := by
    have nz : conj (p-q) ≠ 0 := by exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h)
    unfold foot k
    field_simp
    rw [map_sub]; ring
  rw [e,f,scale]
  rw [show ‖k‖ = ‖p‖/‖p-q‖ by unfold k; rw [norm_div, Complex.norm_conj]]

/-- geo.plane.pythagoras.proof-by-similar-triangles, with C at zero. -/
theorem similar (p q : ℂ) (right : (p*conj q).re = 0) (pos : 0 < D p q) :
    ‖q‖^2+‖p‖^2=‖p-q‖^2 := by
  have h : p ≠ q := by intro e; rw [e] at pos; simp [D,mul_comm] at pos
  have a := small q p h.symm
  rw [← common p q right h, norm_sub_rev q p,
      show D q p = -D p q by unfold D; ring] at a
  have areas := split p q h
  rw [small p q h, show D (-foot p q) (q-foot p q) =
      -D (q-foot p q) (-foot p q) by unfold D; ring, a] at areas
  have nz := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  field_simp at areas
  nlinarith

lemma perp (p q : ℂ) (right : (p*conj q).re = 0) :
    D (I*(p-q)) (foot p q) = 0 := by
  have e : foot p q * conj (p-q) = p * conj (p-q) - p * conj p := by
    by_cases h : p=q
    · subst q; simp at right; simp [mul_conj, normSq_apply, right]
    have nz : conj (p-q) ≠ 0 := by exact (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr h)
    unfold foot; field_simp
  have a := congrArg Complex.re e
  simp at a right
  simp [D]
  nlinarith

lemma rectangle (p q : ℂ) (right : (p*conj q).re = 0) (h : p ≠ q) :
    ‖p‖^2=‖p-q‖*‖p-foot p q‖ := by
  have first : D p (I*p) = D (p-q) (I*p) := by
    simp [D] at *; nlinarith
  have rotate : D (p-q) (I*p) = D (I*(p-q)) (-p) := by simp [D]; ring
  have second : D (I*(p-q)) (-p) = D (I*(p-q)) (-(p-foot p q)) := by
    have a := perp p q right
    simp [D] at a ⊢; nlinarith
  rw [← square p, first, rotate, second, projection p q h, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (normSq_nonneg _) (normSq_nonneg _))]
  have e := square (p-q)
  simp [D] at e ⊢
  linear_combination (normSq p / normSq (p-q))*e

/-- geo.plane.pythagoras.proof-by-shearing, with both rectangle identities. -/
theorem shearing (p q : ℂ) (right : (p*conj q).re = 0) (h : p ≠ q) :
    ‖q‖^2+‖p‖^2=‖p-q‖^2 := by
  have a := rectangle p q right h
  have b := rectangle q p (by simp at right ⊢; nlinarith) h.symm
  rw [← common p q right h, norm_sub_rev q p] at b
  have between : ‖p-foot p q‖+‖q-foot p q‖=‖p-q‖ := by
    have e := projection q p h.symm
    rw [← common p q right h, show q-p = -(p-q) by ring] at e
    let s := normSq p / normSq (p-q)
    let t := normSq q / normSq (-(p-q))
    have sum : (s:ℂ)*(p-q)+(t:ℂ)*(p-q)=p-q := by
      have f := projection p q h
      change q-_ = (t:ℂ)*_ at e
      change p-_ = (s:ℂ)*_ at f
      linear_combination -f + e
    have st : s+t=1 := by
      apply Complex.ofReal_injective
      rw [ofReal_add, ofReal_one]
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      simpa [add_mul] using sum
    have hs : 0 ≤ s := div_nonneg (normSq_nonneg _) (normSq_nonneg _)
    have ht : 0 ≤ t := div_nonneg (normSq_nonneg _) (normSq_nonneg _)
    rw [projection p q h, e]
    change ‖(s:ℂ)*(p-q)‖+‖(t:ℂ)*(-(p-q))‖=_
    simp [norm_sub_rev q p, abs_of_nonneg hs, abs_of_nonneg ht, ← add_mul, st]
  rw [a,b]; linear_combination ‖p-q‖*between

-- Twice the signed polygon area is the sum of D along its edges.
def quad (p q r s : ℂ) := (D p q+D q r+D r s+D s p)/2
def tri (x y z : ℂ) := (D x y+D y z+D z x)/2

/-- geo.plane.pythagoras.proof-by-four-triangles in leg-aligned coordinates. -/
theorem four (a b : ℝ) (_ha : 0<a) (_hb : 0<b) :
    a^2+b^2=‖(b:ℂ)+a*I‖^2 := by
  let X : ℂ := ↑(a+b)
  let Y := I*X
  let P : ℂ := a
  let Q : ℂ := X+a*I
  let R : ℂ := b+Y
  let S : ℂ := b*I
  let v : ℂ := b+a*I
  have sides : Q=P+v ∧ R=P+v+I*v ∧ S=P+I*v := by
    simp [Q,P,R,S,X,Y,v]; constructor <;> ring_nf; simp [I_sq]
  have middle : quad P Q R S = ‖v‖^2 := by
    rw [sides.1,sides.2.1,sides.2.2,← square]
    simp [quad,D]; ring
  have outer : quad 0 X (X+Y) Y = (a+b)^2 := by simp [X,Y,quad,D]; ring
  have pieces : tri 0 P S + tri X Q P + tri (X+Y) R Q + tri Y S R = 4*(a*b/2) := by
    simp [tri,D,X,Y,P,Q,R,S]; ring
  have add : quad 0 X (X+Y) Y =
      tri 0 P S + tri X Q P + tri (X+Y) R Q + tri Y S R + quad P Q R S := by
    simp [quad,tri,D,X,Y,P,Q,R,S]; ring
  rw [outer,pieces,middle] at add
  change _ = ‖v‖^2
  linarith
end Arche.Lessons.PlaneGeometry.Pythagoras
