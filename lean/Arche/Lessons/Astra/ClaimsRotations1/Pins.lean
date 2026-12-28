import Arche.Lessons.Astra.ClaimsRotations1.Restrict

namespace Arche.Lessons.Astra.ClaimsRotations1.Pins

open Plane Set
open scoped Real ComplexConjugate
noncomputable section

def root (n : ℕ) := Complex.exp (2 * π * Complex.I / n)

lemma primitive {n : ℕ} (h : 2 ≤ n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n (by omega)

lemma root_ne {n : ℕ} (h : 2 ≤ n) : root n ≠ 1 := by
  intro e
  have a := (primitive h).eq_orderOf
  rw [e, orderOf_one] at a
  omega

def turn (p : ℂ) (n : ℕ) : Motion :=
  ⟨root n,(1-root n)*p,by
    by_cases h : n = 0
    · simp [root,h]
    · exact (Complex.isPrimitiveRoot_exp n h).norm'_eq_one h⟩

def pins (p q : ℂ) (m n : ℕ) : Subgroup Motion :=
  Subgroup.closure {turn p m, turn q n}

/-- The two products have the same angle but distinct translation parts. -/
private lemma hidden {p q : ℂ} (hp : p ≠ q) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ v ∈ shifts (pins p q m n), v ≠ 0 := by
  let G := pins p q m n
  let g := turn p m
  let h := turn q n
  have hg : g ∈ G := Subgroup.subset_closure (by simp [g])
  have hh : h ∈ G := Subgroup.subset_closure (by simp [h])
  let v := (1-root m)*(1-root n)*(p-q)
  have he : shift v * (h*g) = g*h := by
    ext1 <;> simp [g,h,turn,v] <;> ring
  refine ⟨v,?_,mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (root_ne hm).symm)
    (sub_ne_zero.mpr (root_ne hn).symm)) (sub_ne_zero.mpr hp)⟩
  change shift v ∈ G
  rw [← mul_inv_cancel_right (shift v) (h*g), he]
  exact G.mul_mem (G.mul_mem hg hh) (G.inv_mem (G.mul_mem hh hg))

private lemma compatible {p q : ℂ} (hp : p ≠ q) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : Tidy (pins p q m n)) : (m ∣ 4 ∧ n ∣ 4) ∨ (m ∣ 6 ∧ n ∣ 6) := by
  have t := hidden hp hm hn
  have a : turn p m ∈ pins p q m n := Subgroup.subset_closure (by simp)
  have b : turn q n ∈ pins p q m n := Subgroup.subset_closure (by simp)
  have pm : root m ^ 4 = 1 ∨ root m ^ 6 = 1 := Restrict.powers h t a
  have pn : root n ^ 4 = 1 ∨ root n ^ 6 = 1 := Restrict.powers h t b
  have both : (root m * root n)^4 = 1 ∨ (root m * root n)^6 = 1 :=
    Restrict.powers h t ((pins p q m n).mul_mem a b)
  simp only [← (primitive hm).pow_eq_one_iff_dvd, ← (primitive hn).pow_eq_one_iff_dvd]
  rw [mul_pow,mul_pow] at both
  rcases pm with pm|pm <;> rcases pn with pn|pn <;> rcases both with both|both <;>
    simp_all

private structure Grid where
  q : ℂ
  k : ℤ
  quadratic : q^2 = k*q-1
  im : q.im ≠ 0

private def lattice (L : Grid) : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b*L.q}
  one_mem' := ⟨1,0,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c+b*d*L.k,?_⟩
    push_cast
    linear_combination (b:ℂ)*d*L.quadratic

private lemma finite_grid (L : Grid) (C : Set ℂ) (hc : IsCompact C) :
    (C ∩ (lattice L : Set ℂ)).Finite := by
  let y (z : ℂ) := z.im / L.q.im
  let x (z : ℂ) := z.re - y z * L.q.re
  have cy : Continuous y := by unfold y; fun_prop
  have cx : Continuous x := by unfold x; fun_prop
  let A := ((↑) : ℤ → ℝ) ⁻¹' (x '' C)
  let B := ((↑) : ℤ → ℝ) ⁻¹' (y '' C)
  have fa : A.Finite := (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hc.image cx)).finite_of_discrete
  have fb : B.Finite := (Int.isClosedEmbedding_coe_real.isCompact_preimage
    (hc.image cy)).finite_of_discrete
  refine ((fa.prod fb).image (fun t => (t.1:ℂ) + t.2*L.q)).subset ?_
  rintro _ ⟨hz,a,b,rfl⟩
  have ey : y ((a:ℂ) + b*L.q) = b := by simp [y, Complex.mul_im, L.im]
  refine ⟨(a,b),⟨⟨_,hz,?_⟩,⟨_,hz,ey⟩⟩,rfl⟩
  simp [x,ey,Complex.mul_re]
