import Mathlib

namespace Arche.Lessons.PlaneGeometry.Desargues
open Matrix
variable {K : Type*} [Field K]

-- Origin O. Distinct rays give unique coefficients in each ordered pair.
def independent (A B : K × K) : Prop :=
  ∀ s t u v : K, s • A + t • B = u • A + v • B → s = u ∧ t = v

structure Side (A B P : K × K) (a b : K) where
  s : K
  t : K
  first : P = s • A + (1-s) • B
  second : P = (t*a) • A + ((1-t)*b) • B

structure Figure (A B C P Q R : K × K) (a b c : K) where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  a1 : a ≠ 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  ab : independent A B
  bc : independent B C
  ca : independent C A
  triangle : independent (A-C) (B-C)
  prime : independent (a • A-c • C) (b • B-c • C)
  p : Side A B P a b
  q : Side B C Q b c
  r : Side C A R c a

def weight (a b : K) := 1/(1-a)-1/(1-b)
def scaled (a : K) (A : K × K) := (a/(1-a)) • A

lemma difference {A B P : K × K} {a b : K}
    (i : independent A B) (h : Side A B P a b) (ha : a ≠ 1) (hb : b ≠ 1) :
    weight a b ≠ 0 ∧ weight a b • P = scaled a A - scaled b B := by
  obtain ⟨u,v⟩ := i _ _ _ _ (h.first.symm.trans h.second)
  have sum : h.t*a+(1-h.t)*b = 1 := by linear_combination -u-v
  have ne : a ≠ b := by
    intro e
    apply ha
    linear_combination sum + (1-h.t)*e
  have den := sub_ne_zero.mpr ne
  have da := sub_ne_zero.mpr ha.symm
  have db := sub_ne_zero.mpr hb.symm
  have t : h.t = (1-b)/(a-b) := by
    apply (eq_div_iff den).mpr
    linear_combination sum
  have w : weight a b = (a-b)/((1-a)*(1-b)) := by
    unfold weight
    field_simp
    ring
  rw [w]
  refine ⟨div_ne_zero den (mul_ne_zero da db),?_⟩
  rw [h.second,t,smul_add,smul_smul,smul_smul,scaled,scaled,sub_eq_add_neg (_ • A) (_ • B),← neg_smul]
  congr 2 <;> field_simp; ring

variable {A B C P Q R : K × K} {a b c : K}

/-- geo.plane.desargues.proof-by-coordinates. Telescope three weighted differences. -/
theorem coordinates (h : Figure A B C P Q R a b c) :
    ∃ u v : K, u+v = 1 ∧ P = u • Q + v • R := by
  obtain ⟨l,p⟩ := difference h.ab h.p h.a1 h.b1
  obtain ⟨_,q⟩ := difference h.bc h.q h.b1 h.c1
  obtain ⟨_,r⟩ := difference h.ca h.r h.c1 h.a1
  have total : weight a b • P + weight b c • Q + weight c a • R = 0 := by
    rw [p,q,r]; abel
  have sum : weight a b + weight b c + weight c a = 0 := by unfold weight; ring
  refine ⟨-weight b c / weight a b,-weight c a / weight a b,?_,?_⟩
  · rw [← add_div,div_eq_iff l]; linear_combination -sum
  · apply (smul_right_injective (K × K) l)
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ l,mul_div_cancel₀ _ l,
      neg_smul,neg_smul]
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg,neg_add,neg_neg,neg_neg,← add_assoc,total])

-- Space in the affine frame S,A,B,C. S is zero and Π has coordinate sum 1.
-- S'=(1-σ)O, A'=aA+(1-a)O. A₁=rA=(1-t)S'+tA'.
structure Lift (σ a : K) where
  r : K
  t : K
  axis : r = t*a
  cancelO : (1-t)*(1-σ)+t*(1-a) = 0
  nz : r ≠ 0
  outside : r ≠ 1

def liftPoint (σ a : K) (s0 : σ ≠ 0) (s1 : σ ≠ 1) (sa : σ ≠ a)
    (a0 : a ≠ 0) (a1 : a ≠ 1) : Lift σ a := by
  have d := sub_ne_zero.mpr sa.symm
  let t := (1-σ)/(a-σ)
  refine ⟨t*a,t,rfl,?_,mul_ne_zero (div_ne_zero (sub_ne_zero.mpr s1.symm) d) a0,?_⟩
  · unfold t; field_simp; ring
  · intro h
    unfold t at h
    field_simp at h
    apply mul_ne_zero s0 (sub_ne_zero.mpr a1)
    linear_combination -h

-- The lifts on the coordinate axes are affinely independent. Their plane
-- is x/rA + y/rB + z/rC = 1, distinct from Π since rA ≠ 1.
lemma liftedTriangle {σ : K} (l : Lift σ a) (m : Lift σ b) (n : Lift σ c)
    (x y z : K) (hx : x*l.r = 0) (hy : y*m.r = 0) (hz : z*n.r = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 :=
  ⟨(mul_eq_zero.mp hx).resolve_right l.nz,(mul_eq_zero.mp hy).resolve_right m.nz,
    (mul_eq_zero.mp hz).resolve_right n.nz⟩

-- In the SAB plane the S'A'B' plane cuts out precisely the line joining
-- the two lifts. In coordinates relative to A,B,O eliminate the O term.
lemma cut {σ : K} (s1 : σ ≠ 1) (l : Lift σ a) (m : Lift σ b)
    (x y u v : K) (hx : x = u*a) (hy : y = v*b)
    (plane : (1-u-v)*(1-σ)+u*(1-a)+v*(1-b) = 0) :
    x/l.r+y/m.r = 1 := by
  have lx : x/l.r*l.t = u := by
    rw [div_mul_eq_mul_div,div_eq_iff l.nz,l.axis,hx]; ring
  have my : y/m.r*m.t = v := by
    rw [div_mul_eq_mul_div,div_eq_iff m.nz,m.axis,hy]; ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr s1.symm)
  linear_combination (x/l.r)*l.cancelO + (y/m.r)*m.cancelO - plane +
    (a-σ)*lx + (b-σ)*my

lemma inCut (φ : K →+* AlgebraicClosure K) {σ : AlgebraicClosure K}
    (s1 : σ ≠ 1) (l : Lift σ (φ a)) (m : Lift σ (φ b))
    (i : independent A B) (h : Side A B P a b) :
    φ h.s * (1/l.r-1) + φ (1-h.s) * (1/m.r-1) = 0 := by
  obtain ⟨u,v⟩ := i _ _ _ _ (h.first.symm.trans h.second)
  have U := congrArg φ u
  have V := congrArg φ v
  simp only [map_mul,map_sub,map_one] at U V
  have H := cut s1 l m (φ h.s) (1-φ h.s) (φ h.t) (1-φ h.t) U V
    (by linear_combination U+V)
  rw [map_sub,map_one]
  linear_combination H

/-- geo.plane.desargues.proof-through-space. Intersect the lifted plane with Π
and descend the resulting affine dependence to the ground field. -/
theorem space (h : Figure A B C P Q R a b c) :
    ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x+y+z = 0 ∧
      x • P + y • Q + z • R = 0 := by
  classical
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨σ,hs⟩ := Infinite.exists_notMem_finset ({0,1,φ a,φ b,φ c} : Finset _)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hs
  obtain ⟨s0,s1,sa,sb,sc⟩ := hs
  have nz (t : K) (ht : t ≠ 0) : φ t ≠ 0 := by simpa using ht
  have no (t : K) (ht : t ≠ 1) : φ t ≠ 1 := fun e => ht (φ.injective (e.trans (map_one φ).symm))
  let l := liftPoint σ (φ a) s0 s1 sa (nz a h.a0) (no a h.a1)
  let m := liftPoint σ (φ b) s0 s1 sb (nz b h.b0) (no b h.b1)
  let n := liftPoint σ (φ c) s0 s1 sc (nz c h.c0) (no c h.c1)
  have _triangle := liftedTriangle l m n
  have p := inCut φ s1 l m h.ab h.p
  have q := inCut φ s1 m n h.bc h.q
  have r := inCut φ s1 n l h.ca h.r
  let M : Matrix (Fin 3) (Fin 3) K :=
    !![h.p.s,1-h.p.s,0; 0,h.q.s,1-h.q.s; 1-h.r.s,0,h.r.s]
  have det : M.det = 0 := by
    apply φ.injective
    rw [map_zero,φ.map_det,← exists_mulVec_eq_zero_iff]
    refine ⟨![1/l.r-1,1/m.r-1,1/n.r-1],?_,?_⟩
    · intro he
      have e : 1/l.r-1 = 0 := congrFun he 0
      apply l.outside; simpa using ((div_eq_iff l.nz).mp (sub_eq_zero.mp e)).symm
    · ext i
      fin_cases i <;> simp [M,mulVec,dotProduct,Fin.sum_univ_succ] at p q r ⊢ <;>
        first | exact p | exact q | exact (add_comm _ _).trans r
  obtain ⟨v,hv,dep⟩ := exists_vecMul_eq_zero_iff.mpr det
  have d0 := congrFun dep 0
  have d1 := congrFun dep 1
  have d2 := congrFun dep 2
  simp [M,vecMul,dotProduct,Fin.sum_univ_succ] at d0 d1 d2
  refine ⟨v 0,v 1,v 2,?_,by linear_combination d0+d1+d2,?_⟩
  · by_contra! e
    apply hv
    ext i
    fin_cases i <;> simp [e.1,e.2.1,e.2.2]
  · simp only [h.p.first,h.q.first,h.r.first]
    calc
      _ = (v 0*h.p.s+v 2*(1-h.r.s)) • A + (v 0*(1-h.p.s)+v 1*h.q.s) • B +
          (v 1*(1-h.q.s)+v 2*h.r.s) • C := by module
      _ = 0 := by rw [d0,d1,d2]; simp

end Arche.Lessons.PlaneGeometry.Desargues
