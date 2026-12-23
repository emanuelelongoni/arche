import Mathlib
import Arche.Lessons.QuadraticForms.Local
import Arche.Lessons.QuadraticForms.Ternary

/-! Auxiliary lemmas for `nt.quadratic.hasse-minkowski.proof` and `nt.quadratic.three-squares.proof`: zeros of
diagonal forms in few variables, cutting a form into two pieces, and extension of scalars. -/

namespace Arche.Lessons.QuadraticForms.Shared2
open Shared Representing Diagonal Invariant Local QuadraticMap Module TensorProduct

section Field
variable {K : Type*} [Field K] {n : ℕ} {a b c s t : K}

/-- `⟨a,b⟩` has the value `t` exactly if `(at,bt) = 1`. -/
lemma pairSymbol (two : (2 : K) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    (∃ x, diag ![a,b] x = t) ↔ hilb (a*t) (b*t) = 1 := by
  rw [hilb_value two (mul_ne_zero ha ht) (mul_ne_zero hb ht)]
  constructor
  · rintro ⟨x,h⟩
    rw [diag_apply,Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h
    exact ⟨![x 0/t,x 1/t],by rw [pairValue]; field_simp; linear_combination h⟩
  · rintro ⟨x,h⟩
    rw [diag_apply,Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at h
    exact ⟨![x 0*t,x 1*t],by rw [pairValue]; linear_combination t*h⟩

/-- The values of a form are closed under multiplication by squares. -/
lemma valueSim {V : Type*} [AddCommGroup V] [Module K V] {q : QuadraticForm K V} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : Sim t s) (v : ∃ x, q x = s) : ∃ x, q x = t := by
  obtain ⟨c,-,rfl⟩ := h.exists ht hs
  obtain ⟨x,rfl⟩ := v
  exact ⟨c•x,by rw [QuadraticMap.map_smul,smul_eq_mul]; ring⟩

/-- Two variables: `⟨a,b⟩` has a zero exactly if `-ab` is a square. -/
lemma twoVariables {a : Fin 2 → K} (h0 : a 0 ≠ 0) : Isotropic (diag a) ↔ IsSquare (-(a 0*a 1)) := by
  constructor
  · rintro ⟨x,ne,e⟩
    rw [diag_apply,Fin.sum_univ_two] at e
    have y0 : x 1 ≠ 0 := by
      intro z
      have x0 : x 0 = 0 := by rw [z] at e; simpa [h0] using e
      exact ne (funext fun i => by fin_cases i <;> assumption)
    exact ⟨a 0*x 0/x 1,by field_simp; linear_combination -e⟩
  · rintro ⟨c,hc⟩
    refine ⟨![c,a 0],fun z => h0 (congrFun z 1),?_⟩
    rw [diag_apply,Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination -a 0*hc

/-- Three variables: the zeros of `⟨a,b,c⟩` are the solutions of `z² = -acx² - bcy²`. -/
lemma threeVariables {a : Fin 3 → K} (hc : a 2 ≠ 0) :
    Isotropic (diag a) ↔ Solvable (-(a 0*a 2)) (-(a 1*a 2)) := by
  constructor
  · rintro ⟨x,ne,e⟩
    rw [diag_apply,Fin.sum_univ_three] at e
    refine ⟨x 0,x 1,a 2*x 2,fun z => ne (funext fun i => ?_),by linear_combination a 2*e⟩
    simp only [Prod.mk.injEq] at z
    fin_cases i
    · exact z.1
    · exact z.2.1
    · exact (mul_eq_zero.mp z.2.2).resolve_left hc
  · rintro ⟨x,y,z,ne,e⟩
    refine ⟨![x,y,z/a 2],fun h => ne ?_,?_⟩
    · have h0 : x = 0 := congrFun h 0
      have h1 : y = 0 := congrFun h 1
      have h2 : z/a 2 = 0 := congrFun h 2
      rw [h0,h1,(div_eq_zero_iff.mp h2).resolve_right hc]
    · rw [diag_apply,Fin.sum_univ_three]
      simp only [Matrix.cons_val]
      field_simp; linear_combination e

/-- The idea of nt.quadratic.hasse-minkowski.proof: `⟨a₁,…,aₙ⟩ = h ⊥ (-g)` with `h = ⟨a₁,a₂⟩`. -/
lemma cutValue (a x : Fin (n+2) → K) : diag a x =
    diag ![a 0,a 1] ![x 0,x 1] - diag (fun i => -a i.succ.succ) (fun i => x i.succ.succ) := by
  rw [pairValue,diag_apply,diag_apply,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [show (Fin.succ 0 : Fin (n+2)) = 1 from rfl]; ring

lemma cut {a : Fin (n+2) → K} (h : Isotropic (diag a)) :
    Isotropic ((diag ![a 0,a 1]).prod (-(diag fun i => -a i.succ.succ))) := by
  obtain ⟨x,ne,e⟩ := h
  refine ⟨(![x 0,x 1],fun i => x i.succ.succ),fun z => ne (funext fun i => ?_),?_⟩
  · have z1 := congrArg Prod.fst z
    have z2 := congrArg Prod.snd z
    refine Fin.cases (congrFun z1 0) (fun j => Fin.cases (congrFun z1 1) (fun k => congrFun z2 k) j) i
  · rw [QuadraticMap.prod_apply,neg_apply,← sub_eq_add_neg,← cutValue,e]

/-- A common value of both pieces gives a zero. -/
lemma join {a : Fin (n+2) → K} (ht : t ≠ 0) (h : ∃ x, diag ![a 0,a 1] x = t)
    (g : ∃ y, diag (fun i => -a i.succ.succ) y = t) : Isotropic (diag a) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  have e : diag a (Fin.cons (x 0) (Fin.cons (x 1) y : Fin (n+1) → K) : Fin (n+2) → K) = 0 := by
    rw [cutValue]
    have : ![x 0,x 1] = x := by ext i; fin_cases i <;> rfl
    change diag ![a 0,a 1] ![x 0,x 1] - diag (fun i => -a i.succ.succ) y = 0
    rw [this,hx,hy,sub_self]
  refine ⟨_,fun z => ht ?_,e⟩
  have h0 : x 0 = 0 := congrFun z 0
  have h1 : x 1 = 0 := congrFun z 1
  rw [← hx,diag_apply,Fin.sum_univ_two,h0,h1]; ring

lemma prodSwap {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (q : QuadraticForm K V)
    (q' : QuadraticForm K W) : (q.prod q').Equivalent (q'.prod q) :=
  ⟨⟨LinearEquiv.prodComm K V W,fun x => by
    change (q'.prod q) (x.2,x.1) = _
    rw [QuadraticMap.prod_apply,QuadraticMap.prod_apply]; exact add_comm _ _⟩⟩

/-- nt.quadratic.representing for diagonal forms: `t` is a value of `q` exactly if `⟨-t⟩ ⊥ q` is isotropic. -/
lemma valueDiag (two : (2 : K) ≠ 0) {a : Fin n → K} (ha : ∀ i, a i ≠ 0) (t : K) :
    (∃ x, diag a x = t) ↔ Isotropic (diag (Fin.cons (-t) a : Fin (n+1) → K)) := by
  rw [value_iff two (nondegenerate two ha)]
  have e := (prodSwap (diag a) (line (-t))).trans (consSplit (-t) a)
  exact ⟨isotropicCongr e.symm,isotropicCongr e⟩

end Field

section Scalars
variable {A : Type*} [Field A] [Algebra ℚ A] {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- An isometry stays one after extension of the scalars. -/
lemma baseCongr {q : QuadraticForm ℚ V} {q' : QuadraticForm ℚ W} (h : q.Equivalent q') :
    (q.baseChange A).Equivalent (q'.baseChange A) := by
  obtain ⟨e⟩ := h
  let f := e.toLinearEquiv.baseChange ℚ A V W
  have k : (q'.baseChange A).comp f.toLinearMap = q.baseChange A := by
    refine _root_.baseChange_ext fun x => ?_
    change q'.baseChange A (1 ⊗ₜ[ℚ] (e x)) = _
    rw [QuadraticForm.baseChange_tmul,QuadraticForm.baseChange_tmul,e.map_app]
  exact ⟨⟨f,fun x => congrArg (fun r => r x) k⟩⟩

/-- Extension of scalars of `⟨a₁,…,aₙ⟩`. -/
lemma baseDiag {n : ℕ} (a : Fin n → ℚ) : ((diag a).baseChange A).Equivalent (diag fun i => algebraMap ℚ A (a i)) := by
  let f := TensorProduct.piScalarRight ℚ A A (Fin n)
  have k : (diag fun i => algebraMap ℚ A (a i)).comp f.toLinearMap = (diag a).baseChange A := by
    refine _root_.baseChange_ext fun x => ?_
    change diag _ (f (1 ⊗ₜ[ℚ] x)) = _
    rw [QuadraticForm.baseChange_tmul,diag_apply,diag_apply,mul_one,Algebra.smul_def,mul_one,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have fi : f (1 ⊗ₜ[ℚ] x) i = algebraMap ℚ A (x i) := by simp [f,Algebra.smul_def]
    rw [fi,map_mul,map_pow]
  exact ⟨⟨f,fun x => congrArg (fun r => r x) k⟩⟩

end Scalars

end Arche.Lessons.QuadraticForms.Shared2
