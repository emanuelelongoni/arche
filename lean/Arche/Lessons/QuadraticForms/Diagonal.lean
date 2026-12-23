import Mathlib
import Arche.Lessons.QuadraticForms.Shared
import Arche.Lessons.QuadraticForms.Representing
import Arche.Lessons.Forms.Cancellation

/-! Diagonal forms `⟨a₁,…,aₙ⟩` and their isometries, for `nt.quadratic.invariant.proof` and
`nt.quadratic.local.proof`. Isometry is Mathlib's `QuadraticMap.Equivalent`. -/

namespace Arche.Lessons.QuadraticForms.Diagonal
open Shared Representing QuadraticMap Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n m : ℕ}

/-- The form `⟨a₁,…,aₙ⟩`. -/
abbrev diag (a : Fin n → K) : QuadraticForm K (Fin n → K) := weightedSumSquares K a

lemma diag_apply (a x : Fin n → K) : diag a x = ∑ i, a i*x i^2 := by
  simp [diag,weightedSumSquares_apply,_root_.sq]

lemma nondegenerate (two : (2 : K) ≠ 0) {a : Fin n → K} (h : ∀ i, a i ≠ 0) : (diag a).Nondegenerate := by
  let := invertibleOfNonzero two
  have : NeZero (2 : K) := ⟨two⟩
  rw [nondegenerate_iff_radical_eq_bot,QuadraticForm.radical_weightedSumSquares,eq_bot_iff]
  intro v hv
  rw [Pi.mem_spanSubset_iff] at hv
  exact funext fun i => hv i (h i)

/-- lin.forms.diagonal: a nondegenerate form is a diagonal form with nonzero coefficients. -/
lemma diagonalise (two : (2 : K) ≠ 0) [FiniteDimensional K V] {q : QuadraticForm K V} (nd : q.Nondegenerate)
    (h : finrank K V = n) : ∃ a : Fin n → K, (∀ i, a i ≠ 0) ∧ q.Equivalent (diag a) := by
  let := invertibleOfNonzero two
  subst h
  obtain ⟨w,hw⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' q
    (nondegenerate_associated_iff.mpr nd).1
  refine ⟨fun i => w i,fun i => (w i).ne_zero,?_⟩
  rwa [show diag (fun i => (w i : K)) = weightedSumSquares K w by ext x; simp [weightedSumSquares_apply,Units.smul_def]]

/-- The order of the coefficients does not matter. -/
lemma permute (a : Fin n → K) (σ : Equiv.Perm (Fin n)) : (diag a).Equivalent (diag (a ∘ σ)) := by
  refine ⟨⟨LinearEquiv.funCongrLeft K K σ,fun x => ?_⟩⟩
  change diag (a ∘ σ) (x ∘ σ) = diag a x
  rw [diag_apply,diag_apply]
  exact Equiv.sum_comp σ fun i => a i*x i^2

/-- Coordinates `(s,x)` for `n+1` variables. -/
def headTail : (K × (Fin n → K)) ≃ₗ[K] (Fin (n+1) → K) where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0,Fin.tail y)
  left_inv _ := by simp
  right_inv y := Fin.cons_self_tail y
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

lemma cons_apply (t s : K) (c x : Fin n → K) :
    diag (Fin.cons t c : Fin (n+1) → K) (Fin.cons s x : Fin (n+1) → K) = t*s^2 + diag c x := by
  rw [diag_apply,diag_apply,Fin.sum_univ_succ]; simp

lemma consSplit (t : K) (c : Fin n → K) : ((line t).prod (diag c)).Equivalent (diag (Fin.cons t c : Fin (n+1) → K)) := by
  refine ⟨⟨headTail,fun ⟨s,x⟩ => ?_⟩⟩
  change diag _ (Fin.cons s x : Fin (n+1) → K) = _
  rw [cons_apply,QuadraticMap.prod_apply,line_apply]; ring

lemma consCongr (t : K) {c d : Fin n → K} (h : (diag c).Equivalent (diag d)) :
    (diag (Fin.cons t c : Fin (n+1) → K)).Equivalent (diag (Fin.cons t d : Fin (n+1) → K)) :=
  (consSplit t c).symm.trans ((Equivalent.prod (.refl _) h).trans (consSplit t d))

/-- nt.quadratic.representing for diagonal forms: a value can be made the first coefficient. -/
lemma splitValue (two : (2 : K) ≠ 0) {a : Fin (n+1) → K} (ha : ∀ i, a i ≠ 0) {t : K} (ht : t ≠ 0)
    (h : ∃ x, diag a x = t) : ∃ c : Fin n → K, (∀ i, c i ≠ 0) ∧ (diag a).Equivalent (diag (Fin.cons t c : Fin (n+1) → K)) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨U,q,nd,⟨e⟩⟩ := splitOff two (nondegenerate two ha) ht hx
  have dim : finrank K U = n := by
    have := e.toLinearEquiv.finrank_eq
    rw [finrank_prod,finrank_self,finrank_fin_fun] at this
    omega
  obtain ⟨c,hc,k⟩ := diagonalise two nd dim
  exact ⟨c,hc,(Equivalent.trans ⟨e⟩ (Equivalent.prod (.refl _) k)).trans (consSplit t c)⟩

/-- lin.forms.cancellation: a common first coefficient can be removed. -/
lemma cancelFirst (two : (2 : K) ≠ 0) {t : K} (ht : t ≠ 0) {c d : Fin n → K}
    (h : (diag (Fin.cons t c : Fin (n+1) → K)).Equivalent (diag (Fin.cons t d : Fin (n+1) → K))) :
    (diag c).Equivalent (diag d) := by
  let := invertibleOfNonzero two
  obtain ⟨T⟩ := (consSplit t c).trans (h.trans (consSplit t d).symm)
  have nd : (associated (R := K) (line t)).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
      (fun y z h => (associated_isSymm K _ z y).trans h)).mpr fun x hx => ?_
    have := hx x
    rw [associated_eq_self_apply,line_apply] at this
    simpa [ht] using this
  have sym {E : Type _} [AddCommGroup E] [Module K E] (q : QuadraticForm K E) :
      LinearMap.BilinForm.IsSymm (associated (R := K) q) :=
    ⟨fun x y => associated_isSymm K q x y⟩
  obtain ⟨S,hS⟩ := Forms.Cancellation.cancel (sym (line t)) (sym (diag c)) (sym (diag d)) nd T.toLinearEquiv (fun x => by
    simp only [associated_eq_self_apply]
    exact T.map_app x)
  refine ⟨⟨S,fun x => ?_⟩⟩
  have := hS x
  rwa [associated_eq_self_apply,associated_eq_self_apply] at this

/-- Coordinates `(u,x)` with `u` in two variables. -/
def twoTail : ((Fin 2 → K) × (Fin n → K)) ≃ₗ[K] (Fin (n+2) → K) where
  toFun x := Fin.cons (x.1 0) (Fin.cons (x.1 1) x.2)
  invFun y := (![y 0,y 1],fun i => y i.succ.succ)
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i <;> rfl
    · rfl
  right_inv y := by
    ext i; refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => rfl) j) i
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp
  map_smul' c x := by ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> simp

/-- An isometry of the first two coefficients. -/
lemma pairCongr {a b c d : K} (r : Fin n → K) (h : (diag ![a,b]).Equivalent (diag ![c,d])) :
    (diag (Fin.cons a (Fin.cons b r : Fin (n+1) → K) : Fin (n+2) → K)).Equivalent
      (diag (Fin.cons c (Fin.cons d r : Fin (n+1) → K) : Fin (n+2) → K)) := by
  have split (a b : K) : ((diag ![a,b]).prod (diag r)).Equivalent
      (diag (Fin.cons a (Fin.cons b r : Fin (n+1) → K) : Fin (n+2) → K)) := by
    refine ⟨⟨twoTail,fun ⟨u,x⟩ => ?_⟩⟩
    change diag _ (Fin.cons (u 0) (Fin.cons (u 1) x : Fin (n+1) → K) : Fin (n+2) → K) = _
    rw [cons_apply,cons_apply,QuadraticMap.prod_apply,diag_apply ![a,b],Fin.sum_univ_two]
    simp [add_assoc]
  exact (split a b).symm.trans ((Equivalent.prod h (.refl _)).trans (split c d))

/-- Isometric forms have the same values. -/
lemma valueCongr {W : Type*} [AddCommGroup W] [Module K W] {q : QuadraticForm K V} {q' : QuadraticForm K W}
    (h : q.Equivalent q') (t : K) : (∃ x, q x = t) ↔ ∃ y, q' y = t := by
  obtain ⟨e⟩ := h
  exact ⟨fun ⟨x,hx⟩ => ⟨e x,(e.map_app x).trans hx⟩,fun ⟨y,hy⟩ => ⟨e.symm y,(e.symm.map_app y).trans hy⟩⟩

lemma pairValue (a b x y : K) : diag ![a,b] ![x,y] = a*x^2+b*y^2 := by
  rw [diag_apply,Fin.sum_univ_two]; rfl

/-- The determinants of isometric binary forms agree up to a square. -/
lemma pairDet (two : (2 : K) ≠ 0) {a b c d : K} (h : (diag ![a,b]).Equivalent (diag ![c,d])) :
    ∃ s, c*d = a*b*s^2 := by
  obtain ⟨e⟩ := h.symm
  let f := e ![1,0]
  let g := e ![0,1]
  have hf : a*f 0^2+b*f 1^2 = c := by
    have := e.map_app ![1,0]
    rw [pairValue,diag_apply,Fin.sum_univ_two] at this; simpa using this
  have hg : a*g 0^2+b*g 1^2 = d := by
    have := e.map_app ![0,1]
    rw [pairValue,diag_apply,Fin.sum_univ_two] at this; simpa using this
  have hs : a*(f 0+g 0)^2+b*(f 1+g 1)^2 = c+d := by
    have := e.map_app (![1,0]+![0,1])
    rw [show e (![1,0]+![0,1]) = f+g from map_add e.toLinearEquiv _ _,
      show (![1,0]+![0,1] : Fin 2 → K) = ![1,1] by ext i; fin_cases i <;> simp,
      pairValue,diag_apply,Fin.sum_univ_two] at this
    simpa using this
  have z : a*f 0*g 0+b*f 1*g 1 = 0 := by
    apply (mul_eq_zero.mp (?_ : (2 : K)*_ = 0)).resolve_left two
    linear_combination hs-hf-hg
  exact ⟨f 0*g 1-f 1*g 0,by rw [← hf,← hg]; linear_combination (a*f 0*g 0+b*f 1*g 1)*z⟩

/-- A square factor of one coefficient. -/
lemma pairScale (a b : K) {s : K} (hs : s ≠ 0) : (diag ![a*s^2,b]).Equivalent (diag ![a,b]) := by
  refine ⟨⟨LinearEquiv.piCongrRight fun i : Fin 2 =>
    if i = 0 then LinearEquiv.smulOfNeZero K K s hs else LinearEquiv.refl K K,fun x => ?_⟩⟩
  change diag ![a,b] _ = diag _ _
  rw [diag_apply,diag_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  simp [mul_pow,mul_assoc]

end Arche.Lessons.QuadraticForms.Diagonal
