import Mathlib
import Arche.Lessons.GroebnerBases.Buchberger

open MvPolynomial MonomialOrder
noncomputable section
namespace Arche.Lessons.GroebnerBases.System
open Buchberger (BasisTest ZeroRem ordered)

local notation "A" => MvPolynomial (Fin 2) ℚ
local notation "x" => (X 0 : A)
local notation "y" => (X 1 : A)
local notation "L" => (MonomialOrder.lex : MonomialOrder (Fin 2))
local notation "a" => (C (1/2 : ℚ) : A)
def p : A := a * (y^3 - C 5*y)
def q : A := -(C 5*y^2 - C 4)
def G : Fin 2 → A := ![x+p,y^4+q]
def J : Ideal A := Ideal.span {x^2+y^2-5,x*y-2}

private lemma half : 2*a = 1 := by
  rw [show (2 : A) = C (2 : ℚ) from (map_ofNat _ _).symm,← map_mul]
  norm_num

/-- x.ring.groebner.system.solution, step 1. Both changes of generators. -/
theorem equalIdeals : Ideal.span (Set.range G) = J := by
  let f := x^2+y^2-5
  let b := x*y-2
  have hf : f ∈ J := Ideal.subset_span (by simp [f])
  have hb : b ∈ J := Ideal.subset_span (by simp [b])
  have h1 : x+p = a*(y*f-x*b) := by
    unfold p f b
    simp only [map_ofNat]
    linear_combination -x * half
  have h2 : y^4+q = 2*y*(x+p)-2*b := by
    rw [h1]
    unfold q b f
    simp only [map_ofNat]
    linear_combination -(y*(2*x+y^3-5*y)) * half
  have h3 : b = y*(x+p)-a*(y^4+q) := by
    rw [h2]
    linear_combination (y*(x+p)-b) * half
  have h4 : 4*f = 4*(x-p)*(x+p)+(y^2-5)*(y^4+q) := by
    unfold f p q
    simp only [map_ofNat]
    linear_combination ((2*a+1)*(y^3-5*y)^2) * half
  apply le_antisymm
  · have u : x+p ∈ J := h1.symm ▸ J.mul_mem_left a
        (sub_mem (J.mul_mem_left y hf) (J.mul_mem_left x hb))
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact u
    · change y^4+q ∈ J
      rw [h2]
      exact sub_mem (J.mul_mem_left _ u) (J.mul_mem_left _ hb)
  let B := Ideal.span (Set.range G)
  have u : x+p ∈ B := Ideal.subset_span (Set.mem_range_self (0 : Fin 2))
  have v : y^4+q ∈ B := Ideal.subset_span (Set.mem_range_self (1 : Fin 2))
  have ff : f = a^2*(4*f) := by linear_combination -(2*a+1)*f * half
  apply Ideal.span_le.mpr
  rw [Set.insert_subset_iff,Set.singleton_subset_iff]
  change f ∈ B ∧ b ∈ B
  rw [ff,h4,h3]
  exact ⟨B.mul_mem_left _ (add_mem (B.mul_mem_left _ u) (B.mul_mem_left _ v)),
    sub_mem (B.mul_mem_left _ u) (B.mul_mem_left _ v)⟩

private lemma yp : (L).toSyn ((L).degree p) ≤ (L).toSyn ((L).degree (y^3)) := by
  unfold p
  apply (L).toSyn_degree_mul_le.trans
  rw [(L).degree_C,map_zero,zero_add]
  apply (L).degree_sub_le.trans
  refine sup_le le_rfl ((L).toSyn_degree_mul_le.trans ?_)
  rw [(L).degree_C,map_zero,zero_add,(L).degree_pow,(L).degree_X]
  apply le_of_lt
  rw [lex_lt_iff,Finsupp.Lex.lt_iff]
  exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩

private lemma yq : (L).toSyn ((L).degree q) < (L).toSyn ((L).degree (y^4)) := by
  unfold q
  rw [(L).degree_neg]
  refine lt_of_le_of_lt (L).degree_sub_le (max_lt (lt_of_le_of_lt (L).toSyn_degree_mul_le ?_) ?_)
  · simp only [(L).degree_C,map_zero,zero_add,(L).degree_pow,(L).degree_X,
      lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩
  · rw [(L).degree_C,(L).degree_pow,(L).degree_X,lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨1,by intro j hj; fin_cases j <;> norm_num [Finsupp.single_apply] at *,by norm_num [Finsupp.single_apply]⟩

/-- x.ring.groebner.system.solution, step 2. Lex leading terms and
the single bounded reduction S + q g₁ = p g₂. -/
theorem basis : ∀ f ∈ J, f ≠ 0 → ∃ i, (L).degree (G i) ≤ (L).degree f := by
  rw [← equalIdeals]
  apply ordered L G
  intro i j hij
  have ij : i = 0 ∧ j = 1 := by omega
  obtain ⟨rfl,rfl⟩ := ij
  have big : (L).toSyn ((L).degree (y^4))+(L).toSyn ((L).degree p) < (L).toSyn ((L).degree x) := by
    refine lt_of_le_of_lt (add_le_add le_rfl yp) ?_
    rw [← map_add,(L).degree_pow,(L).degree_pow,(L).degree_X,(L).degree_X,lex_lt_iff,Finsupp.Lex.lt_iff]
    exact ⟨0,by intro j hj; omega,by norm_num [Finsupp.single_apply]⟩
  have small : (L).toSyn ((L).degree p) < (L).toSyn ((L).degree x) :=
    lt_of_le_of_lt (le_add_of_nonneg_left bot_le) big
  change ZeroRem L G ((L).sPolynomial (x+p) (y^4+q))
  have h1 := (L).degree_add_of_lt small
  have h2 := (L).degree_add_of_lt yq
  have hs : (L).sPolynomial (x+p) (y^4+q) = y^4*(x+p)-x*(y^4+q) := by
    rw [(L).sPolynomial_def,h1,h2,(L).leadingCoeff_add_of_lt small,(L).leadingCoeff_add_of_lt yq,
      (L).leadingCoeff_pow,(L).leadingCoeff_X,(L).leadingCoeff_X,one_pow,(L).degree_pow,(L).degree_X,(L).degree_X]
    have e : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ⊔ 4 • Finsupp.single 1 1 =
        Finsupp.single 0 1 + Finsupp.single 1 4 := by
      ext k; fin_cases k <;> norm_num [Finsupp.single_apply]
    rw [e,add_tsub_cancel_left,show (4:ℕ) • (Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) =
      Finsupp.single 1 4 by ext k; fin_cases k <;> norm_num [Finsupp.single_apply],
      add_tsub_cancel_right,← X_pow_eq_monomial]
    rfl
  rw [hs]
  have hq : q ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval fun _ : Fin 2 => (0 : ℚ)) h
    norm_num [q] at this
  have hred : (L).toSyn ((L).degree (p*(y^4+q))) < (L).toSyn ((L).degree (q*(x+p))) := by
    apply lt_of_le_of_lt (L).toSyn_degree_mul_le
    have hx : x+p ≠ 0 := by
      intro h
      rw [h,(L).degree_zero,(L).degree_X] at h1
      exact (Finsupp.single_ne_zero.mpr (show (1:ℕ) ≠ 0 by decide)) h1.symm
    rw [(L).degree_mul hq hx,h1,h2,map_add,add_comm]
    exact big.trans_le (le_add_of_nonneg_left bot_le)
  have eq : y^4*(x+p)-x*(y^4+q) = p*(y^4+q) + -(q*(x+p)) := by ring
  rw [eq,add_comm]
  have ht := (L).degree_add_of_lt (g := p*(y^4+q)) (f := -(q*(x+p))) (by rw [(L).degree_neg]; exact hred)
  refine ⟨![-q,p],by simp [Fin.sum_univ_two,G],fun k => ?_⟩
  dsimp only
  rw [ht,(L).degree_neg]
  fin_cases k
  · simp [G]
  · exact hred.le

/-- x.ring.groebner.system.solution, step 3. Factor the eliminant and
recover x for each root, over any characteristic-zero field. -/
theorem solutions {F : Type*} [Field F] [CharZero F] (u v : F) :
    (u^2+v^2 = 5 ∧ u*v = 2) ↔
    (u = 2 ∧ v = 1) ∨ (u = -2 ∧ v = -1) ∨ (u = 1 ∧ v = 2) ∨ (u = -1 ∧ v = -2) := by
  constructor
  · rintro ⟨h,k⟩
    have h1 : 2*u+v^3-5*v = 0 := by linear_combination v*h-u*k
    have h2 : v^4-5*v^2+4 = 0 := by linear_combination v*h1-2*k
    have fac : (v-1)*(v+1)*((v-2)*(v+2)) = 0 := by linear_combination h2
    simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at fac
    rcases fac with (rfl|rfl)|(rfl|rfl) <;> norm_num at h1 ⊢ <;> linear_combination h1/2
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

/-- x.ring.groebner.system.solution. Change of generators, lex basis and zero set. -/
theorem system :
    Ideal.span (Set.range G) = J ∧
    (∀ f ∈ J, f ≠ 0 → ∃ i, (L).degree (G i) ≤ (L).degree f) ∧
    ∀ u v : ℚ, (u^2+v^2 = 5 ∧ u*v = 2) ↔
    (u = 2 ∧ v = 1) ∨ (u = -2 ∧ v = -1) ∨ (u = 1 ∧ v = 2) ∨ (u = -1 ∧ v = -2) :=
  ⟨equalIdeals,basis,solutions⟩
