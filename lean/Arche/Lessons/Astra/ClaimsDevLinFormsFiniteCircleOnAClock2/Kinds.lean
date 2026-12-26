import Arche.Lessons.Forms.FiniteFields
import Arche.Lessons.Forms.Inertia

namespace Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Kinds
open Arche.Lessons.Forms Module
noncomputable section

abbrev V (K : Type*) := Fin 4 → K

variable {K : Type*} [Field K]

def q (d x : V K) := ∑ i, d i * (x i)^2

def Same (d e : V K) := ∃ T : V K ≃ₗ[K] V K, ∀ x, q d (T x) = q e x

def Count (K : Type*) [Field K] (n : ℕ) :=
  ∃ m : Fin n → V K, (∀ j i, m j i ≠ 0) ∧
    (∀ d : V K, (∀ i, d i ≠ 0) → ∃ j, Same d (m j)) ∧
    ∀ i j, Same (m i) (m j) → i = j

open FiniteFields

lemma normalFour [Fintype K] (h : ringChar K ≠ 2) (d : V K) (hd : ∀ i, d i ≠ 0) :
    ∃ z : K, z ≠ 0 ∧ ∃ T : V K ≃ₗ[K] V K, ∀ x, q d (T x) = model 3 z x x := by
  let B : LinearMap.BilinForm K (V K) := Matrix.toBilin' (Matrix.diagonal d)
  have ev (x y : V K) : B x y = ∑ i, x i * d i * y i := by
    simp [B,Matrix.toBilin'_apply,Matrix.diagonal_apply,mul_ite,ite_mul]
  have sy : B.IsSymm := by
    constructor
    intro x y
    rw [ev,ev]
    apply Finset.sum_congr rfl
    intros; ring
  have sep (x : V K) (hx : ∀ y, B x y = 0) : x = 0 := by
    funext i
    simpa [ev,Pi.single_apply,mul_ite,hd] using hx (Pi.single i 1)
  have nd : B.Nondegenerate := ⟨sep,fun x hx => sep x (fun y => (sy.eq x y).trans (hx y))⟩
  obtain ⟨z,hz,T,hT⟩ := FiniteFields.normal h sy nd 3 (by simp [V])
  refine ⟨z,hz,T,fun x => ?_⟩
  rw [← hT,ev,q]
  apply Finset.sum_congr rfl
  intros; ring

lemma standard (z : K) (x : V K) : q (wt 3 z) x = model 3 z x x := by
  rw [q,eval]
  apply Finset.sum_congr rfl
  intros; ring

lemma nine [Fintype K] (h9 : Fintype.card K = 9) : Count K 2 := by
  have h : ringChar K ≠ 2 := by
    intro e
    have := FiniteField.even_card_of_char_two e
    omega
  obtain ⟨r,hr,_,_,ne,all⟩ := classes h 3
  let m := fun j : Fin 2 => wt 3 (if j = 0 then 1 else r)
  refine ⟨m,?_,?_,?_⟩
  · intro j i
    simp [m,wt,hr]
  · intro d hd
    obtain ⟨z,hz,T,hT⟩ := normalFour h d hd
    have aux (j : Fin 2) (a : Iso 3 (if j = 0 then 1 else r) z) : Same d (m j) := by
      obtain ⟨U,hU⟩ := a
      refine ⟨U.symm.trans T,fun x => ?_⟩
      rw [LinearEquiv.trans_apply,hT,← hU,LinearEquiv.apply_symm_apply]
      exact (standard _ _).symm
    rcases all z hz with a|a
    · exact ⟨0,aux 0 a⟩
    · exact ⟨1,aux 1 a⟩
  · rintro i j ⟨T,hT⟩
    simp only [m,standard] at hT
    fin_cases i <;> fin_cases j <;> norm_num at hT ⊢
    · exact ne ⟨T,hT⟩
    · exact ne ⟨T.symm,fun x => by rw [← hT,LinearEquiv.apply_symm_apply]⟩

#check LinearEquiv.funCongrLeft
#check LinearEquiv.funCongrLeft_apply
#check Pi.basisFun_repr
#check Basis.map_repr
#check Equiv.sum_comp
#check Fintype.card_subtype_compl
#check Inertia.inertia
#check Equiv.subtypeCongr

end
end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Kinds
