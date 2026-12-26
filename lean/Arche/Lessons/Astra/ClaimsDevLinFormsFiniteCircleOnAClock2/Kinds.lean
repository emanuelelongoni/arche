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
    simp [m,wt]; split_ifs <;> simp [hr]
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

open Inertia

lemma same_pos (d e : V ℝ) (hd : ∀ i,d i ≠ 0) (he : ∀ i,e i ≠ 0)
    (h : (pos d).card = (pos e).card) : Same d e := by
  have hc : Fintype.card {i // 0 < e i} = Fintype.card {i // 0 < d i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h.symm
  let u := Fintype.equivOfCardEq hc
  let v : {i // ¬ 0 < e i} ≃ {i // ¬ 0 < d i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,hc])
  let σ := Equiv.subtypeCongr u v
  have signs (i) : 0 < e i ↔ 0 < d (σ i) := by
    by_cases hi : 0 < e i
    · have eq : σ i = (u ⟨i,hi⟩).val := by simp [σ,Equiv.subtypeCongr,hi]
      rw [eq]
      exact iff_of_true hi (u ⟨i,hi⟩).property
    · have eq : σ i = (v ⟨i,hi⟩).val := by simp [σ,Equiv.subtypeCongr,hi]
      rw [eq]
      exact iff_of_false hi (v ⟨i,hi⟩).property
  have hp (i) : 0 < e i / d (σ i) := by
    rcases lt_or_gt_of_ne (he i) with a|a
    · exact div_pos_of_neg_of_neg a (lt_of_le_of_ne (not_lt.mp (mt (signs i).mpr a.not_gt)) (hd _))
    · exact div_pos a ((signs i).mp a)
  let t (i) : ℝˣ := Units.mk0 _ (Real.sqrt_pos.mpr (hp i)).ne'
  let U : V ℝ ≃ₗ[ℝ] V ℝ := LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (t i)
  let L := LinearEquiv.funCongrLeft ℝ ℝ σ.symm
  refine ⟨U.trans L,fun x => ?_⟩
  unfold q
  rw [← Equiv.sum_comp σ (fun i => d i * (U.trans L x i)^2)]
  apply Finset.sum_congr rfl
  intro i _
  change d (σ i) * ((↑(t (σ.symm (σ i))) : ℝ)*x (σ.symm (σ i)))^2 = _
  rw [σ.symm_apply_apply,mul_pow]
  change d (σ i) * ((Real.sqrt (e i / d (σ i)))^2 * (x i)^2) = _
  rw [Real.sq_sqrt (hp i).le,← mul_assoc,mul_div_cancel₀ _ (hd _)]

lemma distinct {d e : V ℝ} (h : Same d e) : (pos d).card = (pos e).card := by
  obtain ⟨T,hT⟩ := h
  let b := Pi.basisFun ℝ (Fin 4)
  have h1 (x) : q d x = ∑ i,d i * (b.repr x i)^2 := by simp [q,b]
  have h2 (x) : q d x = ∑ i,e i * ((b.map T).repr x i)^2 := by
    simpa [q,b,Basis.map_repr] using hT (T.symm x)
  exact (Inertia.inertia b (q d) d h1 (b.map T) e h2).2.1

def signs (j : Fin 5) : V ℝ := fun i => if i.val < j.val then 1 else -1

lemma card (j : Fin 5) : (pos (signs j)).card = j.val := by
  have eq : pos (signs j) = Finset.univ.filter (fun i : Fin 4 => i.val < j.val) := by
    ext i
    simp only [pos,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hi : i.val < j.val <;> norm_num [signs,hi]
  rw [eq]
  fin_cases j <;> decide

lemma real : Count ℝ 5 := by
  have nz (j) (i) : signs j i ≠ 0 := by unfold signs; split <;> norm_num
  refine ⟨signs,nz,?_,?_⟩
  · intro d hd
    have := Inertia.total d
    let j : Fin 5 := ⟨(pos d).card,by omega⟩
    exact ⟨j,same_pos _ _ hd (nz j) (card j).symm⟩
  · intro i j h
    exact Fin.ext ((card i).symm.trans ((distinct h).trans (card j)))

theorem how_many_kinds (K : Type*) [Field K] [Fintype K] (h : Fintype.card K = 9) :
    Count K 2 ∧ Count ℝ 5 := ⟨nine h,real⟩

end
end Arche.Lessons.Astra.ClaimsDevLinFormsFiniteCircleOnAClock2.Kinds
