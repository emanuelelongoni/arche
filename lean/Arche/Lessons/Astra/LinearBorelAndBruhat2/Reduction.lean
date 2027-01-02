import Arche.Lessons.Astra.LinearBorelAndBruhat1.Common
import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

noncomputable section
namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Reduction
open Matrix Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Bruhat
open Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags
variable {F : Type*} [Field F] {n : ℕ}
local notation "E" => Matrix.GeneralLinearGroup.transvection

def shears (F : Type*) [Field F] (w : Equiv.Perm (Fin n)) : Set (GL (Fin n) F) :=
  {g | ∃ (i j : Fin n) (h : i < j) (c : F), w.symm j < w.symm i ∧ g = E i j h.ne c}

lemma unit {i j : Fin n} (h : i < j) (c : F) : E i j h.ne c ∈ U F n := by
  rw [mem_U]
  constructor
  · intro a b hab
    change Matrix.transvection i j c a b = 0
    simp [Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
    grind
  · intro a
    change Matrix.transvection i j c a a = 1
    simp [Matrix.transvection, Matrix.single_apply]
    grind

lemma rows (m : GL (Fin n) F) (p : Fin n) (c : Fin n → F) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, i < p) :
    ∃ u ∈ U F n, (∀ w : Equiv.Perm (Fin n), (∀ i ∈ s, w.symm p < w.symm i) →
      u ∈ Subgroup.closure (shears F w)) ∧
    ∀ i j, (u * m).val i j = m.val i j + (if i ∈ s then c i else 0) * m.val p j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(U F n).one_mem,fun _ _ => Subgroup.one_mem _, by simp⟩
  | @insert i s hi ih =>
    have ip := hs i (by simp)
    obtain ⟨u,hu,cl,act⟩ := ih (fun a ha => hs a (by simp [ha]))
    refine ⟨E i p ip.ne (c i) * u,(U F n).mul_mem (unit ip _) hu,?_,?_⟩
    · intro w hw
      apply Subgroup.mul_mem _ _ (cl w fun a ha => hw a (by simp [ha]))
      exact Subgroup.subset_closure ⟨i,p,ip,c i,hw i (by simp),rfl⟩
    · intro a b
      rw [mul_assoc]
      change (Matrix.transvection i p (c i) * (u * m).val) a b = _
      by_cases eq : a = i
      · subst a
        have pn : p ∉ s := by intro hp;exact lt_irrefl _ (hs p (by simp [hp]))
        rw [transvection_mul_apply_same,act,act]
        simp [hi,pn]
      · rw [transvection_mul_apply_of_ne _ _ a b eq,act]
        simp [eq]

lemma columns (m : GL (Fin n) F) (p : Fin n) (c : Fin n → F) (s : Finset (Fin n))
    (hs : ∀ j ∈ s, p < j) :
    ∃ u ∈ U F n,
    ∀ i j, (m * u).val i j = m.val i j + (if j ∈ s then c j else 0) * m.val i p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,(U F n).one_mem,by simp⟩
  | @insert j s hj ih =>
    have pj := hs j (by simp)
    obtain ⟨u,hu,act⟩ := ih (fun a ha => hs a (by simp [ha]))
    refine ⟨u * E p j pj.ne (c j),(U F n).mul_mem hu (unit pj _),?_⟩
    intro a b
    rw [← mul_assoc]
    change ((m * u).val * Matrix.transvection p j (c j)) a b = _
    by_cases eq : b = j
    · subst b
      have pn : p ∉ s := by intro hp;exact lt_irrefl _ (hs p (by simp [hp]))
      rw [mul_transvection_apply_same,act,act]
      simp [hj,pn]
    · rw [mul_transvection_apply_of_ne _ _ a b eq,act]
      simp [eq]

def Isolated (m : GL (Fin n) F) (p j : Fin n) : Prop :=
  m.val p j ≠ 0 ∧ (∀ i, i ≠ p → m.val i j = 0) ∧ (∀ l, l ≠ j → m.val p l = 0)

lemma pivot (m : GL (Fin n) F) (j : Fin n) :
    ∃ p, m.val p j ≠ 0 ∧ ∀ i, m.val i j ≠ 0 → i ≤ p := by
  classical
  let s := Finset.univ.filter (fun i => m.val i j ≠ 0)
  have hs : s.Nonempty := by
    by_contra e
    have hz (i : Fin n) : m.val i j = 0 :=
      by_contra fun h => e ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) F => M j j) m.inv_val
    simp [Matrix.mul_apply,hz] at h
  exact ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,
    fun i h => Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

lemma step (m : GL (Fin n) F) (j : Fin n) (f : Fin n → Fin n)
    (prev : ∀ k < j, Isolated m (f k) k) :
    ∃ (p : Fin n) (a b : GL (Fin n) F), a ∈ U F n ∧ b ∈ U F n ∧
      (∀ w : Equiv.Perm (Fin n), (∀ k < j, w k = f k) → w j = p →
        a ∈ Subgroup.closure (shears F w)) ∧
      Isolated (a * m * b) p j ∧ ∀ k < j, Isolated (a * m * b) (f k) k := by
  classical
  obtain ⟨p,hp,low⟩ := pivot m j
  have old (k : Fin n) (h : k < j) : m.val (f k) j = 0 := (prev k h).2.2 j h.ne'
  have diff (k : Fin n) (h : k < j) : p ≠ f k := fun eq => hp (eq ▸ old k h)
  have before (k : Fin n) (h : k < j) : m.val p k = 0 := (prev k h).2.1 p (diff k h)
  let s := Finset.univ.filter (fun i => i ≠ p ∧ m.val i j ≠ 0)
  have mem (i) : i ∈ s ↔ i ≠ p ∧ m.val i j ≠ 0 := by simp [s]
  obtain ⟨a,ha,cl,ar⟩ := rows m p (fun i => -m.val i j / m.val p j) s
    (fun i hi => lt_of_le_of_ne (low i ((mem i).mp hi).2) ((mem i).mp hi).1)
  have pivotRow (l) : (a * m).val p l = m.val p l := by rw [ar];simp [mem]
  have cleared (i) (hi : i ≠ p) : (a * m).val i j = 0 := by
    rw [ar]
    by_cases z : m.val i j = 0
    · simp [z]
    · rw [ite_eq_left ((mem i).mpr ⟨hi,z⟩),div_mul_cancel₀ _ hp,add_neg_cancel]
  obtain ⟨b,hb,bc⟩ := columns (a * m) j (fun l => -m.val p l / m.val p j)
    (Finset.Ioi j) (by simp)
  have other (i) (hi : i ≠ p) (l) : (a * m * b).val i l = (a * m).val i l := by
    rw [bc,cleared i hi,mul_zero,add_zero]
  have prior (k : Fin n) (h : k < j) (i) : (a * m * b).val i k = m.val i k := by
    rw [bc,ite_eq_right (by simp [not_lt_of_ge h.le]),ar,before k h];ring
  refine ⟨p,a,b,ha,hb,?_,⟨?_,?_,?_⟩,?_⟩
  · intro w hw hj
    apply cl
    intro i hi
    rw [← hj,w.symm_apply_apply]
    by_contra! e
    have eq := w.apply_symm_apply i
    rcases e.eq_or_lt with e|e
    · rw [e,hj] at eq
      exact ((mem i).mp hi).1 eq.symm
    · rw [hw _ e] at eq
      exact ((mem i).mp hi).2 (eq ▸ old _ e)
  · rw [bc,pivotRow];simpa using hp
  · intro i hi;rw [other i hi,cleared i hi]
  · intro l hl
    rw [bc,pivotRow,pivotRow]
    rcases hl.lt_or_gt with h|h
    · simp [before l h, not_lt_of_ge h.le]
    · rw [ite_eq_left (Finset.mem_Ioi.mpr h),div_mul_cancel₀ _ hp,add_neg_cancel]
  · intro k hk
    obtain ⟨hne,col,row⟩ := prev k hk
    refine ⟨by rwa [prior k hk],fun i hi => by rw [prior k hk,col i hi],?_⟩
    intro l hl
    rw [other _ (diff k hk).symm,ar,row l hl,old k hk]
    simp

lemma stages (g : GL (Fin n) F) (r : ℕ) (hr : r ≤ n) :
    ∃ (f : Fin n → Fin n) (u v : GL (Fin n) F), u ∈ U F n ∧ v ∈ U F n ∧
      (∀ w : Equiv.Perm (Fin n), (∀ k : Fin n, k.val < r → w k = f k) →
        u ∈ Subgroup.closure (shears F w)) ∧
      ∀ k : Fin n, k.val < r → Isolated (u * g * v) (f k) k := by
  induction r with
  | zero => exact ⟨id,1,1,(U F n).one_mem,(U F n).one_mem,fun _ _ => Subgroup.one_mem _,by simp⟩
  | succ r ih =>
    obtain ⟨f,u,v,hu,hv,cl,prev⟩ := ih (by omega)
    let j : Fin n := ⟨r,hr⟩
    obtain ⟨p,a,b,ha,hb,ca,new,old⟩ := step (u * g * v) j f prev
    let f' := Function.update f j p
    have before (k) (h : k < j) : f' k = f k := by simp [f',h.ne]
    have same : f' j = p := by simp [f']
    refine ⟨f',a * u,v * b,(U F n).mul_mem ha hu,(U F n).mul_mem hv hb,?_,?_⟩
    · intro w hw
      have pre (k : Fin n) (h : k < j) : w k = f k :=
        (hw k (Nat.lt_succ_of_lt h)).trans (before k h)
      exact Subgroup.mul_mem _ (ca w pre ((hw j (Nat.lt_succ_self r)).trans same)) (cl w pre)
    · intro k hk
      rw [show a * u * g * (v * b) = a * (u * g * v) * b by group]
      rcases (show k ≤ j from Nat.le_of_lt_succ hk).eq_or_lt with e|e
      · rw [e,same];exact new
      · rw [before k e];exact old k e

theorem certificate (g : GL (Fin n) F) :
    ∃ (w : Equiv.Perm (Fin n)) (u₁ u₂ d : GL (Fin n) F),
    u₁ ∈ U F n ∧ u₂ ∈ U F n ∧ d ∈ T F n ∧ u₁ * g * u₂ = P F w * d ∧
    g ∈ cell F w ∧ u₁ ∈ Subgroup.closure (shears F w) := by
  obtain ⟨f,u,v,hu,hv,cl,done'⟩ := stages g n le_rfl
  let m := u * g * v
  have piv (j : Fin n) : Isolated m (f j) j := done' j j.isLt
  have inj : Function.Injective f := by
    intro i j eq
    by_contra h
    exact (piv j).1 (eq ▸ (piv i).2.2 j (Ne.symm h))
  let w := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let d : (Fin n → F)ˣ :=
    ⟨fun i => m.val (f i) i,fun i => (m.val (f i) i)⁻¹,
      funext fun i => mul_inv_cancel₀ (piv i).1,funext fun i => inv_mul_cancel₀ (piv i).1⟩
  have final : m = P F w * insertDiag d := by
    apply Units.ext
    ext i j
    change m.val i j = ((P F w).val * Matrix.diagonal d.val) i j
    rw [Matrix.mul_diagonal,P_apply]
    change _ = (if i = f j then 1 else 0) * m.val (f j) j
    split
    · subst i;simp
    · next h => rw [(piv j).2.1 i h,zero_mul]
  refine ⟨w,u,v,insertDiag d,hu,hv,⟨d,rfl⟩,final,?_,cl w (fun _ _ => rfl)⟩
  refine ⟨u⁻¹,(B F n).inv_mem (U_le_B hu),insertDiag d * v⁻¹,
    (B F n).mul_mem (diag_upper d) ((B F n).inv_mem (U_le_B hv)),?_⟩
  rw [mul_assoc,← mul_assoc (P F w),← final]
  dsimp [m]
  group

end Arche.Lessons.Astra.LinearBorelAndBruhat2.Reduction
