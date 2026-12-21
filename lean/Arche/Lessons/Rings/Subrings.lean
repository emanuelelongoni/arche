import Mathlib

namespace Arche.Subrings
variable {R : Type*} [Ring R]

theorem test (S : Set R) :
    (∃ T : Subring R, (T : Set R) = S) ↔
      1 ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x-y ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨T.one_mem, fun _ hx _ hy => T.sub_mem hx hy, fun _ hx _ hy => T.mul_mem hx hy⟩
  · rintro ⟨ho,hs,hm⟩
    have hz : (0 : R) ∈ S := by simpa using hs 1 ho 1 ho
    have hn (x : R) (hx : x ∈ S) : -x ∈ S := by simpa using hs 0 hz x hx
    exact ⟨{carrier := S
            one_mem' := ho
            zero_mem' := hz
            neg_mem' := fun {x} hx => hn x hx
            add_mem' := fun {x y} hx hy => by simpa using hs x hx (-y) (hn y hy)
            mul_mem' := fun {x y} hx hy => hm x hx y hy}, rfl⟩

open Matrix
def corner (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,0;0,0]

theorem cornerRing : Function.Injective corner ∧ corner 0 = 0 ∧
    (∀ a b, corner (a-b) = corner a - corner b) ∧
    (∀ a b, corner (a*b) = corner a * corner b) ∧
    (∀ a, corner 1 * corner a = corner a ∧ corner a * corner 1 = corner a) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ Set.range corner := by
  have prod (a b : ℝ) : corner (a*b) = corner a * corner b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [corner, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_,?_,?_,prod,?_,?_⟩
  · intro a b h
    exact congrArg (fun M => M 0 0) h
  · ext i j; fin_cases i <;> fin_cases j <;> simp [corner]
  · intro a b; ext i j; fin_cases i <;> fin_cases j <;> simp [corner]
  · intro a; rw [← prod, ← prod, one_mul, mul_one]; simp
  · rintro ⟨a,h⟩
    have := congrArg (fun M => M 1 1) h
    simp [corner] at this

theorem lattice (F : Set (Subring R)) :
    (∀ x, x ∈ sInf F ↔ ∀ S ∈ F, x ∈ S) ∧
    sInf (∅ : Set (Subring R)) = ⊤ ∧ IsGLB F (sInf F) ∧
    IsLUB F (sInf (upperBounds F)) := by
  refine ⟨fun _ => Subring.mem_sInf, sInf_empty, isGLB_sInf F, ?_⟩
  exact ⟨fun S h => le_sInf (fun _ ht => ht h), fun _ h => sInf_le h⟩

theorem generated (X : Set R) :
    Subring.closure X = sInf {S : Subring R | X ⊆ S} ∧
    IsLeast {S : Subring R | X ⊆ S} (Subring.closure X) := by
  exact ⟨rfl,Subring.subset_closure,fun _ h => Subring.closure_le.mpr h⟩

inductive Combo (X : Set R) : R → Prop
  | word (w : List R) (h : ∀ a ∈ w, a ∈ X) : Combo X w.prod
  | add {a b} : Combo X a → Combo X b → Combo X (a+b)
  | neg {a} : Combo X a → Combo X (-a)

theorem product {X : Set R} {a b : R} (ha : Combo X a) (hb : Combo X b) :
    Combo X (a*b) := by
  induction ha with
  | word w hw =>
    induction hb with
    | word v hv =>
      rw [← List.prod_append]
      apply Combo.word
      intro a ha
      exact (List.mem_append.mp ha).elim (hw a) (hv a)
    | add _ _ h k => rw [mul_add]; exact .add h k
    | neg _ h => rw [mul_neg]; exact .neg h
  | add _ _ h k => rw [add_mul]; exact .add h k
  | neg _ h => rw [neg_mul]; exact .neg h

theorem words (X : Set R) (x : R) : x ∈ Subring.closure X ↔ Combo X x := by
  have one : Combo X 1 := .word [] (by simp)
  have diff : ∀ a ∈ {r | Combo X r}, ∀ b ∈ {r | Combo X r}, a-b ∈ {r | Combo X r} := by
    intro a ha b hb
    rw [sub_eq_add_neg]
    exact Combo.add ha (Combo.neg hb)
  obtain ⟨S,hS⟩ := (test {r | Combo X r}).mpr ⟨one,diff,fun _ h _ k => product h k⟩
  constructor
  · intro hx
    have inc : X ⊆ S := by
      rw [hS]
      intro a ha
      simpa using Combo.word (X := X) [a] (by simpa using ha)
    have mem : x ∈ (S : Set R) := Subring.closure_le.mpr inc hx
    rwa [hS] at mem
  · intro h
    induction h with
    | word w hw =>
      induction w with
      | nil => exact one_mem _
      | cons a w ih =>
        simp only [List.forall_mem_cons] at hw
        exact mul_mem (Subring.subset_closure hw.1) (ih hw.2)
    | add _ _ h k => exact add_mem h k
    | neg _ h => exact neg_mem h

theorem empty (x : R) : x ∈ Subring.closure (∅ : Set R) ↔ ∃ z : ℤ, (z : R) = x := by
  constructor
  · intro h
    have hw := (words ∅ x).mp h
    clear h
    induction hw with
    | word w hw =>
      cases w with
      | nil => exact ⟨1,by simp⟩
      | cons a w => exact (hw a (by simp)).elim
    | add _ _ ih ik =>
      obtain ⟨a,rfl⟩ := ih
      obtain ⟨b,rfl⟩ := ik
      exact ⟨a+b, by simp⟩
    | neg _ ih =>
      obtain ⟨a,rfl⟩ := ih
      exact ⟨-a, by simp⟩
  · rintro ⟨z,rfl⟩
    simpa only [zsmul_one] using (Subring.closure (∅ : Set R)).zsmul_mem (one_mem _) z

open Polynomial

theorem adjoinOne {B : Type*} [CommRing B] (S : Subring B) (a : B) :
    Subring.closure (insert a (S : Set B)) = (eval₂RingHom S.subtype a).range := by
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro x (rfl | hx)
    · exact ⟨Polynomial.X, by simp [coe_eval₂RingHom]⟩
    · exact ⟨C (⟨x,hx⟩ : S), by simp [coe_eval₂RingHom]⟩
  · rintro _ ⟨p,rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n b =>
      rw [coe_eval₂RingHom,eval₂_monomial]
      exact mul_mem (Subring.subset_closure (Set.mem_insert_of_mem _ b.property))
        (pow_mem (Subring.subset_closure (Set.mem_insert _ _)) n)

theorem collision :
    Complex.I ∉ Complex.ofRealHom.range ∧
    (X^2 : ℝ[X]) ≠ C (-1) ∧
    eval₂ Complex.ofRealHom Complex.I (X^2 : ℝ[X]) =
      eval₂ Complex.ofRealHom Complex.I (C (-1)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,h⟩
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg (eval (0 : ℝ)) h
    simp at this
  · simp [eval₂_pow, Complex.I_sq]

theorem integers (S : Subring ℤ) : S = ⊤ := by
  apply top_unique
  intro n _
  simpa using S.zsmul_mem (one_mem _) n

end Arche.Subrings
