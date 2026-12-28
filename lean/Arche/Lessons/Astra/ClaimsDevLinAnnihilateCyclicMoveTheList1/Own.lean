import Arche.Developments.MoveTheList.Claim1
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinAnnihilateCyclicMoveTheList1.Own

open Arche.Developments.MoveTheList.Claim1

noncomputable def e (k : ℕ) : ℝ := 3^k - 2^k

lemma er : Rule e := by intro k; unfold e; ring

/-- The two members belong to the solution space and each solution has unique coordinates. -/
def BasisPair (x y : ℕ → ℝ) : Prop :=
  Rule x ∧ Rule y ∧ ∀ z, Rule z → ∃! p : ℝ × ℝ, z = p.1 • x + p.2 • y

lemma closed (x : ℕ → ℝ) (h : Rule x) :
    ∀ m, x m = (x 1 - 2*x 0)*3^m + (3*x 0 - x 1)*2^m := by
  intro m
  exact congrFun (h.ext (y := fun k => (x 1 - 2*x 0)*3^k + (3*x 0 - x 1)*2^k)
    (fun k => by ring) (by ring) (by ring)) m

lemma cyclic (x : ℕ → ℝ) (h : Rule x) :
    BasisPair x (S x) ↔ x 1 ≠ 2*x 0 ∧ x 1 ≠ 3*x 0 := by
  have r : x 2 = 5*x 1 - 6*x 0 := h 0
  constructor
  · intro b
    obtain ⟨⟨u,v⟩,w,_⟩ := b.2.2 e er
    have a : e 0 = u*x 0 + v*x 1 := congrFun w 0
    have d : e 1 = u*x 1 + v*x 2 := congrFun w 1
    norm_num [e,r] at a d
    constructor <;> intro bad <;> rw [bad] at a d <;> linarith
  · rintro ⟨p,q⟩
    refine ⟨h,fun i => h (i+1),?_⟩
    intro z hz
    let D := x 0*x 2 - x 1*x 1
    have hd : D ≠ 0 := by
      have eq : D = -((x 1 - 2*x 0)*(x 1 - 3*x 0)) := by unfold D; rw [r]; ring
      rw [eq]
      exact neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr p) (sub_ne_zero.mpr q))
    let u := (z 0*x 2 - z 1*x 1)/D
    let v := (x 0*z 1 - x 1*z 0)/D
    refine ⟨(u,v), ?_, ?_⟩
    · apply hz.ext
      · intro i
        change u*x (i+2) + v*x (i+1+2) = 5*(u*x (i+1) + v*x (i+2)) - 6*(u*x i + v*x (i+1))
        linear_combination u * h i + v * h (i+1)
      · change z 0 = u*x 0 + v*x 1
        unfold u v
        field_simp
        unfold D
        ring
      · change z 1 = u*x 1 + v*x 2
        unfold u v
        field_simp
        unfold D
        ring
    · rintro ⟨a,b⟩ he
      have f : z 0 = a*x 0 + b*x 1 := congrFun he 0
      have g : z 1 = a*x 1 + b*x 2 := congrFun he 1
      apply Prod.ext
      · change a = u
        unfold u
        rw [f,g,eq_div_iff hd]
        unfold D
        ring
      · change b = v
        unfold v
        rw [f,g,eq_div_iff hd]
        unfold D
        ring

theorem certificate (x : ℕ → ℝ) (h : Rule x) :
    (e 0 = 0 ∧ e 1 = 1 ∧ Rule e) ∧
    x = (x 1 - 5*x 0) • e + x 0 • S e ∧
    (∀ m, x m = (x 1 - 2*x 0)*3^m + (3*x 0 - x 1)*2^m) ∧
    (BasisPair x (S x) ↔ x 1 ≠ 2*x 0 ∧ x 1 ≠ 3*x 0) := by
  have b := Arche.Developments.MoveTheList.Claim1.certificate e
    (by norm_num [e]) (by norm_num [e]) er
  exact ⟨⟨by norm_num [e],by norm_num [e],er⟩,b.2.1 x h,closed x h,cyclic x h⟩

example : BasisPair e (S e) := (cyclic e er).mpr (by norm_num [e])

end Arche.Lessons.Astra.ClaimsDevLinAnnihilateCyclicMoveTheList1.Own
