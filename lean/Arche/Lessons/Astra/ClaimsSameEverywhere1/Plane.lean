import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsSameEverywhere1.Plane

noncomputable section

abbrev Pt := ℝ × ℝ

def det (A B C : Pt) : ℝ :=
  (B.1-A.1)*(C.2-A.2) - (B.2-A.2)*(C.1-A.1)

def center (A B C : Pt) : Pt := (1/3 : ℝ) • (A+B+C)

/-- An affine map in translation and column coordinates. -/
def aff (p u v x : Pt) : Pt := p + x.1 • u + x.2 • v

/-- F is constrained only on three-element noncollinear sets. The
condition on the two columns is precisely invertibility. -/
theorem only (F : Set Pt → Pt)
    (comm : ∀ (p u v : Pt), det 0 u v ≠ 0 → ∀ A B C : Pt, det A B C ≠ 0 →
      F {aff p u v A, aff p u v B, aff p u v C} = aff p u v (F {A,B,C}))
    (A B C : Pt) (h : det A B C ≠ 0) : F {A,B,C} = center A B C := by
  let O : Pt := (0,0)
  let X : Pt := (1,0)
  let Y : Pt := (0,1)
  have st : det O X Y ≠ 0 := by norm_num [det,O,X,Y]
  let r := aff X (Y-X) (O-X)
  have rot : F {r O,r X,r Y} = r (F {O,X,Y}) :=
    comm X (Y-X) (O-X) (by norm_num [det,O,X,Y]) O X Y st
  have ro : r O = X := by ext <;> norm_num [r,aff,O,X,Y]
  have rx : r X = Y := by ext <;> norm_num [r,aff,O,X,Y]
  have ry : r Y = O := by ext <;> norm_num [r,aff,O,X,Y]
  have perm : ({X,Y,O} : Set Pt) = {O,X,Y} := by ext z; simp; tauto
  rw [ro,rx,ry,perm] at rot
  have fix (x : Pt) (hx : x = r x) : x = ((1/3:ℝ),(1/3:ℝ)) := by
    have e := congrArg Prod.fst hx
    have f := congrArg Prod.snd hx
    norm_num [r,aff,O,X,Y] at e f
    exact Prod.ext (by dsimp; linarith) (by dsimp; linarith)
  have eq := comm A (B-A) (C-A) (by simpa [det] using h) O X Y st
  rw [fix _ rot] at eq
  have mO : aff A (B-A) (C-A) O = A := by simp [aff,O]
  have mX : aff A (B-A) (C-A) X = B := by simp [aff,X]
  have mY : aff A (B-A) (C-A) Y = C := by simp [aff,Y]
  rw [mO,mX,mY] at eq
  rw [eq]
  ext <;> simp [aff,center] <;> ring
def third (A B : Pt) : Pt := A + (1/3:ℝ) • (B-A)
def line (A B : Pt) : Set Pt := {X | ∃ t : ℝ, X = A + t • (B-A)}
def area (A B C : Pt) : ℝ := |det A B C| / 2

/-- On AD the crossing with BE occurs at parameter 6/7, or equivalently
at parameter 3/7 on BE. -/
def corner (A B C : Pt) : Pt := A + (6/7:ℝ) • (third B C - A)

private theorem crossing (A B C : Pt) (h : det A B C ≠ 0) (X : Pt) :
    X ∈ line A (third B C) ∧ X ∈ line B (third C A) ↔ X = corner A B C := by
  constructor
  · rintro ⟨⟨t,rfl⟩,s,e⟩
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    have ht : (t-6/7)*det A B C = 0 := by
      simp only [third,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at ex ey
      unfold det
      linear_combination (9/7)*(C.2 + 1/3*(A.2-C.2)-B.2)*ex -
        (9/7)*(C.1 + 1/3*(A.1-C.1)-B.1)*ey
    rw [sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right h)]
    rfl
  · rintro rfl
    refine ⟨⟨6/7,rfl⟩,3/7,?_⟩
    ext <;> simp [corner,third] <;> ring

/-- Identify the three intersections uniquely as well as their area. -/
theorem seventh (A B C : Pt) (h : det A B C ≠ 0) :
    let D := third B C
    let E := third C A
    let F := third A B
    ∃ P Q R : Pt,
      (∀ X, X ∈ line A D ∧ X ∈ line B E ↔ X = P) ∧
      (∀ X, X ∈ line B E ∧ X ∈ line C F ↔ X = Q) ∧
      (∀ X, X ∈ line C F ∧ X ∈ line A D ↔ X = R) ∧
      area P Q R = area A B C / 7 := by
  have rot (U V W : Pt) : det V W U = det U V W := by unfold det; ring
  have h' : det B C A ≠ 0 := by rwa [rot A B C]
  have h'' : det C A B ≠ 0 := by rwa [rot B C A]
  refine ⟨corner A B C, corner B C A, corner C A B, crossing A B C h, crossing B C A h',
    crossing C A B h'', ?_⟩
  have e : det (corner A B C) (corner B C A) (corner C A B) = det A B C / 7 := by
    simp [corner,third,det]
    ring
  rw [area,area,e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)]
  ring

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Plane

