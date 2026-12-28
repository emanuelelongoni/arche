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

end
end Arche.Lessons.Astra.ClaimsSameEverywhere1.Plane

