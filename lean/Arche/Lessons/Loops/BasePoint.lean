import Mathlib
open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Loops.BasePoint
open Path.Homotopic.Quotient FundamentalGroup
variable {X : Type*} [TopologicalSpace X] {a b c : X}

lemma cancel (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient a c) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc,trans_symm,refl_trans]
lemma cancel' (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc,symm_trans,refl_trans]

def move (p : Path.Homotopic.Quotient a b) (x : FundamentalGroup X a) : FundamentalGroup X b :=
  fromPath (p.symm.trans (x.toPath.trans p))

lemma respects (p : Path.Homotopic.Quotient a b) (x y : FundamentalGroup X a) :
    move p (x*y) = move p x * move p y := by
  apply congrArg (@fromPath X _ b)
  change p.symm.trans ((y.toPath.trans x.toPath).trans p) =
    (p.symm.trans (y.toPath.trans p)).trans (p.symm.trans (x.toPath.trans p))
  simp [cancel]

def back (p : Path.Homotopic.Quotient a b) (x : FundamentalGroup X b) : FundamentalGroup X a :=
  fromPath (p.trans (x.toPath.trans p.symm))

def transport (p : Path a b) : FundamentalGroup X a ≃* FundamentalGroup X b where
  toFun := move (mk p)
  invFun := back (mk p)
  map_mul' := respects _
  left_inv x := by
    let u := mk p
    have H : u.trans ((u.symm.trans (x.toPath.trans u)).trans u.symm) = x.toPath := by
      simp [cancel]
    exact congrArg fromPath H
  right_inv x := by
    let u := mk p
    have H : u.symm.trans ((u.trans (x.toPath.trans u.symm)).trans u) = x.toPath := by
      simp [cancel']
    exact congrArg fromPath H

def changeLoop (p q : Path a b) : FundamentalGroup X b :=
  fromPath ((mk p).symm.trans (mk q))

lemma reverseLoop (p q : Path a b) : (changeLoop p q)⁻¹ = changeLoop q p := by
  change fromPath (mk ((p.symm.trans q).symm)) = fromPath (mk (q.symm.trans p))
  simp

/-- top.loops.base-point.proof. Mathlib writes the last path on the left. -/
theorem basePoint (p q : Path a b) :
    ∃ T : FundamentalGroup X a ≃* FundamentalGroup X b,
      (∀ α : Path a a, T (fromPath (mk α)) = fromPath (mk ((p.symm.trans α).trans p))) ∧
      ∀ x, transport q x = changeLoop p q * T x * (changeLoop p q)⁻¹ := by
  refine ⟨transport p,fun α => ?_,fun x => ?_⟩
  · change fromPath ((mk p).symm.trans ((mk α).trans (mk p))) =
      fromPath (((mk p).symm.trans (mk α)).trans (mk p))
    rw [trans_assoc]
  rw [reverseLoop]
  have H : (mk q).symm.trans (x.toPath.trans (mk q)) =
      ((mk q).symm.trans (mk p)).trans
        (((mk p).symm.trans (x.toPath.trans (mk p))).trans ((mk p).symm.trans (mk q))) := by
    simp [cancel]
  exact congrArg fromPath H

