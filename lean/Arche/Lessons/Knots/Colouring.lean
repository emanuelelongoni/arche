import Mathlib
import Arche.Lessons.Knots.Diagram

namespace Arche.Lessons.Knots.Colouring
open Diagram

variable {A B R : Type}

abbrev Sol (op : Bool → R → R → R) (D : Code A) :=
  {f : A → R // Valid op D f}

theorem cons_valid (op : Bool → R → R → R) (p : Patch A) (D : Code A) (f : A → R) :
    Valid op (p :: D) f ↔ holds op f p ∧ Valid op D f := by
  simp [Valid]

def collapse (x : A) (a : Option A) := a.getD x

def subdivision (op : Bool → R → R → R) (D : Code (Option A)) (x : Wire A) :
    Sol op (D.map (Patch.rename (collapse x.label))) ≃
      Sol op (.straight ⟨none,x.component⟩ (x.rename some) :: D) where
  toFun f := ⟨f.val ∘ collapse x.label, (cons_valid ..).mpr
    ⟨rfl, (rename_valid ..).mp f.property⟩⟩
  invFun f := by
    obtain ⟨h, hd⟩ := (cons_valid ..).mp f.property
    refine ⟨f.val ∘ some, (rename_valid ..).mpr ?_⟩
    have e : (f.val ∘ some) ∘ collapse x.label = f.val := by
      funext a
      cases a with
      | none => exact Eq.symm (show f.val none = f.val (some x.label) from h)
      | some => rfl
    rwa [e]
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext a
    cases a with
    | none => exact Eq.symm (show f.val none = f.val (some x.label) from
        ((cons_valid ..).mp f.property).1)
    | some => rfl

def expose (op : Bool → R → R → R) (d : Disc A) (D : Code A) :
    Sol op (d.patch :: D) ≃ Sol op (d.expand ++ D.map (Patch.rename some)) where
  toFun f := ⟨fun a => a.elim (d.inner op f.val) f.val,
    (expanded ..).mpr ⟨f.property,rfl⟩⟩
  invFun f := ⟨f.val ∘ some, ((expanded ..).mp f.property).1⟩
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    funext a
    cases a with
    | none => exact ((expanded ..).mp f.property).2.symm
    | some => rfl

def backEquiv {op : Bool → R → R → R} (l : Laws op)
    (side s t : Bool) (x y z v w : Wire A) (D : Code A) :
    Sol op (backward side s t x y z v w D) ≃ Sol op (.slide side s t x y z v w :: D) :=
  (Equiv.subtypeEquivRight (backwards_iff l side s t x y z v w D)).trans
    (expose op (.three side s t x y z v w) D).symm

theorem other_one {op : Bool → R → R → R} (l : Laws op)
    (s : Bool) (x z : Wire A) (D : Code A) (f : A → R) :
    Valid op (.cross s x z x :: D) f ↔ Valid op (.straight z x :: D) f := by
  rw [cons_valid,cons_valid]
  apply and_congr_left'
  change op s _ _ = _ ↔ f z.label = f x.label
  constructor
  · intro h
    exact (l.two s (f x.label) (f z.label)).symm.trans (by rw [h,l.one])
  · intro h
    rw [h,l.one]

theorem correspondence {op : Bool → R → R → R} (l : Laws op)
    {D : Code A} {E : Code B} (h : Chain D E) : Nonempty (Sol op D ≃ Sol op E) := by
  induction h with
  | otherCurl s x z _ D => exact ⟨Equiv.subtypeEquivRight (other_one l s x z D)⟩
  | otherSlide s t x y z v w D =>
    exact ⟨(backEquiv l true s t x y z v w D).trans ((Equiv.subtypeEquivRight
      (transport l (.rel _ _ (.disc (.three ..) D)))).trans (backEquiv l false s t x y z v w D).symm)⟩
  | join => exact ⟨Equiv.subtypeEquivRight (fun _ => by simp [cons_valid,holds])⟩
  | curl => exact ⟨Equiv.subtypeEquivRight (fun _ => by rw [cons_valid,cons_valid]; rfl)⟩
  | expose d D => exact ⟨expose op d D⟩
  | localMoves h => exact ⟨Equiv.subtypeEquivRight (transport l h)⟩
  | rename D e =>
    refine ⟨Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl R)) ?_⟩
    intro f
    rw [rename_valid]
    simp [Function.comp_def]
  | split D x => exact ⟨(subdivision op D x).symm⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ i j => exact ⟨i.some.trans j.some⟩

variable (n : ℕ)

theorem rules : Laws (fox (R := ZMod n)) where
  one := by intros; unfold fox; ring
  two := by intros; unfold fox; ring
  three := by
    intro s t x y z
    unfold fox
    calc
      _ = 2*x-2*y+z := by ring
      _ = _ := by ring

abbrev Colors (D : Code A) := Sol (fox (R := ZMod n)) D
noncomputable def count (D : Code A) := Nat.card (Colors n D)

/-- top.knots.colouring.proof. Unique local extensions preserve counts. -/
theorem invariant {D : Code A} {E : Code B} (h : Chain D E) :
    count n D = count n E :=
  Nat.card_congr (correspondence (rules n) h).some

/-- top.knots.colouring.proof. Evaluation at the only arc. -/
theorem circle_count [NeZero n] : count n circle = n := by
  let e : Colors n circle ≃ ZMod n :=
    { toFun := fun f => f.val ()
      invFun := fun a => ⟨fun _ => a, by simp [Valid, circle]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card, ZMod.card])

theorem linear_patch (p : Patch A) (f g : A → ZMod n) (r : ZMod n)
    (hf : holds fox f p) (hg : holds fox g p) :
    holds fox (r • f + g) p := by
  cases p with
  | slide b =>
    cases b <;> simp [holds,fox] at *
    all_goals
      constructor
      · linear_combination r*hf.1 + hg.1
      · linear_combination r*hf.2 + hg.2
  | _ =>
    simp [holds,fox] at *
    linear_combination r*hf + hg

/-- top.knots.colouring.proof. Colourings form a submodule under pointwise operations. -/
def space (D : Code A) : Submodule (ZMod n) (A → ZMod n) where
  carrier := {f | Valid fox D f}
  zero_mem' := by
    intro p _
    cases p <;> simp [holds,fox]
  add_mem' := by
    intro f g hf hg p hp
    simpa using linear_patch n p f g 1 (hf p hp) (hg p hp)
  smul_mem' := by
    intro r f hf p hp
    have hz : holds (fox (R := ZMod n)) (0 : A → ZMod n) p := by
      cases p <;> simp [holds,fox]
    simpa using linear_patch n p f 0 r (hf p hp) hz

/-- top.knots.colouring.proof. Counts are invariant and the circle has n choices. -/
theorem certificate [NeZero n] {D : Code A} {E : Code B} (h : Chain D E) :
    count n D = count n E ∧ count n circle = n :=
  ⟨invariant n h, circle_count n⟩

end Arche.Lessons.Knots.Colouring
