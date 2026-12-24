import Mathlib
import Arche.Lessons.Knots.Diagram

namespace Arche.Lessons.Knots.Linking
open Diagram

variable {A B : Type} (k l : ℕ)

def event (s : Bool) (x y : Wire A) : List Bool :=
  if (x.component = k ∧ y.component = l) ∨ (x.component = l ∧ y.component = k)
  then [s] else []

def trace : Patch A → List Bool
  | .straight .. => []
  | .cross s x y _ => event k l s x y
  | .curl s x _ => event k l s x x
  | .pair s x y _ => event k l s x y ++ event k l (!s) x y
  | .slide side s t x y z _ _ =>
    let a := event k l s x y
    let b := event k l s x z
    let c := event k l t y z
    if side then a ++ b ++ c else c ++ b ++ a

def signs (D : Code A) := D.flatMap (trace k l)
def value (s : Bool) : ℤ := if s then 1 else -1
def total (L : List Bool) := (L.map value).sum
def lk (D : Code A) : ℚ := (total (signs k l D) : ℚ) / 2

theorem append (a b : List Bool) : total (a ++ b) = total a + total b := by
  simp [total]

theorem local_sum (h : k ≠ l) {p q : Patch A} (m : Local p q) :
    total (trace k l p) = total (trace k l q) := by
  cases m with
  | one s x z =>
    have e : ¬ (x.component = k ∧ x.component = l) := fun a => h (a.1.symm.trans a.2)
    simp [trace, event, e, and_comm]
  | two s x y z =>
    cases s <;> simp [trace, event] <;> split <;> simp [total, value]
  | three => simp only [trace, ite_true, Bool.false_eq_true, ite_false, append]; abel

theorem unchanged (h : k ≠ l) {D E : Code A} (r : Related D E) :
    total (signs k l D) = total (signs k l E) := by
  induction r with
  | rel _ _ m =>
    cases m with
    | disc m rest => simp [signs, append, local_sum k l h m]
    | reorder m => exact ((m.flatMap_right (trace k l)).map value).sum_eq
  | refl => rfl
  | symm _ _ _ i => exact i.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem relabel (g : A → B) (D : Code A) :
    signs k l (D.map (Patch.rename g)) = signs k l D := by
  induction D with
  | nil => rfl
  | cons p D ih =>
    change signs k l (D.map (Patch.rename g)) = signs k l D at ih
    unfold signs at *
    simp only [List.map_cons, List.flatMap_cons, ih]
    cases p <;> rfl

/-- top.knots.linking.proof. Mixed signed sums survive each local move. -/
theorem invariant (h : k ≠ l) {D : Code A} {E : Code B} (m : Chain D E) :
    lk k l D = lk k l E := by
  induction m with
  | otherCurl s x z e D =>
    have r : ¬ (z.component = k ∧ z.component = l) := fun c => h (c.1.symm.trans c.2)
    simp [lk,signs,trace,event,e,r,and_comm]
  | otherSlide s t x y z v w D =>
    simp [lk,signs,backward,Disc.expand,trace,event,Wire.rename,append]
    ring
  | join => rfl
  | curl s x z D =>
    simp only [lk,signs,List.flatMap_cons,trace]
  | expose d D =>
    have t : total (signs k l d.expand) = total (trace k l d.patch) := by
      cases d with
      | two => simp [signs,Disc.expand,Disc.patch,trace,event,Wire.rename]
      | three b => cases b <;>
          simp [signs,Disc.expand,Disc.patch,trace,event,Wire.rename,append]; abel
    unfold lk
    have e {X : Type} : ∀ a b : Code X, signs k l (a ++ b) = signs k l a ++ signs k l b :=
      by intros; simp [signs]
    rw [e,append,t,relabel]
    simp [signs,append]
  | localMoves r => unfold lk; rw [unchanged k l h r]
  | rename => simp [lk, relabel]
  | split D x =>
    unfold lk
    rw [relabel]
    rfl
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

/-- top.knots.linking.proof. No mixed crossings give zero. -/
theorem separated (D : Code A) (h : signs k l D = []) : lk k l D = 0 := by
  simp [lk, h, total]

/-- top.knots.linking.proof. Reversing all mixed signs negates the sum. -/
theorem reverse_signs (L : List Bool) : total (L.map Bool.not) = -total L := by
  induction L with
  | nil => simp [total]
  | cons s L ih =>
    unfold total at *
    cases s <;> simp [ih, value, -List.map_map] <;> ring

def walk (b : Bool) : List Bool → Bool
  | [] => b
  | _ :: xs => !(walk b xs)

theorem toggles (b : Bool) (L : List Bool) :
    walk b L = b ↔ Even L.length := by
  induction L with
  | nil => simp [walk]
  | cons s L ih => simp [walk, Nat.even_add_one, ← ih]; cases walk b L <;> cases b <;> decide

theorem even_total (L : List Bool) (h : Even L.length) : Even (total L) := by
  induction L using List.twoStepInduction with
  | nil => simp [total]
  | singleton => simp at h
  | cons_cons a b L ih =>
    have e : Even L.length := by simpa [Nat.even_add_one] using h
    obtain ⟨z,hz⟩ := ih e
    unfold total at *
    cases a <;> cases b <;> simp only [List.map_cons, List.sum_cons, hz] <;> simp [value]
    rw [even_iff_two_dvd]; omega

/-- top.knots.linking.proof. The only possible obstruction to integrality is
ending the face walk on the opposite colour. No closure assumption is used. -/
theorem integer (D : Code A) (b : Bool) :
    ∃ z : ℤ, lk k l D = z - (if walk b (signs k l D) = b then 0 else 1/2) := by
  by_cases h : walk b (signs k l D) = b
  · obtain ⟨z,e⟩ := even_total _ ((toggles ..).mp h)
    refine ⟨z, ?_⟩
    rw [lk,e,Int.cast_add]
    simp only [h,↓reduceIte]
    ring
  · have c : walk b (true :: signs k l D) = b := by
      rw [walk]
      revert h
      generalize walk b (signs k l D) = a
      cases a <;> cases b <;> decide
    obtain ⟨z,e⟩ := even_total _ ((toggles ..).mp c)
    change 1 + total (signs k l D) = z + z at e
    refine ⟨z, ?_⟩
    rw [lk,show total (signs k l D) = z + z - 1 by omega]
    simp only [h,↓reduceIte]
    push_cast
    ring

/-- top.knots.linking.proof. Reversing one component reverses the half-sum. -/
theorem reversed (D : Code A) :
    (total ((signs k l D).map Bool.not) : ℚ) / 2 = -lk k l D := by
  rw [lk,reverse_signs,Int.cast_neg,neg_div]

/-- top.knots.linking.proof. Local invariance, separation, reversal and the face-walk test. -/
theorem certificate (h : k ≠ l) (D : Code A) :
    (∀ {T : Type} (E : Code T), Chain D E → lk k l D = lk k l E) ∧
    (signs k l D = [] → lk k l D = 0) ∧
    (total ((signs k l D).map Bool.not) : ℚ) / 2 = -lk k l D ∧
    ∀ b, ∃ z : ℤ, lk k l D = z - (if walk b (signs k l D) = b then 0 else 1/2) :=
  ⟨fun _ m => invariant k l h m,separated k l D,reversed k l D,integer k l D⟩

end Arche.Lessons.Knots.Linking
