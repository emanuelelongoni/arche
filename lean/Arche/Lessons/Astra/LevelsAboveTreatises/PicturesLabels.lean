import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines

namespace Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLabels
open Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines Equiv MulAction
noncomputable section

abbrev Label := Option (Fin 3)
abbrev P := Perm (Fin 3)
def Labels (n : ℕ) := Fin n → Label

instance (n : ℕ) : Fintype (Labels n) := inferInstanceAs (Fintype (Fin n → Label))
instance (n : ℕ) : DecidableEq (Labels n) := inferInstanceAs (DecidableEq (Fin n → Label))

instance (n : ℕ) : MulAction P (Labels n) where
  smul g x := fun i => Option.map g (x i)
  one_smul x := by
    funext i
    change Option.map (1 : P) (x i) = x i
    cases x i <;> rfl
  mul_smul g h x := by
    funext i
    change Option.map (g*h) (x i) = Option.map g (Option.map h (x i))
    cases x i <;> rfl

abbrev Patterns (n : ℕ) := orbitRel.Quotient P (Labels n)

def fixed (n : ℕ) (g : P) := Fintype.card {p : Labels n // g • p = p}

theorem burnside (n : ℕ) : (∑ g : P, fixed n g) = Nat.card (Patterns n) * 6 := by
  classical
  let : Fintype (Patterns n) := Fintype.ofFinite _
  let (g : P) : Fintype (fixedBy (Labels n) g) := inferInstanceAs (Fintype {p : Labels n // g • p = p})
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group P (Labels n)
  rw [Nat.card_eq_fintype_card, show (6 : ℕ) = Fintype.card P by decide +kernel]
  exact h

set_option maxRecDepth 100000 in
theorem counts : Nat.card (Patterns 3) = 15 ∧ Nat.card (Patterns 4) = 51 := by
  have a := burnside 3
  have b := burnside 4
  rw [show (∑ g : P, fixed 3 g) = 90 by decide +kernel] at a
  rw [show (∑ g : P, fixed 4 g) = 306 by decide +kernel] at b
  omega

variable {K : Type*} [Field K] {n : ℕ}

def draw (K : Type*) [Field K] : Label → Plane K
  | none => 0
  | some i => triple K i

@[simp] theorem zero (a : Label) : draw K a = 0 ↔ a = none := by
  cases a <;> simp [draw, (firstThree K).1]

theorem drawInj (K : Type*) [Field K] : Function.Injective (fun i => line (draw K i)) := by
  rintro (_|a) (_|b) h
  · rfl
  · symm at h; simp [draw, line, (firstThree K).1] at h
  · simp [draw, line, (firstThree K).1] at h
  · exact congrArg some ((firstThree K).2 h)

theorem rename (p : Labels n) (g : P) :
    Same (draw K ∘ p) (draw K ∘ (g • p)) := by
  have hd : Different (triple K ∘ g) :=
    ⟨fun i => (firstThree K).1 (g i), (firstThree K).2.comp g.injective⟩
  obtain ⟨f,hf⟩ := PicturesLines.symm (normalized hd)
  refine ⟨f, fun i => ?_⟩
  change line (f (draw K (p i))) = line (draw K (Option.map g (p i)))
  cases p i with
  | none => simp [draw]
  | some j => exact hf j

theorem relabel (p q : Labels n) (h : Same (draw K ∘ p) (draw K ∘ q)) :
    ∃ g : P, g • p = q := by
  classical
  have hn (i : Fin n) : p i = none ↔ q i = none :=
    (zero (K := K) (p i)).symm.trans ((nonzero h i).trans (zero (K := K) (q i)))
  have he (i j : Fin n) : p i = p j ↔ q i = q j := by
    exact (drawInj K).eq_iff.symm.trans ((matching h i j).trans (drawInj K).eq_iff)
  let S := {a : Fin 3 // ∃ i, p i = some a}
  have get (a : S) : ∃ b, ∀ i, p i = some a.val → q i = some b := by
    obtain ⟨i,hi⟩ := a.property
    obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ((hn i).not.mp (by simp [hi]))
    exact ⟨b, fun j hj => ((he j i).mp (hj.trans hi.symm)).trans hb⟩
  choose r hr using get
  have hi : Function.Injective r := by
    intro a b hab
    obtain ⟨i,hi⟩ := a.property
    obtain ⟨j,hj⟩ := b.property
    have e := (he i j).mpr ((hr a i hi).trans ((congrArg some hab).trans (hr b j hj).symm))
    exact Subtype.ext (Option.some.inj (hi.symm.trans (e.trans hj)))
  obtain ⟨g,hg⟩ := Perm.exists_extending_pair Subtype.val r Subtype.val_injective hi
  refine ⟨g, ?_⟩
  funext i
  change Option.map g (p i) = q i
  cases hv : p i with
  | none => exact ((hn i).mp hv).symm
  | some a =>
    let s : S := ⟨a, i, hv⟩
    exact (congrArg some (hg s)).trans (hr s i hv).symm

end
end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLabels
