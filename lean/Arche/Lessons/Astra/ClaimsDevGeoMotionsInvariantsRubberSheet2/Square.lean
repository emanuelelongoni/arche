import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Square

abbrev Corner := ZMod 4
abbrev Pair := {p : Corner × Corner // p.1 ≠ p.2}

def turn (a x : Corner) := x + a
def symmetry (s : Bool × Corner) (x : Corner) :=
  if s.1 then s.2 - x else turn s.2 x

def Kept {G α : Type*} (act : G → Corner → Corner) (f : Pair → α) : Prop :=
  ∀ (g : G) (p q : Pair), act g p.val.1 = q.val.1 → act g p.val.2 = q.val.2 → f p = f q

def direction (p : Pair) : Fin 3 :=
  if p.val.2 - p.val.1 = 1 then 0 else if p.val.2 - p.val.1 = 2 then 1 else 2

def distance (p : Pair) : Fin 2 :=
  if p.val.2 - p.val.1 = 2 then 1 else 0

private def next : Pair := ⟨(0, 1), by decide⟩
private def across : Pair := ⟨(0, 2), by decide⟩
private def previous : Pair := ⟨(0, 3), by decide⟩

private def turnRep (i : Fin 3) : Pair :=
  if i = 0 then next else if i = 1 then across else previous

private def symRep (i : Fin 2) : Pair := if i = 0 then next else across

private theorem sharp {G α : Type*} {n : ℕ} (act : G → Corner → Corner)
    (label : Pair → Fin n) (rep : Fin n → Pair)
    (right : ∀ i, label (rep i) = i)
    (orbit : ∀ p : Pair, ∃ g, act g (rep (label p)).val.1 = p.val.1 ∧
      act g (rep (label p)).val.2 = p.val.2) :
    (∀ f : Pair → α, Kept act f → Nat.card (Set.range f) ≤ n) ∧
    Nat.card (Set.range label) = n := by
  constructor
  · intro f hf
    let values : Fin n → Set.range f := fun i => ⟨f (rep i), rep i, rfl⟩
    have surj : Function.Surjective values := by
      rintro ⟨_, p, rfl⟩
      obtain ⟨g, h, k⟩ := orbit p
      exact ⟨label p, Subtype.ext (hf g _ _ h k)⟩
    simpa using Nat.card_le_card_of_surjective values surj
  · have hs : Function.Surjective label := fun i => ⟨rep i, right i⟩
    rw [Set.range_eq_univ.mpr hs]
    simp

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem pairs_of_corners (α : Type*) :
    ((∀ f : Pair → α, Kept turn f → Nat.card (Set.range f) ≤ 3) ∧
      Nat.card (Set.range direction) = 3) ∧ Kept turn direction ∧
    ((∀ f : Pair → α, Kept symmetry f → Nat.card (Set.range f) ≤ 2) ∧
      Nat.card (Set.range distance) = 2) ∧ Kept symmetry distance := by
  refine ⟨sharp turn direction turnRep (by decide) ?_, ?_,
    sharp symmetry distance symRep (by decide) ?_, ?_⟩
  · decide
  · unfold Kept
    decide
  · decide
  · unfold Kept
    decide

/-- Entries of a list are indexed by the original corners in cyclic order. -/
def lists {G : Type*} (act : G → Corner → Corner) : Set (Corner → Corner) :=
  Set.range (fun g i => act g i)

theorem size_of_the_relation :
    Nat.card (lists turn) = 4 ∧ Nat.card (lists symmetry) = 8 ∧
    Nat.card (lists (fun g : Equiv.Perm Corner => fun i => g i)) = 24 := by
  have turnInj : Function.Injective turn := by
    intro g h e
    simpa [turn] using congrFun e 0
  have symInj : Function.Injective symmetry := by
    have test : ∀ g h : Bool × Corner, symmetry g 0 = symmetry h 0 →
        symmetry g 1 = symmetry h 1 → g = h := by decide
    exact fun g h e => test g h (congrFun e 0) (congrFun e 1)
  have permInj : Function.Injective (fun g : Equiv.Perm Corner => fun i => g i) :=
    fun _ _ e => Equiv.ext (congrFun e)
  unfold lists
  rw [Nat.card_range_of_injective turnInj, Nat.card_range_of_injective symInj,
    Nat.card_range_of_injective permInj]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_perm, Corner, ZMod.card]
  decide

end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Square
