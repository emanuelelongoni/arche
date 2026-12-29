import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Together
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Projection Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Circuits

variable {S T : Type*}

def Joint (G : Sheet S) (H : Sheet T) (x : S) (y : T) (z : S × T) : Prop :=
  ∀ R : S → T → Prop, R x y →
    (∀ i j, R i j → R (G.a i) (H.a j)) →
    (∀ i j, R i j → R (G.b i) (H.b j)) →
    (∀ i j, R i j → R (G.c i) (H.c j)) → R z.1 z.2

variable (G : Sheet S) (H : Sheet T) (x : S) (y : T)
abbrev Pairs := {z : S × T // Joint G H x y z}

def base : Pairs G H x y := ⟨(x,y), fun _ h _ _ _ => h⟩

def liftFlip (a : Flip S) (b : Flip T)
    (keep : ∀ z : Pairs G H x y, Joint G H x y (a z.val.1,b z.val.2)) :
    Flip (Pairs G H x y) where
  act z := ⟨(a z.val.1,b z.val.2), keep z⟩
  twice _ := Subtype.ext (Prod.ext (a.twice _) (b.twice _))
  move _ h := a.move _ (congrArg (fun w : Pairs G H x y => w.val.1) h)

def together : Sheet (Pairs G H x y) where
  a := liftFlip G H x y G.a H.a fun z R h a b c => a _ _ (z.property R h a b c)
  b := liftFlip G H x y G.b H.b fun z R h a b c => b _ _ (z.property R h a b c)
  c := liftFlip G H x y G.c H.c fun z R h a b c => c _ _ (z.property R h a b c)
  commute z := Subtype.ext (Prod.ext (G.commute _) (H.commute _))
  connected p a b c := by
    have h (z : Pairs G H x y) : p z ↔ p (base G H x y) := by
      let R := fun i j => ∀ h : Joint G H x y (i,j), p ⟨(i,j),h⟩ ↔ p (base G H x y)
      refine z.property R (fun _ => Iff.rfl) ?_ ?_ ?_ z.property
      · intro i j h h'
        let w : Pairs G H x y := ⟨(i,j),fun r s u v w => by
          have t := u _ _ (h' r s u v w)
          simpa only [G.a.twice _, H.a.twice _] using t⟩
        exact (a w).trans (h w.property)
      · intro i j h h'
        let w : Pairs G H x y := ⟨(i,j),fun r s u v w => by
          have t := v _ _ (h' r s u v w)
          simpa only [G.b.twice _, H.b.twice _] using t⟩
        exact (b w).trans (h w.property)
      · intro i j h h'
        let w : Pairs G H x y := ⟨(i,j),fun r s u v w => by
          have t := w _ _ (h' r s u v w)
          simpa only [G.c.twice _, H.c.twice _] using t⟩
        exact (c w).trans (h w.property)
    exact fun i j => (h i).trans (h j).symm

/-- Step 1. The period is at most that of the factors by applying the
two identities coordinatewise, and at least that of the first by projection. -/
theorem joint_period [Finite S] [Finite T] {a b : Flip (Pairs G H x y)}
    {u v : Flip S} {w z : Flip T} {k : ℕ}
    (m : ∀ i, minimalPeriod (turn u v) i = k) (n : ∀ j, minimalPeriod (turn w z) j = k)
    (f : ∀ t, (turn a b t).val.1 = turn u v t.val.1)
    (g : ∀ t, (turn a b t).val.2 = turn w z t.val.2)
    (t : Pairs G H x y) : minimalPeriod (turn a b) t = k := by
  let r (i : Pairs G H x y) := i.val.1
  let s (i : Pairs G H x y) := i.val.2
  have hr : Semiconj r (turn a b) (turn u v) := f
  have hs : Semiconj s (turn a b) (turn w z) := g
  apply le_antisymm
  · have h1 := iterate_minimalPeriod (f := turn u v) (x := r t)
    have h2 := iterate_minimalPeriod (f := turn w z) (x := s t)
    rw [m] at h1
    rw [n] at h2
    have per : IsPeriodicPt (turn a b) k t := Subtype.ext (Prod.ext
      ((hr.iterate_right k t).trans h1) ((hs.iterate_right k t).trans h2))
    exact per.minimalPeriod_le ((m (r t)) ▸ period_pos _ _ (r t))
  · have h : IsPeriodicPt (turn u v) (minimalPeriod (turn a b) t) (r t) :=
      (hr.iterate_right _ t).symm.trans (congrArg r iterate_minimalPeriod)
    rw [← m (r t)]
    exact h.minimalPeriod_le (period_pos _ _ _)

theorem isomorphism [Finite S] [Finite T] {p q : ℕ}
    (s : Shape G p q) (t : Shape H p q) (g : Euler G) (h : Euler H) :
    ∃ f : S ≃ T, Map G H f ∧ f x = y := by
  let K := together G H x y
  let r (i : Pairs G H x y) := i.val.1
  let l (i : Pairs G H x y) := i.val.2
  have mr : Map K G r := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have ml : Map K H l := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have d : Shape K p q := by
    constructor
    · exact joint_period G H x y s.corner t.corner (fun _ => rfl) (fun _ => rfl)
    · exact joint_period G H x y s.ridge t.ridge (fun _ => rfl) (fun _ => rfl)
    · exact joint_period G H x y s.side t.side (fun _ => rfl) (fun _ => rfl)
  let : Nonempty (Pairs G H x y) := ⟨base G H x y⟩
  let i := Equiv.ofBijective r (single K G d s g r mr)
  let j := Equiv.ofBijective l (single K H d t h l ml)
  refine ⟨i.symm.trans j, ml.comp (Map.inverse (f := i) mr), ?_⟩
  change j (i.symm (i (base G H x y))) = y
  rw [i.symm_apply_apply]
  rfl
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Together

