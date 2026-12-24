import Arche.Lessons.Category.PowerObjects

/-!
Elementary toposes, with the finite limits, the exponentials and the classifiers of Archē's own files,
and the reading of a power object by membership. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Toposes.Shared

open CategoryTheory Arche.PairCodes Arche.Lessons.Category Arche.Lessons.Category.Universal
  ProductArrows SubobjectMeets Classifiers Transposes PowerObjects

universe v u

/-- cat.topos.topos. An elementary topos. -/
structure Topos (C : Type u) [Category.{v} C] : Prop where
  limits : FiniteLimits.FinitelyComplete.{v, u, 0, 0} C
  exponentials : HasExponentials C
  classifier : HasClassifier C

/-- Finite limits from a terminal object and pullbacks (cat.complete.finite-limits). -/
theorem complete {C : Type u} [Category.{v} C] (one : ∃ T : C, Terminal T)
    (pull : TradingLimits.HasPullbacks C) : FiniteLimits.FinitelyComplete.{v, u, 0, 0} C :=
  (FiniteLimits.finiteLimits C).2.mpr ⟨one, pull⟩

variable {C : Type u} [Category.{v} C]

/-- A monic arrow is a pullback of a monic arrow if it has the right generalised elements. -/
theorem pullback_iff {A B R N : C} {k : A ⟶ B} {n : N ⟶ B} (hn : Mono n) {r : R ⟶ A} (hr : Mono r) :
    (∃ g : R ⟶ N, Pullback k n r g) ↔ ∀ {T : C} (t : T ⟶ A), Below t r ↔ Below (t ≫ k) n := by
  constructor
  · rintro ⟨g, pb⟩ T t
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x ≫ g, by rw [Category.assoc, Category.assoc, pb.comm]⟩
    · rintro ⟨x, hx⟩
      obtain ⟨m, hm, _⟩ := pb.mediate T t x hx.symm
      exact ⟨m, hm.1⟩
  · intro h
    obtain ⟨g, hg⟩ := (h r).mp ⟨𝟙 _, Category.id_comp _⟩
    refine ⟨g, hg.symm, fun T a b e => ?_⟩
    obtain ⟨m, hm⟩ := (h a).mpr ⟨b, e.symm⟩
    refine ⟨m, ⟨hm, hn.right_cancellation _ _ ?_⟩, fun m' hm' => hr.right_cancellation _ _ (hm'.1.trans hm.symm)⟩
    rw [Category.assoc, hg, ← Category.assoc, hm, e]

section Power

variable {Y P N : C} {p : With C Y} {ε : N ⟶ p.prod P}

/-- The generalised element `t` of `X × Y` lies in the relation that belongs to `u : X ⟶ PY`. -/
def In (p : With C Y) (ε : N ⟶ p.prod P) {T X : C} (t : T ⟶ p.prod X) (u : X ⟶ P) : Prop :=
  Below (t ≫ p.along u) ε

theorem belongs_iff (hε : Mono ε) {R X : C} {r : R ⟶ p.prod X} (hr : Mono r) (u : X ⟶ P) :
    Belongs p ε r u ↔ ∀ {T : C} (t : T ⟶ p.prod X), Below t r ↔ In p ε t u :=
  pullback_iff hε hr

/-- Changing the first factor. -/
theorem in_comp {T X X' : C} (t : T ⟶ p.prod X') (k : X' ⟶ X) (u : X ⟶ P) :
    In p ε t (k ≫ u) ↔ In p ε (t ≫ p.along k) u := by
  rw [In, In, along_comp, Category.assoc]

/-- Arrows into `PY` with the same relation are equal. -/
theorem ext_in (pull : TradingLimits.HasPullbacks C) (h : PowerObject p ε) {X : C} {u u' : X ⟶ P}
    (e : ∀ {T : C} (t : T ⟶ p.prod X), In p ε t u ↔ In p ε t u') : u = u' := by
  obtain ⟨R, r, g, pb⟩ := pull (p.along u) ε
  have hr := PullbackLaws.monic pb h.mono
  have b : Belongs p ε r u := ⟨g, pb⟩
  have b' : Belongs p ε r u' := (belongs_iff h.mono hr u').mpr fun t =>
    ((belongs_iff h.mono hr u).mp b t).trans (e t)
  obtain ⟨_, _, only⟩ := h.only r hr
  exact (only u b).trans (only u' b').symm

end Power

end Arche.Lessons.Toposes.Shared
