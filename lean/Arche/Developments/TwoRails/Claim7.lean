import Arche.Lessons.GeoCoordinates.Plane

set_option autoImplicit false

namespace Arche.Developments.TwoRails.Claim7

/-!
Certificate for the claim `m7` of `dev.geo.infinity.height.two-rails`, stated in the exercise
"Any two lines meet". The plane may be infinite.
-/

open Arche.Lessons.GeoCoordinates.Plane

variable {P : Type*} (A : AffinePlane P)

/-- To be parallel (equal or without a common point) is an equivalence relation on the lines. -/
def parallel : Setoid A.lines where
  r l m := Par l.1 m.1
  iseqv := ⟨fun l => Par.refl l.1, Par.symm,
    fun {l m n} => AffinePlane.par_trans l.2 m.2 n.2⟩

/-- The classes of parallel lines. -/
abbrev Cls := Quotient (parallel A)

/-- The points of the new plane: the old points, and one new point for each class. -/
abbrev Pt := P ⊕ Cls A

/-- An old line together with the new point of its class. -/
def ext (l : A.lines) : Set (Pt A) := Sum.inl '' l.1 ∪ {Sum.inr (Quotient.mk _ l)}

/-- The new line, which consists of all new points. -/
def infinity : Set (Pt A) := Set.range Sum.inr

/-- The lines of the new plane. -/
def newLines : Set (Set (Pt A)) := insert (infinity A) (Set.range (ext A))

variable {A}

theorem inl_ext {p : P} {l : A.lines} : (Sum.inl p : Pt A) ∈ ext A l ↔ p ∈ l.1 := by simp [ext]
theorem inr_ext {c : Cls A} {l : A.lines} : (Sum.inr c : Pt A) ∈ ext A l ↔ c = Quotient.mk _ l := by
  simp [ext]
theorem inl_inf {p : P} : (Sum.inl p : Pt A) ∉ infinity A := by simp [infinity]
theorem inr_inf {c : Cls A} : (Sum.inr c : Pt A) ∈ infinity A := ⟨c, rfl⟩

/-- Two lines have the same new point exactly if they are parallel. -/
theorem same_class (l m : A.lines) :
    (Quotient.mk (parallel A) l = Quotient.mk _ m) ↔ Par l.1 m.1 := Quotient.eq

/-- Two different old lines have exactly one common point in the new plane. -/
theorem old_old {l m : A.lines} (n : l ≠ m) : ∃! x, x ∈ ext A l ∧ x ∈ ext A m := by
  by_cases h : Par l.1 m.1
  · refine ⟨Sum.inr (Quotient.mk _ l), ⟨inr_ext.2 rfl, inr_ext.2 ((same_class l m).2 h)⟩, ?_⟩
    rintro (p | c) ⟨a, b⟩
    · exact (n (Subtype.ext (h.eq (inl_ext.1 a) (inl_ext.1 b)))).elim
    · exact congrArg Sum.inr (inr_ext.1 a)
  · obtain ⟨p, a, b⟩ := AffinePlane.meet h
    refine ⟨Sum.inl p, ⟨inl_ext.2 a, inl_ext.2 b⟩, ?_⟩
    rintro (q | c) ⟨c', d⟩
    · exact congrArg Sum.inl (AffinePlane.one l.2 m.2 (fun e => n (Subtype.ext e))
        (inl_ext.1 c') (inl_ext.1 d) a b)
    · exact (h ((same_class l m).1 ((inr_ext.1 c').symm.trans (inr_ext.1 d)))).elim

/-- An old line and the new line have exactly the new point of the old line in common. -/
theorem old_new (l : A.lines) (x : Pt A) :
    x ∈ ext A l ∧ x ∈ infinity A ↔ x = Sum.inr (Quotient.mk _ l) := by
  rcases x with p | c
  · exact ⟨fun h => (inl_inf h.2).elim, fun h => by cases h⟩
  · exact ⟨fun h => congrArg Sum.inr (inr_ext.1 h.1),
      fun h => ⟨inr_ext.2 (Sum.inr.inj h), inr_inf⟩⟩

/-- The claim `m7`. -/
theorem certificate {P : Type*} (A : AffinePlane P) :
    -- to be parallel is transitive, and also reflexive and symmetric
    (∀ l ∈ A.lines, ∀ m ∈ A.lines, ∀ n ∈ A.lines, Par l m → Par m n → Par l n) ∧
    ((∀ l : Set P, Par l l) ∧ ∀ l m : Set P, Par l m → Par m l) ∧
    -- the new points are the classes: two lines give the same one exactly if they are parallel
    (∀ l m : A.lines, (Quotient.mk (parallel A) l = Quotient.mk _ m) ↔ Par l.1 m.1) ∧
    -- the points of the lines of the new plane
    ((∀ L, L ∈ newLines A ↔ L = infinity A ∨ ∃ l : A.lines, ext A l = L) ∧
      (∀ (l : A.lines) (p : P), (Sum.inl p : Pt A) ∈ ext A l ↔ p ∈ l.1) ∧
      (∀ l m : A.lines, (Sum.inr (Quotient.mk _ m) : Pt A) ∈ ext A l ↔ Par m.1 l.1) ∧
      (∀ p : P, (Sum.inl p : Pt A) ∉ infinity A) ∧
      ∀ c : Cls A, (Sum.inr c : Pt A) ∈ infinity A) ∧
    -- any two different lines of the new plane have exactly one common point
    ∀ L ∈ newLines A, ∀ M ∈ newLines A, L ≠ M → ∃! x, x ∈ L ∧ x ∈ M := by
  refine ⟨fun l hl m hm n hn => AffinePlane.par_trans hl hm hn,
    ⟨Par.refl, fun _ _ => Par.symm⟩, same_class,
    ⟨fun _ => Iff.rfl, fun _ _ => inl_ext, fun l m => inr_ext.trans (same_class m l),
      fun _ => inl_inf, fun _ => inr_inf⟩, ?_⟩
  rintro _ (rfl | ⟨l, rfl⟩) _ (rfl | ⟨m, rfl⟩) n
  · exact (n rfl).elim
  · exact ⟨_, ((old_new m _).2 rfl).symm, fun x h => (old_new m x).1 h.symm⟩
  · exact ⟨_, (old_new l _).2 rfl, fun x h => (old_new l x).1 h⟩
  · exact old_old fun e => n (e ▸ rfl)

end Arche.Developments.TwoRails.Claim7
