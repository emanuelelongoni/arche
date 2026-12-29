import Mathlib

/-!
Two-colour walks and three exchanges. We express reachability by preservation
of all predicates invariant under the indicated steps. Intersecting all
invariant subsets containing the starting flag gives exactly its orbit.
-/
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
noncomputable section
open Set Function

structure Flip (S : Type*) where
  act : S → S
  twice : Involutive act
  move : ∀ x, act x ≠ x

instance {S : Type*} : CoeFun (Flip S) (fun _ => S → S) := ⟨Flip.act⟩

variable {S T U : Type*}

def Holds (a : Flip S) (p : S → Prop) : Prop := ∀ x, p (a x) ↔ p x

theorem holds {a : Flip S} {p : S → Prop} (h : ∀ x, p x → p (a x)) : Holds a p :=
  fun x => ⟨fun hx => (a.twice x) ▸ h (a x) hx, h x⟩

def walks (a b : Flip S) : Setoid S where
  r x y := ∀ p : S → Prop, Holds a p → Holds b p → (p x ↔ p y)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h p i j => (h p i j).symm,
    fun h k p i j => (h p i j).trans (k p i j)⟩

abbrev Block (a b : Flip S) := Quotient (walks a b)

def key (a b : Flip S) : S → Block a b := Quotient.mk _

theorem key_onto (a b : Flip S) : Surjective (key a b) := Quotient.mk_surjective

theorem same {a b : Flip S} {x y : S} :
    key a b x = key a b y ↔
      ∀ p : S → Prop, Holds a p → Holds b p → (p x ↔ p y) :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := walks a b) h⟩

theorem first (a b : Flip S) (x : S) : key a b (a x) = key a b x :=
  same.mpr fun _ h _ => h x

theorem second (a b : Flip S) (x : S) : key a b (b x) = key a b x :=
  same.mpr fun _ _ h => h x

theorem along {a b : Flip S} {f : S → T} (h : ∀ x, f (a x) = f x)
    (k : ∀ x, f (b x) = f x) {x y : S} (e : key a b x = key a b y) :
    f x = f y :=
  (same.mp e (fun z => f x = f z) (fun z => by simp only [h]) (fun z => by simp only [k])).mp rfl

theorem carry {a b : Flip S} {c d : Flip T} {f : S → T}
    (h : Semiconj f a.act c.act) (k : Semiconj f b.act d.act)
    {x y : S} (e : key a b x = key a b y) : key c d (f x) = key c d (f y) :=
  along (f := key c d ∘ f)
    (fun z => by simp only [comp_apply, h z, first])
    (fun z => by simp only [comp_apply, k z, second]) e

/-- The labels are precisely the classes for the two exchanges. -/
structure Labels (a b : Flip S) (v : S → T) : Prop where
  onto : Surjective v
  labels : ∀ x y, v x = v y ↔ key a b x = key a b y

/-- The connected system of flags. -/
structure Sheet (S : Type*) where
  a : Flip S
  b : Flip S
  c : Flip S
  commute : ∀ x, a (c x) = c (a x)
  connected : ∀ p : S → Prop, Holds a p → Holds b p → Holds c p → ∀ x y, p x ↔ p y

abbrev fibre (f : S → T) (x : S) := {y : S // f y = f x}

theorem count_fibres [Finite S] [Finite T] {f : S → T} (onto : Surjective f)
    {k : ℕ} (size : ∀ x, Nat.card (fibre f x) = k) :
    Nat.card S = Nat.card T * k := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  have card (y : T) : Fintype.card {x // f x = y} = k := by
    obtain ⟨x, rfl⟩ := onto y
    simpa only [fibre, Nat.card_eq_fintype_card] using size x
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_eq_fintype_card,
    Fintype.card_sigma, Nat.card_eq_fintype_card]
  simp [card]

theorem descend {v : S → T} {w : S → U} (hv : Surjective v) (hw : Surjective w)
    (e : ∀ x y, v x = v y ↔ w x = w y) :
    ∃ g : T ≃ U, ∀ x, g (v x) = w x := by
  choose i hi using hv
  have he (x : S) : w (i (v x)) = w x := (e _ _).mp (hi _)
  have inj : Injective (w ∘ i) := by
    intro x y h
    exact (hi x).symm.trans (((e _ _).mpr h).trans (hi y))
  have onto : Surjective (w ∘ i) := by
    intro z
    obtain ⟨x, rfl⟩ := hw z
    exact ⟨v x, he x⟩
  exact ⟨Equiv.ofBijective _ ⟨inj, onto⟩, he⟩

theorem Labels.card {a b : Flip S} {v : S → T} (h : Labels a b v) :
    Nat.card (Block a b) = Nat.card T := by
  obtain ⟨g, -⟩ := descend h.onto (key_onto a b) h.labels
  exact Nat.card_congr g.symm

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
