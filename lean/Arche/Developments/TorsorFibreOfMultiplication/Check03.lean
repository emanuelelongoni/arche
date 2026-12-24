import Mathlib

set_option autoImplicit false

namespace Arche.Developments.TorsorFibreOfMultiplication.Check03

/-!
Certificate for the check `dev.grp.actions.torsors.fibre-of-multiplication.check-03`.

For a group `G` acting on `X` on the left:

* `Free`: only the identity fixes a point;
* `Transitive`: `X` is not empty and any point is carried to any other (the library's
  "transitive" includes non-emptiness);
* `Torsor`: free and transitive;
* `Faithful`: only the identity fixes every point.

Claims in `certificate`:

1. The answer: for every group and every `G`-set, `Torsor` iff `X` is non-empty and for all
   `x y` there is exactly one `g` with `g • x = y`.
2. Blank 1, wrong options: `Free` alone, `Transitive` alone, and `Faithful` with `Transitive`
   do not imply `Torsor` (explicit actions: the one-element group on `Bool`, and
   `S₃ = Equiv.Perm (Fin 3)` on `Fin 3`).
3. Blank 2, wrong options: a torsor can be infinite (`Multiplicative ℤ` on itself), and for
   every group the empty set satisfies "exactly one `g` for all `x y`" vacuously, is finite
   and is not a torsor.
4. Blank 3, wrong options: `S₃` on `Fin 3` satisfies "non-empty and at least one", and the
   one-element group on `Bool` satisfies "non-empty and at most one"; neither is a torsor.
-/

section Definitions

variable (G X : Type*) [Group G] [MulAction G X]

/-- Freeness of a left action. -/
def Free : Prop := ∀ (g : G) (x : X), g • x = x → g = 1

/-- Transitivity, including that `X` is not empty. -/
def Transitive : Prop := Nonempty X ∧ ∀ x y : X, ∃ g : G, g • x = y

/-- A torsor: a free and transitive action. -/
def Torsor : Prop := Free G X ∧ Transitive G X

/-- Faithfulness of a left action. -/
def Faithful : Prop := ∀ g : G, (∀ x : X, g • x = x) → g = 1

end Definitions

abbrev S3 := Equiv.Perm (Fin 3)

/-- The trivial action of any group on `Bool`, used for the one-element group. -/
local instance trivialActionBool : MulAction Unit Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The (only possible) action of any group on the empty type. -/
local instance emptyAction (G : Type) [Group G] : MulAction G Empty where
  smul _ e := e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-! ### 1. The answer is right -/

/-- A torsor is exactly a non-empty set on which each pair of points has a unique difference. -/
theorem torsor_iff_exists_unique {G X : Type*} [Group G] [MulAction G X] :
    Torsor G X ↔ (Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y) := by
  constructor
  · rintro ⟨hf, hne, ht⟩
    refine ⟨hne, fun x y => ?_⟩
    obtain ⟨g, hg⟩ := ht x y
    refine ⟨g, hg, fun h hh => ?_⟩
    have he : (g⁻¹ * h) • x = x := by
      rw [mul_smul, hh, ← hg, ← mul_smul, inv_mul_cancel, one_smul]
    have := hf _ _ he
    calc h = g * (g⁻¹ * h) := by simp
      _ = g := by rw [this, mul_one]
  · rintro ⟨hne, hu⟩
    refine ⟨fun g x hg => ?_, hne, fun x y => (hu x y).exists⟩
    exact (hu x x).unique hg (one_smul G x)

/-! ### 2. Blank 1: the wrong options -/

/-- The one-element group acts freely on `Bool`. -/
theorem unit_bool_free : Free Unit Bool := fun _ _ _ => Subsingleton.elim _ _

/-- Not transitive: no element carries `false` to `true`. -/
theorem unit_bool_not_transitive : ¬ Transitive Unit Bool := by
  rintro ⟨_, h⟩
  obtain ⟨_, hg⟩ := h false true
  exact Bool.false_ne_true hg

/-- Hence free but not a torsor: "free" is not enough. -/
theorem unit_bool_not_torsor : ¬ Torsor Unit Bool := fun h => unit_bool_not_transitive h.2

/-- `S₃` acts transitively on `Fin 3`. -/
theorem s3_transitive : Transitive S3 (Fin 3) := by
  refine ⟨⟨0⟩, fun x y => ⟨Equiv.swap x y, ?_⟩⟩
  show Equiv.swap x y x = y
  simp

/-- `S₃` acts faithfully on `Fin 3`. -/
theorem s3_faithful : Faithful S3 (Fin 3) := fun _ h => Equiv.ext h

/-- `S₃` does not act freely on `Fin 3`: `(2 3)` fixes the point `1`. -/
theorem s3_not_free : ¬ Free S3 (Fin 3) := by
  intro h
  have h1 := h (Equiv.swap 1 2) 0 (by decide)
  revert h1
  decide

/-- `S₃` on `Fin 3` is not a torsor. -/
theorem s3_not_torsor : ¬ Torsor S3 (Fin 3) := fun h => s3_not_free h.1

/-! ### 3. Blank 2: the wrong options -/

/-- A group acts on itself by left multiplication as a torsor. -/
theorem self_torsor (G : Type*) [Group G] : Torsor G G := by
  refine ⟨fun g x hg => ?_, ⟨1⟩, fun x y => ⟨y * x⁻¹, ?_⟩⟩
  · have : g * x = x := hg
    simpa using this
  · show y * x⁻¹ * x = y
    simp

/-- `Multiplicative ℤ` is infinite. -/
theorem multiplicative_int_infinite : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective (Multiplicative.ofAdd : ℤ → Multiplicative ℤ)
    Multiplicative.ofAdd.injective

/-- Over the empty set, for every group, "exactly one `g` for all `x y`" holds vacuously. -/
theorem empty_unique (G : Type) [Group G] : ∀ x y : Empty, ∃! g : G, g • x = y :=
  fun x _ => x.elim

/-- The empty set is not a torsor. -/
theorem empty_not_torsor (G : Type) [Group G] : ¬ Torsor G Empty :=
  fun h => h.2.1.elim fun e => e.elim

/-! ### 4. Blank 3: the wrong options -/

/-- At most one `g` in the one-element group, on a two-point type. -/
theorem unit_bool_at_most_one :
    Nonempty Bool ∧ ∀ x y : Bool, ∀ g g' : Unit, g • x = y → g' • x = y → g = g' :=
  ⟨⟨true⟩, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- At least one `g` for `S₃` on `Fin 3`. -/
theorem s3_at_least_one : Nonempty (Fin 3) ∧ ∀ x y : Fin 3, ∃ g : S3, g • x = y :=
  s3_transitive

/-- All parts of the check together. -/
theorem certificate :
    -- 1. the answer
    (∀ (G : Type) (X : Type) [Group G] [MulAction G X],
        Torsor G X ↔ (Nonempty X ∧ ∀ x y : X, ∃! g : G, g • x = y)) ∧
    -- 2. blank 1: "free", "transitive", "faithful and transitive" are not enough
    (Free Unit Bool ∧ ¬ Torsor Unit Bool) ∧
    (Transitive S3 (Fin 3) ∧ ¬ Torsor S3 (Fin 3)) ∧
    (Faithful S3 (Fin 3) ∧ Transitive S3 (Fin 3) ∧ ¬ Torsor S3 (Fin 3)) ∧
    -- 3. blank 2: "finite" is not needed, and not enough; "any set" is wrong
    (Torsor (Multiplicative ℤ) (Multiplicative ℤ) ∧ Infinite (Multiplicative ℤ)) ∧
    (∀ (G : Type) [Group G], Finite Empty ∧ (∀ x y : Empty, ∃! g : G, g • x = y) ∧
        ¬ Torsor G Empty) ∧
    -- 4. blank 3: "at least one" and "at most one" are wrong
    (Nonempty (Fin 3) ∧ (∀ x y : Fin 3, ∃ g : S3, g • x = y) ∧ ¬ Torsor S3 (Fin 3)) ∧
    (Nonempty Bool ∧ (∀ x y : Bool, ∀ g g' : Unit, g • x = y → g' • x = y → g = g') ∧
        ¬ Torsor Unit Bool) :=
  ⟨fun _ _ _ _ => torsor_iff_exists_unique,
   ⟨unit_bool_free, unit_bool_not_torsor⟩,
   ⟨s3_transitive, s3_not_torsor⟩,
   ⟨s3_faithful, s3_transitive, s3_not_torsor⟩,
   ⟨self_torsor _, multiplicative_int_infinite⟩,
   fun G _ => ⟨inferInstance, empty_unique G, empty_not_torsor G⟩,
   ⟨s3_at_least_one.1, s3_at_least_one.2, s3_not_torsor⟩,
   ⟨unit_bool_at_most_one.1, unit_bool_at_most_one.2, unit_bool_not_torsor⟩⟩

end Arche.Developments.TorsorFibreOfMultiplication.Check03
