import Arche.Lessons.Category.TerminalObjects
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
"Every good thing is an end". Rings have a 1 and need not be commutative; homomorphisms send 1 to 1. In
Lean, `f ≫ g` is first `f`, then `g`.
-/

open CategoryTheory Polynomial
open Arche.Lessons.Category.Universal (Initial Terminal)

universe u v w

/-! ### Rings with a marked element -/

/-- A ring with a marked element. -/
structure Marked : Type (u + 1) where
  R : Type u
  [ring : Ring R]
  mark : R

attribute [instance] Marked.ring

/-- The arrows are the homomorphisms that send the mark to the mark. -/
instance : Category.{u} Marked.{u} where
  Hom A B := {f : A.R →+* B.R // f A.mark = B.mark}
  id A := ⟨RingHom.id A.R, rfl⟩
  comp f g := ⟨g.1.comp f.1, (congrArg g.1 f.2).trans g.2⟩

/-- To every ring with a marked element `r`, commutative or not and in any universe, there is exactly one
homomorphism from `ℤ[x]` that sends `x` to `r`. It puts `r` for `x`. -/
theorem evaluation (R : Type u) [Ring R] (r : R) :
    ∃ f : ℤ[X] →+* R, f X = r ∧ (∀ p, f p = p.sum fun n a => a • r ^ n) ∧
      ∀ g : ℤ[X] →+* R, g X = r → g = f := by
  let f : ℤ[X] →+* R := eval₂RingHom' (Int.castRingHom R) r fun a => Int.cast_commute a r
  have hf : f X = r := eval₂_X _ _
  refine ⟨f, hf, fun p => ?_, fun g hg => ?_⟩
  · change eval₂ _ _ p = _
    rw [eval₂_eq_sum]
    simp [zsmul_eq_mul]
  · exact Polynomial.ringHom_ext (fun a => by rw [eq_intCast C a, map_intCast, map_intCast])
      (hg.trans hf.symm)

/-! ### Two sets -/

/-- A set `S` with a map to `X` and a map to `Y`. -/
structure Over₂ (X Y : Type u) : Type (u + 1) where
  S : Type u
  fst : S → X
  snd : S → Y

/-- The arrows are the maps that respect the maps to `X` and to `Y`. -/
instance (X Y : Type u) : Category.{u} (Over₂ X Y) where
  Hom A B := {f : A.S → B.S // (∀ s, B.fst (f s) = A.fst s) ∧ ∀ s, B.snd (f s) = A.snd s}
  id A := ⟨fun s => s, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨fun s => g.1 (f.1 s), fun s => (g.2.1 _).trans (f.2.1 s),
    fun s => (g.2.2 _).trans (f.2.2 s)⟩

/-! ### Remainders -/

/-- There is a homomorphism from `ℤ/n` to a ring exactly if `n` ones have the sum `0`. -/
theorem from_remainders (n : ℕ) (R : Type u) [Ring R] :
    Nonempty (ZMod n →+* R) ↔ n • (1 : R) = 0 := by
  constructor
  · rintro ⟨f⟩
    rw [← map_one f, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
  · intro h
    obtain ⟨d, _⟩ := CharP.exists R
    rw [nsmul_one, CharP.cast_eq_zero_iff R d] at h
    exact ⟨ZMod.castHom h R⟩

/-- The rings in which `n · 1 = 0`. -/
def Killed (n : ℕ) : ObjectProperty RingCat.{0} := fun R => n • (1 : R) = 0

theorem killed_self (n : ℕ) : Killed n (RingCat.of (ZMod n)) := by
  change n • (1 : ZMod n) = 0
  rw [nsmul_one, ZMod.natCast_self]

/-- `ℤ/n` is initial among some rings to which it belongs, with all homomorphisms, exactly if `n · 1 = 0`
in each of them. -/
theorem remainders_initial {n : ℕ} {P : ObjectProperty RingCat.{0}} (h : P (RingCat.of (ZMod n))) :
    Initial (⟨RingCat.of (ZMod n), h⟩ : P.FullSubcategory) ↔ ∀ R : RingCat.{0}, P R → Killed n R := by
  constructor
  · intro i R hR
    obtain ⟨f, _⟩ := i ⟨R, hR⟩
    exact (from_remainders n R).mp ⟨f.hom.hom⟩
  · intro all R
    obtain ⟨f⟩ := (from_remainders n R.obj).mpr (all _ R.property)
    exact ⟨ObjectProperty.homMk (RingCat.ofHom f), fun g => P.ι.map_injective
      (RingCat.hom_ext (Subsingleton.elim (α := ZMod n →+* R.obj) _ _))⟩

/-- Claim `m4`. First `ℤ[x]` with the mark `x`: it is initial in the category of marked rings, and also
for rings of any universe there is exactly one arrow, the evaluation. Then the set of pairs with its two
projections: it is terminal, and the only arrow from `S` sends `s` to the pair of its two images; `S` may
again lie in any universe. Last `ℤ/n` for `n ≥ 1`: it belongs to the rings in which `n · 1 = 0`, is initial
among them, and has exactly one homomorphism to each such ring of any universe. Moreover `n · 1 = 0` in
`ℤ/n` itself, and `n · 1 = 0` in every ring, of any universe, to which there is a homomorphism from `ℤ/n`:
no weaker condition will do. -/
theorem certificate :
    (Initial (⟨ℤ[X], X⟩ : Marked.{0}) ∧
      ∀ (R : Type u) [Ring R] (r : R), ∃ f : ℤ[X] →+* R, f X = r ∧
        (∀ p, f p = p.sum fun n a => a • r ^ n) ∧ ∀ g : ℤ[X] →+* R, g X = r → g = f) ∧
    (∀ X Y : Type u, Terminal (⟨X × Y, Prod.fst, Prod.snd⟩ : Over₂ X Y) ∧
      ∀ (S : Type v) (a : S → X) (b : S → Y) (f : S → X × Y),
        ((∀ s, (f s).1 = a s) ∧ ∀ s, (f s).2 = b s) ↔ f = fun s => (a s, b s)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (∃ h : Killed n (RingCat.of (ZMod n)),
        Initial (⟨RingCat.of (ZMod n), h⟩ : (Killed n).FullSubcategory)) ∧
      (∀ (R : Type w) [Ring R], n • (1 : R) = 0 → ∃ f : ZMod n →+* R, ∀ g : ZMod n →+* R, g = f) ∧
      n • (1 : ZMod n) = 0 ∧
      ∀ (R : Type w) [Ring R], Nonempty (ZMod n →+* R) → n • (1 : R) = 0 := by
  have pairs {X Y : Type u} {S : Type v} (a : S → X) (b : S → Y) (f : S → X × Y) :
      ((∀ s, (f s).1 = a s) ∧ ∀ s, (f s).2 = b s) ↔ f = fun s => (a s, b s) :=
    ⟨fun h => funext fun s => Prod.ext (h.1 s) (h.2 s), fun h => by subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩⟩
  refine ⟨⟨fun A => ?_, evaluation⟩, fun X Y => ⟨fun A => ?_, fun S => pairs⟩, fun n _ =>
    ⟨⟨killed_self n, (remainders_initial _).mpr fun _ h => h⟩, fun R _ h => ?_,
      killed_self n, fun R _ => (from_remainders n R).mp⟩⟩
  · obtain ⟨f, hf, _, only⟩ := evaluation A.R A.mark
    exact ⟨⟨f, hf⟩, fun g => Subtype.ext (only g.1 g.2)⟩
  · exact ⟨⟨fun s => (A.fst s, A.snd s), fun _ => rfl, fun _ => rfl⟩, fun g => Subtype.ext
      (funext fun s => Prod.ext (g.2.1 s) (g.2.2 s))⟩
  · obtain ⟨f⟩ := (from_remainders n R).mpr h
    exact ⟨f, fun g => Subsingleton.elim _ _⟩

end Arche.Developments.CountingThrough.Claim4
