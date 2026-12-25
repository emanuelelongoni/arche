import Arche.Developments.EightCases.Claim7
import Arche.Lessons.First.W2Structures.Distributive

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim1
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.OneClass
open Arche.Developments.EightCases.Claim7
universe u

/-!
Certificate for the claim `m1` of `dev.alg.structures.distributive.eight-cases`, stated in the opening
and in the section "Back to the eight cases".

`⊓` is "the smaller" and `⊔` is "the larger" on `{0, 1} = Fin 2`; in a lattice they are the two
operations. The proof goes the way of the page: eight cases, and then the theorem that an equation
between terms that holds in `{0, 1}` holds in every distributive lattice.
-/

/-- The left side `(x ∧ y) ∨ (y ∧ z) ∨ (z ∧ x)` of the equation. -/
def left {L : Type u} [Lattice L] (x y z : L) : L := x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x

/-- The right side `(x ∨ y) ∧ (y ∨ z) ∧ (z ∨ x)` of the equation. -/
def right {L : Type u} [Lattice L] (x y z : L) : L := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)

/-- How many of `x, y, z` are `1`. -/
def ones (x y z : Fin 2) : ℕ := (Finset.univ.filter fun i : Fin 3 => ![x, y, z] i = 1).card

/-- The eight cases. -/
lemma eight : ∀ x y z : Fin 2,
    (left x y z = 1 ↔ 2 ≤ ones x y z) ∧ (right x y z = 1 ↔ 2 ≤ ones x y z) := by
  unfold left right ones
  decide

/-- The meet of two terms. -/
def tmeet (s t : Term latSig (Fin 3)) : Term latSig (Fin 3) := .app LatSym.meet ![s, t]

/-- The join of two terms. -/
def tjoin (s t : Term latSig (Fin 3)) : Term latSig (Fin 3) := .app LatSym.join ![s, t]

/-- The left side as a term in the variables 0, 1, 2. -/
def tleft : Term latSig (Fin 3) :=
  tjoin (tjoin (tmeet (.var 0) (.var 1)) (tmeet (.var 1) (.var 2))) (tmeet (.var 2) (.var 0))

/-- The right side as a term in the variables 0, 1, 2. -/
def tright : Term latSig (Fin 3) :=
  tmeet (tmeet (tjoin (.var 0) (.var 1)) (tjoin (.var 1) (.var 2))) (tjoin (.var 2) (.var 0))

lemma value_left {L : Type u} [Lattice L] (a : Fin 3 → L) :
    value (A := latAlg L) a tleft = left (a 0) (a 1) (a 2) := rfl

lemma value_right {L : Type u} [Lattice L] (a : Fin 3 → L) :
    value (A := latAlg L) a tright = right (a 0) (a 1) (a 2) := rfl

/-- The equation holds in `{0, 1}`: in none of the eight cases do the sides differ. -/
lemma holds_two : Holds (latAlg (Fin 2)) tleft tright := by
  intro (a : Fin 3 → Fin 2)
  rw [value_left, value_right]
  have h := eight (a 0) (a 1) (a 2)
  exact (by decide : ∀ i j : Fin 2, (i = 1 ↔ j = 1) → i = j) _ _ (h.1.trans h.2.symm)

/-- So it holds in every distributive lattice. -/
lemma holds_all {L : Type u} [DistribLattice L] (x y z : L) : left x y z = right x y z := by
  let a : Fin 3 → L := ![x, y, z]
  exact (value_left a).symm.trans
    (((Arche.Lessons.First.W2Structures.Distributive.identities L tleft tright).2 holds_two a).trans
      (value_right a))

/-- The positive integers with the greatest common divisor and the least common multiple form a
distributive lattice: look at the prime powers that divide the two sides. -/
instance : DistribLattice Pos :=
  { (inferInstance : Lattice Pos) with
    le_sup_inf := fun a b c => by
      refine dvd_of_windows fun p k hp _ h => ?_
      change p ^ k ∣ Nat.gcd (Nat.lcm a.1 b.1) (Nat.lcm a.1 c.1) at h
      change p ^ k ∣ Nat.lcm a.1 (b ⊓ c).1
      rw [Nat.dvd_gcd_iff, pow_dvd_lcm hp, pow_dvd_lcm hp] at h
      rw [pow_dvd_lcm hp]
      change _ ∨ p ^ k ∣ Nat.gcd b.1 c.1
      rw [Nat.dvd_gcd_iff]
      tauto }

/-- The claim `m1`. -/
theorem certificate :
    -- the eight cases: both sides say whether at least two of `x, y, z` are `1`
    (∀ x y z : Fin 2,
      (x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = 1 ↔ 2 ≤ (Finset.univ.filter fun i : Fin 3 => ![x, y, z] i = 1).card) ∧
      ((x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x) = 1 ↔
        2 ≤ (Finset.univ.filter fun i : Fin 3 => ![x, y, z] i = 1).card)) ∧
    -- the equation holds in every distributive lattice
    (∀ (L : Type u) [DistribLattice L] (x y z : L),
      x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x = (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)) ∧
    -- in particular for all positive integers
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      Nat.lcm (Nat.lcm (Nat.gcd a b) (Nat.gcd b c)) (Nat.gcd c a) =
        Nat.gcd (Nat.gcd (Nat.lcm a b) (Nat.lcm b c)) (Nat.lcm c a)) ∧
    -- the numbers 12, 18, 40
    (Nat.gcd 12 18 = 6 ∧ Nat.gcd 18 40 = 2 ∧ Nat.gcd 40 12 = 4 ∧
      Nat.lcm 12 18 = 36 ∧ Nat.lcm 18 40 = 360 ∧ Nat.lcm 40 12 = 120 ∧
      Nat.lcm (Nat.lcm 6 2) 4 = 12 ∧ Nat.gcd (Nat.gcd 36 360) 120 = 12) :=
  ⟨eight, fun _ _ => holds_all, fun a b c ha hb hc =>
    congrArg Subtype.val (holds_all (L := Pos) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩), by decide⟩

end Arche.Developments.EightCases.Claim1
