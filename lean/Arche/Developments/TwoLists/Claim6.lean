import Arche.Lessons.First.W2Laws.Preserved
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.TwoLists.Claim6
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Laws.Preserved (holds_image)

/-!
Certificate for the claim `m6` of `dev.alg.closure.models-laws.two-lists`, the problem "Six permutations".

`S` is the group of the permutations of three things. `ℤ/n` is written with multiplication as Mathlib's
`Multiplicative (ZMod n)`, where `x ^ 6` is `6x`. The symmetry group of the square is `DihedralGroup 4`, and `r 1`
is the rotation by `90°`. The groups are taken as algebras with the product, the inverse and `e`.
-/

universe u v x

/-- The group of the permutations of three things. -/
abbrev S : Type := Equiv.Perm (Fin 3)

/-! ### Laws pass to parts and squares -/

/-- A homomorphism respects the values of terms. -/
def homOf {G : Type u} {H : Type v} [Group G] [Group H] (f : G →* H) : Hom (groupAlg G) (groupAlg H) where
  toFun := f
  map_op
    | .mul, _ => map_mul f _ _
    | .inv, _ => map_inv f _
    | .one, _ => map_one f

/-- If there is an injective homomorphism from `H` to `G × G`, all laws of `G` hold in `H`. -/
theorem laws_of_square {G : Type u} {H : Type v} [Group G] [Group H] (f : H →* G × G)
    (hf : Function.Injective f) {X : Type x} {t t' : Term groupSig X} (h : Holds (groupAlg G) t t') :
    Holds (groupAlg H) t t' := by
  intro a
  have c (p : G × G →* G) : p (f (value a t)) = p (f (value a t')) :=
    ((homOf (p.comp f)).map_value a t).trans ((h _).trans ((homOf (p.comp f)).map_value a t').symm)
  exact hf (Prod.ext (c (MonoidHom.fst G G)) (c (MonoidHom.snd G G)))

/-- A subgroup of `G` is isomorphic to one of `G × G`. -/
theorem diagonal {G : Type u} {H : Type v} [Group G] [Group H] (f : H →* G) (hf : Function.Injective f) :
    Function.Injective (f.prod (1 : H →* G)) := fun _ _ e => hf (congrArg Prod.fst e)

/-! ### The parts of `S` and `S × S` -/

/-- Send `1` in `ℤ/n` to an element `g` with `gⁿ = e`. -/
def powers {G : Type u} [Group G] (n : ℕ) [NeZero n] (g : G) (h : g ^ n = 1) : Multiplicative (ZMod n) →* G where
  toFun x := g ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
    rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h]

/-- The permutation that exchanges the first two things. -/
def flip : S := Equiv.swap 0 1
/-- The permutation that moves all three things round. -/
def turn : S := finRotate 3

def two : Multiplicative (ZMod 2) →* S := powers 2 flip (by decide)
def three : Multiplicative (ZMod 3) →* S := powers 3 turn (by decide)
/-- `ℤ/6` in `S × S`. -/
def six : Multiplicative (ZMod 6) →* S × S := powers 6 (flip, turn) (by decide)
/-- `ℤ/2 × ℤ/2` in `S × S`. -/
def klein : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* S × S := two.prodMap two

theorem two_injective : Function.Injective two := by decide
theorem three_injective : Function.Injective three := by decide
theorem six_injective : Function.Injective six := by decide
theorem klein_injective : Function.Injective klein := two_injective.prodMap two_injective

/-! ### The groups with at most five elements -/

/-- A group with one, two or three elements is isomorphic to a subgroup of `S`. -/
theorem small_embeds (G : Type u) [Group G] (h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) :
    ∃ f : G →* S, Function.Injective f := by
  have cyc (p : ℕ) [Fact p.Prime] (hp : Nat.card G = p) : Nonempty (G ≃* Multiplicative (ZMod p)) := by
    have := isCyclic_of_prime_card hp
    exact ⟨(zmodCyclicMulEquiv this).symm.trans (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hp).toAddEquiv)⟩
  rcases h with h | h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    exact ⟨1, Function.injective_of_subsingleton _⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨e⟩ := cyc 2 h
    exact ⟨two.comp e.toMonoidHom, two_injective.comp e.injective⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨e⟩ := cyc 3 h
    exact ⟨three.comp e.toMonoidHom, three_injective.comp e.injective⟩

/-- A group with four elements in which `x⁶ = e` is isomorphic to `ℤ/2 × ℤ/2`. -/
theorem klein_of_four (G : Type u) [Group G] (h : Nat.card G = 4) (e : ∀ x : G, x ^ 6 = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have sq (x : G) : x ^ 2 = 1 := by
    have h4 : x ^ 4 = 1 := h ▸ pow_card_eq_one'
    have h6 := e x
    rwa [show 6 = 4 + 2 from rfl, pow_add, h4, one_mul] at h6
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsKleinFour G := ⟨h, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
    orderOf_eq_prime (sq g) hg⟩
  have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ⟨by simp, (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg =>
      orderOf_eq_prime (by revert g; decide) hg⟩
  exact IsKleinFour.nonempty_mulEquiv

/-- Which groups with at most five elements satisfy `x⁶ = e`. -/
theorem small_iff (G : Type u) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    (∀ x : G, x ^ 6 = 1) ↔ (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) ∨
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  constructor
  · intro e
    have pos : 0 < Nat.card G := Nat.card_pos
    by_cases h4 : Nat.card G = 4
    · exact .inr (klein_of_four G h4 e)
    by_cases h5 : Nat.card G = 5
    · have : Subsingleton G := by
        refine subsingleton_of_forall_eq 1 fun x => ?_
        have h5' : x ^ 5 = 1 := h5 ▸ pow_card_eq_one'
        have h6 := e x
        rwa [show 6 = 5 + 1 from rfl, pow_add, h5', one_mul, pow_one] at h6
      have := Nat.card_of_subsingleton (1 : G)
      omega
    · exact .inl (by omega)
  · have six : ∀ x : S, x ^ 6 = 1 := by decide
    rintro (h | ⟨⟨f⟩⟩) x
    · obtain ⟨f, hf⟩ := small_embeds G h
      exact hf (by rw [map_pow, six, map_one])
    · refine f.injective ?_
      rw [map_pow, map_one]
      generalize f x = y
      revert y
      decide

/-- The claim `m6`. -/
theorem certificate :
    -- in `S` the laws `x² y² = y² x²` and `x⁶ = e` hold; the squares are `e` and the two permutations that move
    -- all three things round
    ((∀ x y : S, x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2) ∧ (∀ x : S, x ^ 6 = 1) ∧
      ∀ g : S, (∃ x : S, x ^ 2 = g) ↔ g = 1 ∨ ∀ i, g i ≠ i) ∧
    -- `ℤ/6` is isomorphic to a subgroup of `S × S`, and so all laws of `S` hold in it
    ((∃ H : Subgroup (S × S), Nonempty (Multiplicative (ZMod 6) ≃* H)) ∧
      ∀ (X : Type x) (t t' : Term groupSig X), Holds (groupAlg S) t t' →
        Holds (groupAlg (Multiplicative (ZMod 6))) t t') ∧
    -- in `ℤ/4` the law `6x = 0` fails, for `6 · 1 = 2 ≠ 0`
    ((¬ ∀ x : ZMod 4, 6 • x = 0) ∧ 6 • (1 : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0) ∧
    -- in the symmetry group of the square `x² y² = y² x²` holds and `x⁶ = e` fails, for a rotation by `90°`
    ((∀ x y : DihedralGroup 4, x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2) ∧ (¬ ∀ x : DihedralGroup 4, x ^ 6 = 1) ∧
      (DihedralGroup.r 1 : DihedralGroup 4) ^ 6 = .r 1 ^ 2 ∧
      (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1) ∧
    -- a group with at most five elements satisfies `x⁶ = e` if and only if it has 1, 2 or 3 elements or is
    -- isomorphic to `ℤ/2 × ℤ/2`
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 5 →
      ((∀ x : G, x ^ 6 = 1) ↔ (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))) ∧
    -- the first are isomorphic to subgroups of `S`, the last one to a subgroup of `S × S`
    ((∀ (G : Type u) [Group G], (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) →
        ∃ H : Subgroup S, Nonempty (G ≃* H)) ∧
      ∃ H : Subgroup (S × S), Nonempty (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ≃* H)) ∧
    -- so these are exactly the groups with at most five elements that satisfy all laws of `S`
    ∀ (G : Type u) [Group G] [Finite G], Nat.card G ≤ 5 →
      ((∀ t t' : Term groupSig ℕ, Holds (groupAlg S) t t' → Holds (groupAlg G) t t') ↔
        (Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  have law6 : ∀ x : S, x ^ 6 = 1 := by decide
  refine ⟨⟨by decide, law6, by decide⟩,
    ⟨⟨_, ⟨MonoidHom.ofInjective six_injective⟩⟩, fun X t t' => laws_of_square six six_injective⟩,
    by decide, by decide, fun G _ _ => small_iff G, ⟨fun G _ h => ?_, _,
      ⟨MonoidHom.ofInjective klein_injective⟩⟩, fun G _ _ h => ⟨fun H => ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := small_embeds G h
    exact ⟨_, ⟨MonoidHom.ofInjective hf⟩⟩
  · refine (small_iff G h).mp fun x => ?_
    -- the term `x⁶`, and the term `e`
    let p (t : Term groupSig ℕ) : Term groupSig ℕ := .app .mul ![t, .var 0]
    let one : Term groupSig ℕ := .app .one Fin.elim0
    have val {K : Type u} [Group K] (a : ℕ → K) :
        value (A := groupAlg K) a (p (p (p (p (p (p one)))))) = a 0 ^ 6 := by
      change 1 * a 0 * a 0 * a 0 * a 0 * a 0 * a 0 = a 0 ^ 6
      simp only [pow_succ, pow_zero]
    have valS (a : ℕ → S) :
        value (A := groupAlg S) a (p (p (p (p (p (p one)))))) = a 0 ^ 6 := by
      change 1 * a 0 * a 0 * a 0 * a 0 * a 0 * a 0 = a 0 ^ 6
      simp only [pow_succ, pow_zero]
    exact (val fun _ => x).symm.trans (H _ one (fun a => (valS a).trans (law6 _)) fun _ => x)
  · rintro (h | ⟨⟨f⟩⟩) t t' H
    · obtain ⟨f, hf⟩ := small_embeds G h
      exact laws_of_square _ (diagonal f hf) H
    · exact laws_of_square (klein.comp f.toMonoidHom) (klein_injective.comp f.injective) H

end Arche.Developments.TwoLists.Claim6
