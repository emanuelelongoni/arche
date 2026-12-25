import Arche.Developments.ThreeCorners.Claim6
import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.ThreeCorners.Claim7
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Products
open Arche.Lessons.First.W2Structures.OneClass (GroupOps)
open Arche.Lessons.First.W2Structures.IrreducibleGroups (abAlg)
open Arche.Lessons.First.W2Structures.Clock (rem)
open Arche.Lessons.First.W2Structures.Signatures (groupAlg)
universe s u

/-!
Certificate for the claim `m7` of `dev.alg.structures.two-factors.three-corners`, the blocks of the
table in the section "Is it enough that one can get everywhere?". `GroupOps A` says that `A` is a
group whose product, inverse and neutral element are among the keys of `A`. `abAlg (ZMod 12)` is the
group of the hours with the keys `0`, change of sign and `+`, and `a.val` is the hour `a` as one of
the numbers `0, ..., 11`.
-/

/-- What the claim says of two congruences: `α ∘ β` is a congruence `γ`, and it tells which places
are taken. -/
def Blocks {σ : Signature.{s}} {A : Alg.{s,u} σ} (α β γ : Cong A) : Prop :=
  -- `γ` is `α ∘ β`
  (∀ a c, γ.rel a c ↔ ∃ b, α.rel a b ∧ β.rel b c) ∧
  -- if `a` and `c` are related by `γ`, the place (row of `a`, column of `c`) is taken
  (∀ a c, γ.rel a c → ∃ b, (α.proj b, β.proj b) = (α.proj a, β.proj c)) ∧
  -- if not, it is empty
  (∀ a c, ¬ γ.rel a c → ¬ ∃ b, (α.proj b, β.proj b) = (α.proj a, β.proj c)) ∧
  -- a whole row and a whole column lie in one class of `γ`
  (∀ a b, α.rel a b → γ.rel a b) ∧ ∀ a b, β.rel a b → γ.rel a b

theorem blocks_of {σ : Signature.{s}} {A : Alg.{s,u} σ} {α β γ : Cong A}
    (h : ∀ a c, γ.rel a c ↔ ∃ b, α.rel a b ∧ β.rel b c) : Blocks α β γ :=
  ⟨h, fun a c k => ((h a c).1 k).imp fun b => (classes_hits α β a b c).2,
    fun a c k ⟨b, hb⟩ => k ((h a c).2 ⟨b, (classes_hits α β a b c).1 hb⟩),
    fun a b k => (h a b).2 ⟨b, k, β.equiv.refl b⟩, fun a b k => (h a b).2 ⟨a, α.equiv.refl a, k⟩⟩

/-- The claim `m7`. -/
theorem certificate :
    -- for congruences on a group, or on an algebra with a group among its operations, `α ∘ β` is a
    -- congruence, and it tells which places are taken
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A], GroupOps A → ∀ α β : Cong A,
      ∃ γ : Cong A, Blocks α β γ) ∧
    (∀ (G : Type u) [Group G] (α β : Cong (groupAlg G)), ∃ γ : Cong (groupAlg G), Blocks α β γ) ∧
    -- the hours with "same remainder modulo 6" and "same remainder modulo 2"
    ∃ α β γ : Cong (abAlg (ZMod 12)),
      (∀ a b : ZMod 12, α.rel a b ↔ a.val % 6 = b.val % 6) ∧
      (∀ a b : ZMod 12, β.rel a b ↔ a.val % 2 = b.val % 2) ∧ Blocks α β γ ∧
      -- there are two classes, the even and the odd hours
      ∀ S : Set (ZMod 12), (∃ a : ZMod 12, S = {b : ZMod 12 | γ.rel a b}) ↔
        S = {0, 2, 4, 6, 8, 10} ∨ S = {1, 3, 5, 7, 9, 11} := by
  have general (σ : Signature.{s}) (A : Alg.{s,u} σ) [Group A] (hA : GroupOps A) (α β : Cong A) :
      ∃ γ : Cong A, Blocks α β γ :=
    (permuting α β (Claim6.permute hA α β)).imp fun _ h => blocks_of h.1
  have h6 : ∀ a b : ZMod 12, (ker (rem (show 6 ∣ 12 by decide))).rel a b ↔
      a.val % 6 = b.val % 6 := by
    change ∀ a b : ZMod 12, ZMod.castHom (show 6 ∣ 12 by decide) (ZMod 6) a =
      ZMod.castHom (show 6 ∣ 12 by decide) (ZMod 6) b ↔ _
    decide
  have h2 : ∀ a b : ZMod 12, (ker (rem (show 2 ∣ 12 by decide))).rel a b ↔
      a.val % 2 = b.val % 2 := by
    change ∀ a b : ZMod 12, ZMod.castHom (show 2 ∣ 12 by decide) (ZMod 2) a =
      ZMod.castHom (show 2 ∣ 12 by decide) (ZMod 2) b ↔ _
    decide
  refine ⟨general, fun G _ => ?_, ker (rem (show 6 ∣ 12 by decide)),
    ker (rem (show 2 ∣ 12 by decide)), ker (rem (show 2 ∣ 12 by decide)), h6, h2,
    blocks_of fun (a : ZMod 12) (c : ZMod 12) => ?_, fun S => ?_⟩
  · exact fun α β => (permuting α β (Claim6.permute (Claim6.group_ops G) α β)).imp
      fun _ h => blocks_of h.1
  · -- hours with the same remainder modulo 6 are both even or both odd
    refine (h2 a c).trans ⟨fun h => ⟨a, (h6 a a).2 rfl, (h2 a c).2 h⟩, ?_⟩
    rintro ⟨b, hb, hb'⟩
    have := (h6 a b).1 hb
    have := (h2 b c).1 hb'
    omega
  · simp only [h2]
    have even : ∀ a : ZMod 12, a.val % 2 = 0 → ∀ b, a.val % 2 = b.val % 2 ↔
        b ∈ ({0, 2, 4, 6, 8, 10} : Finset (ZMod 12)) := by decide
    have odd : ∀ a : ZMod 12, a.val % 2 = 1 → ∀ b, a.val % 2 = b.val % 2 ↔
        b ∈ ({1, 3, 5, 7, 9, 11} : Finset (ZMod 12)) := by decide
    have even' (a : ZMod 12) (h : a.val % 2 = 0) :
        {b : ZMod 12 | a.val % 2 = b.val % 2} = {0, 2, 4, 6, 8, 10} :=
      Set.ext fun b => by simpa using even a h b
    have odd' (a : ZMod 12) (h : a.val % 2 = 1) :
        {b : ZMod 12 | a.val % 2 = b.val % 2} = {1, 3, 5, 7, 9, 11} :=
      Set.ext fun b => by simpa using odd a h b
    constructor
    · rintro ⟨a, rfl⟩
      exact (Nat.mod_two_eq_zero_or_one a.val).imp (even' a) (odd' a)
    · rintro (rfl | rfl)
      · exact ⟨0, (even' 0 (by decide)).symm⟩
      · exact ⟨1, (odd' 1 (by decide)).symm⟩

end Arche.Developments.ThreeCorners.Claim7
