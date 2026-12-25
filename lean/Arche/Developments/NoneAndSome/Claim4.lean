import Arche.Lessons.First.W2Laws.Preserved

set_option autoImplicit false

namespace Arche.Developments.NoneAndSome.Claim4
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Signatures
open Arche.Lessons.First.W2Laws.Preserved

/-!
Certificate for the claim `m4` of `dev.alg.laws.preserved.none-and-some`, on cancelling in groups.
-/

universe u v

/-- The five identities that the page lists for groups:
`(xy)z ≈ x(yz)`, `ex ≈ x`, `xe ≈ x`, `x⁻¹x ≈ e`, `xx⁻¹ ≈ e`. -/
def GroupLaws (A : Alg.{0, u} groupSig) : Prop :=
  Holds A (mulT (mulT (.var (0 : Fin 3)) (.var 1)) (.var 2))
    (mulT (.var 0) (mulT (.var 1) (.var 2))) ∧
  Holds A (mulT oneT (.var (0 : Fin 3))) (.var 0) ∧
  Holds A (mulT (.var (0 : Fin 3)) oneT) (.var 0) ∧
  Holds A (mulT (invT (.var (0 : Fin 3))) (.var 0)) oneT ∧
  Holds A (mulT (.var (0 : Fin 3)) (invT (.var 0))) oneT

/-- They hold in every group. -/
theorem groupLaws_group (G : Type u) [Group G] : GroupLaws (groupAlg G) :=
  ⟨fun a => mul_assoc (G := G) (a 0) (a 1) (a 2), fun a => one_mul (M := G) (a 0),
    fun a => mul_one (M := G) (a 0), fun a => inv_mul_cancel (G := G) (a 0),
    fun a => mul_inv_cancel (G := G) (a 0)⟩

/-- They pass to images, as all identities do. -/
theorem groupLaws_image {A : Alg.{0, u} groupSig} {B : Alg.{0, v} groupSig} (h : GroupLaws A)
    (f : Hom A B) (hf : Function.Surjective f) : GroupLaws B :=
  ⟨holds_image h.1 f hf, holds_image h.2.1 f hf, holds_image h.2.2.1 f hf,
    holds_image h.2.2.2.1 f hf, holds_image h.2.2.2.2 f hf⟩

/-- If `xz = yz`, then `x = y`: multiply by the inverse of `z` and use the identities. -/
theorem cancel {A : Alg.{0, u} groupSig} (h : GroupLaws A) (x y z : A)
    (e : A.op .mul ![x, z] = A.op .mul ![y, z]) : x = y := by
  have key := cancels_of_identities ⟨h.1, h.2.2.1, h.2.2.2.2⟩ ![x, y, z]
  have v (i j : Fin 3) : value ![x, y, z] (mulT (.var i) (.var j)) =
      A.op .mul ![![x, y, z] i, ![x, y, z] j] :=
    congrArg (A.op .mul) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  exact key ((v 0 2).trans (e.trans (v 1 2).symm))

/-- The claim `m4`. -/
theorem certificate :
    -- in every algebra with the keys of a group in which the identities of a group hold, `xz = yz` gives
    -- `x = y`
    (∀ A : Alg.{0, u} groupSig, GroupLaws A →
      ∀ x y z : A, A.op .mul ![x, z] = A.op .mul ![y, z] → x = y) ∧
    -- the identities hold in every group and in every homomorphic image of a group
    (∀ (G : Type u) [Group G], GroupLaws (groupAlg G) ∧
      ∀ (B : Alg.{0, v} groupSig) (f : Hom (groupAlg G) B), Function.Surjective f → GroupLaws B) ∧
    -- so one may cancel in every homomorphic image of a group
    (∀ (G : Type u) [Group G] (B : Alg.{0, v} groupSig) (f : Hom (groupAlg G) B),
      Function.Surjective f → ∀ x y z : B, B.op .mul ![x, z] = B.op .mul ![y, z] → x = y) ∧
    -- `0, 1, 2, …` is closed under `+` and `0` in the integers
    (IsSub intMonoid (Set.range ((↑) : ℕ → ℤ)) ∧
      -- and not under the change of sign
      ¬ IsSub intGroup (Set.range ((↑) : ℕ → ℤ)) ∧
      (1 : ℤ) ∈ Set.range ((↑) : ℕ → ℤ) ∧ (-1 : ℤ) ∉ Set.range ((↑) : ℕ → ℤ)) ∧
    -- with the change of sign as a key the partner is described by the law `x + (-x) ≈ 0`
    Holds intGroup (mulT (.var ()) (invT (.var ()))) oneT := by
  have neg : (-1 : ℤ) ∉ Set.range ((↑) : ℕ → ℤ) := by
    rintro ⟨n, hn⟩
    omega
  refine ⟨fun A h => cancel h, fun G _ => ⟨groupLaws_group G, fun B f hf =>
    groupLaws_image (groupLaws_group G) f hf⟩, fun G _ B f hf =>
    cancel (groupLaws_image (groupLaws_group G) f hf), ⟨⟨⟨_, ?_⟩, rfl⟩, ?_, ⟨1, rfl⟩, neg⟩,
    fun a => Int.add_right_neg (a ())⟩
  · rintro (_ | _) a h
    · obtain ⟨m, hm⟩ := h (0 : Fin 2)
      obtain ⟨n, hn⟩ := h (1 : Fin 2)
      exact ⟨m + n, (Int.natCast_add m n).trans (congrArg₂ (fun x y : ℤ => x + y) hm hn)⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨U, hU⟩
    refine neg (hU ▸ U.closed .inv (fun _ => (1 : ℤ)) fun _ => ?_)
    rw [hU]
    exact ⟨1, rfl⟩

end Arche.Developments.NoneAndSome.Claim4
