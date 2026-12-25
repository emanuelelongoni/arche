import Arche.Developments.ThreePoints.Shared
import Arche.Lessons.First.G1Affine.Group
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Perm.Basic

set_option autoImplicit false

namespace Arche.Developments.ThreePoints.Claim9

/-!
Certificate for the claim `m9` of `dev.geo.affine.determined.three-points`, the problem "A plane
with four points". `Aff K X` is the group of the bijective affine maps of `X`, a subgroup of the
group of all permutations of `X`. As in the reading, its elements are counted by counting ordered
triangles.
-/

open PointsWithoutOrigin.Claim4 (OnOneLine)
open Lessons.First.G1Affine.Frames Lessons.First.G1Affine.Group Shared

section
variable {K : Type*} [Field K]

/-- The determinant of `B - A` and `C - A`. -/
def det (A B C : K × K) : K :=
  (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- Three points of `K × K` are on one line if and only if the determinant is 0. -/
theorem onOneLine_iff_det {A B C : K × K} : OnOneLine K A B C ↔ det A B C = 0 := by
  constructor
  · rintro ⟨P, v, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
    simp only [det, vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  · intro h
    by_cases hAB : A = B
    · subst hAB
      exact ⟨A, C - A, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
    rw [onOneLine_iff hAB]
    unfold det at h
    by_cases h1 : B.1 - A.1 = 0
    · have h2 : B.2 - A.2 ≠ 0 := fun h2 =>
        hAB (Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)
      have h3 : C.1 - A.1 = 0 := by
        rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.1 h).resolve_left h2
      refine ⟨(C.2 - A.2) / (B.2 - A.2), Prod.ext ?_ ?_⟩
      · simp [h1, sub_eq_zero.1 h3]
      · simp [div_mul_cancel₀ _ h2]
    · refine ⟨(C.1 - A.1) / (B.1 - A.1), Prod.ext ?_ ?_⟩
      · simp [div_mul_cancel₀ _ h1]
      · simp only [vsub_eq_sub, vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        field_simp
        linear_combination h

/-- The affine group of the plane has one element for each ordered triangle: the one that sends the
triangle `(0,0), (1,0), (0,1)` to it. -/
theorem card_aff : Nat.card (Aff K (K × K)) =
    Nat.card {T : (K × K) × (K × K) × (K × K) // ¬ OnOneLine K T.1 T.2.1 T.2.2} := by
  have h0 : ¬ OnOneLine K ((0, 0) : K × K) (1, 0) (0, 1) := by
    rw [onOneLine_iff_det]
    simp [det]
  have hd : Module.finrank K (K × K) = 2 := by simp
  refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨(f.1 (0, 0), f.1 (1, 0), f.1 (0, 1)),
    (bijective_iff hd hd h0 f.2).1 f.1.bijective⟩) ⟨fun f g h => ?_, ?_⟩)
  · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (DFunLike.coe_injective ((three_images hd h0 _ _ _).unique
      ⟨f.2, h.1, h.2.1, h.2.2⟩ ⟨g.2, rfl, rfl, rfl⟩))
  · rintro ⟨⟨A, B, C⟩, hT⟩
    obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, -⟩ := three_images hd h0 A B C
    exact ⟨⟨Equiv.ofBijective f ((bijective_iff hd hd h0 hf).2 hT), hf⟩, rfl⟩

/-- The number of ordered triangles as the number of triples with a determinant other than 0. -/
theorem card_triangles [Fintype K] [DecidableEq K] :
    Nat.card {T : (K × K) × (K × K) × (K × K) // ¬ OnOneLine K T.1 T.2.1 T.2.2} =
      Fintype.card {T : (K × K) × (K × K) × (K × K) // det T.1 T.2.1 T.2.2 ≠ 0} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T => not_congr onOneLine_iff_det)

end

theorem card_two : Nat.card (Aff (ZMod 2) (ZMod 2 × ZMod 2)) = 24 := by
  rw [card_aff, card_triangles]
  decide +kernel

theorem card_three : Nat.card (Aff (ZMod 3) (ZMod 3 × ZMod 3)) = 432 := by
  rw [card_aff, card_triangles]
  decide +kernel

/-- The claim `m9`. -/
theorem certificate :
    -- in the plane over the field with 2 elements, which has four points, no three different points
    -- are on one line,
    Fintype.card (ZMod 2 × ZMod 2) = 4 ∧
    (∀ A B C : ZMod 2 × ZMod 2, A ≠ B → A ≠ C → B ≠ C → ¬ OnOneLine (ZMod 2) A B C) ∧
    -- the affine group has 24 elements,
    Nat.card (Aff (ZMod 2) (ZMod 2 × ZMod 2)) = 24 ∧
    -- and every permutation of the four points is affine
    (∀ σ : Equiv.Perm (ZMod 2 × ZMod 2), IsAffine (ZMod 2) σ) ∧
    -- over the field with 3 elements the affine group of the plane, which has nine points, has 432
    -- elements,
    Fintype.card (ZMod 3 × ZMod 3) = 9 ∧
    Nat.card (Aff (ZMod 3) (ZMod 3 × ZMod 3)) = 432 ∧
    -- there are `9! = 362880` permutations,
    Nat.card (Equiv.Perm (ZMod 3 × ZMod 3)) = Nat.factorial 9 ∧ Nat.factorial 9 = 362880 ∧
    -- and a permutation that exchanges two points and keeps the other seven is not affine
    (∀ P Q : ZMod 3 × ZMod 3, P ≠ Q → ¬ IsAffine (ZMod 3) (Equiv.swap P Q)) := by
  refine ⟨by decide, ?_, card_two, fun σ => ?_, by decide, card_three, ?_, by decide, ?_⟩
  · simp only [onOneLine_iff_det]
    decide +kernel
  · have h : Aff (ZMod 2) (ZMod 2 × ZMod 2) = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      rw [card_two, Nat.card_perm, Nat.card_eq_fintype_card]
      decide
    have h2 : σ ∈ Aff (ZMod 2) (ZMod 2 × ZMod 2) := h ▸ Subgroup.mem_top σ
    exact h2
  · rw [Nat.card_perm, Nat.card_eq_fintype_card]
    congr 1
  · -- three of the seven points are not on one line, and the only affine map that keeps these
    -- three keeps all points
    intro P Q hPQ hf
    have key : ∀ P Q : ZMod 3 × ZMod 3, P ≠ Q → ∃ A B C : ZMod 3 × ZMod 3, det A B C ≠ 0 ∧
        (A ≠ P ∧ A ≠ Q) ∧ (B ≠ P ∧ B ≠ Q) ∧ (C ≠ P ∧ C ≠ Q) := by
      decide +kernel
    obtain ⟨A, B, C, hd, hA, hB, hC⟩ := key P Q hPQ
    have h1 : ⇑(Equiv.swap P Q) = id :=
      (three_images (by simp) (mt onOneLine_iff_det.1 hd) A B C).unique
        ⟨hf, Equiv.swap_apply_of_ne_of_ne hA.1 hA.2, Equiv.swap_apply_of_ne_of_ne hB.1 hB.2,
          Equiv.swap_apply_of_ne_of_ne hC.1 hC.2⟩ ⟨⟨LinearMap.id, id_linearPart⟩, rfl, rfl, rfl⟩
    have h2 := congrFun h1 P
    rw [Equiv.swap_apply_left] at h2
    exact hPQ h2.symm

end Arche.Developments.ThreePoints.Claim9
