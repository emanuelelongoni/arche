import Arche.Developments.MassesAndWater.SharedA

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.affine.ceva.masses-and-water`, stated in the section "When
the masses add up to zero" and in the pause before it.

`IsBalance b c B C D` says that `b + c` is not 0 and that `(b + c)(D - O) = b(B - O) + c(C - O)` for
every origin `O`. The triangle may lie in an affine space of any dimension.
-/

namespace Arche.Developments.MassesAndWater.Claim3

open PointsWithoutOrigin.Claim2 (average)
open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple coords_unique)
open SharedA

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The sum `aA + bB + cC`, seen from the origin `O`. -/
def total (a b c : K) (A B C O : X) : V := a • (A -ᵥ O) + b • (B -ᵥ O) + c • (C -ᵥ O)

/-- For the sum 0 the origin can be moved to `A`. -/
theorem total_eq {a b c : K} (h : a + b + c = 0) (A B C O : X) :
    (total a b c A B C O : V) = b • (B -ᵥ A) + c • (C -ᵥ A) := by
  rw [total, ← vsub_sub_vsub_cancel_right B A O, ← vsub_sub_vsub_cancel_right C A O,
    show a = -(b + c) by linear_combination h]
  module

theorem total_rot (a b c : K) (A B C O : X) :
    (total a b c A B C O : V) = total b c a B C A O := by
  unfold total; abel

theorem total_ne_zero {a b c : K} (h : a + b + c = 0) (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) {A B C : X}
    (hABC : ¬ OnOneLine K A B C) (O : X) : (total a b c A B C O : V) ≠ 0 := by
  rw [total_eq h]
  intro e
  obtain ⟨rfl, rfl⟩ := coords_unique hABC (e.trans (by simp : (0 : V) =
    (0 : K) • (B -ᵥ A) + (0 : K) • (C -ᵥ A)))
  exact h0 ⟨by simpa using h, rfl, rfl⟩

/-- "Put `B` and `C` together": the shift is `(b + c)(D - A)`. -/
theorem total_balance {a b c : K} (h : a + b + c = 0) {A B C D : X} (hD : IsBalance b c B C D)
    (O : X) : (total a b c A B C O : V) = (b + c) • (D -ᵥ A) := by
  rw [total_eq h, hD.2 A]

/-- The lines `AD` and `BE` have no common point. -/
theorem no_common {a b c : K} (h : a + b + c = 0) (hc : c ≠ 0) {A B C D E : X}
    (hABC : ¬ OnOneLine K A B C) (hD : IsBalance b c B C D) (hE : IsBalance c a C A E) :
    ¬ ∃ P : X, P ∈ line K A D ∧ P ∈ line K B E := by
  rintro ⟨P, h1, h2⟩
  obtain ⟨x, y, z, hP⟩ : ∃ x y z : K, IsTriple A B C P x y z := by
    obtain ⟨t, rfl⟩ := h1
    exact ⟨_, _, _, triple_line (triple_first A B C) (hD.triple A) t⟩
  have e1 := (hD.mem_cevian hABC hP).1 h1
  have e2 := (hE.mem_cevian (not_onOneLine_rot hABC) (triple_rot hP)).1 h2
  -- `x`, `y`, `z` are proportional to `a`, `b`, `c`, so that their sum would be 0
  refine hc ?_
  linear_combination e1 - e2 + z * h - c * hP.1

end

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]
    -- let `A`, `B`, `C` be the corners of a triangle
    (A B C : X) (hABC : ¬ OnOneLine K A B C) :
    -- two masses whose sum is not 0 have exactly one balance point
    (∀ (b c : K) (P Q : X), b + c ≠ 0 → ∃! D : X, IsBalance b c P Q D) ∧
    -- let `a + b + c = 0`
    (∀ a b c : K, a + b + c = 0 →
      -- the vector `a(A - O) + b(B - O) + c(C - O)` does not depend on `O`
      (∀ O O' : X, a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) =
        a • (A -ᵥ O') + b • (B -ᵥ O') + c • (C -ᵥ O')) ∧
      -- and is not 0, if `a`, `b`, `c` are not all 0
      (¬ (a = 0 ∧ b = 0 ∧ c = 0) →
        ∀ O : X, a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) ≠ 0) ∧
      -- if `b + c` is not 0 and `D` is the balance point, it is `(b + c)(D - A)`
      (b + c ≠ 0 → ∀ D : X, IsBalance b c B C D →
        ∀ O : X, a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) = (b + c) • (D -ᵥ A)) ∧
      -- let `a`, `b`, `c` be all different from 0, and `D`, `E`, `F` the three balance points
      (a ≠ 0 → b ≠ 0 → c ≠ 0 →
        (b + c ≠ 0 ∧ c + a ≠ 0 ∧ a + b ≠ 0) ∧
        ∀ D E F : X, IsBalance b c B C D → IsBalance c a C A E → IsBalance a b A B F →
          -- then `AD`, `BE`, `CF` are lines
          (A ≠ D ∧ B ≠ E ∧ C ≠ F) ∧
          -- the vector, which is not 0, is a multiple of `D - A`, of `E - B` and of `F - C`
          (∀ O : X, a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) = (b + c) • (D -ᵥ A) ∧
            a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) = (c + a) • (E -ᵥ B) ∧
            a • (A -ᵥ O : V) + b • (B -ᵥ O) + c • (C -ᵥ O) = (a + b) • (F -ᵥ C)) ∧
          -- and no two of the three lines have a common point
          (¬ ∃ P : X, P ∈ line K A D ∧ P ∈ line K B E) ∧
          (¬ ∃ P : X, P ∈ line K B E ∧ P ∈ line K C F) ∧
          (¬ ∃ P : X, P ∈ line K C F ∧ P ∈ line K A D))) ∧
    -- the masses `-2`, `1`, `1`: the sum is 0,
    ((-2 : K) + 1 + 1 = 0 ∧
      -- `D` is the midpoint of `B` and `C` (it exists if `1 + 1` is not 0 in `K`),
      (∀ D : X, IsBalance (1 : K) 1 B C D → (D -ᵥ B : V) = C -ᵥ D ∧
        ∀ O : X, D = average ![1 / 2, (1 / 2 : K)] ![B, C] O) ∧
      -- `E = 2A - C`
      (∀ E : X, IsBalance (1 : K) (-2) C A E ↔ ∀ O : X, E = average ![2, (-1 : K)] ![A, C] O) ∧
      -- `F = 2A - B`
      (∀ F : X, IsBalance (-2 : K) 1 A B F ↔ ∀ O : X, F = average ![2, (-1 : K)] ![A, B] O)) := by
  have hB := not_onOneLine_rot hABC
  have hC := not_onOneLine_rot hB
  refine ⟨fun b c P Q h => exists_balance h P Q, fun a b c h => ⟨fun O O' => ?_, fun h0 =>
    total_ne_zero h h0 hABC, fun _ D hD => total_balance h hD, fun ha hb hc => ?_⟩,
    by ring, fun D hD => ⟨?_, ?_⟩, fun E => ?_, fun F => ?_⟩
  · exact (total_eq h A B C O).trans (total_eq h A B C O').symm
  · have h1 : b + c + a = 0 := by linear_combination h
    have h2 : c + a + b = 0 := by linear_combination h
    refine ⟨⟨fun e => ha (by linear_combination h - e), fun e => hb (by linear_combination h - e),
      fun e => hc (by linear_combination h - e)⟩, fun D E F hD hE hF => ⟨⟨first_ne hABC
      (hD.triple A), first_ne hB (hE.triple B), first_ne hC (hF.triple C)⟩, fun O =>
      ⟨total_balance h hD O, (total_rot a b c A B C O).trans (total_balance h1 hE O),
        ((total_rot a b c A B C O).trans (total_rot b c a B C A O)).trans (total_balance h2 hF O)⟩,
      no_common h hc hABC hD hE, no_common h1 ha hB hE hF, no_common h2 hb hC hF hD⟩⟩
  · simpa using hD.vsub_left
  · have h1 := (isBalance_iff hD.1).1 hD
    rwa [one_add_one_eq_two] at h1
  · have h1 : (1 : K) + -2 = -1 := by ring
    rw [isBalance_iff (by rw [h1]; simp), h1]
    refine forall_congr' fun O => ?_
    simp [average, Fin.sum_univ_two, add_comm]
  · have h1 : (-2 : K) + 1 = -1 := by ring
    rw [isBalance_iff (by rw [h1]; simp), h1]
    refine forall_congr' fun O => ?_
    simp [average, Fin.sum_univ_two]

end Arche.Developments.MassesAndWater.Claim3
