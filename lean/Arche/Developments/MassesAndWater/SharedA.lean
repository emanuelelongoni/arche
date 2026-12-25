import Arche.Developments.ThreePoints.Shared

set_option autoImplicit false

/-!
Lemmas for the certificates of the claims `m1` to `m5` of `dev.geo.affine.ceva.masses-and-water`.

An affine space `X` over `K` with the shifts `V` is Mathlib's `AddTorsor V X`; `v +ᵥ P` is the point
`P + v` and `Q -ᵥ P` is the shift `Q - P`. A plane is a space with `Module.finrank K V = 2`, and a
triangle is given by three points with `¬ OnOneLine K A B C`. The definitions `average`, `OnOneLine`,
`line` and `IsTriple` are those of `dev.grp.actions.torsor.points-without-origin`.
-/

namespace Arche.Developments.MassesAndWater.SharedA

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple triple_iff coords_unique)
open Lessons.First.G1Affine.Frames (IsAffine)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- `D` is the balance point of the mass `b` in `B` and the mass `c` in `C`: `b + c` is not 0, and
`(b + c) D = b B + c C`, seen from any origin `O`. -/
def IsBalance (b c : K) (B C D : X) : Prop :=
  b + c ≠ 0 ∧ ∀ O : X, (b + c) • (D -ᵥ O : V) = b • (B -ᵥ O) + c • (C -ᵥ O)

/-- The two ways to write a balance point. -/
theorem isBalance_iff {b c : K} (h : b + c ≠ 0) {B C D : X} :
    IsBalance b c B C D ↔ ∀ O : X, D = average ![b / (b + c), c / (b + c)] ![B, C] O := by
  rw [IsBalance, and_iff_right h]
  refine forall_congr' fun O => ?_
  simp only [average, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [eq_vadd_iff_vsub_eq, ← (smul_right_injective V h).eq_iff (a := D -ᵥ O), smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]

theorem exists_balance {b c : K} (h : b + c ≠ 0) (B C : X) : ∃! D : X, IsBalance b c B C D := by
  have hs : ∑ i, (![b / (b + c), c / (b + c)] : Fin 2 → K) i = 1 := by
    simp [Fin.sum_univ_two, ← add_div, div_self h]
  exact ⟨average ![b / (b + c), c / (b + c)] ![B, C] B,
    (isBalance_iff h).2 fun O => average_indep hs _ B O, fun D hD => (isBalance_iff h).1 hD B⟩

theorem IsBalance.vsub_left {b c : K} {B C D : X} (h : IsBalance b c B C D) :
    b • (D -ᵥ B : V) = c • (C -ᵥ D) := by
  have h1 := h.2 D
  rw [vsub_self, smul_zero, ← neg_vsub_eq_vsub_rev D B, smul_neg] at h1
  exact (neg_add_eq_zero.1 h1.symm)

/-- The next corner first. -/
theorem not_onOneLine_rot {A B C : X} (h : ¬ OnOneLine K A B C) : ¬ OnOneLine K B C A := by
  rintro ⟨P, v, hB, hC, hA⟩
  exact h ⟨P, v, hA, hB, hC⟩

theorem triple_rot {A B C P : X} {a b c : K} (h : IsTriple A B C P a b c) :
    IsTriple B C A P b c a := by
  refine ⟨by linear_combination h.1, fun O => (h.2 O).trans ?_⟩
  simp only [average, Fin.sum_univ_three, Matrix.cons_val]
  congr 1
  abel

theorem triple_unique {A B C P : X} (h : ¬ OnOneLine K A B C) {a b c a' b' c' : K}
    (hP : IsTriple A B C P a b c) (hP' : IsTriple A B C P a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := triple_iff.1 hP
  obtain ⟨h1', h2'⟩ := triple_iff.1 hP'
  obtain ⟨rfl, rfl⟩ := coords_unique h (h2.symm.trans h2')
  exact ⟨by linear_combination h1 - h1', rfl, rfl⟩

theorem triple_ext {A B C P Q : X} {a b c : K} (hP : IsTriple A B C P a b c)
    (hQ : IsTriple A B C Q a b c) : P = Q := (hP.2 A).trans (hQ.2 A).symm

theorem triple_first (A B C : X) : IsTriple A B C A (1 : K) 0 0 := triple_iff.2 ⟨by ring, by simp⟩

theorem triple_second (A B C : X) : IsTriple A B C B (0 : K) 1 0 := triple_iff.2 ⟨by ring, by simp⟩

theorem triple_third (A B C : X) : IsTriple A B C C (0 : K) 0 1 := triple_iff.2 ⟨by ring, by simp⟩

/-- The point `P + t (Q - P)` has the numbers `1 - t` times those of `P` plus `t` times those
of `Q`. -/
theorem triple_line {A B C P Q : X} {a b c a' b' c' : K} (hP : IsTriple A B C P a b c)
    (hQ : IsTriple A B C Q a' b' c') (t : K) :
    IsTriple A B C ((t • (Q -ᵥ P)) +ᵥ P) ((1 - t) * a + t * a') ((1 - t) * b + t * b')
      ((1 - t) * c + t * c') := by
  obtain ⟨h1, h2⟩ := triple_iff.1 hP
  obtain ⟨h1', h2'⟩ := triple_iff.1 hQ
  refine triple_iff.2 ⟨by linear_combination (1 - t) * h1 + t * h1', ?_⟩
  rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right Q P A, h2, h2']
  module

/-- A point of the line `BC`. -/
theorem triple_side (A B C : X) (t : K) :
    IsTriple A B C ((t • (C -ᵥ B)) +ᵥ B) 0 (1 - t) t := by
  simpa using triple_line (triple_second A B C) (triple_third A B C) t

/-- "Put `B` and `C` together first": the points of the line `AD`, for a point `D` of `BC`. -/
theorem mem_cevian {A B C D P : X} (h : ¬ OnOneLine K A B C) {y z a b c : K}
    (hD : IsTriple A B C D 0 y z) (hP : IsTriple A B C P a b c) :
    P ∈ line K A D ↔ z * b = y * c := by
  have hyz : 0 + y + z = 1 := hD.1
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨-, rfl, rfl⟩ := triple_unique h hP (triple_line (triple_first A B C) hD t)
    ring
  · intro e
    refine ⟨b + c, triple_ext hP ?_⟩
    convert triple_line (triple_first A B C) hD (b + c) using 1
    · linear_combination hP.1
    · linear_combination -b * hyz + e
    · linear_combination -c * hyz - e

theorem IsBalance.triple {b c : K} {B C D : X} (h : IsBalance b c B C D) (A : X) :
    IsTriple A B C D 0 (b / (b + c)) (c / (b + c)) := by
  have h0 := h.1
  refine triple_iff.2 ⟨by field_simp; ring, ?_⟩
  rw [← (smul_right_injective V h0).eq_iff, h.2 A, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]

theorem IsBalance.mem_cevian {A B C D P : X} (h : ¬ OnOneLine K A B C) {a b c x y : K}
    (hD : IsBalance x y B C D) (hP : IsTriple A B C P a b c) :
    P ∈ line K A D ↔ y * b = x * c := by
  have h0 := hD.1
  rw [SharedA.mem_cevian h (hD.triple A) hP]
  field_simp

/-- A point of the line `BC` is not the corner `A`. -/
theorem first_ne {A B C D : X} (h : ¬ OnOneLine K A B C) {y z : K}
    (hD : IsTriple A B C D 0 y z) : A ≠ D := by
  rintro rfl
  exact one_ne_zero (triple_unique h (triple_first A B C) hD).1

theorem sides_ne {A B C : X} (h : ¬ OnOneLine K A B C) : B ≠ C := by
  rintro rfl
  exact one_ne_zero (triple_unique h (triple_second A B B) (triple_third A B B)).2.1

/-- The height of the point `P + t (Q - P)`. -/
theorem height_line {h : X → K} (hh : IsAffine K h) (P Q : X) (t : K) :
    h ((t • (Q -ᵥ P)) +ᵥ P) = (1 - t) * h P + t * h Q := by
  obtain ⟨L, hL⟩ := hh
  have h1 := hL P (Q -ᵥ P)
  rw [vsub_vadd, vadd_eq_add] at h1
  rw [hL, map_smul, h1, vadd_eq_add, smul_eq_mul]
  ring

end

end Arche.Developments.MassesAndWater.SharedA
