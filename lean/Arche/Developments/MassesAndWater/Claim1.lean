import Arche.Developments.MassesAndWater.SharedA
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m1` of `dev.geo.affine.ceva.masses-and-water`, stated in the opening and in
the section "Masses in the corners".

`IsTriple A B C P a b c` says that `a + b + c = 1` and `P = aA + bB + cC`, computed from any origin.
-/

namespace Arche.Developments.MassesAndWater.Claim1

open PointsWithoutOrigin.Claim2 (average average_indep)
open PointsWithoutOrigin.Claim4 (OnOneLine line IsTriple exists_triple)
open SharedA

/-- The points `P ≠ Q` and `R ≠ S` give two lines `PQ` and `RS` with the same direction. -/
def Parallel {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] (P Q R S : X) : Prop :=
  P ≠ Q ∧ R ≠ S ∧ ∃ t : ℝ, (S -ᵥ R : V) = t • (Q -ᵥ P)

section
variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- The lines `AD` and `BE` are not parallel. -/
theorem not_parallel {A B C D E : X} (h : ¬ OnOneLine ℝ A B C)
    (hD : IsTriple A B C D 0 (2 / 3) (1 / 3 : ℝ)) (hE : IsTriple B C A E 0 (2 / 3) (1 / 3 : ℝ)) :
    ¬ Parallel A D B E := by
  rintro ⟨-, -, t, ht⟩
  -- `B + (E - B) = B + t (D - A)`, and the numbers of this point are found in two ways
  have h1 := triple_line (triple_first A B C) hD t
  obtain ⟨-, e2⟩ := PointsWithoutOrigin.Claim4.triple_iff.1 h1
  obtain ⟨-, e3⟩ := PointsWithoutOrigin.Claim4.triple_iff.1 (triple_rot (triple_rot hE))
  rw [vadd_vsub, ← ht] at e2
  have e4 : (E -ᵥ B : V) = (-1 : ℝ) • (B -ᵥ A) + (2 / 3 : ℝ) • (C -ᵥ A) := by
    rw [← vsub_sub_vsub_cancel_right E B A, e3]
    module
  obtain ⟨h2, h3⟩ := PointsWithoutOrigin.Claim4.coords_unique h (e2.symm.trans e4)
  linarith

end

/-- The claim `m1`. -/
theorem certificate (V X : Type*) [AddCommGroup V] [Module ℝ V] [AddTorsor V X]
    -- let `A`, `B`, `C` be the corners of a triangle in a real plane
    (hV : Module.finrank ℝ V = 2) (A B C : X) (hABC : ¬ OnOneLine ℝ A B C)
    -- and let `D`, `E`, `F` be one third of the way from `B` to `C`, from `C` to `A`, from `A` to `B`
    (D E F : X) (hD : D = ((1 / 3 : ℝ) • (C -ᵥ B)) +ᵥ B) (hE : E = ((1 / 3 : ℝ) • (A -ᵥ C)) +ᵥ C)
    (hF : F = ((1 / 3 : ℝ) • (B -ᵥ A)) +ᵥ A) :
    -- the lines in the numbers of a point; every point has such numbers
    (∀ P : X, ∃ a b c : ℝ, IsTriple A B C P a b c) ∧
    (∀ (P : X) (a b c : ℝ), IsTriple A B C P a b c →
      (P ∈ line ℝ A D ↔ b = 2 * c) ∧ (P ∈ line ℝ B E ↔ c = 2 * a) ∧
      (P ∈ line ℝ C F ↔ a = 2 * b)) ∧
    -- no point lies on all three lines
    (¬ ∃ P : X, P ∈ line ℝ A D ∧ P ∈ line ℝ B E ∧ P ∈ line ℝ C F) ∧
    -- they are lines, and no two of them are parallel
    (A ≠ D ∧ B ≠ E ∧ C ≠ F ∧ ¬ Parallel A D B E ∧ ¬ Parallel B E C F ∧ ¬ Parallel C F A D) ∧
    -- let `F'` be a point of the line `AB`; the lines `AD`, `BE`, `CF'` have a common point if and
    -- only if `F' = 1/5 A + 4/5 B`, that is, four fifths of the way from `A` to `B`. (For `F' = B`
    -- both sides are false, so that this case need not be excluded.)
    (∀ F' ∈ line ℝ A B,
      ((∃ P : X, P ∈ line ℝ A D ∧ P ∈ line ℝ B E ∧ P ∈ line ℝ C F') ↔
        ∀ O : X, F' = average ![1 / 5, (4 / 5 : ℝ)] ![A, B] O) ∧
      ((∀ O : X, F' = average ![1 / 5, (4 / 5 : ℝ)] ![A, B] O) ↔
        F' = ((4 / 5 : ℝ) • (B -ᵥ A)) +ᵥ A)) := by
  have hB := not_onOneLine_rot hABC
  have hC := not_onOneLine_rot hB
  have tD : IsTriple A B C D 0 (2 / 3) (1 / 3 : ℝ) := by
    rw [hD]; convert triple_side A B C (1 / 3 : ℝ) using 1; norm_num
  have tE : IsTriple B C A E 0 (2 / 3) (1 / 3 : ℝ) := by
    rw [hE]; convert triple_side B C A (1 / 3 : ℝ) using 1; norm_num
  have tF : IsTriple C A B F 0 (2 / 3) (1 / 3 : ℝ) := by
    rw [hF]; convert triple_side C A B (1 / 3 : ℝ) using 1; norm_num
  have lines : ∀ (P : X) (a b c : ℝ), IsTriple A B C P a b c →
      (P ∈ line ℝ A D ↔ b = 2 * c) ∧ (P ∈ line ℝ B E ↔ c = 2 * a) ∧
      (P ∈ line ℝ C F ↔ a = 2 * b) := by
    intro P a b c hP
    rw [mem_cevian hABC tD hP, mem_cevian hB tE (triple_rot hP),
      mem_cevian hC tF (triple_rot (triple_rot hP))]
    refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith
  refine ⟨exists_triple hV hABC, lines, ?_, ⟨first_ne hABC tD, first_ne hB tE, first_ne hC tF,
    not_parallel hABC tD tE, not_parallel hB tE tF, not_parallel hC tF tD⟩, ?_⟩
  · -- `a = 2b = 4c = 8a`
    rintro ⟨P, h1, h2, h3⟩
    obtain ⟨a, b, c, hP⟩ := exists_triple hV hABC P
    obtain ⟨l1, l2, l3⟩ := lines P a b c hP
    linarith [l1.1 h1, l2.1 h2, l3.1 h3, hP.1]
  · rintro F' ⟨t, rfl⟩
    have hs : ∑ i, (![1 / 5, 4 / 5] : Fin 2 → ℝ) i = 1 := by norm_num [Fin.sum_univ_two]
    have e0 : average ![1 / 5, (4 / 5 : ℝ)] ![A, B] A = ((4 / 5 : ℝ) • (B -ᵥ A)) +ᵥ A := by
      simp [average, Fin.sum_univ_two]
    have e1 : (∀ O : X, (t • (B -ᵥ A)) +ᵥ A = average ![1 / 5, (4 / 5 : ℝ)] ![A, B] O) ↔
        (t • (B -ᵥ A)) +ᵥ A = ((4 / 5 : ℝ) • (B -ᵥ A)) +ᵥ A :=
      ⟨fun h => (h A).trans e0, fun h O => h.trans (e0.symm.trans (average_indep hs _ A O))⟩
    refine ⟨?_, e1⟩
    have t4 := triple_side C A B t
    rw [e1]
    constructor
    · rintro ⟨P, h1, h2, h3⟩
      obtain ⟨a, b, c, hP⟩ := exists_triple hV hABC P
      obtain ⟨l1, l2, -⟩ := lines P a b c hP
      have h1 := l1.1 h1
      have h2 := l2.1 h2
      have h3 := (mem_cevian hC t4 (triple_rot (triple_rot hP))).1 h3
      have ha : a = 1 / 7 := by linarith [hP.1]
      have hb : b = 4 / 7 := by linarith [hP.1]
      rw [ha, hb] at h3
      rw [show t = 4 / 5 by linarith]
    · intro e
      have ht : t = 4 / 5 :=
        (triple_unique hC t4 (e ▸ triple_side C A B (4 / 5 : ℝ))).2.2
      subst ht
      have hP : IsTriple A B C (((2 / 7 : ℝ) • (C -ᵥ A) + (4 / 7 : ℝ) • (B -ᵥ A)) +ᵥ A)
          (1 / 7) (4 / 7) (2 / 7 : ℝ) :=
        PointsWithoutOrigin.Claim4.triple_iff.2 ⟨by norm_num, by rw [vadd_vsub, add_comm]⟩
      obtain ⟨l1, l2, -⟩ := lines _ _ _ _ hP
      exact ⟨_, l1.2 (by norm_num), l2.2 (by norm_num),
        (mem_cevian hC t4 (triple_rot (triple_rot hP))).2 (by norm_num)⟩

end Arche.Developments.MassesAndWater.Claim1
