import Arche.Drills.Items.OddNumber
import Arche.Lessons.Next.N1Circle.Ideals
import Arche.Lessons.Next.N1Circle.Lengths

namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Lists

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Lessons.Next.N1Circle.Ideals Arche.Lessons.Next.N1Circle.Gcd
open Arche.Drills.Items.ThreeWays Arche.Drills.Items.OddNumber
open Real (pi)

noncomputable def angles (S : Multiset ℝ) := I (S.map pt)

private theorem symmAngles (S : Multiset ℝ) : Symm (S.map pt) := by
  apply Symm.of_circle
  intro z hz
  obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp hz
  exact norm_pt t

private theorem four :
    sin 2 ≠ 0 ∧ zeros (sin 2) = ({0, pi / 2, pi, 3 * pi / 2} : Multiset ℝ).map pt := by
  have h1 := ne_zero_two
  have h2 := mul_ne_zero h1 sin_ne
  rw [sin_two]
  refine ⟨mul_ne_zero h2 cos_ne, ?_⟩
  rw [zeros_mul h2 cos_ne, zeros_mul h1 sin_ne,
    (isUnit_iff h1).mp (isUnit_ofNat 2), zeros_sin, zeros_cos, zero_add]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, pt_zero,
    pt_half, pt_pi, pt_three, Multiset.cons_add, Multiset.singleton_add]
  rw [Multiset.cons_swap (-1) Complex.I]

private theorem two :
    (1 - cos 1 : Trig) ≠ 0 ∧ zeros (1 - cos 1) = ({0, 0} : Multiset ℝ).map pt := by
  simpa [pt_zero, Multiset.insert_eq_cons] using Lengths.zeros_one_sub_cos

/-- The full zero lists and the ideal of the two functions, compared with every option. -/
theorem idealOfTwo :
    zeros (sin 2) = ({0, pi / 2, pi, 3 * pi / 2} : Multiset ℝ).map pt ∧
    zeros (1 - cos 1) = ({0, 0} : Multiset ℝ).map pt ∧
    let J := Ideal.span {sin 2, 1 - cos 1}
    J = angles {0} ∧ J ≠ angles {0, 0} ∧ J ≠ angles {0, pi / 2, pi, 3 * pi / 2} ∧
      J ≠ angles {0, 0, pi / 2, pi, 3 * pi / 2} := by
  refine ⟨four.2, two.2, ?_⟩
  intro J
  have h : J = angles {0} := by
    unfold J angles
    rw [Ideal.span_insert, span_eq_I four.1, span_eq_I two.1,
      I_sup (zeros_symm four.1) (zeros_symm two.1), Lengths.zeros_one_sub_cos.2]
    congr 1
    ext z
    rw [Multiset.count_inter]
    by_cases hz : z = 1
    · subst z
      have m : (1 : ℂ) ∈ zeros (sin 2) := by rw [four.2]; simp [pt_zero, Multiset.insert_eq_cons]
      have hn : (zeros (sin 2)).Nodup := (Lengths.zeros_sin (n := 2) (by decide)).2
      rw [Multiset.count_eq_one_of_mem hn m]
      simp [pt_zero, Multiset.insert_eq_cons]
    · simp [pt_zero, Multiset.insert_eq_cons, hz]
  have no (S : Multiset ℝ) (hc : S.card ≠ 1) : J ≠ angles S := by
    rw [h]
    intro e
    have := congrArg Multiset.card (I_injective (symmAngles {0}) (symmAngles S) e)
    exact hc (by simpa using this.symm)
  exact ⟨h, no _ (by simp), no _ (by simp), no _ (by simp)⟩

/-- The parity criterion, the generators for the even lists, and the two odd lists.
All alternative generators differ by multiplication by a nonzero real constant. -/
theorem singleGenerator :
    (∀ S : Multiset ℝ, (∃ f, angles S = Ideal.span {f}) ↔ Even S.card) ∧
    angles {0, 0} = Ideal.span {1 - cos 1} ∧
    (¬ ∃ f, angles {0, pi / 2, pi} = Ideal.span {f}) ∧
    angles {0, pi / 2, pi, 3 * pi / 2} = Ideal.span {sin 2} ∧
    angles 0 = Ideal.span {(1 : Trig)} ∧
    (¬ ∃ f, angles {pi, pi, pi} = Ideal.span {f}) ∧
    (∀ f g : Trig, Ideal.span {f} = Ideal.span {g} →
      ∃ r : ℝ, r ≠ 0 ∧ g = f * algebraMap ℝ Trig r) := by
  have parity (S : Multiset ℝ) : (∃ f, angles S = Ideal.span {f}) ↔ Even S.card := by
    rw [angles, principal_iff (symmAngles S), ← (symmAngles S).even_iff, Multiset.card_map]
  refine ⟨parity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [span_eq_I two.1, two.2]; rfl
  · rw [parity]; simp; decide
  · rw [span_eq_I four.1, four.2]; rfl
  · simp [angles, I_zero]
  · rw [parity]; simp; decide
  · intro f g h
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
    obtain ⟨r, hr, he⟩ := (Degree.unit_iff _).mp u.isUnit
    exact ⟨r, hr, by rw [← he, hu]⟩

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.Lists
