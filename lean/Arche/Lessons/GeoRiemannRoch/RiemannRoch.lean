import Arche.Lessons.GeoRiemannRoch.Canonical

/-! Steps 3 to 5 of `geo.riemann-roch.theorem.proof`: the theorem of Riemann and Roch. -/

open Module
open scoped Manifold
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.RiemannRoch
open Shared Mero Arche.Lessons.GeoRiemannRoch.Finite Spaces Effective Canonical

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- `D ≤ A` with `A ≥ 0`. -/
lemma above (D : X →₀ ℤ) : ∃ A : X →₀ ℤ, 0 ≤ A ∧ 0 ≤ A - D :=
  ⟨D.mapRange (max · 0) (by simp), fun x => by simp, fun x => by simp⟩

/-- **Step 3**. -/
lemma lower (D : X →₀ ℤ) : FiniteDimensional ℂ (L D) ∧
    deg D + 1 - finrank ℂ (Ω X) ≤ finrank ℂ (L D) := by
  obtain ⟨A, hA, hC⟩ := above D
  obtain ⟨fA, eA⟩ := effective hA
  obtain ⟨f, le⟩ := conditions 0 A hC fA
  rw [sub_sub_cancel] at f le
  rw [deg_sub] at le
  change (finrank ℂ (L A) : ℤ) ≤ finrank ℂ (L D) + _ at le
  exact ⟨f, by omega⟩

lemma fin_I (D : X →₀ ℤ) : FiniteDimensional ℂ (I' D) := by
  obtain ⟨w, hw, w0⟩ := (canonical (X := X)).1
  have := (lower (dv w - D)).1
  exact (canon hw w0 D).finiteDimensional

/-- The first case of **Step 4**: `L(D) ≠ 0`. -/
lemma case_one {D : X →₀ ℤ} (h : 0 < finrank ℂ (L D)) :
    (finrank ℂ (L D) : ℤ) - finrank ℂ (I' D) = deg D + 1 - finrank ℂ (Ω X) := by
  have := (lower D).1
  obtain ⟨⟨s, hs, o⟩, s0⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)).1 h
  have s0 : s ≠ 0 := fun k => s0 (Subtype.ext k)
  obtain ⟨i0, id⟩ := dv_inv hs s0
  have pos : 0 ≤ D + dv s := fun x => by
    have := o x
    rw [dv_spec hs s0] at this
    have : -D x ≤ dv s x := by exact_mod_cast this
    simp; omega
  have e := (effective pos).2
  -- division by `s`, multiplication by `s`
  have a : finrank ℂ (L D) = finrank ℂ (L (D + dv s)) := by
    have := (shift (inv_mem hs) i0 0 D).finrank_eq
    rw [id, sub_neg_eq_add] at this; exact this
  have b : finrank ℂ (I' D) = finrank ℂ (I' (D + dv s)) := by
    have := (shift hs s0 1 (-D)).finrank_eq
    rw [show -D - dv s = -(D + dv s) by abel] at this; exact this
  rw [a, b, e, deg_add, deg_principal hs s0, add_zero]

/-- `geo.riemann-roch.theorem.proof`, all parts. -/
theorem riemann_roch (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] :
    (∀ D : X →₀ ℤ, FiniteDimensional ℂ (L D) ∧ FiniteDimensional ℂ (I' D) ∧
      (finrank ℂ (L D) : ℤ) - finrank ℂ (I' D) = deg D + 1 - finrank ℂ (Ω X)) ∧
    (∀ w ∈ Mer X 1, w ≠ 0 → deg (dv w) = 2 * finrank ℂ (Ω X) - 2 ∧
      ∀ D : X →₀ ℤ, (finrank ℂ (L D) : ℤ) - finrank ℂ (L (dv w - D)) =
        deg D + 1 - finrank ℂ (Ω X)) ∧
    ∀ D : X →₀ ℤ, (deg D < 0 → finrank ℂ (L D) = 0) ∧
      (2 * (finrank ℂ (Ω X) : ℤ) - 1 ≤ deg D →
        (finrank ℂ (L D) : ℤ) = deg D + 1 - finrank ℂ (Ω X)) := by
  obtain ⟨⟨w, hw, w0⟩, dK⟩ := canonical (X := X)
  have a : ∀ D : X →₀ ℤ, (finrank ℂ (L D) : ℤ) - finrank ℂ (I' D) =
      deg D + 1 - finrank ℂ (Ω X) := fun D => by
    have e1 := (canon hw w0 D).finrank_eq
    have dk := dK w hw w0
    rcases Nat.eq_zero_or_pos (finrank ℂ (L D)) with h | h
    · rcases Nat.eq_zero_or_pos (finrank ℂ (L (dv w - D))) with h' | h'
      · have l1 := (lower D).2
        have l2 := (lower (dv w - D)).2
        rw [deg_sub] at l2; omega
      · have c := case_one h'
        have e2 := (canon hw w0 (dv w - D)).finrank_eq
        rw [sub_sub_cancel] at e2
        rw [deg_sub] at c; omega
    · exact case_one h
  have c1 : ∀ D : X →₀ ℤ, deg D < 0 → finrank ℂ (L D) = 0 := fun D hD => by
    by_contra h
    have := (lower D).1
    obtain ⟨⟨s, hs, o⟩, s0⟩ := (finrank_pos_iff_exists_ne_zero (R := ℂ)).1 (Nat.pos_of_ne_zero h)
    have s0 : s ≠ 0 := fun k => s0 (Subtype.ext k)
    have pos : 0 ≤ D + dv s := fun x => by
      have := o x
      rw [dv_spec hs s0] at this
      have : -D x ≤ dv s x := by exact_mod_cast this
      simp; omega
    have : 0 ≤ deg (D + dv s) := Finset.sum_nonneg fun x _ => pos x
    rw [deg_add, deg_principal hs s0] at this; omega
  refine ⟨fun D => ⟨(lower D).1, fin_I D, a D⟩, fun w' hw' w0' => ⟨dK w' hw' w0', fun D => ?_⟩,
    fun D => ⟨c1 D, fun hD => ?_⟩⟩
  · rw [(canon hw' w0' D).finrank_eq]; exact a D
  · have e1 := (canon hw w0 D).finrank_eq
    have dk := dK w hw w0
    have := c1 (dv w - D) (by rw [deg_sub]; omega)
    have := a D; omega

end Arche.Lessons.GeoRiemannRoch.RiemannRoch
