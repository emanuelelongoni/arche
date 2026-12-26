import Arche.Lessons.Undecidable.Listable

/-! Three programs into which the computation of `φ x x` is written. They are used by several
atoms on procedures; each is an application of part (b) of logic.diagonal.universal. -/
namespace Arche.Lessons.Next.N13Procedures.Programs
open Computable
open Undecidable.Universal Undecidable.Halting

/-- The program `s x` ignores its input and carries out the computation of `φ x x`. -/
theorem ignoring : ∃ s : ℕ → ℕ, Computable s ∧ ∀ x y, φ (s x) y = φ x x :=
  specializeInput (g := fun x _ => φ x x) (universal.comp fst fst)

/-- The program `r x` carries out the computation of `φ x x`, and if it stops, it gives `v`. -/
theorem completing (v : ℕ) : ∃ r : ℕ → ℕ, Computable r ∧
    (∀ x, K x → ∀ y, φ (r x) y = Part.some v) ∧ ∀ x, ¬ K x → ∀ y, φ (r x) y = Part.none := by
  obtain ⟨r, hr, H⟩ := specializeInput (g := fun x _ => (φ x x).map fun _ => v)
    ((universal.comp fst fst).map (Computable.const v).to₂)
  refine ⟨r, hr, fun x hx y => ?_, fun x hx y => ?_⟩
  · obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hx
    rw [H, Part.eq_some_iff.mpr hz, Part.map_some]
  · rw [H, Part.eq_none_iff'.mpr hx, Part.map_none]

/-- The program `q x` gives `0` on the input `y` if `φ x x` does not stop within `y` steps, and
otherwise it gives nothing. -/
theorem destroying : ∃ q : ℕ → ℕ, Computable q ∧
    ∀ x y, φ (q x) y = if clock ((x, x), y) = 0 then Part.some 0 else Part.none := by
  have hc : Computable fun p : ℕ × ℕ => decide (clock ((p.1, p.1), p.2) = 0) :=
    Primrec.eq.decide.to_comp.comp
      (timed.1.to_comp.comp ((fst.pair fst).pair snd)) (Computable.const 0)
  obtain ⟨q, hq, H⟩ := specializeInput
    (g := fun x y => cond (decide (clock ((x, x), y) = 0)) (Part.some 0) Part.none)
    (Partrec.cond hc (Computable.const 0).partrec Partrec.none)
  refine ⟨q, hq, fun x y => (H x y).trans ?_⟩
  by_cases h : clock ((x, x), y) = 0 <;> simp [h]

/-- If `x ∉ K`, the clock stays at `0`, and `q x` computes the constant function `0`. -/
theorem quiet {x : ℕ} (hx : ¬ K x) (y : ℕ) : clock ((x, x), y) = 0 :=
  timed.2.2.1 x x hx y

/-- If `x ∈ K`, the clock is positive for all large `y`. -/
theorem rings {x : ℕ} (hx : K x) : ∃ k, ∀ y ≥ k, clock ((x, x), y) ≠ 0 := by
  obtain ⟨z, hz⟩ := Part.dom_iff_mem.mp hx
  obtain ⟨k, hk⟩ := timed.2.1 x x z hz
  exact ⟨k, fun y hy => by rw [hk y hy]; exact Nat.succ_ne_zero z⟩

end Arche.Lessons.Next.N13Procedures.Programs
