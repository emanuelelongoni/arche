import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Lines

open Complex
noncomputable section

/-- A line in unit normal form. The real part gives the component along the normal. -/
def line (s : Circle × ℝ) : Set ℂ := {x | ((s.1 : ℂ)⁻¹ * x).re = s.2}

abbrev Space := Quotient (Setoid.ker line)

def name (s : Circle × ℝ) : Space := Quotient.mk _ s

theorem same (u v : Circle) (p q : ℝ) :
    line (u,p) = line (v,q) ↔ (u = v ∧ p = q) ∨ (u = -v ∧ p = -q) := by
  constructor
  · intro h
    have step (t : ℝ) : (((v : ℂ)⁻¹ * u) * (p + t * I)).re = q := by
      rw [mul_assoc]
      change (u : ℂ) * (p + t * I) ∈ line (v,q)
      rw [← h]
      change ((u : ℂ)⁻¹ * ((u : ℂ) * (p + t * I))).re = p
      simp
    let z := v⁻¹ * u
    have e : (z : ℂ).re * p = q := by simpa [z] using step 0
    have im0 : (z : ℂ).im = 0 := by
      have w : (z : ℂ).re * p - (z : ℂ).im = q := by simpa [z] using step 1
      linarith
    have sq := Circle.normSq_coe z
    rw [normSq_apply, im0, zero_mul, add_zero] at sq
    rcases mul_eq_zero.mp (show ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 by nlinarith) with a | a
    · have r : (z : ℂ).re = 1 := by linarith
      have f : z = 1 := Circle.ext (Complex.ext r im0)
      exact Or.inl ⟨by simpa [z] using congrArg (v * ·) f, by simpa [r] using e⟩
    · have r : (z : ℂ).re = -1 := by linarith
      have f : z = -1 := Circle.ext (by apply Complex.ext <;> simp [r, im0])
      exact Or.inr ⟨by simpa [z] using congrArg (v * ·) f, by rw [r] at e; linarith⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · ext x
      simp [line]
      constructor <;> intro <;> linarith

/-- The open Möbius band in its double-cover model, with an open interval
as fibre and reversal after a half-turn of the normal. -/
abbrev Height := Metric.ball (0 : ℝ) 1

def twist (s t : Circle × Height) : Prop :=
  s = t ∨ (s.1 = -t.1 ∧ (s.2 : ℝ) = -(t.2 : ℝ))

abbrev Mobius := Quot twist

def band : Space ≃ₜ Mobius := by
  let e : ℝ ≃ₜ Height := Homeomorph.unitBall
  refine Homeomorph.Quot.congr ((Homeomorph.refl Circle).prodCongr e) ?_
  rintro ⟨u,p⟩ ⟨v,q⟩
  change line (u,p) = line (v,q) ↔ twist (u,e p) (v,e q)
  have neg : (e (-q) : ℝ) = -(e q : ℝ) := by
    change (Real.sqrt (1 + ‖-q‖ ^ 2))⁻¹ • (-q) = -((Real.sqrt (1 + ‖q‖ ^ 2))⁻¹ • q)
    simp
  rw [same, twist]
  simp only [Prod.mk.injEq, e.injective.eq_iff, ← neg, Subtype.val_inj]

/-- A side is specified by its outward unit normal. Translating from the
closest point by that normal would give a continuous choice off the line. -/
theorem noSide : ¬ ∃ f : Space → Circle, Continuous f ∧
    ∀ (u : Circle) (p : ℝ), f (name (u,p)) = u ∨ f (name (u,p)) = -u := by
  rintro ⟨f, hc, hf⟩
  let g := fun u : Circle => ((u : ℂ)⁻¹ * (f (name (u,0)) : ℂ)).re
  have cn : Continuous name := continuous_quot_mk
  have cg : Continuous g := by unfold g; fun_prop (disch := simp)
  have ng (u : Circle) : g u = 1 ∨ g u = -1 := by
    unfold g
    rcases hf u 0 with e | e <;> simp [e]
  have nm : name (-1,0) = name (1,0) := Quotient.sound
    (show line (-1,0) = line (1,0) from (same ..).mpr (Or.inr ⟨rfl, by simp⟩))
  have opp : g (-1) = -g 1 := by simp [g, nm]
  have zero : (0 : ℝ) ∈ Set.range g := by
    rcases ng 1 with h | h
    · exact intermediate_value_univ (-1) 1 cg (by rw [opp, h]; norm_num)
    · exact intermediate_value_univ 1 (-1) cg (by rw [opp, h]; norm_num)
  obtain ⟨u, hu⟩ := zero
  rcases ng u with e | e <;> linarith

theorem certificate : Nonempty (Space ≃ₜ Mobius) ∧
    ¬ ∃ f : Space → Circle, Continuous f ∧
       ∀ (u : Circle) (p : ℝ), f (name (u,p)) = u ∨ f (name (u,p)) = -u :=
  ⟨⟨band⟩, noSide⟩

end
end Arche.Lessons.Astra.ClaimsGluingSpaces1.Lines
