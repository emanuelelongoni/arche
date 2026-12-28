import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Basic
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Deep
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Trail
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Ratio
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Classification

open Function Basic Deep

theorem certificate (a b c d : ℤ) :
    let f := act a b c d
    let n := a*d-b*c
    (∀ y, f (f y) - (a+d) • f y + n • y = 0) ∧
    (∀ y, n • y ∈ Set.range f) ∧
    (Injective f ↔ n ≠ 0) ∧
    (Bijective f ↔ n = 1 ∨ n = -1) ∧
    (n ≠ 0 → n ≠ 1 → n ≠ -1 → ∀ y,
      (f (f y) = y ∧ ∀ k : ℕ, y ∈ Set.range (f^[k])) ∨
      (f (f y) ≠ y ∧ ∃! p : ℕ × P, p.2 ∉ Set.range f ∧ y = f^[p.1] p.2)) := by
  intro f n
  obtain ⟨h1,h2,h3,h4⟩ := basic a b c d
  refine ⟨h1,h2,h3,h4,?_⟩
  intro hn hp hm y
  have hf : Injective f := h3.mpr hn
  apply Trail.trail f hf y
  intro deep
  let q := fun z : P => z.1*(f z).2 - z.2*(f z).1
  have scale (z : P) : q (f z) = n * q z := by
    simp only [q,f,n,act]
    ring
  have line : q y = 0 := by
    apply vanish n _ (by omega)
    intro k
    obtain ⟨z,hz⟩ := deep k
    refine ⟨q z, ?_⟩
    rw [← hz]
    clear hz
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',scale,ih,pow_succ]; ring
  have sm (r : ℤ) (z : P) : f (r • z) = r • f z := by
    ext <;> simp [f,act] <;> ring
  change y.1*(f y).2 - y.2*(f y).1 = 0 at line
  by_cases u : y.1 = 0
  · apply periodic f hf sm y deep d
    have first : (f y).1 = 0 := by
      by_cases h : y.2 = 0
      · simp [f,act,u,h]
      · apply mul_left_cancel₀ h
        rw [u] at line
        linarith
    exact Prod.ext (by simp [first,u]) (by simp [f,act,u])
  have hv : (f y).1 ≠ 0 := by
    intro h
    have e : (f y).2 = 0 := by
      apply mul_left_cancel₀ u
      rw [h] at line
      linarith
    have yz : y = 0 := hf (by rw [show f 0 = 0 by simp [f,act]]; exact Prod.ext h e)
    exact u (by rw [yz]; rfl)
  obtain ⟨r,er⟩ := Ratio.ratio y.1 (f y).1 (a+d) n u hv (by
    simp only [f,act,n] at line ⊢
    linear_combination -b * line)
  apply periodic f hf sm y deep r
  refine Prod.ext er ?_
  change (f y).2 = r * y.2
  apply mul_left_cancel₀ u
  rw [er] at line
  linear_combination line

end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail4.Classification
