import Arche.Lessons.Next.N1Factoring.Capelli
import Mathlib.Analysis.Complex.Basic

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Root

open Polynomial Arche.Lessons.Next.N1Factoring.Quartic Arche.Lessons.Next.N1Factoring.Capelli

def InSquare (β : ℂ) := ∃ x y : ℚ, ((x : ℂ) + y * β)^2 = β

private theorem criterion (a : ℚ) (ha : ∀ t : ℚ, t^2 ≠ a) (β : ℂ) (hb : β^2 = a) :
    InSquare β ↔ ∃ x : ℚ, x ≠ 0 ∧ a = -4*x^4 := by
  constructor
  · rintro ⟨x,y,h⟩
    let u := x^2 + a*y^2
    let v := 1 - 2*x*y
    have hu : (u : ℂ) = v * β := by
      unfold u v
      push_cast
      linear_combination h - (y:ℂ)^2 * hb
    have hv : v = 0 := by
      by_contra hn
      apply ha (u/v)
      have hh : ((u/v : ℚ) : ℂ) = β := by
        rw [Rat.cast_div, hu, mul_comm, mul_div_cancel_right₀ _ (by exact_mod_cast hn)]
      exact_mod_cast (show ((↑(u/v : ℚ) : ℂ))^2 = a by rw [hh,hb])
    rw [hv] at hu
    have hu' : u = 0 := by simpa using hu
    unfold u at hu'
    unfold v at hv
    refine ⟨x, fun hx => by simp [hx] at hv, ?_⟩
    linear_combination 4*x^2*hu' + a*(1+2*x*y)*hv
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x, 1/(2*x), ?_⟩
    push_cast at hb ⊢
    have h : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    field_simp
    linear_combination hb

theorem root :
    (∀ a : ℚ, (∀ t : ℚ, t^2 ≠ a) → ∀ β : ℂ, β^2 = a →
      (InSquare β ↔ ∃ x : ℚ, x ≠ 0 ∧ a = -4*x^4)) ∧
    ∀ β : ℂ, (β^2 = -1 → ¬ InSquare β) ∧ (β^2 = -4 → InSquare β) ∧
      (β^2 = -16 → ¬ InSquare β) ∧ (β^2 = -1/4 → InSquare β) ∧
      (β^2 = 2 → ¬ InSquare β) := by
  refine ⟨criterion, fun β => ⟨?_,?_,?_,?_,?_⟩⟩
  · intro h hs
    obtain ⟨x,_,hx⟩ := (criterion (-1) (fun t => by nlinarith [sq_nonneg t]) β
      (by norm_num; exact h)).mp hs
    exact rat_two (2*x) (by nlinarith [sq_nonneg x])
  · intro h
    exact (criterion (-4) (fun t => by nlinarith [sq_nonneg t]) β
      (by norm_num; exact h)).mpr ⟨1, by norm_num, by norm_num⟩
  · intro h hs
    obtain ⟨x,_,hx⟩ := (criterion (-16) (fun t => by nlinarith [sq_nonneg t]) β
      (by norm_num; exact h)).mp hs
    exact rat_two x (by nlinarith [sq_nonneg x])
  · intro h
    exact (criterion (-1/4) (fun t => by nlinarith [sq_nonneg t]) β
      (by push_cast; exact h)).mpr ⟨1/2, by norm_num, by norm_num⟩
  · intro h hs
    obtain ⟨x,_,hx⟩ := (criterion 2 rat_two β (by norm_num; exact h)).mp hs
    nlinarith [show 0 ≤ x^4 by positivity]

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour2.Root
