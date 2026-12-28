import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Average
noncomputable section

open Finset Polynomial
def Bounds (n : ℕ) (c : ℝ) (s : Fin n → Fin n → ℝ) :=
  (∀ i, ∑ j, s i j < 1365) ∧ c * n ^ 2 ≤ ∑ i, ∑ j, s i j

lemma strict {n : ℕ} {c : ℝ} {s : Fin n → Fin n → ℝ} (h : Bounds n c s) (hn : 0 < n) :
    c * n < 1365 := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have a : c * n ^ 2 < ∑ _ : Fin n, (1365:ℝ) :=
    h.2.trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h.1 i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ n by positivity)
  convert a using 1
  ring

/-- Even a constant polynomial realizes the row and total hypotheses
at thirteen, for any choice of arguments, whenever the threshold permits it. -/
theorem certificate :
    (∀ n s, Bounds n 100 s → n ≤ 13) ∧
    (∃ P : ℝ[X], ∀ t : Fin 13 → Fin 13 → ℝ,
      Bounds 13 100 (fun i j => P.eval (t i j))) ∧
    (∀ c : ℝ, (∃ P : ℝ[X], ∀ t : Fin 13 → Fin 13 → ℝ,
      Bounds 13 c (fun i j => P.eval (t i j))) ↔ 13*c < 1365) ∧
    (∀ n s, Bounds n 105 s → n ≤ 12) := by
  refine ⟨?_,⟨C 100, fun _ => by norm_num [Bounds]⟩,?_,?_⟩
  · intro n s h
    by_contra! hn
    have := strict h (by omega)
    have : (14:ℝ) ≤ n := by exact_mod_cast (show 14 ≤ n by omega)
    linarith
  · intro c
    constructor
    · rintro ⟨P,h⟩
      have a := strict (h 0) (by decide)
      norm_num at a
      linarith
    intro h
    refine ⟨C c, fun t => ⟨fun i => ?_, ?_⟩⟩
    · simpa using h
    simp
    linarith
  intro n s h
  by_contra! hn
  have := strict h (by omega)
  have : (13:ℝ) ≤ n := by exact_mod_cast (show 13 ≤ n by omega)
  linarith

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall2.Average
