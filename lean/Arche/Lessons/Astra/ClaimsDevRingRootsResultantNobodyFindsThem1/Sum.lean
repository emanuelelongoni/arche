import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Sum

open Polynomial
noncomputable section

def f : ℂ[X] := X ^ 2 - 2
def g (c : ℂ) : ℂ[X] := (C c - X) ^ 3 - (C c - X) - 1
def A (c : ℂ) := c ^ 3 + 5 * c - 1
def B (c : ℂ) := 3 * c ^ 2 + 1
def equation : ℤ[X] := (X ^ 3 + 5 * X - 1) ^ 2 - 2 * (3 * X ^ 2 + 1) ^ 2

lemma remainder (c : ℂ) : g c %ₘ f = C (A c) - C (B c) * X := by
  have hm : f.Monic := by unfold f; monicity!
  apply (div_modByMonic_unique (3 * C c - X) _ hm _).2
  constructor
  · simp only [A, B, f, g, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat]
    ring
  · apply degree_lt_degree
    rw [show f.natDegree = 2 by unfold f; compute_degree!]
    compute_degree!

private lemma rootF (x : ℂ) : f.IsRoot x ↔ x ^ 2 = 2 := by
  simp [IsRoot, f, sub_eq_zero]

private lemma value (c x : ℂ) (hx : x ^ 2 = 2) : eval x (g c) = A c - B c * x := by
  have h := (rootF x).mpr hx
  rw [← modByMonic_add_div (g c) f, eval_add, eval_mul, h.eq_zero, zero_mul, add_zero,
    remainder, eval_sub, eval_C, eval_mul, eval_C, eval_X]

private lemma product (c x : ℂ) (hx : x ^ 2 = 2) :
    eval x (g c) * eval (-x) (g c) = A c ^ 2 - 2 * B c ^ 2 := by
  rw [value c x hx, value c (-x) (by rwa [neg_sq])]
  linear_combination -(B c) ^ 2 * hx

private lemma criterion (c : ℂ) :
    A c ^ 2 = 2 * B c ^ 2 ↔ ∃ x, f.IsRoot x ∧ (g c).IsRoot x := by
  constructor
  · intro h
    let x := (Real.sqrt 2 : ℂ)
    have hx : x ^ 2 = 2 := by
      unfold x; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hz := product c x hx
    rw [h, sub_self, mul_eq_zero] at hz
    rcases hz with hp | hn
    · exact ⟨x, (rootF _).mpr hx, hp⟩
    · exact ⟨-x, (rootF _).mpr (by rwa [neg_sq]), hn⟩
  · rintro ⟨x, hf, hg⟩
    rw [← sub_eq_zero, ← product c x ((rootF _).mp hf), hg.eq_zero, zero_mul]

private lemma determinant (c : ℂ) : f.resultant (g c) = A c ^ 2 - 2 * B c ^ 2 := by
  let x := (Real.sqrt 2 : ℂ)
  have hx : x ^ 2 = 2 := by unfold x; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have he : f = (X - C x) * (X - C (-x)) := by
    have hh := congrArg (C : ℂ →+* ℂ[X]) hx
    rw [map_pow, map_ofNat] at hh
    rw [f, map_neg]
    linear_combination hh
  rw [he, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    resultant_mul_left _ _ _ _ le_rfl, natDegree_X_sub_C, natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ le_rfl, resultant_X_sub_C_left _ _ _ le_rfl, product _ _ hx]

theorem sumOfRoots :
    (∀ c : ℂ, g c %ₘ f = C (A c) - C (B c) * X) ∧
    (∀ a b : ℂ, a ^ 2 = 2 → b ^ 3 - b - 1 = 0 →
      f.IsRoot a ∧ (g (a + b)).IsRoot a ∧ A (a + b) ^ 2 = 2 * B (a + b) ^ 2) ∧
    (∀ c : ℂ, A c ^ 2 = 2 * B c ^ 2 ↔ ∃ x, f.IsRoot x ∧ (g c).IsRoot x) ∧
    equation.Monic ∧ equation.natDegree = 6 ∧
    (∀ c : ℂ, aeval c equation = A c ^ 2 - 2 * B c ^ 2) ∧
    (∀ c : ℂ, f.resultant (g c) = A c ^ 2 - 2 * B c ^ 2) := by
  refine ⟨remainder, ?_, criterion, ?_, ?_, ?_, determinant⟩
  · intro a b ha hb
    have hg : (g (a + b)).IsRoot a := by simpa [IsRoot, g] using hb
    exact ⟨(rootF a).mpr ha, hg, (criterion _).mpr ⟨a, (rootF a).mpr ha, hg⟩⟩
  · unfold equation; monicity!
  · unfold equation; compute_degree!
  · intro c
    simp [equation, A, B, map_ofNat]

end
end Arche.Lessons.Astra.ClaimsDevRingRootsResultantNobodyFindsThem1.Sum
