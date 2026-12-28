import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Odds
noncomputable section

def invariant {Y : Type*} (F : ℝ → ℝ → ℝ → ℝ → Y) :=
  ∀ a b c d t : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 < t →
    F a b c d = F (t*a) (t*b) c d ∧ F a b c d = F a b (t*c) (t*d) ∧
    F a b c d = F (t*a) b (t*c) d ∧ F a b c d = F a (t*b) c (t*d)

theorem onlyOdds {Y : Type*} (F : ℝ → ℝ → ℝ → ℝ → Y) (h : invariant F)
    (a b c d A B C D : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (e : a*d/(b*c) = A*D/(B*C)) : F a b c d = F A B C D := by
  have canon : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d →
      F a b c d = F (a*d/(b*c)) 1 1 1 := by
    intro x y z w hx hy hz hw
    rw [(h x y z w y⁻¹ hx hy hz hw (by positivity)).1, inv_mul_cancel₀ hy.ne',
      (h _ 1 z w w⁻¹ (by positivity) one_pos hz hw (by positivity)).2.1,
      inv_mul_cancel₀ hw.ne',
      (h _ 1 _ 1 (w/z) (by positivity) one_pos (by positivity) one_pos (by positivity)).2.2.1]
    congr 1 <;> field_simp
  rw [canon a b c d ha hb hc hd, canon A B C D hA hB hC hD, e]

theorem circles {n : ℕ} (hn : 1 ≤ n) (o : Fin n → Fin n → ℝ)
    (pos : ∀ i j, i ≠ j → 0 < o i j) (inv : ∀ i j, i ≠ j → o i j * o j i = 1) :
    (∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ ∀ i j, i ≠ j → o i j = r i / r j) ↔
    ∀ i j k, i ≠ j → j ≠ k → k ≠ i → o i j * o j k * o k i = 1 := by
  constructor
  · rintro ⟨r,h,e⟩ i j k a b c
    rw [e i j a, e j k b, e k i c]
    have := h i
    have := h j
    have := h k
    field_simp
  · intro tri
    let k : Fin n := ⟨0,hn⟩
    refine ⟨fun i => if i = k then 1 else o i k, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact one_pos
      · exact pos _ _ ‹_›
    intro i j a
    by_cases b : j = k
    · subst j
      simp [a]
    dsimp only
    rw [ite_eq_right b, eq_div_iff (pos j k b).ne']
    split
    · subst i
      exact inv _ _ a
    · exact mul_right_cancel₀ (pos k i (Ne.symm ‹i ≠ k›)).ne'
        ((tri i j k a b (Ne.symm ‹i ≠ k›)).trans (inv i k ‹i ≠ k›).symm)

end
end Arche.Lessons.Astra.ClaimsChanceAsAnswer1.Odds
