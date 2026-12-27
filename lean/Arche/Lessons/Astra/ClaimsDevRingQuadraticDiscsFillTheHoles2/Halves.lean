import Arche.Lessons.Rings.QuadraticDomains

namespace Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Halves
open Arche.QuadraticDomains

noncomputable def root (n : ℕ) : ℂ := Real.sqrt n * Complex.I
noncomputable def w (n : ℕ) : ℂ := (1 + root n)/2
def RingGrid (n : ℕ) := ∃ S : Subring ℂ, (S : Set ℂ) = spanPair (w n)

lemma root_sq (n : ℕ) : root n ^ 2 = -(n : ℂ) := by
  rw [root,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simp

lemma formula (n : ℕ) : w n ^ 2 = w n - (n+1)/4 := by
  unfold w
  linear_combination root_sq n / 4

lemma criterion (n : ℕ) (hn : 0 < n) : RingGrid n ↔ 4 ∣ n+1 := by
  have h : ¬IsSquare (-(n:ℤ)) := by
    rintro ⟨x,hx⟩
    have := mul_self_nonneg x
    omega
  have e : RingGrid n ↔ formsDomain (w n) :=
    ⟨fun ⟨S,hs⟩ => ⟨S,hs,inferInstance⟩,fun ⟨S,hs,_⟩ => ⟨S,hs⟩⟩
  rw [e,w,halves h (by simpa using root_sq n)]
  omega

theorem may_the_middles_be_added :
    (∀ n, w n ^ 2 = w n - (n+1)/4) ∧
    (∀ n, 0 < n → (RingGrid n ↔ 4 ∣ n+1)) ∧
    ¬RingGrid 5 ∧ RingGrid 7 ∧ ¬RingGrid 9 ∧ RingGrid 15 ∧ ¬RingGrid 17 ∧ RingGrid 19 ∧
    root 9 = 3*Complex.I ∧ w 9 ^ 2 = w 9 - 5/2 := by
  refine ⟨formula, criterion, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [criterion _ (by decide)]; decide
  · rw [criterion _ (by decide)]; decide
  · rw [criterion _ (by decide)]; decide
  · rw [criterion _ (by decide)]; decide
  · rw [criterion _ (by decide)]; decide
  · rw [criterion _ (by decide)]; decide
  · have h : Real.sqrt 9 = 3 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    norm_num [root,h]
  · rw [formula]; norm_num

end Arche.Lessons.Astra.ClaimsDevRingQuadraticDiscsFillTheHoles2.Halves
