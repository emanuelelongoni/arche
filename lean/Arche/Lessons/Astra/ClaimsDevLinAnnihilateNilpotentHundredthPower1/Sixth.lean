import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinAnnihilateNilpotentHundredthPower1.Sixth
open Matrix

def reduce := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)

theorem evenTriple : ∀ a b c : ZMod 8, reduce a = 0 → reduce b = 0 → reduce c = 0 →
    a * b * c = 0 := by decide +kernel

theorem certificate :
    (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 8), (∃ k : ℕ, 1 ≤ k ∧ A^k = 0) → A^6 = 0) ∧
    (!![0,1;2,0] : Matrix (Fin 2) (Fin 2) (ZMod 8))^5 ≠ 0 := by
  constructor
  · rintro A ⟨k,_,hk⟩
    let f : Module.End (ZMod 2) (Fin 2 → ZMod 2) := toLinAlgEquiv' (reduce.mapMatrix A)
    have hf : f^k = 0 := by
      unfold f
      rw [← map_pow, ← map_pow, hk, map_zero, map_zero]
    have h := Module.End.ker_pow_le_ker_pow_finrank f k
    rw [LinearMap.ker_eq_top.mpr hf, top_le_iff, LinearMap.ker_eq_top] at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    have hs : reduce.mapMatrix (A^2) = 0 := by
      apply toLinAlgEquiv'.injective
      rw [map_pow, map_pow, map_zero]
      exact h
    have he (i j : Fin 2) : reduce ((A^2) i j) = 0 := congrFun (congrFun hs i) j
    rw [show 6 = 2*3 by decide, pow_mul, pow_succ, pow_two]
    ext i j
    simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro r _
    exact evenTriple _ _ _ (he i r) (he r l) (he l j)
  · intro h
    have he := congrFun (congrFun h 0) 1
    exact (by decide +kernel :
      ((!![0,1;2,0] : Matrix (Fin 2) (Fin 2) (ZMod 8))^5) 0 1 ≠ 0) he

end Arche.Lessons.Astra.ClaimsDevLinAnnihilateNilpotentHundredthPower1.Sixth
