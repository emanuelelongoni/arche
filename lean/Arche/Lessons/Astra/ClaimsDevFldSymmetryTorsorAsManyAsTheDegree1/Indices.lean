import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Indices

/-- Euler's theorem provides a positive return time. -/
theorem back (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) : ∃ j : ℕ, 0 < j ∧ 2^j % n = 1 :=
  ⟨n.totient, Nat.totient_pos.mpr (by omega),
    Nat.pow_totient_mod_eq_one (by omega) ho.coprime_two_left⟩

/-- Up to sign, the first six powers suffice for each of the seven odd moduli. -/
private theorem table : ∀ n : Fin 16, 3 ≤ n.val → n.val % 2 = 1 →
    ∀ k : Fin 8, 1 ≤ k.val → k.val ≤ n.val/2 → Nat.Coprime k.val n.val →
      ∃ j : Fin 6, 2^j.val % n.val = k.val ∨ 2^j.val % n.val = n.val - k.val := by
  decide

theorem small (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) (hu : n ≤ 15) (k : ℕ)
    (hk : 1 ≤ k) (hb : k ≤ n/2) (hc : Nat.Coprime k n) :
    ∃ j : ℕ, 2^j % n = k ∨ 2^j % n = n-k := by
  obtain ⟨j,hj⟩ := table ⟨n,by omega⟩ hn (Nat.odd_iff.mp ho) ⟨k,by omega⟩ hk hb hc
  exact ⟨j.val,hj⟩

end Arche.Lessons.Astra.ClaimsDevFldSymmetryTorsorAsManyAsTheDegree1.Indices
