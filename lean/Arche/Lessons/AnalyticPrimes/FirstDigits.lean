import Mathlib

namespace Arche.Lessons.AnalyticPrimes.FirstDigits
open Real Chebyshev Finset Filter Topology
noncomputable section

/-- x.nt.analytic.first-digits.solution, a count increase detects a prime in the half-open interval. -/
theorem interval {x d : ℝ} (hx : 0 < x) (hd : 1 < d) :
    ⌊x⌋₊.primeCounting < ⌊d*x⌋₊.primeCounting ↔
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ d*x := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  constructor
  · intro h
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    have hn' : ⌊x⌋₊ < p := lt_of_not_ge fun h' => hn (Nat.mem_primesLE.mpr ⟨h',hp'⟩)
    exact ⟨p,hp',(Nat.floor_lt hx.le).mp hn',
      (Nat.le_floor_iff (by positivity : 0 ≤ d*x)).mp hle⟩
  · rintro ⟨p,hp,hl,hu⟩
    have hs := Nat.primesLE_mono (Nat.floor_mono (show x ≤ d*x by nlinarith))
    refine card_lt_card ⟨hs, fun h => ?_⟩
    have hm := h ((Nat.mem_primesLE (p := p)).mpr
      ⟨(Nat.le_floor_iff (by positivity : 0 ≤ d*x)).mpr hu, hp⟩)
    exact ((Nat.floor_lt hx.le).mpr hl).not_ge (Nat.mem_primesLE.mp hm).1

end
end Arche.Lessons.AnalyticPrimes.FirstDigits
