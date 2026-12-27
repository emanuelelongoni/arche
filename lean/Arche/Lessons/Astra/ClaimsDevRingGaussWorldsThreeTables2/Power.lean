import Arche.Lessons.Rings.GaussianAxes
namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Power

def row (p c r : ℕ) : Prop :=
  p.Prime ∧ (∀ a : ZMod p, a^2 ≠ (c : ZMod p)) ∧
    c^((p-1)/4) % p = r ∧ (r : ZMod p)^2 = -1

theorem certificate :
    row 13 2 8 ∧ row 17 3 13 ∧ row 29 2 12 ∧
    (2^3 = 8 ∧ 8^2 = 64 ∧ 64 = 5*13-1) ∧
    (3^4 = 81 ∧ 81 = 4*17+13 ∧ 13^2 = 169 ∧ 169 = 10*17-1) ∧
    (2^7 = 128 ∧ 128 = 4*29+12 ∧ 12^2 = 144 ∧ 144 = 5*29-1) := by
  unfold row
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Power
