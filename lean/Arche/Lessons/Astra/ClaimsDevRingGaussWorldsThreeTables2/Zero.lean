import Arche.Lessons.Rings.GaussianAxes
namespace Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Zero

open Arche.Gauss

def fails (p : ℕ) : Prop :=
  ∃ z w : G, (p : G) ∣ z*w ∧ ¬ (p : G) ∣ z ∧ ¬ (p : G) ∣ w

lemma criterionForProducts {p : ℕ} (hp : p.Prime) :
    fails p ↔ ¬ Prime (p : G) := by
  constructor
  · rintro ⟨z,w,h,a,b⟩ pr
    exact (pr.dvd_or_dvd h).elim a b
  · intro h
    by_contra he
    apply h
    refine ⟨by exact_mod_cast hp.ne_zero, mt (castUnit p).mp hp.ne_one, ?_⟩
    intro z w hd
    by_contra hn
    exact he ⟨z,w,hd,fun a => hn (.inl a),fun b => hn (.inr b)⟩

theorem certificate :
    (∀ p : ℕ, p.Prime →
      (fails p ↔ ∃ a : ZMod p, a^2 = -1) ∧ (fails p ↔ p = 2 ∨ p%4 = 1)) ∧
    (fails 2 ∧ ¬ fails 11 ∧ ¬ fails 19 ∧ fails 29 ∧ fails 37 ∧ ¬ fails 43) ∧
    (11%4 = 3 ∧ 19%4 = 3 ∧ 43%4 = 3 ∧ 29%4 = 1 ∧ 37%4 = 1) ∧
    (12^2 + 1 = 145 ∧ 145 = 5 * 29 ∧ 6^2 + 1 = 37) := by
  have modTest {p : ℕ} (hp : p.Prime) : fails p ↔ p = 2 ∨ p%4 = 1 := by
    rw [criterionForProducts hp, integer hp]
    rcases hp.eq_two_or_odd with rfl|h <;> omega
  refine ⟨fun p hp => ⟨?_,modTest hp⟩,?_,by decide,by decide⟩
  · rw [criterionForProducts hp, noRoot hp]
    push Not
    simp only [← eq_neg_iff_add_eq_zero]
  · rw [modTest (by decide : Nat.Prime 2), modTest (by decide : Nat.Prime 11),
      modTest (by decide : Nat.Prime 19), modTest (by decide : Nat.Prime 29),
      modTest (by decide : Nat.Prime 37), modTest (by decide : Nat.Prime 43)]
    decide

end Arche.Lessons.Astra.ClaimsDevRingGaussWorldsThreeTables2.Zero
