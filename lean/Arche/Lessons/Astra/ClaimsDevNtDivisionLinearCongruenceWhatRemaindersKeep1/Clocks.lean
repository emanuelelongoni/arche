import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevNtDivisionLinearCongruenceWhatRemaindersKeep1.Clocks

def pair (m n x : ℤ) := (x % m, x % n)

theorem certificate (m n : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let d := m.gcd n
    let period := m * n / (d : ℤ)
    (∀ a b : ℤ, (∃ x : ℤ, x ≡ a [ZMOD m] ∧ x ≡ b [ZMOD n]) ↔ a ≡ b [ZMOD d]) ∧
    (∀ a b x : ℤ, x ≡ a [ZMOD m] → x ≡ b [ZMOD n] →
      ∀ y : ℤ, (y ≡ a [ZMOD m] ∧ y ≡ b [ZMOD n]) ↔ period ∣ y - x) ∧
    ((Set.range (pair m n)).ncard : ℤ) = period := by
  intro d period
  have pos : 0 < m.lcm n := Int.lcm_pos (by omega) (by omega)
  have pe : period = (m.lcm n : ℤ) := by
    have prod := congrArg (fun t : ℕ => (t : ℤ)) (Int.gcd_mul_lcm m n)
    simp only [Nat.cast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ m),
      Int.natAbs_of_nonneg (by omega : 0 ≤ n)] at prod
    have hd := Int.gcd_pos_of_ne_zero_left n (by omega : m ≠ 0)
    unfold period d
    rw [← prod, Int.mul_ediv_cancel_left _ (by omega)]
  have same (x y : ℤ) : pair m n x = pair m n y ↔ x ≡ y [ZMOD m.lcm n] := by
    rw [← Int.modEq_and_modEq_iff_modEq_lcm, pair, pair, Prod.mk.injEq]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro a b
    constructor
    · rintro ⟨x,hx,hy⟩
      exact (hx.symm.of_dvd (Int.gcd_dvd_left m n)).trans (hy.of_dvd (Int.gcd_dvd_right m n))
    · intro h
      obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp h
      rw [show (d : ℤ) = _ from Int.gcd_eq_gcd_ab m n] at e
      refine ⟨a + m * (m.gcdA n * k), ?_, ?_⟩
      · exact Int.modEq_iff_dvd.mpr ⟨-(m.gcdA n * k), by ring⟩
      · exact Int.modEq_iff_dvd.mpr ⟨m.gcdB n * k, by linear_combination e⟩
  · intro a b x hx hy y
    rw [pe, ← Int.modEq_iff_dvd, ← Int.modEq_and_modEq_iff_modEq_lcm]
    exact ⟨fun h => ⟨hx.trans h.1.symm, hy.trans h.2.symm⟩,
      fun h => ⟨h.1.symm.trans hx, h.2.symm.trans hy⟩⟩
  · let f (i : Fin (m.lcm n)) := pair m n i.val
    have inj : Function.Injective f := by
      intro i j h
      have e := Int.natCast_modEq_iff.mp ((same _ _).mp h)
      apply Fin.ext
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using e
    have eq : Set.range (pair m n) = Set.range f := by
      ext p
      constructor
      · rintro ⟨x,rfl⟩
        have hp : 0 < (m.lcm n : ℤ) := by exact_mod_cast pos
        have lo := Int.emod_nonneg x hp.ne'
        have hi := Int.emod_lt_of_pos x hp
        refine ⟨⟨(x % (m.lcm n : ℤ)).toNat, by omega⟩, (same _ _).mpr ?_⟩
        simp [Int.ModEq, Int.toNat_of_nonneg lo]
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,rfl⟩
    rw [eq, Set.ncard_range_of_injective inj, Nat.card_fin, pe]

end Arche.Lessons.Astra.ClaimsDevNtDivisionLinearCongruenceWhatRemaindersKeep1.Clocks
