import Mathlib

namespace Arche.Lessons.Cosets.Statements.PowerLandsInFiniteIndex

variable {G : Type*} [Group G]

/-- Source: grp.cosets.power-lands-in-finite-index. The positive return time is the
number of distinct left cosets reached by nonnegative powers, and the integer
return times are its multiples. -/
theorem powerLandsInFiniteIndex (H : Subgroup G) [Finite (G ⧸ H)] (g : G) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ H.index ∧ g ^ k ∈ H) ∧
    g ^ H.index.factorial ∈ H ∧
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ H.index ∧
      (∀ k : ℤ, g ^ k ∈ H ↔ (d : ℤ) ∣ k) ∧
      Nat.card (Set.range fun k : ℕ => (QuotientGroup.mk (g ^ k) : G ⧸ H)) = d) := by
  classical
  let q : G ⧸ H := QuotientGroup.mk (1 : G)
  let d := MulAction.period g q
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  have act (a : G) : a • q = (QuotientGroup.mk a : G ⧸ H) := by
    change (QuotientGroup.mk (a * 1) : G ⧸ H) = _
    rw [mul_one]
  have fixes (a : G) : a • q = q ↔ a ∈ H := by
    rw [act]
    change (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk 1 ↔ _
    simp [QuotientGroup.eq]
  have pos : 0 < d :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (MulAction.injective g) q)
  have leIndex : d ≤ H.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact Function.minimalPeriod_le_card
  have rangeCard : Nat.card (Set.range fun k : ℕ => (QuotientGroup.mk (g ^ k) : G ⧸ H)) = d := by
    let f : ℕ → G ⧸ H := fun k => QuotientGroup.mk (g ^ k)
    let e : Fin d → Set.range f := fun i => ⟨f i, ⟨i, rfl⟩⟩
    have iterate (k : ℕ) : (g • ·)^[k] q = f k :=
      (smul_iterate_apply g k q).trans (act (g ^ k))
    have inj : Function.Injective e := by
      intro i j eq
      apply Fin.ext
      apply Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt
      exact (iterate i).trans ((congrArg Subtype.val eq).trans (iterate j).symm)
    have onto : Function.Surjective e := by
      rintro ⟨_, k, rfl⟩
      refine ⟨⟨k % d, Nat.mod_lt _ pos⟩, Subtype.ext ?_⟩
      change f (k % d) = f k
      rw [← iterate, ← iterate]
      exact Function.iterate_mod_minimalPeriod_eq
    rw [← Nat.card_congr (Equiv.ofBijective e ⟨inj, onto⟩), Nat.card_fin]
  exact ⟨⟨d, pos, leIndex, (fixes _).mp (MulAction.pow_period_smul g q)⟩,
    (fixes _).mp (MulAction.pow_smul_eq_iff_period_dvd.mpr (Nat.dvd_factorial pos leIndex)),
    d, pos, leIndex, fun k => (fixes _).symm.trans MulAction.zpow_smul_eq_iff_period_dvd, rangeCard⟩

end Arche.Lessons.Cosets.Statements.PowerLandsInFiniteIndex
