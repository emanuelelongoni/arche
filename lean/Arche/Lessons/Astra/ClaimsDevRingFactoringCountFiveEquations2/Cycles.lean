import Arche.Lessons.Next.N1Factoring.Unity

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Cycles

open Polynomial Arche.Lessons.Next.N1Factoring.Count Arche.Lessons.Next.N1Factoring.Unity

variable {p n m : ℕ} [Fact p.Prime] [NeZero n]

/-- Row i lists a complete cycle. The factors are indexed by the rows, with
degrees given by the cycle lengths. -/
def Table (p : ℕ) [Fact p.Prime] (n m : ℕ) [NeZero n] (h : p.Coprime n)
    (r : Fin m → ZMod n) (rows : Fin m → Finset (ZMod n)) (deg : Fin m → ℕ) : Prop :=
  (∀ i j, (times h).SameCycle (r i) j ↔ j ∈ rows i) ∧
  (∀ j, ∃! i, j ∈ rows i) ∧
  (factors (X ^ n - 1 : (ZMod p)[X])).ncard = m ∧
  ∃ e : Fin m ≃ factors (X ^ n - 1 : (ZMod p)[X]), ∀ i, (e i).val.natDegree = deg i

theorem verify (h : p.Coprime n)
    (r : Fin m → ZMod n) (rows : Fin m → Finset (ZMod n)) (deg : Fin m → ℕ)
    (d : ℕ) (hd : 0 < d) (hp : (p : ZMod n) ^ d = 1)
    (cycles : ∀ i j, (∃ k : Fin d, (p : ZMod n) ^ k.val * r i = j) ↔ j ∈ rows i)
    (cover : ∀ j, ∃ i, j ∈ rows i)
    (sep : ∀ i l, r i ∈ rows l → i = l)
    (size : ∀ i, (rows i).card = deg i) :
    Table p n m h r rows deg := by
  have hc (i j) : (times h).SameCycle (r i) j ↔ j ∈ rows i := by
    rw [← cycles]
    constructor
    · intro hs
      obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
      rw [times_pow, pow_eq_pow_mod k hp] at hk
      exact ⟨⟨k % d, Nat.mod_lt _ hd⟩, hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, times_pow, hk]⟩
  let f : Fin m → Orbits h := fun i => Quotient.mk _ (r i)
  have bij : Function.Bijective f := by
    constructor
    · intro i l he
      exact sep i l ((hc l _).mp (Quotient.exact he.symm))
    · intro x
      obtain ⟨j, rfl⟩ := Quotient.exists_rep x
      obtain ⟨i, hi⟩ := cover j
      exact ⟨i, Quotient.sound ((hc i j).mpr hi)⟩
  have ht := (Arche.Lessons.Next.N1Factoring.Unity.rootsOfUnity.{0}).1 (ZMod p) n
  rw [ZMod.card] at ht
  obtain ⟨g, hg⟩ := (ht h).2.2.1
  let e := (Equiv.ofBijective f bij).trans g.symm
  refine ⟨hc, fun j => ?_, ?_, e, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := cover j
    refine ⟨i, hi, fun l hl => ?_⟩
    exact sep l i ((hc i _).mp (((hc i j).mpr hi).trans ((hc l j).mpr hl).symm))
  · rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_fin]
  · have hs : elements (f i) = (rows i : Set (ZMod n)) := by
      ext j
      change Quotient.mk _ j = f i ↔ j ∈ rows i
      rw [← hc]
      exact ⟨fun he => Quotient.exact he.symm, fun hj => Quotient.sound hj.symm⟩
    rw [hg, show g (e i) = f i from g.apply_symm_apply _, hs, Set.ncard_coe_finset, size]

theorem five :
    Table 2 5 2 (by decide) ![0, 1] ![{0}, {1, 2, 4, 3}] ![1, 4] := by
  apply verify _ _ _ _ 4 <;> decide

theorem sevenRows :
    Table 2 7 3 (by decide) ![0, 1, 3] ![{0}, {1, 2, 4}, {3, 6, 5}] ![1, 3, 3] := by
  apply verify _ _ _ _ 3 <;> decide

theorem fifteen :
    Table 2 15 5 (by decide) ![0, 5, 1, 3, 7]
      ![{0}, {5, 10}, {1, 2, 4, 8}, {3, 6, 12, 9}, {7, 14, 13, 11}] ![1, 2, 4, 4, 4] := by
  apply verify _ _ _ _ 4 <;> decide

theorem countTheCycles :
    (factors (X ^ 5 - 1 : (ZMod 2)[X])).ncard = 2 ∧
    (factors (X ^ 7 - 1 : (ZMod 2)[X])).ncard = 3 ∧
    (factors (X ^ 15 - 1 : (ZMod 2)[X])).ncard = 5 :=
  ⟨five.2.2.1, sevenRows.2.2.1, fifteen.2.2.1⟩

theorem degreesModuloThree :
    Table 3 8 5 (by decide) ![0, 4, 1, 2, 5]
      ![{0}, {4}, {1, 3}, {2, 6}, {5, 7}] ![1, 1, 2, 2, 2] := by
  apply verify _ _ _ _ 2 <;> decide

/-- A list of degrees, up to arbitrary reordering of the factors. -/
def Degrees {k : ℕ} (v : Fin k → ℕ) : Prop :=
  ∃ e : Fin k ≃ factors (X ^ 8 - 1 : (ZMod 3)[X]), ∀ i, (e i).val.natDegree = v i

theorem degreeChoices :
    ¬ Degrees ![1, 7] ∧ ¬ Degrees ![1, 1, 6] ∧ Degrees ![1, 1, 2, 2, 2] ∧
    ¬ Degrees ![1, 1, 1, 1, 4] ∧ ¬ Degrees ![2, 2, 2, 2] := by
  obtain ⟨e, he⟩ := degreesModuloThree.2.2.2
  have length {k : ℕ} (v : Fin k → ℕ) (h : Degrees v) : k = 5 := by
    obtain ⟨f, _⟩ := h
    simpa using Nat.card_congr (f.trans e.symm)
  refine ⟨fun h => (by decide : 2 ≠ 5) (length _ h),
    fun h => (by decide : 3 ≠ 5) (length _ h), ⟨e, he⟩, ?_,
    fun h => (by decide : 4 ≠ 5) (length _ h)⟩
  rintro ⟨f, hf⟩
  obtain ⟨i, hi⟩ := e.surjective (f 4)
  have noFour : ∀ j : Fin 5, (![1, 1, 2, 2, 2] : Fin 5 → ℕ) j ≠ 4 := by decide
  apply noFour i
  rw [← he, hi, hf]
  rfl

end Arche.Lessons.Astra.ClaimsDevRingFactoringCountFiveEquations2.Cycles
