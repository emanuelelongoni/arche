import Arche.Lessons.Astra.ClassificationListUpTo1.Powers

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Shared

open Arche.Drills.Items.TwentyAndTwentyEight

noncomputable def roots (G : Type*) [Group G] (d : ℕ) :=
  Nat.card {x : G // x ^ d = 1}

noncomputable def key (G : Type*) [Group G] := (roots G 2, roots G 4, roots G 8)

private theorem splitRoots (G : Type*) [Group G] [Finite G] {d : ℕ} (hd : d ≠ 0) :
    roots G d = ∑ n ∈ d.divisors, count G n := by
  classical
  have := Fintype.ofFinite G
  rw [roots, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (sum_card_orderOf_eq_card_pow_eq_one hd).symm.trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem allRoots (G : Type*) [Group G] [Finite G] (g : Nat.card G = 16) :
    roots G 16 = 16 := by
  refine Eq.trans ?_ g
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun x => by rw [← g, pow_card_eq_one'])

private theorem other (G : Type*) [Group G] [Finite G] (g : Nat.card G = 16)
    (n : ℕ) (hn : ¬ n ∣ 16) : count G n = 0 := by
  have : IsEmpty {x : G // orderOf x = n} := by
    refine ⟨fun x => hn ?_⟩
    rw [← x.property, ← g]
    exact orderOf_dvd_natCard _
  exact Nat.card_of_isEmpty

/-- At order sixteen there are only three informative root counts. Recover each
element count by subtracting the contributions of its proper divisors. -/
theorem same {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (g : Nat.card G = 16) (h : Nat.card H = 16) :
    (∀ n, count G n = count H n) ↔ key G = key H := by
  constructor
  · intro eq
    have r (n : ℕ) : roots G n = roots H n :=
      Arche.Lessons.Astra.ClassificationListUpTo1.Powers.same eq n
    rw [key, key, r, r, r]
  · intro eq
    simp only [key, Prod.mk.injEq] at eq
    have agree (d : ℕ) (hd : d ∣ 16) : roots G d = roots H d := by
      have mem : d ∈ Nat.divisors 16 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
      rw [show Nat.divisors 16 = {1, 2, 4, 8, 16} by decide] at mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl
      · simp [roots]
      · exact eq.1
      · exact eq.2.1
      · exact eq.2.2
      · rw [allRoots G g, allRoots H h]
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n ∣ 16
      · have nz : n ≠ 0 := by rintro rfl; simp at hn
        have e := agree n hn
        rw [splitRoots G nz, splitRoots H nz, ← Nat.insert_self_properDivisors nz,
          Finset.sum_insert Nat.self_notMem_properDivisors,
          Finset.sum_insert Nat.self_notMem_properDivisors,
          Finset.sum_congr rfl fun d hd => ih d (Nat.mem_properDivisors.mp hd).2] at e
        exact Nat.add_right_cancel e
      · rw [other G g n hn, other H h n hn]

end Arche.Lessons.Astra.ClaimsDevGrpClassificationOrderStatisticsCountingOrders1.Shared
