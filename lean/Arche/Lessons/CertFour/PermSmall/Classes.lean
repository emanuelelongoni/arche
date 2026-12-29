import Mathlib
import Arche.Lessons.CertFour.PermSmall.Shared

/-! The conjugacy classes of `A₃`, `A₄`, `A₅`, `A₆` and `A₇`.

`Table typeA T` says: there is a list of all the conjugacy classes of the group, each occurring
once, whose members have in turn the cycle types and the sizes given by `T`. Cycle types leave out
the fixed points, as in Mathlib: `0` is the type of the identity. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.Classes

open Equiv Equiv.Perm Shared

/-- The even types on at most seven points, found among the submultisets of `parts7`. -/
theorem complete {n : ℕ} (hn : n ≤ 7) (ms : List (Multiset ℕ))
    (h : ∀ m ∈ parts7.powerset, m.sum ≤ n → Even (m.sum + Multiset.card m) → m ∈ ms) :
    ∀ m : Multiset ℕ, m.sum ≤ n → (∀ a ∈ m, 2 ≤ a) → Even (m.sum + Multiset.card m) → m ∈ ms :=
  fun m s two e => h m (le_parts7 m (s.trans hn) two) s e

/-- The types whose parts, fixed points included, are odd and pairwise distinct are `3` for
`n = 3`, `3, 1` for `n = 4`, `5, 1` for `n = 6` and `7` for `n = 7`. In these four degrees exactly
these split. In degree `5`, which is not treated here, the type `5` splits. -/
theorem split_types :
    (∀ m ∈ ([0, {3}] : List (Multiset ℕ)), DistinctOdd 3 m ↔ m = {3}) ∧
    (∀ m ∈ ([0, {2, 2}, {3}] : List (Multiset ℕ)), DistinctOdd 4 m ↔ m = {3}) ∧
    (∀ m ∈ ([0, {2, 2}, {3}, {3, 3}, {4, 2}, {5}] : List (Multiset ℕ)),
      DistinctOdd 6 m ↔ m = {5}) ∧
    ∀ m ∈ ([0, {2, 2}, {3}, {3, 2, 2}, {3, 3}, {4, 2}, {5}, {7}] : List (Multiset ℕ)),
      DistinctOdd 7 m ↔ m = {7} := by decide +kernel

/-- `A₃`. -/
theorem table3 : Table (typeA : A 3 → Multiset ℕ) [(0, 1), ({3}, 1), ({3}, 1)] := by
  have := tableA (n := 3) (by omega) [0, {3}] (by decide) (by decide +kernel)
    (complete (by omega) _ (by decide +kernel))
  rwa [show [0, {3}].flatMap (rowsA 3) = [(0, 1), ({3}, 1), ({3}, 1)] by decide +kernel] at this

/-- `A₄`. -/
theorem table4 : Table (typeA : A 4 → Multiset ℕ) [(0, 1), ({2, 2}, 3), ({3}, 4), ({3}, 4)] :=
  tableA4

/-- `A₅`: the types `1⁵`, `2,2,1`, `3,1,1` do not split and `5` does. -/
theorem table5 : Table (typeA : A 5 → Multiset ℕ)
    [(0, 1), ({2, 2}, 15), ({3}, 20), ({5}, 12), ({5}, 12)] := by
  have := tableA (n := 5) (by omega) [0, {2, 2}, {3}, {5}] (by decide) (by decide +kernel)
    (complete (by omega) _ (by decide +kernel))
  rwa [show [0, {2, 2}, {3}, {5}].flatMap (rowsA 5) =
    [(0, 1), ({2, 2}, 15), ({3}, 20), ({5}, 12), ({5}, 12)] by decide +kernel] at this

/-- `A₆`. -/
theorem table6 : Table (typeA : A 6 → Multiset ℕ)
    [(0, 1), ({2, 2}, 45), ({3}, 40), ({3, 3}, 40), ({4, 2}, 90), ({5}, 72), ({5}, 72)] := by
  have := tableA (n := 6) (by omega) [0, {2, 2}, {3}, {3, 3}, {4, 2}, {5}] (by decide)
    (by decide +kernel) (complete (by omega) _ (by decide +kernel))
  rwa [show [0, {2, 2}, {3}, {3, 3}, {4, 2}, {5}].flatMap (rowsA 6) =
    [(0, 1), ({2, 2}, 45), ({3}, 40), ({3, 3}, 40), ({4, 2}, 90), ({5}, 72), ({5}, 72)] by
      decide +kernel] at this

/-- `A₇`. -/
theorem table7 : Table (typeA : A 7 → Multiset ℕ)
    [(0, 1), ({2, 2}, 105), ({3}, 70), ({3, 2, 2}, 210), ({3, 3}, 280), ({4, 2}, 630),
      ({5}, 504), ({7}, 360), ({7}, 360)] := by
  have := tableA (n := 7) (by omega) [0, {2, 2}, {3}, {3, 2, 2}, {3, 3}, {4, 2}, {5}, {7}]
    (by decide) (by decide +kernel) (complete (by omega) _ (by decide +kernel))
  rwa [show [0, {2, 2}, {3}, {3, 2, 2}, {3, 3}, {4, 2}, {5}, {7}].flatMap (rowsA 7) =
    [(0, 1), ({2, 2}, 105), ({3}, 70), ({3, 2, 2}, 210), ({3, 3}, 280), ({4, 2}, 630),
      ({5}, 504), ({7}, 360), ({7}, 360)] by decide +kernel] at this

theorem card_A (n : ℕ) (hn : 2 ≤ n) : Nat.card (A n) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [nat_card_alternatingGroup, Nat.card_fin]

/-- Certifies `grp.permutations.classes-of-small-an.proof-test-each-even-cycle-type`: the complete
tables of the classes of `A₃`, `A₄`, `A₆` and `A₇`, the numbers of classes and the class
equations. -/
theorem smallAn :
    (Table (typeA : A 3 → Multiset ℕ) [(0, 1), ({3}, 1), ({3}, 1)] ∧
      Nat.card (ConjClasses (A 3)) = 3 ∧ Nat.card (A 3) = 3 ∧ 3 = 1 + 1 + 1) ∧
    (Table (typeA : A 4 → Multiset ℕ) [(0, 1), ({2, 2}, 3), ({3}, 4), ({3}, 4)] ∧
      Nat.card (ConjClasses (A 4)) = 4 ∧ Nat.card (A 4) = 12 ∧ 12 = 1 + 3 + 4 + 4) ∧
    (Table (typeA : A 6 → Multiset ℕ)
        [(0, 1), ({2, 2}, 45), ({3}, 40), ({3, 3}, 40), ({4, 2}, 90), ({5}, 72), ({5}, 72)] ∧
      Nat.card (ConjClasses (A 6)) = 7 ∧ Nat.card (A 6) = 360 ∧
      360 = 1 + 45 + 40 + 40 + 90 + 72 + 72) ∧
    (Table (typeA : A 7 → Multiset ℕ)
        [(0, 1), ({2, 2}, 105), ({3}, 70), ({3, 2, 2}, 210), ({3, 3}, 280), ({4, 2}, 630),
          ({5}, 504), ({7}, 360), ({7}, 360)] ∧
      Nat.card (ConjClasses (A 7)) = 9 ∧ Nat.card (A 7) = 2520 ∧
      2520 = 1 + 105 + 70 + 210 + 280 + 630 + 504 + 360 + 360) :=
  ⟨⟨table3, table3.card, card_A 3 (by omega), rfl⟩, ⟨table4, table4.card, card_A 4 (by omega), rfl⟩,
    ⟨table6, table6.card, card_A 6 (by omega), rfl⟩, ⟨table7, table7.card, card_A 7 (by omega), rfl⟩⟩

/-! ### The powers of a `5`-cycle -/

/-- `x = (1 2 3 4 5)`. -/
def x : A 5 := ⟨c[0, 1, 2, 3, 4], by rw [mem_alternatingGroup]; decide⟩

/-- Every permutation commuting with `x` is even. -/
theorem x_no_odd : ¬ Permutations.ClassSplitting.CommutesWithOdd x.1 := by
  rw [commutesWithOdd_iff, not_not, show x.1.cycleType = {5} by decide +kernel]
  decide

/-- If some odd permutation carries `x` to `y`, then `y` is not in the `A₅`-class of `x`: all the
permutations carrying `x` to `y` have one sign. -/
theorem not_conj {y : A 5} (σ : Perm (Fin 5)) (odd : sign σ = -1) (h : y.1 = σ * x.1 * σ⁻¹) :
    ¬ IsConj x y := by
  intro c
  obtain ⟨g, hg⟩ := isConj_iff.mp c
  have same := (Permutations.ClassSplitting.cosetSigns x.1 y.1 σ h).2 x_no_odd g.1
    (congrArg Subtype.val hg).symm
  rw [mem_alternatingGroup.mp g.2, odd] at same
  exact Permutations.ClassSplitting.signsDiffer same

/-- `g = (2 5)(3 4)`, even. -/
def g : A 5 := ⟨swap 1 4 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩

/-- `σ = (2 3 5 4)`, odd. -/
def σ : Perm (Fin 5) := c[1, 2, 4, 3]

theorem conj4 : IsConj x (x ^ 4) := isConj_iff.mpr ⟨g, by decide +kernel⟩

theorem σ_carries : (x ^ 2).1 = σ * x.1 * σ⁻¹ := by decide +kernel

theorem σg_carries : (x ^ 3).1 = (σ * g.1) * x.1 * (σ * g.1)⁻¹ := by
  -- invert `σ x σ⁻¹ = x²` and replace `x⁻¹` by `g x g⁻¹`
  have h3 : x ^ 3 = (x ^ 2)⁻¹ := by decide +kernel
  have hg : g.1 * x.1 * g.1⁻¹ = x.1⁻¹ := by decide +kernel
  rw [h3, Subgroup.coe_inv, σ_carries]
  calc (σ * x.1 * σ⁻¹)⁻¹ = σ * x.1⁻¹ * σ⁻¹ := by group
    _ = σ * (g.1 * x.1 * g.1⁻¹) * σ⁻¹ := by rw [hg]
    _ = _ := by group

theorem not_conj2 : ¬ IsConj x (x ^ 2) := not_conj σ (by decide) σ_carries
theorem not_conj3 : ¬ IsConj x (x ^ 3) := not_conj (σ * g.1) (by decide +kernel) σg_carries

/-- Certifies `grp.permutations.classes-of-a5.proof-apply-the-criterion-type-by-type`. -/
theorem classesOfA5 :
    Table (typeA : A 5 → Multiset ℕ)
      [(0, 1), ({2, 2}, 15), ({3}, 20), ({5}, 12), ({5}, 12)] ∧
    Nat.card (ConjClasses (A 5)) = 5 ∧ Nat.card (A 5) = 60 ∧ 60 = 1 + 15 + 20 + 12 + 12 ∧
    x⁻¹ = x ^ 4 ∧ IsConj x (x ^ 4) ∧ ¬ IsConj x (x ^ 2) ∧ ¬ IsConj x (x ^ 3) ∧
    ConjClasses.mk x ≠ ConjClasses.mk (x ^ 2) ∧
    (ConjClasses.mk x).carrier.ncard = 12 ∧ (ConjClasses.mk (x ^ 2)).carrier.ncard = 12 ∧
    (ConjClasses.mk x).carrier ∪ (ConjClasses.mk (x ^ 2)).carrier = {y | typeA y = {5}} ∧
    x ^ 4 ∈ (ConjClasses.mk x).carrier ∧ x ^ 3 ∈ (ConjClasses.mk (x ^ 2)).carrier := by
  have ne : ConjClasses.mk x ≠ ConjClasses.mk (x ^ 2) :=
    fun h => not_conj2 (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have ne3 : ConjClasses.mk (x ^ 3) ≠ ConjClasses.mk x :=
    fun h => not_conj3 (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
  have t1 : typeA x = {5} := by decide +kernel
  have t2 : typeA (x ^ 2) = {5} := by decide +kernel
  have t3 : typeA (x ^ 3) = {5} := by decide +kernel
  -- the two rows of type `5`
  obtain ⟨L, nd, all, f⟩ := table5
  obtain ⟨C1, L1, h1, f1, rfl⟩ := List.forall₂_cons_right_iff.mp f
  obtain ⟨C2, L2, h2, f2, rfl⟩ := List.forall₂_cons_right_iff.mp f1
  obtain ⟨C3, L3, h3, f3, rfl⟩ := List.forall₂_cons_right_iff.mp f2
  obtain ⟨C4, L4, h4, f4, rfl⟩ := List.forall₂_cons_right_iff.mp f3
  obtain ⟨C5, L5, h5, f5, rfl⟩ := List.forall₂_cons_right_iff.mp f4
  obtain rfl := List.forall₂_nil_right_iff.mp f5
  have five (y : A 5) (hy : typeA y = {5}) : ConjClasses.mk y = C4 ∨ ConjClasses.mk y = C5 := by
    have m := all (ConjClasses.mk y)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with m | m | m | m | m
    · exact absurd (hy.symm.trans (h1.1 y (m ▸ ConjClasses.mem_carrier_mk))) (by decide)
    · exact absurd (hy.symm.trans (h2.1 y (m ▸ ConjClasses.mem_carrier_mk))) (by decide)
    · exact absurd (hy.symm.trans (h3.1 y (m ▸ ConjClasses.mem_carrier_mk))) (by decide)
    · exact Or.inl m
    · exact Or.inr m
  have two (y : A 5) (hy : typeA y = {5}) :
      ConjClasses.mk y = ConjClasses.mk x ∨ ConjClasses.mk y = ConjClasses.mk (x ^ 2) := by
    rcases five x t1 with a | a <;> rcases five (x ^ 2) t2 with b | b <;>
      rcases five y hy with c | c
    all_goals first
      | exact absurd (a.trans b.symm) ne
      | exact Or.inl (c.trans a.symm)
      | exact Or.inr (c.trans b.symm)
  have size (y : A 5) (hy : typeA y = {5}) : (ConjClasses.mk y).carrier.ncard = 12 := by
    rcases five y hy with c | c
    · rw [c, h4.2]
    · rw [c, h5.2]
  refine ⟨table5, table5.card, card_A 5 (by omega), rfl, by decide +kernel, conj4, not_conj2,
    not_conj3, ne, size x t1, size _ t2, ?_, ?_, ?_⟩
  · ext y
    rw [Set.mem_union, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mem_carrier_iff_mk_eq]
    refine ⟨?_, two y⟩
    rintro (h | h)
    · exact (type_of_mem (ConjClasses.mem_carrier_iff_mk_eq.mpr h)).trans t1
    · exact (type_of_mem (ConjClasses.mem_carrier_iff_mk_eq.mpr h)).trans t2
  · exact ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr conj4.symm)
  · exact ConjClasses.mem_carrier_iff_mk_eq.mpr ((two _ t3).resolve_left ne3)

end Arche.Lessons.CertFour.PermSmall.Classes
