import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Drills.Items.Commuting

open Subgroup

/-!
Certificates for the drills of `library/drills/dev.grp.actions.orbit-counting.commuting.yaml`.

The set of ordered pairs `(x, y)` with `xy = yx` is `{p : G × G // p.1 * p.2 = p.2 * p.1}`. Mathlib's
`commProb G` is the number of these pairs divided by `|G|²`, which is the chance that two elements
commute that are chosen independently and each with the same chance. The elements that commute with
`x` form `centralizer {x}`, and `ConjClasses G` is the set of the conjugacy classes. The points
`1, 2, 3, …` of a drill are `0, 1, 2, …` here.
-/

/-! ### General facts -/

section General

variable {G : Type*} [Group G]

/-- The number of commuting pairs is the number of classes times the order. -/
theorem pairs_eq (G : Type*) [Group G] :
    Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Nat.card (ConjClasses G) * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

/-- The commuting pairs, sorted by the first member. -/
theorem pairs_by_rows [Fintype G] :
    Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} =
      ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
  rw [← Nat.card_sigma]
  refine Nat.card_congr ⟨fun p => ⟨p.val.1, p.val.2, ?_⟩, fun q => ⟨(q.1, q.2), ?_⟩, fun _ => rfl,
    fun _ => rfl⟩
  · exact mem_centralizer_singleton_iff.mpr p.property.symm
  · exact (mem_centralizer_singleton_iff.mp q.2.property).symm

/-- The row of `x` is full exactly if `x` is in the centre. -/
theorem centralizer_eq_top (x : G) : centralizer ({x} : Set G) = ⊤ ↔ x ∈ center G := by
  rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff, SetLike.mem_coe]

/-- The elements that commute with `x` are the elements of the centraliser. -/
theorem card_row (x : G) :
    Nat.card {y : G // x * y = y * x} = Nat.card (centralizer ({x} : Set G)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h => mem_centralizer_singleton_iff.mpr h.symm,
      fun h => (mem_centralizer_singleton_iff.mp h).symm⟩)

/-- The row of a central element has `|G|` marks. -/
theorem card_row_center {x : G} (hx : x ∈ center G) :
    Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  rw [(centralizer_eq_top x).mpr hx, card_top]

/-- The row of any other element has at most `|G| / 2` marks. -/
theorem card_row_other [Finite G] {x : G} (hx : x ∉ center G) :
    2 * Nat.card (centralizer ({x} : Set G)) ≤ Nat.card G := by
  have h := one_lt_index_of_ne_top (mt (centralizer_eq_top x).mp hx)
  rw [← card_mul_index (centralizer ({x} : Set G)), mul_comm]
  exact Nat.mul_le_mul_left _ h

/-- If the group is not abelian, its centre has at most a quarter of the elements. -/
theorem card_center [Finite G] (h : ¬ ∀ a b : G, a * b = b * a) :
    4 * Nat.card (center G) ≤ Nat.card G := by
  have not_cyclic : ¬ IsCyclic (G ⧸ center G) := fun _ =>
    h (isMulCommutative_of_isCyclic_quotient_center_self (G := G)).is_comm.comm
  have four : 4 ≤ (center G).index := by
    by_contra hlt
    have pos : 0 < (center G).index := Nat.card_pos
    apply not_cyclic
    have hc : Nat.card (G ⧸ center G) = (center G).index := rfl
    have : (center G).index = 1 ∨ (center G).index = 2 ∨ (center G).index = 3 := by omega
    rcases this with e | e | e
    · have := (Nat.card_eq_one_iff_unique.mp (hc.trans e)).1
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact isCyclic_of_prime_card (hc.trans e)
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact isCyclic_of_prime_card (hc.trans e)
  rw [← card_mul_index (center G), mul_comm]
  exact Nat.mul_le_mul_left _ four

/-- At most five eighths of all pairs commute, if the group is not abelian. -/
theorem five_eighths [Finite G] (h : ¬ ∀ a b : G, a * b = b * a) : commProb G ≤ 5 / 8 := by
  classical
  have := Fintype.ofFinite G
  have rows : 2 * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤
      Nat.card G * Nat.card G + Nat.card (center G) * Nat.card G := by
    rw [pairs_by_rows, Finset.mul_sum]
    calc ∑ x : G, 2 * Nat.card (centralizer ({x} : Set G))
        ≤ ∑ x : G, (Nat.card G + if x ∈ center G then Nat.card G else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ center G
          · rw [ite_eq_left hx, card_row_center hx, two_mul]
          · rw [ite_eq_right hx, add_zero]
            exact card_row_other hx
      _ = Nat.card G * Nat.card G + Nat.card (center G) * Nat.card G := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Nat.card_eq_fintype_card,
            ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have quarter := Nat.mul_le_mul_right (Nat.card G) (card_center h)
  have bound : 8 * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤
      5 * (Nat.card G * Nat.card G) := by
    rw [mul_assoc] at quarter
    omega
  have pos : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := by
    have : (0 : ℚ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    positivity
  have cast : (8 : ℚ) * Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} ≤
      5 * (Nat.card G * Nat.card G) := by exact_mod_cast bound
  rw [commProb_def, div_le_iff₀ pos]
  change (Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} : ℚ) ≤ _
  linarith

/-- The size of the class of `x` times the number of elements that commute with `x` is the order. -/
theorem class_mul_centralizer [Finite G] (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (centralizer ({x} : Set G)) = Nat.card G := by
  have e : Nat.card (centralizer ({x} : Set G)) =
      Nat.card (MulAction.stabilizer (ConjAct G) x) := by
    rw [ConjAct.stabilizer_eq_centralizer]
    rfl
  rw [← ConjAct.orbit_eq_carrier_conjClasses,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x), e, mul_comm]
  exact card_mul_index (MulAction.stabilizer (ConjAct G) x)

end General

/-! ### From classes to pairs -/

/-- The classes of the permutations of a finite set are the possible lengths of the cycles, that is
the partitions of the number of its points. -/
theorem classes_perm (α : Type*) [Fintype α] [DecidableEq α] :
    Nat.card (ConjClasses (Equiv.Perm α)) = Fintype.card (Fintype.card α).Partition := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun σ : Equiv.Perm α => σ.partition)
      fun _ _ h => Equiv.Perm.partition_eq_of_isConj.mp h) ⟨?_, fun p => ?_⟩)
  · rintro ⟨σ⟩ ⟨τ⟩ h
    exact Quotient.sound (Equiv.Perm.partition_eq_of_isConj.mpr h)
  · have split : (p.parts.filter fun n => 2 ≤ n).sum + (p.parts.filter fun n => ¬ 2 ≤ n).sum =
        Fintype.card α := by
      rw [← Multiset.sum_add, Multiset.filter_add_not]
      exact p.parts_sum
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := α)
      (m := p.parts.filter fun n => 2 ≤ n)).mpr
        ⟨by omega, fun a ha => (Multiset.mem_filter.mp ha).2⟩
    refine ⟨Quotient.mk _ σ, ?_⟩
    -- the parts that are left are all `1`, one for each point that `σ` leaves alone
    have ones : p.parts.filter (fun n => ¬ 2 ≤ n) =
        Multiset.replicate (Multiset.card (p.parts.filter fun n => ¬ 2 ≤ n)) 1 :=
      Multiset.eq_replicate_card.mpr fun b hb => by
        have h1 := p.parts_pos (Multiset.mem_filter.mp hb).1
        have h2 := (Multiset.mem_filter.mp hb).2
        omega
    have count : (p.parts.filter fun n => ¬ 2 ≤ n).sum =
        Multiset.card (p.parts.filter fun n => ¬ 2 ≤ n) := by
      conv_lhs => rw [ones]
      rw [Multiset.sum_replicate, smul_eq_mul, mul_one]
    have moved : σ.supportFinset.card = (p.parts.filter fun n => 2 ≤ n).sum := by
      rw [← hσ, Equiv.Perm.sum_cycleType]
    have rest : Fintype.card α - σ.supportFinset.card =
        Multiset.card (p.parts.filter fun n => ¬ 2 ≤ n) := by omega
    apply Nat.Partition.ext
    change σ.partition.parts = p.parts
    rw [Equiv.Perm.parts_partition, hσ, rest, ← ones,
      Multiset.filter_add_not]

/-- All lists of at most `f` positive numbers, without regard to their order, with a sum that is at most
`n`: the empty list, or a first number `k + 1` and then such a list for what is left. -/
def lists : ℕ → ℕ → Finset (Multiset ℕ)
  | 0, _ => {0}
  | f + 1, n => insert 0 ((Finset.range n).biUnion fun k =>
      (lists f (n - (k + 1))).image fun s => (k + 1) ::ₘ s)

/-- Every list of at most `f` positive numbers occurs. -/
theorem mem_lists (s : Multiset ℕ) : ∀ f : ℕ, Multiset.card s ≤ f → (∀ i ∈ s, 0 < i) →
    s ∈ lists f s.sum := by
  induction s using Multiset.induction with
  | empty => intro f _ _; cases f <;> simp [lists]
  | cons a t ih =>
    intro f hf hpos
    rw [Multiset.card_cons] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a t)
    have ht := ih f (by omega) fun i hi => hpos i (Multiset.mem_cons_of_mem hi)
    rw [lists, Multiset.sum_cons]
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a - 1, ?_, ?_⟩)
    · exact Finset.mem_range.mpr (by omega)
    · rw [Nat.sub_add_cancel ha, Nat.add_sub_cancel_left]
      exact Finset.mem_image_of_mem _ ht

/-- The ways to write `n` as a sum of positive numbers, without regard to their order. -/
theorem partitions_eq (n : ℕ) :
    Finset.univ.image (fun p : Nat.Partition n => p.parts) =
      (lists n n).filter fun s => s.sum = n ∧ ∀ i ∈ s, 0 < i := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨p, rfl⟩
    have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
    have few : Multiset.card p.parts ≤ n := by
      have := Multiset.card_nsmul_le_sum (a := 1) hpos
      rwa [p.parts_sum, smul_eq_mul, mul_one] at this
    have := mem_lists p.parts n few hpos
    rw [p.parts_sum] at this
    exact ⟨this, p.parts_sum, hpos⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨s, fun hi => h2 _ hi, h1⟩, rfl⟩

/-- Their number. -/
theorem card_partitions (n : ℕ) : Fintype.card (Nat.Partition n) =
    ((lists n n).filter fun s => s.sum = n ∧ ∀ i ∈ s, 0 < i).card := by
  rw [← partitions_eq, Finset.card_image_of_injective _ fun _ _ => Nat.Partition.ext,
    Finset.card_univ]

/-- Drill `dev.grp.actions.orbit-counting.commuting/pairs-that-commute`. The numbers of ordered pairs
with `xy = yx` are `120` for the permutations of four points, `840` for those of five points, and `100`
for the residues modulo `10` under addition. The reasons follow: the number of pairs is the number of
classes times the order; two permutations are conjugate exactly if their cycles have the same lengths;
the lengths for four points are the five lists that the drill names; so there are `5` classes and `24`
elements, and for five points `7` classes and `120` elements. -/
theorem pairs_that_commute :
    (Nat.card {p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) // p.1 * p.2 = p.2 * p.1} = 120 ∧
      Nat.card {p : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 5) // p.1 * p.2 = p.2 * p.1} = 840 ∧
      Nat.card {p : ZMod 10 × ZMod 10 // p.1 + p.2 = p.2 + p.1} = 100) ∧
    (∀ (G : Type*) [Group G],
      Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = Nat.card (ConjClasses G) * Nat.card G) ∧
    (∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      IsConj σ τ ↔ σ.partition.parts = τ.partition.parts) ∧
    (Finset.univ.image (fun p : Nat.Partition 4 => p.parts) =
      {{1, 1, 1, 1}, {2, 1, 1}, {2, 2}, {3, 1}, {4}}) ∧
    (Nat.card (ConjClasses (Equiv.Perm (Fin 4))) = 5 ∧ Nat.card (Equiv.Perm (Fin 4)) = 24 ∧
      Fintype.card (Nat.Partition 5) = 7 ∧
      Nat.card (ConjClasses (Equiv.Perm (Fin 5))) = 7 ∧ Nat.card (Equiv.Perm (Fin 5)) = 120) := by
  have c4 : Nat.card (ConjClasses (Equiv.Perm (Fin 4))) = 5 := by
    rw [classes_perm, Fintype.card_fin, card_partitions]; decide +kernel
  have c5 : Nat.card (ConjClasses (Equiv.Perm (Fin 5))) = 7 := by
    rw [classes_perm, Fintype.card_fin, card_partitions]; decide +kernel
  have o4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have o5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  refine ⟨⟨by rw [pairs_eq, c4, o4], by rw [pairs_eq, c5, o5], ?_⟩, fun G _ => pairs_eq G,
    fun n σ τ => ?_, by rw [partitions_eq]; decide +kernel, c4, o4,
    by rw [card_partitions]; decide +kernel, c5, o5⟩
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p : ZMod 10 × ZMod 10 => add_comm p.1 p.2),
      Nat.card_prod, Nat.card_zmod]
  · rw [Equiv.Perm.partition_eq_of_isConj, Nat.Partition.ext_iff]

/-! ### Use the bound -/

/-- Among the permutations of three points the chance is `3/6 = 1/2`. -/
theorem chance_S3 : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧ commProb (Equiv.Perm (Fin 3)) = 1 / 2 := by
  have c : Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 := by
    rw [classes_perm, Fintype.card_fin, card_partitions]; decide +kernel
  have o : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  exact ⟨c, o, by rw [commProb_def', c, o]; norm_num⟩

/-- For the eight symmetries of a square the chance is `40/64 = 5/8`. -/
theorem chance_D4 : commProb (DihedralGroup 4) = 5 / 8 := by
  have c : Nat.card {p : DihedralGroup 4 × DihedralGroup 4 // Commute p.1 p.2} = 40 := by
    change Nat.card {p : DihedralGroup 4 × DihedralGroup 4 // p.1 * p.2 = p.2 * p.1} = 40
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  rw [commProb_def, c, DihedralGroup.nat_card]
  norm_num

/-- Drill `dev.grp.actions.orbit-counting.commuting/possible-chances`. The chances `1`, `1/2` and `5/8`
occur, and `2/3` and `3/4` do not occur for any finite group. The second part gives the reasons: the
chance is `1` for every abelian group and at most `5/8` for every other finite group, it is
`3/6 = 1/2` for the permutations of three points and `5/8` for the symmetries of a square, and `2/3` and
`3/4` lie strictly between `5/8` and `1`. -/
theorem possible_chances :
    ((∃ (G : Type) (_ : Group G), Finite G ∧ commProb G = 1) ∧
      (∃ (G : Type) (_ : Group G), Finite G ∧ commProb G = 1 / 2) ∧
      (∃ (G : Type) (_ : Group G), Finite G ∧ commProb G = 5 / 8) ∧
      (∀ (G : Type*) [Group G] [Finite G], commProb G ≠ 2 / 3) ∧
      (∀ (G : Type*) [Group G] [Finite G], commProb G ≠ 3 / 4)) ∧
    (∀ (G : Type*) [Group G] [Finite G],
      ((∀ a b : G, a * b = b * a) → commProb G = 1) ∧
      ((¬ ∀ a b : G, a * b = b * a) → commProb G ≤ 5 / 8)) ∧
    ((Nat.card (ConjClasses (Equiv.Perm (Fin 3))) = 3 ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
        commProb (Equiv.Perm (Fin 3)) = 1 / 2) ∧
      commProb (DihedralGroup 4) = 5 / 8) ∧
    ((5 / 8 : ℚ) < 2 / 3 ∧ (2 / 3 : ℚ) < 1 ∧ (5 / 8 : ℚ) < 3 / 4 ∧ (3 / 4 : ℚ) < 1) := by
  refine ⟨⟨⟨Unit, inferInstance, inferInstance, commProb_eq_one_iff.mpr ⟨⟨fun _ _ => rfl⟩⟩⟩,
    ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, chance_S3.2.2⟩,
    ⟨DihedralGroup 4, inferInstance, inferInstance, chance_D4⟩, fun G _ _ h => ?_,
    fun G _ _ h => ?_⟩, fun G _ _ => ⟨fun h => commProb_eq_one_iff.mpr ⟨⟨h⟩⟩, five_eighths⟩,
    ⟨chance_S3, chance_D4⟩, by norm_num⟩
  · by_cases hG : ∀ a b : G, a * b = b * a
    · rw [commProb_eq_one_iff.mpr ⟨⟨hG⟩⟩] at h
      norm_num at h
    · have := five_eighths hG
      rw [h] at this
      norm_num at this
  · by_cases hG : ∀ a b : G, a * b = b * a
    · rw [commProb_eq_one_iff.mpr ⟨⟨hG⟩⟩] at h
      norm_num at h
    · have := five_eighths hG
      rw [h] at this
      norm_num at this

/-- Triples of residues modulo `3`, for an example of a group with `27` elements. -/
@[ext] structure Triple where
  /-- The first entry. -/
  a : ZMod 3
  /-- The second entry. -/
  b : ZMod 3
  /-- The third entry. -/
  c : ZMod 3
  deriving DecidableEq

/-- There are finitely many triples. -/
instance : Fintype Triple :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    ⟨fun p => ⟨p.1, p.2.1, p.2.2⟩, fun t => (t.a, t.b, t.c), fun _ => rfl, fun _ => rfl⟩

/-- `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`. -/
instance : Group Triple where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := Triple.ext (add_assoc _ _ _) (add_assoc _ _ _) (by
    change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
      x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
    ring)
  one_mul x := Triple.ext (zero_add _) (zero_add _) (by
    change 0 + x.c + 0 * x.b = x.c
    ring)
  mul_one x := Triple.ext (add_zero _) (add_zero _) (by
    change x.c + 0 + x.a * 0 = x.c
    ring)
  inv_mul_cancel x := Triple.ext (neg_add_cancel _) (neg_add_cancel _) (by
    change -x.c + x.a * x.b + x.c + -x.a * x.b = 0
    ring)

/-- The triples are an example of a group with `27` elements whose centre has `3`. -/
theorem triple : Nat.card Triple = 27 ∧ (¬ ∀ a b : Triple, a * b = b * a) ∧
    Nat.card (center Triple) = 3 := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide, by decide, ?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun z : Triple => mem_center_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- Drill `dev.grp.actions.orbit-counting.commuting/twenty-seven-elements`. In every group with `27`
elements that is not abelian and whose centre has `3` elements, exactly `9` elements commute with a given
element outside the centre, `297` ordered pairs satisfy `xy = yx`, there are `11` conjugacy classes, and
the chance is `11/27`. The elements of the centre commute with all `27`. The last part says that there is
such a group. -/
theorem twenty_seven_elements :
    (∀ (G : Type*) [Group G], Nat.card G = 27 → (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (center G) = 3 →
      ((∀ x : G, x ∉ center G → Nat.card {y : G // x * y = y * x} = 9) ∧
        Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 297 ∧ Nat.card (ConjClasses G) = 11) ∧
      (∀ x : G, x ∈ center G → Nat.card {y : G // x * y = y * x} = 27) ∧
      commProb G = 11 / 27) ∧
    (3 * 27 + 24 * 9 = 297 ∧ 297 / 27 = 11) ∧
    ∃ (G : Type) (_ : Group G), Nat.card G = 27 ∧ (¬ ∀ a b : G, a * b = b * a) ∧
      Nat.card (center G) = 3 := by
  classical
  refine ⟨fun G _ hG hab hZ => ?_, by decide, Triple, inferInstance, triple⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite G
    have nine (x : G) (hx : x ∉ center G) : Nat.card (centralizer ({x} : Set G)) = 9 := by
      have half := card_row_other hx
      have dvd : Nat.card (centralizer ({x} : Set G)) ∣ 27 := hG ▸ card_subgroup_dvd_card _
      have more : Nat.card (center G) < Nat.card (centralizer ({x} : Set G)) := by
        apply Set.Finite.card_lt_card (Set.toFinite _)
        refine ⟨center_le_centralizer _, fun h => hx (h ?_)⟩
        exact mem_centralizer_singleton_iff.mpr rfl
      rw [hG] at half
      rw [hZ] at more
      generalize Nat.card (centralizer ({x} : Set G)) = c at *
      have : c ≤ 13 := by omega
      interval_cases c <;> first | rfl | (exfalso; revert dvd; decide)
    have pairs : Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1} = 297 := by
      rw [pairs_by_rows]
      calc ∑ x : G, Nat.card (centralizer ({x} : Set G))
          = ∑ x : G, (9 + if x ∈ center G then 18 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : x ∈ center G
            · rw [ite_eq_left hx, card_row_center hx, hG]
            · rw [ite_eq_right hx, nine x hx]
        _ = 297 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, ← Nat.card_eq_fintype_card,
              ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hG]
            change 27 * 9 + Nat.card (center G) * 18 = 297
            rw [hZ]
    have classes : Nat.card (ConjClasses G) = 11 := by
      have := pairs_eq G
      rw [pairs, hG] at this
      omega
    exact ⟨⟨fun x hx => (card_row x).trans (nine x hx), pairs, classes⟩,
      fun x hx => (card_row x).trans ((card_row_center hx).trans hG), by
        rw [commProb_def', classes, hG]; norm_num⟩

/-! ### Sums of fractions -/

/-- The pairs `(c, d)` of positive integers with `c ≤ d` and `1/n = 1/c + 1/d`. -/
def Ways (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ p.1 ≤ p.2 ∧ (1 / n : ℚ) = 1 / p.1 + 1 / p.2}

/-- The first fraction is less than the sum and at least half of it, so `n < c ≤ 2n`; and the equation
is `cd = n(c + d)`. -/
theorem ways_iff {n : ℕ} (hn : 0 < n) (c d : ℕ) :
    (c, d) ∈ Ways n ↔ c ≤ d ∧ n < c ∧ c ≤ 2 * n ∧ c * d = n * (c + d) := by
  constructor
  · rintro ⟨hc, hcd, h⟩
    simp only at hc hcd h
    have hd : 0 < d := hc.trans_le hcd
    have key : c * d = n * (c + d) := by
      have hn' : (n : ℚ) ≠ 0 := by positivity
      have hc' : (c : ℚ) ≠ 0 := by positivity
      have hd' : (d : ℚ) ≠ 0 := by positivity
      field_simp at h
      have h' : (c * d : ℚ) = n * (c + d) := by linarith
      exact_mod_cast h'
    refine ⟨hcd, ?_, ?_, key⟩
    · by_contra hlt
      have := Nat.mul_le_mul_right d (not_lt.mp hlt)
      have pos := Nat.mul_pos hn hc
      rw [key, mul_add] at this
      omega
    · apply Nat.le_of_mul_le_mul_right _ hd
      rw [key, mul_comm 2 n, mul_assoc]
      exact Nat.mul_le_mul_left n (by omega)
  · rintro ⟨hcd, hnc, -, h⟩
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    refine ⟨hc, hcd, ?_⟩
    have h' : (c * d : ℚ) = n * (c + d) := by exact_mod_cast h
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hc' : (c : ℚ) ≠ 0 := by positivity
    have hd' : (d : ℚ) ≠ 0 := by positivity
    simp only
    field_simp
    linarith

theorem ways_four : Ways 4 = {(5, 20), (6, 12), (8, 8)} := by
  ext ⟨c, d⟩
  rw [ways_iff (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    interval_cases c <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem ways_six : Ways 6 = {(7, 42), (8, 24), (9, 18), (10, 15), (12, 12)} := by
  ext ⟨c, d⟩
  rw [ways_iff (by decide)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    interval_cases c <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- Drill `dev.grp.actions.orbit-counting.commuting/two-fractions`. There are `3` ways to write `1/4` as
`1/c + 1/d` with positive integers `c ≤ d`, and the largest `d` is `20`. For `1/6` there are `5` ways, and
the largest `d` is `42`. The pairs are those of the explanation, `1/c` is less than the sum and at least
half of it, and so `c` is one of `5, …, 8` and one of `7, …, 12`. -/
theorem two_fractions :
    ((Ways 4).ncard = 3 ∧ IsGreatest {d | ∃ c, (c, d) ∈ Ways 4} 20 ∧
      (Ways 6).ncard = 5 ∧ IsGreatest {d | ∃ c, (c, d) ∈ Ways 6} 42) ∧
    (Ways 4 = {(5, 20), (6, 12), (8, 8)} ∧
      Ways 6 = {(7, 42), (8, 24), (9, 18), (10, 15), (12, 12)}) ∧
    (∀ n : ℕ, 0 < n → ∀ c d : ℕ, (c, d) ∈ Ways n →
      (1 / c : ℚ) < 1 / n ∧ 1 / 2 * (1 / n : ℚ) ≤ 1 / c ∧ n < c ∧ c ≤ 2 * n) := by
  have e4 : Ways 4 = ↑({(5, 20), (6, 12), (8, 8)} : Finset (ℕ × ℕ)) := by
    rw [ways_four]; push_cast; rfl
  have e6 : Ways 6 =
      ↑({(7, 42), (8, 24), (9, 18), (10, 15), (12, 12)} : Finset (ℕ × ℕ)) := by
    rw [ways_six]; push_cast; rfl
  refine ⟨⟨?_, ⟨⟨5, ?_⟩, ?_⟩, ?_, ⟨⟨7, ?_⟩, ?_⟩⟩, ⟨ways_four, ways_six⟩, fun n hn c d h => ?_⟩
  · rw [e4, Set.ncard_coe_finset]; decide
  · rw [ways_four]; simp
  · rintro d ⟨c, h⟩
    rw [ways_four] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega
  · rw [e6, Set.ncard_coe_finset]; decide
  · rw [ways_six]; simp
  · rintro d ⟨c, h⟩
    rw [ways_six] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    omega
  · obtain ⟨-, h1, h2, -⟩ := (ways_iff hn c d).mp h
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have h1' : (n : ℚ) < c := by exact_mod_cast h1
    have h2' : (c : ℚ) ≤ 2 * n := by exact_mod_cast h2
    refine ⟨one_div_lt_one_div_of_lt hn' h1', ?_, h1, h2⟩
    have hc' : (0 : ℚ) < c := hn'.trans h1'
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le hc' h2'

/-! ### Classes and chances -/

/-- One element from each conjugacy class of the even permutations of four points: two cycles of length
three, a product of two swaps, and the identity. -/
def fromA4 : Fin 4 → alternatingGroup (Fin 4) :=
  ![⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, 1]

/-- Drill `dev.grp.actions.orbit-counting.commuting/read-the-denominators`. Let `x 0, …, x 3` be one
element from each conjugacy class of a finite group, and let the numbers of the elements that commute with
them be `3, 3, 4, 12`. Then the group has `12` elements, the largest class has `4`, and exactly one element
commutes with all others. The classes have `4, 4, 3, 1` elements, and the element that commutes with all is
`e`. The even permutations of four points are such a group. -/
theorem read_the_denominators :
    (∀ (G : Type*) [Group G] [Finite G] (x : Fin 4 → G), (∀ g : G, ∃! i, IsConj (x i) g) →
      (∀ i, Nat.card {y : G // x i * y = y * x i} = ![3, 3, 4, 12] i) →
      (Nat.card G = 12 ∧
        ((∃ C : ConjClasses G, Nat.card C.carrier = 4) ∧
          ∀ C : ConjClasses G, Nat.card C.carrier ≤ 4) ∧
        Nat.card {z : G // ∀ y, z * y = y * z} = 1) ∧
      (∀ i, Nat.card (ConjClasses.mk (x i)).carrier = ![4, 4, 3, 1] i) ∧
      (∀ z : G, (∀ y, z * y = y * z) ↔ z = 1) ∧
      ∀ z : G, (∀ y, z * y = y * z) ↔ Nat.card {y : G // z * y = y * z} = 12) ∧
    ((∀ g : alternatingGroup (Fin 4), ∃! i, IsConj (fromA4 i) g) ∧
      ∀ i, Nat.card {y : alternatingGroup (Fin 4) // fromA4 i * y = y * fromA4 i} =
        ![3, 3, 4, 12] i) := by
  constructor
  · intro G _ _ x hx hc
    have central {z : G} (hz : ∀ y, z * y = y * z) : ∃ i, x i = z := by
      obtain ⟨i, hi, -⟩ := hx z
      obtain ⟨c, h⟩ := isConj_iff.mp hi
      exact ⟨i, by rw [← mul_left_inj c⁻¹, ← mul_right_inj c, ← mul_assoc, h, ← mul_assoc,
        ← hz c, mul_assoc, mul_inv_cancel, mul_one]⟩
    have full {z : G} (hz : ∀ y, z * y = y * z) :
        Nat.card {y : G // z * y = y * z} = Nat.card G :=
      Nat.card_congr (Equiv.subtypeUnivEquiv hz)
    have order : Nat.card G = 12 := by
      obtain ⟨i, hi⟩ := central (z := 1) fun y => by rw [one_mul, mul_one]
      have h1 := hc i
      rw [hi, full fun y => by rw [one_mul, mul_one]] at h1
      have h2 : Nat.card {y : G // x 3 * y = y * x 3} ≤ Nat.card G := Finite.card_subtype_le _
      rw [hc 3] at h2
      fin_cases i <;> simp at h1 h2 <;> omega
    have third {z : G} (hz : ∀ y, z * y = y * z) : z = x 3 := by
      obtain ⟨i, rfl⟩ := central hz
      have h := (full hz).symm.trans (hc i)
      rw [order] at h
      fin_cases i <;> simp at h ⊢
    have three : x 3 = 1 := (third fun y => by rw [one_mul, mul_one]).symm
    have centre (z : G) : (∀ y, z * y = y * z) ↔ z = 1 :=
      ⟨fun hz => (third hz).trans three, fun h y => by rw [h, one_mul, mul_one]⟩
    have sizes (i : Fin 4) : Nat.card (ConjClasses.mk (x i)).carrier = ![4, 4, 3, 1] i := by
      have h := class_mul_centralizer (x i)
      have e : Nat.card (centralizer ({x i} : Set G)) = ![3, 3, 4, 12] i := by
        rw [← hc i, card_row]
      rw [e, order] at h
      fin_cases i <;> simp at h ⊢ <;> omega
    refine ⟨⟨order, ⟨⟨_, sizes 0⟩, fun C => ?_⟩, ?_⟩, sizes, centre, fun z => ⟨fun hz =>
      (full hz).trans order, fun h y => ?_⟩⟩
    · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      obtain ⟨i, hi, -⟩ := hx g
      rw [← ConjClasses.mk_eq_mk_iff_isConj.mpr hi, sizes i]
      fin_cases i <;> simp
    · rw [Nat.card_congr (Equiv.subtypeEquivRight centre), Nat.card_unique]
    · by_contra hy
      have : Nat.card {y : G // z * y = y * z} < Nat.card G := Finite.card_subtype_lt hy
      omega
  · constructor
    · intro g
      have : ∀ g : alternatingGroup (Fin 4), ∃ i, IsConj (fromA4 i) g ∧
          ∀ j, IsConj (fromA4 j) g → j = i := by decide +kernel
      exact this g
    · intro i
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      revert i
      decide +kernel

/-- The pairs `(g, a)` of a permutation of three points and a residue modulo `n`. Residues are added, which
Lean writes as a product in `Multiplicative (ZMod n)`. -/
abbrev PairGroup (n : ℕ) := Equiv.Perm (Fin 3) × Multiplicative (ZMod n)

/-- Two pairs commute exactly if their first entries do. -/
theorem pair_commute (n : ℕ) (p q : PairGroup n) : p * q = q * p ↔ p.1 * q.1 = q.1 * p.1 := by
  rw [Prod.ext_iff]
  exact and_iff_left (mul_comm p.2 q.2)

/-- The group of the pairs has `6n` elements, `3n` classes and the chance `1/2`. -/
theorem pair_group (n : ℕ) (hn : 0 < n) : Finite (PairGroup n) ∧ Nat.card (PairGroup n) = 6 * n ∧
    commProb (PairGroup n) = 1 / 2 ∧ Nat.card (ConjClasses (PairGroup n)) = 3 * n := by
  have : NeZero n := ⟨hn.ne'⟩
  have order : Nat.card (PairGroup n) = 6 * n := by
    rw [Nat.card_prod, chance_S3.2.1]
    exact congrArg (6 * ·) (Nat.card_zmod n)
  have chance : commProb (PairGroup n) = 1 / 2 := by
    rw [commProb_prod, chance_S3.2.2, commProb_eq_one_iff.mpr ⟨⟨mul_comm⟩⟩, mul_one]
  refine ⟨inferInstance, order, chance, ?_⟩
  have h := commProb_def' (PairGroup n)
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  rw [chance, order, eq_div_iff (by positivity)] at h
  push_cast at h
  have : (Nat.card (ConjClasses (PairGroup n)) : ℚ) = 3 * n := by linarith
  exact_mod_cast this

/-- Drill `dev.grp.actions.orbit-counting.commuting/same-chance-many-groups`. No finite list of groups
contains, up to isomorphism, every finite group in which two elements commute with probability `1/2`. For
every positive `n` the pairs `(g, a)` of a permutation of three points and a residue modulo `n` form such
a group. Two pairs commute exactly if their first entries do, and the group has `6n` elements and `3n`
classes. -/
theorem same_chance_many_groups :
    (¬ ∃ (k : ℕ) (L : Fin k → Type) (_ : ∀ i, Group (L i)), ∀ (G : Type) [Group G] [Finite G],
      commProb G = 1 / 2 → ∃ i, Nonempty (G ≃* L i)) ∧
    commProb (Equiv.Perm (Fin 3)) = 1 / 2 ∧
    ∀ n : ℕ, 0 < n →
      (∀ p q : PairGroup n, p * q = q * p ↔ p.1 * q.1 = q.1 * p.1) ∧
      Finite (PairGroup n) ∧ Nat.card (PairGroup n) = 6 * n ∧ commProb (PairGroup n) = 1 / 2 ∧
      Nat.card (ConjClasses (PairGroup n)) = 3 * n := by
  refine ⟨?_, chance_S3.2.2, fun n hn => ⟨pair_commute n, pair_group n hn⟩⟩
  rintro ⟨k, L, _, h⟩
  obtain ⟨fin, order, chance, -⟩ := pair_group (∑ i, Nat.card (L i) + 1) (Nat.succ_pos _)
  obtain ⟨i, ⟨e⟩⟩ := h _ chance
  have h1 := Nat.card_congr e.toEquiv
  have h2 : Nat.card (L i) ≤ ∑ i, Nat.card (L i) :=
    Finset.single_le_sum (f := fun i => Nat.card (L i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [order] at h1
  omega

end Arche.Drills.Items.Commuting
