import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.actions.class-equation.conjugating-itself`. The points
`1, 2, 3, 4` are `0, 1, 2, 3` here, and permutations are composed from right to left. -/

set_option autoImplicit false

open Equiv

namespace Arche.Drills.Items.ConjugatingItself

/-- The permutations of four points. -/
abbrev S4 := Perm (Fin 4)

/-! ### Conjugates and what commutes -/

/-- The set of the conjugates `gxg⁻¹` of `x`. -/
def conjugates {G : Type*} [Group G] (x : G) : Set G := {y | ∃ g, g * x * g⁻¹ = y}

/-- The subgroup of all elements that commute with `x`. -/
def commuting {G : Type*} [Group G] (x : G) : Subgroup G where
  carrier := {g | g * x = x * g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change a * b * x = x * (a * b)
    rw [mul_assoc, show b * x = x * b from hb, ← mul_assoc, show a * x = x * a from ha, mul_assoc]
  inv_mem' := by
    intro a ha
    change a⁻¹ * x = x * a⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, show a * x = x * a from ha, mul_inv_cancel_right]

theorem mem_commuting {G : Type*} [Group G] {x g : G} : g ∈ commuting x ↔ g * x = x * g := Iff.rfl

/-- The number of conjugates of `x` is the index of what commutes with `x`. -/
theorem card_conjugates {G : Type*} [Group G] (x : G) :
    Nat.card (conjugates x) = (commuting x).index := by
  refine Nat.card_congr (Equiv.ofBijective (fun q : G ⧸ commuting x =>
    Quotient.liftOn' q (fun g => (⟨g * x * g⁻¹, g, rfl⟩ : conjugates x)) ?_) ⟨?_, ?_⟩).symm
  · intro a b h
    have h := mem_commuting.1 (QuotientGroup.leftRel_apply.1 h)
    apply Subtype.ext
    change a * x * a⁻¹ = b * x * b⁻¹
    rw [eq_mul_inv_iff_mul_eq, mul_assoc a x, mul_assoc a, mul_assoc x, ← h]; group
  · intro a b
    induction a using QuotientGroup.induction_on with | _ a
    induction b using QuotientGroup.induction_on with | _ b
    intro h
    have h : a * x * a⁻¹ = b * x * b⁻¹ := congrArg Subtype.val h
    rw [QuotientGroup.eq, mem_commuting]
    rw [eq_mul_inv_iff_mul_eq] at h
    rw [mul_assoc, ← h]; group
  · rintro ⟨_, g, rfl⟩
    exact ⟨(g : G ⧸ commuting x), rfl⟩

/-- The conjugates times what commutes gives the order of the group. -/
theorem conjugates_mul_commuting {G : Type*} [Group G] (x : G) :
    Nat.card (conjugates x) * Nat.card (commuting x) = Nat.card G := by
  rw [card_conjugates, Subgroup.index_mul_card]

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/find-the-translator`. For exactly three `g`
in `S₄` is `g(1 2 3)g⁻¹ = (1 4 2)`: `(2 4 3)`, `(1 2)(3 4)` and `(1 4 3)`, which are the options 0, 2
and 4. With `(2 3 4)` the conjugate is `(1 3 4)`, and with `(3 4)` it is `(1 2 4)`, the inverse of
`(1 4 2)`. In general `g(a b c)g⁻¹ = (g(a) g(b) g(c))`, where `(a b c)` is written as `(a b)(b c)`. -/
theorem find_the_translator :
    (∀ g : S4, g * c[0, 1, 2] * g⁻¹ = c[0, 3, 1] ↔
      g = c[1, 3, 2] ∨ g = c[0, 1] * c[2, 3] ∨ g = c[0, 3, 2]) ∧
    ((c[1, 2, 3] : S4) * c[0, 1, 2] * c[1, 2, 3]⁻¹ = c[0, 2, 3] ∧
      (c[0, 2, 3] : S4) ≠ c[0, 3, 1]) ∧
    ((c[2, 3] : S4) * c[0, 1, 2] * c[2, 3]⁻¹ = c[0, 1, 3] ∧ (c[0, 1, 3] : S4) ≠ c[0, 3, 1] ∧
      (c[0, 1, 3] : S4) = c[0, 3, 1]⁻¹) ∧
    (Finset.univ.filter fun g : S4 => g * c[0, 1, 2] * g⁻¹ = c[0, 3, 1]).card = 3 ∧
    ((c[0, 3, 1] : S4) = c[3, 1, 0] ∧ (c[0, 3, 1] : S4) = c[1, 0, 3]) ∧
    ((∀ i : Fin 3, (c[1, 3, 2] : S4) (![0, 1, 2] i) = ![0, 3, 1] i) ∧
      (∀ i : Fin 3, (c[0, 3, 2] : S4) (![0, 1, 2] i) = ![3, 1, 0] i) ∧
      ∀ i : Fin 3, (c[0, 1] * c[2, 3] : S4) (![0, 1, 2] i) = ![1, 0, 3] i) ∧
    (∀ (α : Type*) [DecidableEq α] (g : Perm α) (a b c : α),
      g * (swap a b * swap b c) * g⁻¹ = swap (g a) (g b) * swap (g b) (g c)) ∧
    ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      (swap a b * swap b c) a = b ∧ (swap a b * swap b c) b = c ∧ (swap a b * swap b c) c = a := by
  refine ⟨by decide +kernel, by decide, by decide, by decide +kernel, by decide, by decide, ?_,
    by decide⟩
  intro α _ g a b c
  rw [swap_apply_apply, swap_apply_apply]; group

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/how-many-commute`. In `S₄` the numbers of
permutations that commute with `(1 2)`, `(1 2)(3 4)`, `(1 2 3)` and `(1 2 3 4)` are 4, 8, 3 and 4. In
`S₄`, as in every finite symmetric group, two permutations are conjugate exactly when they have the same
cycle lengths; there are 6, 3, 8 and 6 conjugates; and in every group the number of conjugates of `x`
times the number of elements that commute with `x` is the order. What commutes with `(1 2 3)` or with
`(1 2 3 4)` is a power of it, and for the other two this is not so. -/
theorem how_many_commute :
    (Nat.card S4 = 24 ∧ Nat.card (commuting (c[0, 1] : S4)) = 4 ∧
      Nat.card (commuting (c[0, 1] * c[2, 3] : S4)) = 8 ∧
      Nat.card (commuting (c[0, 1, 2] : S4)) = 3 ∧
      Nat.card (commuting (c[0, 1, 2, 3] : S4)) = 4) ∧
    (Nat.card (conjugates (c[0, 1] : S4)) = 6 ∧
      Nat.card (conjugates (c[0, 1] * c[2, 3] : S4)) = 3 ∧
      Nat.card (conjugates (c[0, 1, 2] : S4)) = 8 ∧
      Nat.card (conjugates (c[0, 1, 2, 3] : S4)) = 6) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (x y : Perm α),
      y ∈ conjugates x ↔ x.cycleType = y.cycleType) ∧
    (∀ (G : Type*) [Group G] (x : G),
      Nat.card (conjugates x) * Nat.card (commuting x) = Nat.card G) ∧
    ((commuting (c[0, 1, 2] : S4) = Subgroup.zpowers c[0, 1, 2]) ∧
      (commuting (c[0, 1, 2, 3] : S4) = Subgroup.zpowers c[0, 1, 2, 3]) ∧
      (commuting (c[0, 1] : S4) ≠ Subgroup.zpowers c[0, 1]) ∧
      commuting (c[0, 1] * c[2, 3] : S4) ≠ Subgroup.zpowers (c[0, 1] * c[2, 3])) := by
  have h24 : Nat.card S4 = 24 := by rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
  have key : ∀ (x : S4) (n : ℕ), (Finset.univ.filter fun g : S4 => g * x = x * g).card = n →
      Nat.card (commuting x) = n := by
    intro x n h
    rw [← h]
    exact Nat.subtype_card _ fun g => by rw [Finset.mem_filter_univ, mem_commuting]
  have c1 := key c[0, 1] 4 (by decide +kernel)
  have c2 := key (c[0, 1] * c[2, 3]) 8 (by decide +kernel)
  have c3 := key c[0, 1, 2] 3 (by decide +kernel)
  have c4 := key c[0, 1, 2, 3] 4 (by decide +kernel)
  have k : ∀ (x : S4) (m n : ℕ), Nat.card (commuting x) = n → 0 < n → m * n = 24 →
      Nat.card (conjugates x) = m := by
    intro x m n h hn e
    have := conjugates_mul_commuting x
    rw [h, h24, ← e] at this
    exact Nat.eq_of_mul_eq_mul_right hn this
  have le : ∀ x : S4, Subgroup.zpowers x ≤ commuting x := fun x =>
    (Subgroup.zpowers_le).2 rfl
  have pw : ∀ (x : S4) (n : ℕ), orderOf x = n → Nat.card (commuting x) = n →
      commuting x = Subgroup.zpowers x := fun x n h1 h2 =>
    (Subgroup.eq_of_le_of_card_ge (le x) (by rw [h2, Nat.card_zpowers, h1])).symm
  have npw : ∀ (x : S4) (n : ℕ), orderOf x = 2 → Nat.card (commuting x) = n → n ≠ 2 →
      commuting x ≠ Subgroup.zpowers x := fun x n h1 h2 h3 e => h3 (by
    rw [← h2, e, Nat.card_zpowers, h1])
  refine ⟨⟨h24, c1, c2, c3, c4⟩, ⟨k _ _ _ c1 (by decide) rfl, k _ _ _ c2 (by decide) rfl,
    k _ _ _ c3 (by decide) rfl, k _ _ _ c4 (by decide) rfl⟩, ?_, fun G _ x =>
    conjugates_mul_commuting x, pw _ 3 ?_ c3, pw _ 4 ?_ c4, npw _ _ ?_ c1 (by decide),
    npw _ _ ?_ c2 (by decide)⟩
  · intro α _ _ x y
    rw [← Perm.isConj_iff_cycleType_eq, isConj_iff]; rfl
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime (by decide) (by decide)

/-! ### Whole classes -/

/-- The conjugacy class of `a`, as a finite set. -/
def cl {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a : G) : Finset G :=
  Finset.univ.image fun g : G => g * a * g⁻¹

/-- The conjugacy classes of a finite group. -/
def classes (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset (Finset G) :=
  Finset.univ.image cl

/-- The list of the sizes of all conjugacy classes, each class counted once. -/
def classSizes (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Multiset ℕ :=
  (classes G).val.map Finset.card

section Classes

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem mem_cl {a b : G} : b ∈ cl a ↔ ∃ g, g * a * g⁻¹ = b := by simp [cl]

theorem self_mem_cl (a : G) : a ∈ cl a := mem_cl.2 ⟨1, by simp⟩

theorem cl_eq {a b : G} (h : b ∈ cl a) : cl b = cl a := by
  obtain ⟨g, rfl⟩ := mem_cl.1 h
  ext c
  rw [mem_cl, mem_cl]
  exact ⟨fun ⟨k, e⟩ => ⟨k * g, by rw [← e]; group⟩, fun ⟨k, e⟩ => ⟨k * g⁻¹, by rw [← e]; group⟩⟩

theorem cl_one : cl (1 : G) = {1} := by
  ext b; simp [mem_cl, eq_comm]

open Classical in
/-- The order of a normal subgroup is the sum of the sizes of the classes that lie in it. -/
theorem card_normal (N : Subgroup G) (hN : N.Normal) :
    Nat.card N = ∑ t ∈ (classes G).filter (fun t : Finset G => (t : Set G) ⊆ N), t.card := by
  rw [← Finset.card_biUnion (t := fun t => t)]
  · refine Nat.subtype_card _ fun x => ?_
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨t, ⟨-, h⟩, hx⟩
      exact h hx
    · intro hx
      refine ⟨cl x, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), fun y hy => ?_⟩, self_mem_cl x⟩
      obtain ⟨g, rfl⟩ := mem_cl.1 hy
      exact hN.conj_mem x hx g
  · intro s hs t ht hst
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hs).1
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ht).1
    exact Finset.disjoint_left.2 fun x h1 h2 => hst ((cl_eq h1).symm.trans (cl_eq h2))

end Classes

/-- The number `n` passes both tests for the class sizes 1, 3, 6, 6, 8: it divides 24, and it is the 1 of
the class of `e` plus a sum of some of the other sizes. -/
def Passes (n : ℕ) : Prop := n ∣ 24 ∧ ∃ s ≤ ({3, 6, 6, 8} : Multiset ℕ), n = 1 + s.sum

theorem passes_iff (n : ℕ) : Passes n ↔ n = 1 ∨ n = 4 ∨ n = 12 ∨ n = 24 := by
  have h : ∀ s ∈ ({3, 6, 6, 8} : Multiset ℕ).powerset, 1 + s.sum ∣ 24 →
      1 + s.sum = 1 ∨ 1 + s.sum = 4 ∨ 1 + s.sum = 12 ∨ 1 + s.sum = 24 := by decide +kernel
  constructor
  · rintro ⟨h1, s, h2, rfl⟩
    exact h s (Multiset.mem_powerset.2 h2) h1
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 0, by decide, rfl⟩
    · exact ⟨by decide, {3}, by decide, rfl⟩
    · exact ⟨by decide, {3, 8}, by decide, rfl⟩
    · exact ⟨by decide, {3, 6, 6, 8}, le_rfl, rfl⟩

open Classical in
/-- In a group with the given class sizes the order of every normal subgroup passes both tests. -/
theorem passes_of_normal {G : Type*} [Group G] [Fintype G] [DecidableEq G] (h24 : Nat.card G = 24)
    (h : classSizes G = {1, 3, 6, 6, 8}) (N : Subgroup G) (hN : N.Normal) : Passes (Nat.card N) := by
  refine ⟨h24 ▸ N.card_subgroup_dvd_card, ?_⟩
  set T := (classes G).filter (fun t : Finset G => (t : Set G) ⊆ N) with hT
  have m1 : ({1} : Finset G) ∈ classes G :=
    cl_one (G := G) ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have m2 : ({1} : Finset G) ∈ T := by
    rw [hT, Finset.mem_filter]
    exact ⟨m1, by simp⟩
  refine ⟨(T.erase {1}).val.map Finset.card, ?_, ?_⟩
  · have e : (1 : ℕ) ::ₘ ((classes G).erase {1}).val.map Finset.card = 1 ::ₘ {3, 6, 6, 8} := by
      change _ = ({1, 3, 6, 6, 8} : Multiset ℕ)
      rw [← h, classSizes]
      conv_rhs => rw [← Finset.insert_erase m1, Finset.insert_val_of_notMem (Finset.notMem_erase _ _)]
      simp
    rw [← (Multiset.cons_inj_right 1).1 e]
    exact Multiset.map_le_map (Finset.val_le_iff.2 (Finset.erase_subset_erase _ (Finset.filter_subset _ _)))
  · rw [card_normal N hN, ← hT, ← Finset.add_sum_erase _ _ m2]
    rfl

/-- The identity and the three products of two swaps, as a finite set. -/
def fourSet : Finset S4 := {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}

/-- The subgroup of `S₄` that consists of `e` and the three products of two swaps. -/
def four : Subgroup S4 where
  carrier := {g | g ∈ fourSet}
  one_mem' := by change (1 : S4) ∈ fourSet; decide
  mul_mem' := by
    have : ∀ a ∈ fourSet, ∀ b ∈ fourSet, a * b ∈ fourSet := by decide +kernel
    exact fun {a b} ha hb => this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ fourSet, a⁻¹ ∈ fourSet := by decide +kernel
    exact fun {a} ha => this a ha

theorem four_normal : four.Normal := by
  have : ∀ a ∈ fourSet, ∀ g : S4, g * a * g⁻¹ ∈ fourSet := by decide +kernel
  exact ⟨this⟩

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/orders-of-normal-subgroups`. In every group
with 24 elements whose classes have the sizes 1, 3, 6, 6 and 8, the order of a normal subgroup divides 24
and is 1 plus a sum of some of the numbers 3, 6, 6, 8. The numbers that pass both tests are 1, 4, 12 and
24. So 4 and 12 (options 1 and 4) are not excluded, and 2, 6 and 8 are. The group `S₄` has these classes,
and normal subgroups of order 4 and of order 12. No sum of some of 3, 6, 6, 8 is 7. -/
theorem orders_of_normal_subgroups :
    (∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G], Nat.card G = 24 →
      classSizes G = {1, 3, 6, 6, 8} → ∀ N : Subgroup G, N.Normal → Passes (Nat.card N)) ∧
    (∀ n, Passes n ↔ n = 1 ∨ n = 4 ∨ n = 12 ∨ n = 24) ∧
    (¬ Passes 2 ∧ Passes 4 ∧ ¬ Passes 6 ∧ ¬ Passes 8 ∧ Passes 12) ∧
    (Nat.card S4 = 24 ∧ classSizes S4 = {1, 3, 6, 6, 8} ∧
      (∃ N : Subgroup S4, N.Normal ∧ Nat.card N = 4) ∧
      ∃ N : Subgroup S4, N.Normal ∧ Nat.card N = 12) ∧
    ∀ s ≤ ({3, 6, 6, 8} : Multiset ℕ), s.sum ≠ 7 := by
  refine ⟨fun G _ _ _ h1 h2 N hN => passes_of_normal h1 h2 N hN, passes_iff, ?_,
    ⟨?_, by decide +kernel, ⟨four, four_normal, ?_⟩, ⟨alternatingGroup (Fin 4), inferInstance, ?_⟩⟩, ?_⟩
  · simp [passes_iff]
  · rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
  · exact (Nat.subtype_card fourSet fun x => Iff.rfl).trans (by decide)
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
  · intro s hs
    have : ∀ s ∈ ({3, 6, 6, 8} : Multiset ℕ).powerset, s.sum ≠ 7 := by decide +kernel
    exact this s (Multiset.mem_powerset.2 hs)

/-! ### Groups of prime power order -/

/-- In a group of order `pⁿ` the number of elements of a normal subgroup `N ≠ {e}` that commute with the
whole group is a multiple of `p`. -/
theorem dvd_central {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (N : Subgroup G) (hN : N.Normal) (h1 : N ≠ ⊥) :
    p ∣ Nat.card {x : G // x ∈ N ∧ ∀ g, x * g = g * x} := by
  have : Fact p.Prime := ⟨hp⟩
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have pG : IsPGroup p (ConjAct G) := IsPGroup.of_card (n := n) (by rw [← hG]; rfl)
  have e : Nat.card (MulAction.fixedPoints (ConjAct G) N) =
      Nat.card {x : G // x ∈ N ∧ ∀ g, x * g = g * x} := by
    refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.1.2, fun g => ?_⟩, fun x => ⟨⟨x.1, x.2.1⟩, fun g => ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · have h := congrArg Subtype.val (x.2 (ConjAct.toConjAct g))
      rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul] at h
      exact h.symm
    · apply Subtype.ext
      rw [ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
      exact (x.2.2 _).symm
  rw [← e]
  refine (Nat.modEq_zero_iff_dvd.1 ((pG.card_modEq_card_fixedPoints (α := N)).symm.trans ?_))
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ N.card_subgroup_dvd_card)
  have : k ≠ 0 := by
    rintro rfl
    exact h1 (Subgroup.card_eq_one.1 (by rw [hk, pow_zero]))
  exact Nat.modEq_zero_iff_dvd.2 (hk ▸ dvd_pow_self p this)

/-- The identity is one of these elements, so their number is not zero. -/
theorem central_ne_zero {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n)
    (N : Subgroup G) : Nat.card {x : G // x ∈ N ∧ ∀ g, x * g = g * x} ≠ 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have : Nonempty {x : G // x ∈ N ∧ ∀ g, x * g = g * x} := ⟨1, N.one_mem, by simp⟩
  exact Nat.card_pos.ne'

/-- In a group of order `pⁿ` with `n ≥ 1` the order of the centre is a multiple of `p`. -/
theorem dvd_center {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hG : Nat.card G = p ^ n) : p ∣ Nat.card (Subgroup.center G) := by
  have h := dvd_central hp hG ⊤ inferInstance (fun h => by
    have := Subgroup.card_top (G := G)
    rw [h, Subgroup.card_bot, hG] at this
    exact (Nat.one_lt_pow hn hp.one_lt).ne this)
  rwa [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x => x ∈ Subgroup.center G) fun x => by
    simp [Subgroup.mem_center_iff, eq_comm])] at h

/-- In every group with `n` elements some element besides `e` commutes with everything. -/
def ForcesCentre.{u} (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Nat.card G = n → ∃ z : G, z ≠ 1 ∧ ∀ g, z * g = g * z

theorem forces_pow.{u} {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) : ForcesCentre.{u} (p ^ n) := by
  intro G _ hG
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have h := Nat.le_of_dvd Nat.card_pos (dvd_center hp hn hG)
  have : Nontrivial (Subgroup.center G) := Finite.one_lt_card_iff_nontrivial.1 (hp.one_lt.trans_le h)
  obtain ⟨⟨z, hz⟩, h1⟩ := exists_ne (1 : Subgroup.center G)
  exact ⟨z, fun e => h1 (Subtype.ext e), fun g => (Subgroup.mem_center_iff.1 hz g).symm⟩

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/order-forces-a-centre`. In every group with 9,
16 or 81 elements some element besides `e` commutes with everything (options 1, 3 and 4), and so it is
for every power `pⁿ` of a prime with `n ≥ 1`. For 6 and 12 this is false: in `S₃` and in `A₄` only `e`
commutes with everything, and the classes of `A₄` have 1, 3, 4 and 4 elements. -/
theorem order_forces_a_centre.{u} :
    (¬ ForcesCentre.{0} 6 ∧ ForcesCentre.{u} 9 ∧ ¬ ForcesCentre.{0} 12 ∧ ForcesCentre.{u} 16 ∧
      ForcesCentre.{u} 81) ∧
    (∀ p n : ℕ, p.Prime → n ≠ 0 → ForcesCentre.{u} (p ^ n)) ∧
    (Nat.card (Perm (Fin 3)) = 6 ∧ ∀ z : Perm (Fin 3), (∀ g, z * g = g * z) → z = 1) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ z : alternatingGroup (Fin 4), (∀ g, z * g = g * z) → z = 1) ∧
      classSizes (alternatingGroup (Fin 4)) = {1, 3, 4, 4}) := by
  have s3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_eq_fintype_card]; rfl
  have a4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]; rfl
  have z3 : ∀ z : Perm (Fin 3), (∀ g, z * g = g * z) → z = 1 := by decide
  have z4 : ∀ z : alternatingGroup (Fin 4), (∀ g, z * g = g * z) → z = 1 := by decide +kernel
  refine ⟨⟨fun h => ?_, forces_pow (p := 3) (n := 2) (by norm_num) (by decide), fun h => ?_,
    forces_pow (p := 2) (n := 4) (by norm_num) (by decide),
    forces_pow (p := 3) (n := 4) (by norm_num) (by decide)⟩, fun p n hp hn => forces_pow hp hn,
    ⟨s3, z3⟩, a4, z4, by decide +kernel⟩
  · obtain ⟨z, h1, h2⟩ := h _ s3
    exact h1 (z3 z h2)
  · obtain ⟨z, h1, h2⟩ := h _ a4
    exact h1 (z4 z h2)

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/normal-of-order-p`. In a group with `pⁿ`
elements, `p` a prime, every element of a normal subgroup with exactly `p` elements commutes with every
element of the group. For every normal subgroup `N ≠ {e}` the number of elements of `N` that commute with
the whole group is a multiple of `p` and is not zero. The symmetries of a square, with the half turn and
`e` as `N`, meet the hypotheses for `p = 2`. -/
theorem normal_of_order_p :
    (∀ (G : Type*) [Group G] (p n : ℕ) (N : Subgroup G), p.Prime → Nat.card G = p ^ n → N.Normal →
      Nat.card N = p → ∀ x ∈ N, ∀ g : G, x * g = g * x) ∧
    (∀ (G : Type*) [Group G] (p n : ℕ) (N : Subgroup G), p.Prime → Nat.card G = p ^ n → N.Normal →
      N ≠ ⊥ → p ∣ Nat.card {x : G // x ∈ N ∧ ∀ g, x * g = g * x} ∧
        Nat.card {x : G // x ∈ N ∧ ∀ g, x * g = g * x} ≠ 0) ∧
    (Nat.card (DihedralGroup 4) = 2 ^ 3 ∧
      ∃ N : Subgroup (DihedralGroup 4), N.Normal ∧ Nat.card N = 2 ∧ DihedralGroup.r 2 ∈ N) := by
  refine ⟨fun G _ p n N hp hG hN hc x hx g => ?_, fun G _ p n N hp hG hN h1 =>
    ⟨dvd_central hp hG N hN h1, central_ne_zero hp hG N⟩, DihedralGroup.nat_card,
    Subgroup.zpowers (DihedralGroup.r 2), ⟨?_⟩, ?_, Subgroup.mem_zpowers _⟩
  · have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
    have h1 : N ≠ ⊥ := by
      rintro rfl
      exact hp.one_lt.ne (Subgroup.card_bot.symm.trans hc)
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero (central_ne_zero hp hG N)) (dvd_central hp hG N hN h1)
    have e : ({x : G | x ∈ N ∧ ∀ g, x * g = g * x} : Set G) = N :=
      Set.eq_of_subset_of_ncard_le (fun x h => h.1) (by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact hc.trans_le h) (Set.toFinite _)
    exact (e.superset hx).2 g
  · have c : ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 * g⁻¹ = DihedralGroup.r 2 := by decide
    rintro _ ⟨k, rfl⟩ g
    exact ⟨k, by simp only [← conj_zpow, c g]⟩
  · rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)

/-! ### Is there room? -/

/-- In a finite group let `x` not commute with everything. What commutes with `x` is a subgroup that
contains the centre and `x`; it is larger than the centre and smaller than the group, and its order
divides that of the group. -/
theorem squeeze {G : Type*} [Group G] [Finite G] (x : G) (hx : x ∉ Subgroup.center G) :
    Subgroup.center G ≤ commuting x ∧ x ∈ commuting x ∧
      Nat.card (Subgroup.center G) < Nat.card (commuting x) ∧
      Nat.card (commuting x) < Nat.card G ∧ Nat.card (commuting x) ∣ Nat.card G := by
  have le : Subgroup.center G ≤ commuting x := fun z hz => (Subgroup.mem_center_iff.1 hz x).symm
  refine ⟨le, rfl, lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_,
    Subgroup.card_subgroup_dvd_card _⟩
  · have e := Subgroup.eq_of_le_of_card_ge le h
    exact hx (e ▸ (rfl : x ∈ commuting x))
  · have e := Subgroup.eq_top_of_le_card _ h
    refine hx (Subgroup.mem_center_iff.2 fun g => ?_)
    exact (e ▸ Subgroup.mem_top g : g ∈ commuting x)

/-- A group of order `p³` that is not abelian has a centre of order `p`. -/
theorem center_of_cube {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hn : ¬ ∀ a b : G, a * b = b * a) : Nat.card (Subgroup.center G) = p := by
  have fin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨x, hx⟩ : ∃ x, x ∉ Subgroup.center G := by
    by_contra h
    push Not at h
    exact hn fun a b => (Subgroup.mem_center_iff.1 (h a) b).symm
  obtain ⟨-, -, h1, h2, h3⟩ := squeeze x hx
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ (Subgroup.center G).card_subgroup_dvd_card)
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ h3)
  rw [hk, hm, Nat.pow_lt_pow_iff_right hp.one_lt] at h1
  rw [hG, hm, Nat.pow_lt_pow_iff_right hp.one_lt] at h2
  have h0 : k ≠ 0 := by
    rintro rfl
    have := dvd_center hp (by decide) hG
    rw [hk, pow_zero, Nat.dvd_one] at this
    exact hp.one_lt.ne' this
  rw [hk, show k = 1 by lia, pow_one]

/-- Triples of numbers modulo 3, with the product `(a, b, c)(a', b', c') = (a + a', b + b', c + c' + ab')`.
They are the upper triangular matrices modulo 3 with ones on the diagonal. -/
@[ext] structure Triples where
  /-- The first entry. -/
  a : ZMod 3
  /-- The second entry. -/
  b : ZMod 3
  /-- The entry in the corner. -/
  c : ZMod 3

instance : Group Triples where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    refine Triples.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
    change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b =
      x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
    ring
  one_mul x := by
    refine Triples.ext (zero_add _) (zero_add _) ?_
    change 0 + x.c + 0 * x.b = x.c
    ring
  mul_one x := by
    refine Triples.ext (add_zero _) (add_zero _) ?_
    change x.c + 0 + x.a * 0 = x.c
    ring
  inv_mul_cancel x := by
    refine Triples.ext (neg_add_cancel _) (neg_add_cancel _) ?_
    change -x.c + x.a * x.b + x.c + -x.a * x.b = 0
    ring

/-- Drill `dev.grp.actions.class-equation.conjugating-itself/centre-of-twenty-seven`. In every group with
27 elements that is not abelian exactly 3 elements commute with everything (option 1), so that the number
is not 1, 9 or 27 and does not depend on the group. Such a group exists. In general a group of order
`p³`, `p` a prime, that is not abelian has a centre of order `p`. For every `x` outside the centre of a
finite group, what commutes with `x` is a subgroup that contains the centre and `x`, is larger than the
centre and smaller than the group, and has an order that divides that of the group. -/
theorem centre_of_twenty_seven :
    (∀ (G : Type*) [Group G], Nat.card G = 27 → (¬ ∀ a b : G, a * b = b * a) →
      Nat.card {z : G // ∀ g, z * g = g * z} = 3) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 27 ∧ ¬ ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) → Nat.card (Subgroup.center G) = p) ∧
    (∀ (G : Type*) [Group G] [Finite G] (x : G), x ∉ Subgroup.center G →
      Subgroup.center G ≤ commuting x ∧ x ∈ commuting x ∧
        Nat.card (Subgroup.center G) < Nat.card (commuting x) ∧
        Nat.card (commuting x) < Nat.card G ∧ Nat.card (commuting x) ∣ Nat.card G) := by
  refine ⟨fun G _ hG hn => ?_, ⟨Triples, inferInstance, ?_, fun h => ?_⟩,
    fun G _ p hp hG hn => center_of_cube hp hG hn, fun G _ _ x hx => squeeze x hx⟩
  · rw [← center_of_cube (p := 3) (by norm_num) hG hn]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      simp [Subgroup.mem_center_iff, eq_comm])
  · rw [Nat.card_congr (⟨fun x => (x.a, x.b, x.c), fun x => ⟨x.1, x.2.1, x.2.2⟩, fun _ => rfl,
      fun _ => rfl⟩ : Triples ≃ ZMod 3 × ZMod 3 × ZMod 3), Nat.card_eq_fintype_card]
    rfl
  · exact absurd (congrArg Triples.c (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)) (by decide)

end Arche.Drills.Items.ConjugatingItself
