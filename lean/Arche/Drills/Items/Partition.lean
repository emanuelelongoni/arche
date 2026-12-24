import Mathlib

/-! Certificates for the drills of `grp.cosets.left-cosets-partition`.
"Partition" is `Setoid.IsPartition`: no piece is empty and each point lies in exactly one piece.
A family of sets given as a `Set (Set G)` counts a repeated set once. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.Partition

/-- `grp.cosets.left-cosets-partition/conjugates-overlap`: the conjugates of a proper non-trivial
subgroup never partition the group. They all contain `e`; if `H` is normal there is only one, and
it is not all of `G`. -/
theorem conjugates_overlap {G : Type*} [Group G] (H : Subgroup G) (_hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    ¬ Setoid.IsPartition {S : Set G | ∃ g : G, S = (fun x => g * x * g⁻¹) '' (H : Set G)} ∧
    (∀ g : G, (1 : G) ∈ (fun x => g * x * g⁻¹) '' (H : Set G)) ∧
    (H.Normal → {S : Set G | ∃ g : G, S = (fun x => g * x * g⁻¹) '' (H : Set G)} = {(H : Set G)}) ∧
    (H : Set G) ≠ Set.univ := by
  have one : ∀ g : G, (1 : G) ∈ (fun x => g * x * g⁻¹) '' (H : Set G) :=
    fun g => ⟨1, H.one_mem, by simp⟩
  have self : (H : Set G) = (fun x => 1 * x * 1⁻¹) '' (H : Set G) := by simp
  have proper : (H : Set G) ≠ Set.univ := fun h => ht (SetLike.coe_injective (by simpa using h))
  refine ⟨?_, one, ?_, proper⟩
  · rintro ⟨-, h⟩
    apply proper
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨S, ⟨⟨g, rfl⟩, hx⟩, -⟩ := h x
    have e := (h 1).unique ⟨⟨g, rfl⟩, one g⟩ ⟨⟨1, self⟩, H.one_mem⟩
    rwa [e] at hx
  · intro hn
    have key : ∀ g : G, (fun x => g * x * g⁻¹) '' (H : Set G) = H := by
      intro g
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hn.conj_mem x hx g
      · intro hy
        exact ⟨g⁻¹ * y * g, by simpa using hn.conj_mem y hy g⁻¹, by simp [mul_assoc]⟩
    ext S
    constructor
    · rintro ⟨g, rfl⟩
      exact key g
    · rintro rfl
      exact ⟨1, self⟩

/-- `grp.cosets.left-cosets-partition/conjugacy-classes`: in every group, "`y = gxg⁻¹` for some
`g`" is an equivalence relation and its classes partition the group. In `S₃` the classes of `e`
and of `(1 2)` have 1 and 3 elements, so the pieces need not have one size. -/
theorem conjugacy_classes :
    (∀ (G : Type*) [Group G],
      Equivalence (fun x y : G => ∃ g : G, y = g * x * g⁻¹) ∧
      Setoid.IsPartition {S : Set G | ∃ x : G, S = {y | ∃ g : G, y = g * x * g⁻¹}}) ∧
    Nat.card {y : Equiv.Perm (Fin 3) | ∃ g, y = g * 1 * g⁻¹} = 1 ∧
    Nat.card {y : Equiv.Perm (Fin 3) | ∃ g, y = g * Equiv.swap 0 1 * g⁻¹} = 3 := by
  refine ⟨fun G _ => ?_, ?_, ?_⟩
  · have eqv : Equivalence (fun x y : G => ∃ g : G, y = g * x * g⁻¹) := by
      refine ⟨fun x => ⟨1, by simp⟩, ?_, ?_⟩
      · rintro x _ ⟨g, rfl⟩
        exact ⟨g⁻¹, by group⟩
      · rintro x _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
        exact ⟨k * g, by group⟩
    refine ⟨eqv, ?_, fun a => ⟨{y | ∃ g : G, y = g * a * g⁻¹}, ⟨⟨a, rfl⟩, eqv.refl a⟩, ?_⟩⟩
    · rintro ⟨x, hx⟩
      have : x ∈ (∅ : Set G) := by rw [hx]; exact eqv.refl x
      exact this
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      ext y
      exact ⟨fun hy => eqv.trans (eqv.symm hx) hy, fun hy => eqv.trans hx hy⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide

/-- `grp.cosets.left-cosets-partition/pairs-of-neighbours`: the translates of `{0, 1}` do not
partition `ℤ`, since `{0, 1}` and `{1, 2}` are translates that overlap and differ; the translates
by even numbers alone do partition `ℤ`. -/
theorem pairs_of_neighbours :
    ¬ Setoid.IsPartition {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ ({0, 1} : Set ℤ)} ∧
    (1 : ℤ) +ᵥ ({0, 1} : Set ℤ) = {1, 2} ∧
    (({0, 1} : Set ℤ) ∩ {1, 2}).Nonempty ∧ ({0, 1} : Set ℤ) ≠ {1, 2} ∧
    Setoid.IsPartition {S : Set ℤ | ∃ n : ℤ, S = (2 * n) +ᵥ ({0, 1} : Set ℤ)} := by
  have t : (1 : ℤ) +ᵥ ({0, 1} : Set ℤ) = {1, 2} := by
    simp [Set.vadd_set_insert]
  have ne : ({0, 1} : Set ℤ) ≠ {1, 2} := by
    intro h
    have : (0 : ℤ) ∈ ({1, 2} : Set ℤ) := by rw [← h]; simp
    simp at this
  have mem : ∀ n x : ℤ, x ∈ n +ᵥ ({0, 1} : Set ℤ) ↔ x = n ∨ x = n + 1 := by
    intro n x
    simp [Set.vadd_set_insert]
  refine ⟨?_, t, ⟨1, by simp, by simp⟩, ne, ?_, ?_⟩
  · rintro ⟨-, h⟩
    exact ne ((h 1).unique ⟨⟨0, by simp⟩, by simp⟩ ⟨⟨1, t.symm⟩, by simp⟩)
  · rintro ⟨n, hn⟩
    have : (2 * n) ∈ (∅ : Set ℤ) := by rw [hn, mem]; exact Or.inl rfl
    exact this
  · intro a
    refine ⟨(2 * (a / 2)) +ᵥ ({0, 1} : Set ℤ), ⟨⟨a / 2, rfl⟩, ?_⟩, ?_⟩
    · rw [mem]; omega
    · rintro _ ⟨⟨n, rfl⟩, hn⟩
      rw [mem] at hn
      have : n = a / 2 := by omega
      rw [this]

/-- `grp.cosets.left-cosets-partition/odd-integers`: the translates of the odd integers partition
`ℤ`. They are exactly the odd and the even integers, which differ; the odd integers are no
subgroup, but they are a coset of the even ones, and the translates are the cosets of the
even integers. -/
theorem odd_integers :
    Setoid.IsPartition {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ {m : ℤ | Odd m}} ∧
    {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ {m : ℤ | Odd m}} = {{m | Odd m}, {m | Even m}} ∧
    {m : ℤ | Odd m} ≠ {m | Even m} ∧
    (¬ ∃ K : AddSubgroup ℤ, (K : Set ℤ) = {m | Odd m}) ∧
    (∃ E : AddSubgroup ℤ, (E : Set ℤ) = {m | Even m} ∧ {m : ℤ | Odd m} = (1 : ℤ) +ᵥ (E : Set ℤ) ∧
      {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ {m : ℤ | Odd m}} =
        {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ (E : Set ℤ)}) := by
  have odd : ∀ n : ℤ, n +ᵥ {m : ℤ | Odd m} = if Even n then {m | Odd m} else {m | Even m} := by
    intro n
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    split_ifs with h <;> simp only [Set.mem_ofPred_eq, vadd_eq_add, Int.even_iff, Int.odd_iff] at * <;>
      omega
  have even : ∀ n : ℤ, n +ᵥ {m : ℤ | Even m} = if Even n then {m | Even m} else {m | Odd m} := by
    intro n
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    split_ifs with h <;> simp only [Set.mem_ofPred_eq, vadd_eq_add, Int.even_iff, Int.odd_iff] at * <;>
      omega
  have two : {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ {m : ℤ | Odd m}} = {{m | Odd m}, {m | Even m}} := by
    ext S
    constructor
    · rintro ⟨n, rfl⟩
      rw [odd]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [odd]; simp⟩
  have two' : {S : Set ℤ | ∃ n : ℤ, S = n +ᵥ {m : ℤ | Even m}} = {{m | Odd m}, {m | Even m}} := by
    ext S
    constructor
    · rintro ⟨n, rfl⟩
      rw [even]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨1, by rw [even]; simp⟩
      · exact ⟨0, by simp⟩
  have ne : {m : ℤ | Odd m} ≠ {m | Even m} := by
    intro h
    have : (0 : ℤ) ∈ {m : ℤ | Odd m} := by rw [h]; simp
    simp at this
  refine ⟨?_, two, ne, ?_, ?_⟩
  · rw [two]
    constructor
    · rintro (h | h)
      · have : (1 : ℤ) ∈ (∅ : Set ℤ) := by rw [h]; exact odd_one
        exact this
      · have : (0 : ℤ) ∈ (∅ : Set ℤ) := by rw [Set.mem_singleton_iff.mp h]; exact Even.zero
        exact this
    · intro a
      rcases Int.even_or_odd a with ha | ha
      · refine ⟨{m | Even m}, ⟨by simp, ha⟩, ?_⟩
        rintro _ ⟨rfl | rfl, hb⟩
        · exact absurd ha (Int.not_even_iff_odd.mpr hb)
        · rfl
      · refine ⟨{m | Odd m}, ⟨by simp, ha⟩, ?_⟩
        rintro _ ⟨rfl | rfl, hb⟩
        · rfl
        · exact absurd hb (Int.not_even_iff_odd.mpr ha)
  · rintro ⟨K, hK⟩
    have : (0 : ℤ) ∈ (K : Set ℤ) := K.zero_mem
    rw [hK] at this
    simp at this
  · have hE : ((AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) : Set ℤ) = {m | Even m} := by
      ext x
      simp [Int.mem_zmultiples_iff, even_iff_two_dvd]
    refine ⟨AddSubgroup.zmultiples 2, hE, ?_, ?_⟩
    · rw [hE, even]; simp
    · rw [hE, two, two']

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
def H : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl <;> decide

theorem coe_H : (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} := rfl

/-- `grp.cosets.left-cosets-partition/both-sides-together`: for `H = {e, (1 2)}` in `S₃` the left
and the right cosets taken together are not a partition, because `(1 3)H = {(1 3), (1 2 3)}` and
`H(1 3) = {(1 3), (1 3 2)}` overlap and differ. Here `(1 2 3)` is `finRotate 3`. For every group
and subgroup each family by itself is a partition. -/
theorem both_sides_together :
    ¬ Setoid.IsPartition
      ({S : Set (Equiv.Perm (Fin 3)) | ∃ g : Equiv.Perm (Fin 3), S = g • (H : Set (Equiv.Perm (Fin 3)))} ∪
       {S : Set (Equiv.Perm (Fin 3)) | ∃ g : Equiv.Perm (Fin 3), S = MulOpposite.op g • (H : Set (Equiv.Perm (Fin 3)))}) ∧
    Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) = {Equiv.swap 0 2, finRotate 3} ∧
    MulOpposite.op (Equiv.swap (0 : Fin 3) 2) • (H : Set (Equiv.Perm (Fin 3))) =
      {Equiv.swap 0 2, (finRotate 3)⁻¹} ∧
    ({Equiv.swap 0 2, finRotate 3} : Set (Equiv.Perm (Fin 3))) ≠
      {Equiv.swap 0 2, (finRotate 3)⁻¹} ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G),
      Setoid.IsPartition {S : Set G | ∃ g : G, S = g • (K : Set G)} ∧
      Setoid.IsPartition {S : Set G | ∃ g : G, S = MulOpposite.op g • (K : Set G)}) := by
  have l : Equiv.swap (0 : Fin 3) 2 • (H : Set (Equiv.Perm (Fin 3))) =
      {Equiv.swap 0 2, finRotate 3} := by
    have e : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 := by decide
    rw [coe_H, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul, smul_eq_mul, mul_one, e]
  have r : MulOpposite.op (Equiv.swap (0 : Fin 3) 2) • (H : Set (Equiv.Perm (Fin 3))) =
      {Equiv.swap 0 2, (finRotate 3)⁻¹} := by
    have e : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 = (finRotate 3)⁻¹ := by decide
    rw [coe_H, Set.smul_set_insert, Set.smul_set_singleton, op_smul_eq_mul,
      op_smul_eq_mul, one_mul, e]
  have ne : ({Equiv.swap 0 2, finRotate 3} : Set (Equiv.Perm (Fin 3))) ≠
      {Equiv.swap 0 2, (finRotate 3)⁻¹} := by
    intro h
    have : finRotate 3 ∈ ({Equiv.swap 0 2, (finRotate 3)⁻¹} : Set (Equiv.Perm (Fin 3))) := by
      rw [← h]; simp
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    revert this; decide
  refine ⟨?_, l, r, ne, ?_⟩
  · rintro ⟨-, h⟩
    exact ne ((h (Equiv.swap 0 2)).unique ⟨Or.inl ⟨_, l.symm⟩, by simp⟩
      ⟨Or.inr ⟨_, r.symm⟩, by simp⟩)
  · intro G _ K
    constructor
    · constructor
      · rintro ⟨g, hg⟩
        have : g ∈ (∅ : Set G) := by rw [hg]; exact ⟨1, K.one_mem, by simp⟩
        exact this
      · intro a
        refine ⟨a • (K : Set G), ⟨⟨a, rfl⟩, ⟨1, K.one_mem, by simp⟩⟩, ?_⟩
        rintro _ ⟨⟨g, rfl⟩, k, hk, rfl⟩
        ext x
        simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, mul_inv_rev,
          mul_assoc]
        exact (K.mul_mem_cancel_left (K.inv_mem hk)).symm
    · constructor
      · rintro ⟨g, hg⟩
        have : g ∈ (∅ : Set G) := by rw [hg]; exact ⟨1, K.one_mem, by simp⟩
        exact this
      · intro a
        refine ⟨MulOpposite.op a • (K : Set G), ⟨⟨a, rfl⟩, ⟨1, K.one_mem, by simp⟩⟩, ?_⟩
        rintro _ ⟨⟨g, rfl⟩, k, hk, rfl⟩
        ext x
        simp only [Set.mem_smul_set_iff_inv_smul_mem, MulOpposite.smul_eq_mul_unop, ← MulOpposite.op_inv,
          MulOpposite.unop_op, SetLike.mem_coe, mul_inv_rev, ← mul_assoc]
        exact (K.mul_mem_cancel_right (K.inv_mem hk)).symm

#print axioms conjugates_overlap
#print axioms conjugacy_classes
#print axioms pairs_of_neighbours
#print axioms odd_integers
#print axioms both_sides_together

end Arche.Drills.Items.Partition
