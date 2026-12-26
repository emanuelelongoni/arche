import Arche.Lessons.CertFour.PermSign.ParityReduces
import Arche.Lessons.CertFour.PermSign.OrderOfSn
import Arche.Lessons.Homomorphisms.KernelRoutes
import Arche.Lessons.Homomorphisms.FirstIsomorphismRoutes

set_option autoImplicit false

/-! `grp.permutations.alternating-group` and `grp.permutations.subgroup-half-even`: the even
permutations of `S_n`, and those of a subgroup of `S_n`, each by the kernel of the sign and by
multiplication by an odd element. -/

namespace Arche.Lessons.CertFour.PermSign.AlternatingGroup

open Equiv Equiv.Perm Shared ParityReduces
open scoped Nat Pointwise

variable {n : ℕ}

/-- `(1 2)`, for `n ≥ 2`. -/
def first (hn : 2 ≤ n) : Perm (Fin n) := swap ⟨0, by omega⟩ ⟨1, by omega⟩

lemma sign_first (hn : 2 ≤ n) : sign (first hn) = -1 := sign_swap (by simp)

/-- The definition and theorem `grp.permutations.alternating-group`, for Mathlib's
`alternatingGroup (Fin n)`: it is the set of the even permutations and the kernel of the sign; for
`n ≥ 2` it is normal of index 2 and has `n!/2` elements, and the odd permutations form the coset of
`(1 2)` on both sides; for `n = 1` there are no odd permutations and `A_1 = S_1 = {e}`. -/
def Statement : Prop :=
  (∀ (n : ℕ) (σ : Perm (Fin n)), (σ ∈ alternatingGroup (Fin n) ↔ EvenPerm σ) ∧
    (σ ∈ alternatingGroup (Fin n) ↔ sgn σ = 1)) ∧
  (∀ (n : ℕ) (hn : 2 ≤ n),
    ((alternatingGroup (Fin n)).Normal ∧ (alternatingGroup (Fin n)).index = 2) ∧
    (2 * Nat.card (alternatingGroup (Fin n)) = n ! ∧ Nat.card (alternatingGroup (Fin n)) = n ! / 2) ∧
    {σ : Perm (Fin n) | OddPerm σ} = first hn • (alternatingGroup (Fin n) : Set (Perm (Fin n))) ∧
    {σ : Perm (Fin n) | OddPerm σ} =
      MulOpposite.op (first hn) • (alternatingGroup (Fin n) : Set (Perm (Fin n)))) ∧
  (∀ σ : Perm (Fin 1), ¬ OddPerm σ) ∧ alternatingGroup (Fin 1) = ⊤ ∧
  (alternatingGroup (Fin 1) : Set (Perm (Fin 1))) = {1}

lemma definition (σ : Perm (Fin n)) : (σ ∈ alternatingGroup (Fin n) ↔ EvenPerm σ) ∧
    (σ ∈ alternatingGroup (Fin n) ↔ sgn σ = 1) := by
  rw [evenPerm_iff, sgn_eq_sign, mem_alternatingGroup]
  exact ⟨Iff.rfl, Iff.rfl⟩

lemma one_point : (∀ σ : Perm (Fin 1), ¬ OddPerm σ) ∧ alternatingGroup (Fin 1) = ⊤ ∧
    (alternatingGroup (Fin 1) : Set (Perm (Fin 1))) = {1} := by
  have only : ∀ σ : Perm (Fin 1), σ = 1 := fun σ => Subsingleton.elim _ _
  refine ⟨fun σ h => ?_, ?_, ?_⟩
  · rw [oddPerm_iff, only σ, Perm.sign_one] at h
    exact absurd h (by decide)
  · exact top_unique fun σ _ => by rw [only σ]; exact Subgroup.one_mem _
  · ext σ
    exact ⟨fun _ => only σ, fun h => by rw [Set.mem_singleton_iff.mp h]; exact Subgroup.one_mem _⟩

lemma halves {a b : ℕ} (h : 2 * a = b) : 2 * a = b ∧ a = b / 2 := ⟨h, by omega⟩

/-- The odd permutations are the left and the right coset of an odd permutation. -/
lemma left_coset {t : Perm (Fin n)} (ht : sign t = -1) : {σ : Perm (Fin n) | OddPerm σ} =
    t • (alternatingGroup (Fin n) : Set (Perm (Fin n))) := by
  ext σ
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, oddPerm_iff, SetLike.mem_coe,
    mem_alternatingGroup, smul_eq_mul, Perm.sign_mul, Perm.sign_inv, ht, neg_one_mul, neg_eq_iff_eq_neg]

lemma right_coset {t : Perm (Fin n)} (ht : sign t = -1) : {σ : Perm (Fin n) | OddPerm σ} =
    MulOpposite.op t • (alternatingGroup (Fin n) : Set (Perm (Fin n))) := by
  ext σ
  rw [mem_rightCoset_iff, Set.mem_ofPred_eq, oddPerm_iff, SetLike.mem_coe,
    mem_alternatingGroup, Perm.sign_mul, Perm.sign_inv, ht, mul_neg_one, neg_eq_iff_eq_neg]

/-- Source: grp.permutations.alternating-group.proof-kernel-of-the-sign. -/
theorem byKernel : Statement := by
  refine ⟨fun n => definition, fun n hn => ?_, one_point⟩
  -- a kernel is normal
  have normal : (alternatingGroup (Fin n)).Normal := MonoidHom.normal_ker sign
  -- the sign is onto, because it is `-1` at `(1 2)`
  have onto : Function.Surjective (sign : Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, Perm.sign_one⟩
    · exact ⟨first hn, sign_first hn⟩
  -- the first isomorphism theorem: the quotient is `{1, -1}`
  have index : (alternatingGroup (Fin n)).index = 2 := by
    obtain ⟨-, -, iso, -⟩ :=
      Homomorphisms.FirstIsomorphismRoutes.by_checking.{0, 0, 0} (sign : Perm (Fin n) →* ℤˣ)
    obtain ⟨e, -⟩ := iso onto
    rw [Subgroup.index]
    exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; rfl)
  refine ⟨⟨normal, index⟩, halves ?_, left_coset (sign_first hn), ?_⟩
  · -- Lagrange
    rw [← index, Subgroup.index_mul_card, OrderOfSn.byChoosingImages n (by omega)]
  · -- left and right cosets agree
    rw [left_coset (sign_first hn)]
    exact normal_iff_eq_cosets _ |>.mp normal _

/-- The even permutations are closed under products and inverses and contain `e`, because the sign
is multiplicative. -/
def evenSubgroup (n : ℕ) : Subgroup (Perm (Fin n)) where
  carrier := {σ | sign σ = 1}
  one_mem' := Perm.sign_one
  mul_mem' {σ τ} hσ hτ := by
    rw [Set.mem_ofPred_eq] at hσ hτ ⊢
    rw [Perm.sign_mul, hσ, hτ, mul_one]
  inv_mem' {σ} hσ := by
    rw [Set.mem_ofPred_eq] at hσ ⊢
    rw [Perm.sign_inv, hσ]

lemma evenSubgroup_eq : evenSubgroup n = alternatingGroup (Fin n) :=
  Subgroup.ext fun _ => mem_alternatingGroup.symm

/-- Source: grp.permutations.alternating-group.proof-multiply-by-a-transposition. -/
theorem byTransposition : Statement := by
  refine ⟨fun n => definition, fun n hn => ?_, one_point⟩
  let A : Set (Perm (Fin n)) := {σ | sign σ = 1}
  let O : Set (Perm (Fin n)) := {σ | sign σ = -1}
  -- `S_n` is the disjoint union of `A_n` and `O`
  have disj : Disjoint A O := Set.disjoint_left.mpr fun σ h k => by
    rw [Set.mem_ofPred_eq] at h k
    rw [h] at k
    exact absurd k (by decide)
  have union : A ∪ O = Set.univ :=
    Set.eq_univ_of_forall fun σ => Int.units_eq_one_or (sign σ)
  -- multiplication by `t = (1 2)` exchanges the halves
  let t := first hn
  have ht : sign t = -1 := sign_first hn
  have tt : t * t = 1 := swap_mul_self _ _
  let f : A ≃ O :=
    { toFun := fun σ => ⟨t * σ.val, by
        rw [Set.mem_ofPred_eq, Perm.sign_mul, ht, show sign σ.val = 1 from σ.property, mul_one]⟩
      invFun := fun σ => ⟨t * σ.val, by
        rw [Set.mem_ofPred_eq, Perm.sign_mul, ht, show sign σ.val = -1 from σ.property]; rfl⟩
      left_inv := fun σ => Subtype.ext (by simp only [← mul_assoc, tt, one_mul])
      right_inv := fun σ => Subtype.ext (by simp only [← mul_assoc, tt, one_mul]) }
  have equal : A.ncard = O.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr f]
  have total : A.ncard + O.ncard = n ! := by
    rw [← Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _), union, Set.ncard_univ,
      OrderOfSn.byChoosingImages n (by omega)]
  have cardA : Nat.card (alternatingGroup (Fin n)) = A.ncard := by
    rw [← evenSubgroup_eq]; exact Nat.card_coe_set_eq A
  -- the left cosets are `A_n` and `O`
  have two : (alternatingGroup (Fin n)).index = 2 := by
    refine Subgroup.index_eq_two_iff.mpr ⟨t, fun σ => ?_⟩
    rw [mem_alternatingGroup, mem_alternatingGroup, Perm.sign_mul, ht, mul_neg_one]
    rcases Int.units_eq_one_or (sign σ) with h | h <;> rw [h] <;> decide
  -- index two gives normality
  have normal : (alternatingGroup (Fin n)).Normal := Subgroup.normal_of_index_eq_two two
  exact ⟨⟨normal, two⟩, halves (by omega), left_coset ht, right_coset ht⟩

/-! ### `grp.permutations.subgroup-half-even` -/

/-- The theorem on a subgroup `H` of `S_n`: exactly one of the two cases holds, and in the second
the even elements of `H` are a normal subgroup of index 2 with half of the elements, and the odd ones
its coset by any odd element of `H`. -/
def HalfEven (H : Subgroup (Perm (Fin n))) : Prop :=
  Xor (H ≤ alternatingGroup (Fin n)) (∃ h ∈ H, OddPerm h) ∧
  ((∃ h ∈ H, OddPerm h) →
    2 * Nat.card {x : Perm (Fin n) // x ∈ H ∧ EvenPerm x} = Nat.card H ∧
    ((H ⊓ alternatingGroup (Fin n)).subgroupOf H).Normal ∧
    ((H ⊓ alternatingGroup (Fin n)).subgroupOf H).index = 2 ∧
    ∀ h ∈ H, OddPerm h → {x : Perm (Fin n) | x ∈ H ∧ OddPerm x} =
      h • ((H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))))

lemma exclusive {H : Subgroup (Perm (Fin n))}
    (h : H ≤ alternatingGroup (Fin n) ∨ ∃ h ∈ H, OddPerm h) :
    Xor (H ≤ alternatingGroup (Fin n)) (∃ h ∈ H, OddPerm h) := by
  have not_both : H ≤ alternatingGroup (Fin n) → ¬ ∃ h ∈ H, OddPerm h := by
    rintro le ⟨x, hx, odd⟩
    have := mem_alternatingGroup.mp (le hx)
    rw [(oddPerm_iff x).mp odd] at this
    exact absurd this (by decide)
  rcases h with h | h
  · exact Or.inl ⟨h, not_both h⟩
  · exact Or.inr ⟨h, fun k => not_both k h⟩

lemma card_even (H : Subgroup (Perm (Fin n))) :
    Nat.card {x : Perm (Fin n) // x ∈ H ∧ EvenPerm x} =
      Nat.card ((H ⊓ alternatingGroup (Fin n)).subgroupOf H) := by
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [Subgroup.mem_inf, mem_alternatingGroup, evenPerm_iff]

lemma odd_coset {H : Subgroup (Perm (Fin n))} {h : Perm (Fin n)} (hh : h ∈ H) (odd : OddPerm h) :
    {x : Perm (Fin n) | x ∈ H ∧ OddPerm x} =
      h • ((H ⊓ alternatingGroup (Fin n) : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))) := by
  have sh := (oddPerm_iff h).mp odd
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, oddPerm_iff, SetLike.mem_coe,
    Subgroup.mem_inf, mem_alternatingGroup, smul_eq_mul, Perm.sign_mul, Perm.sign_inv, sh, neg_one_mul,
    neg_eq_iff_eq_neg, Subgroup.mul_mem_cancel_left _ (H.inv_mem hh)]

/-- Source: grp.permutations.subgroup-half-even.proof-restrict-the-sign. -/
theorem halfEvenByKernel (n : ℕ) (H : Subgroup (Perm (Fin n))) : HalfEven H := by
  -- the restriction of the sign to `H` and its kernel
  let s : H →* ℤˣ := (sign : Perm (Fin n) →* ℤˣ).comp H.subtype
  have kernel : (H ⊓ alternatingGroup (Fin n)).subgroupOf H = s.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_alternatingGroup, MonoidHom.mem_ker]
    exact and_iff_right x.property
  -- the image is `{1}` or everything, by Lagrange's theorem
  have image : s.range = ⊥ ∨ s.range = ⊤ := by
    have prime : (Nat.card ℤˣ).Prime := by
      rw [Nat.card_eq_fintype_card]; exact Nat.prime_two
    rcases (Nat.dvd_prime prime).mp (Subgroup.card_subgroup_dvd_card s.range) with h | h
    · exact Or.inl (Subgroup.card_eq_one.mp h)
    · exact Or.inr (Subgroup.eq_top_of_card_eq _ h)
  constructor
  · apply exclusive
    rcases image with h | h
    · refine Or.inl fun x hx => mem_alternatingGroup.mpr ?_
      have : s ⟨x, hx⟩ ∈ s.range := ⟨_, rfl⟩
      rw [h] at this
      exact Subgroup.mem_bot.mp this
    · obtain ⟨x, hx⟩ := MonoidHom.range_eq_top.mp h (-1)
      exact Or.inr ⟨x.val, x.property, (oddPerm_iff _).mpr (by simpa [s] using hx)⟩
  · rintro ⟨h, hh, odd⟩
    have onto : Function.Surjective s := by
      apply MonoidHom.range_eq_top.mp
      refine image.resolve_left fun bot => ?_
      have : s ⟨h, hh⟩ ∈ s.range := ⟨_, rfl⟩
      rw [bot, Subgroup.mem_bot] at this
      exact absurd (((oddPerm_iff h).mp odd).symm.trans this) (by decide)
    have index : s.ker.index = 2 := by
      obtain ⟨-, -, iso, -⟩ := Homomorphisms.FirstIsomorphismRoutes.by_checking.{0, 0, 0} s
      obtain ⟨e, -⟩ := iso onto
      rw [Subgroup.index]
      exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card]; rfl)
    refine ⟨?_, ?_, ?_, fun x hx ox => odd_coset hx ox⟩
    · rw [card_even, kernel, ← index, Subgroup.index_mul_card]
    · rw [kernel]; exact MonoidHom.normal_ker s
    · rw [kernel, index]

/-- Source: grp.permutations.subgroup-half-even.proof-multiply-by-an-odd-element. -/
theorem halfEvenByMultiplication (n : ℕ) (H : Subgroup (Perm (Fin n))) : HalfEven H := by
  constructor
  · apply exclusive
    by_cases h : ∃ h ∈ H, OddPerm h
    · exact Or.inr h
    · refine Or.inl fun x hx => mem_alternatingGroup.mpr ?_
      refine (Int.units_eq_one_or (sign x)).resolve_right fun k => ?_
      exact h ⟨x, hx, (oddPerm_iff x).mpr k⟩
  · rintro ⟨h, hh, odd⟩
    have sh := (oddPerm_iff h).mp odd
    let E : Set H := {x | sign x.val = 1}
    let D : Set H := {x | sign x.val = -1}
    -- `x ↦ h x` and `y ↦ h⁻¹ y` exchange the even and the odd elements of `H`
    let k : H := ⟨h, hh⟩
    let f : E ≃ D :=
      { toFun := fun x => ⟨k * x.val, by
          change sign (h * x.val.val) = -1
          rw [Perm.sign_mul, sh, show sign x.val.val = 1 from x.property, mul_one]⟩
        invFun := fun y => ⟨k⁻¹ * y.val, by
          change sign (h⁻¹ * y.val.val) = 1
          rw [Perm.sign_mul, Perm.sign_inv, sh, show sign y.val.val = -1 from y.property]; rfl⟩
        left_inv := fun x => Subtype.ext (inv_mul_cancel_left k x.val)
        right_inv := fun y => Subtype.ext (mul_inv_cancel_left k y.val) }
    have disj : Disjoint E D := Set.disjoint_left.mpr fun x a b => by
      have : (1 : ℤˣ) = -1 := (show sign x.val = 1 from a).symm.trans b
      exact absurd this (by decide)
    have union : E ∪ D = Set.univ :=
      Set.eq_univ_of_forall fun x => Int.units_eq_one_or (sign x.val)
    have total : E.ncard + D.ncard = Nat.card H := by
      rw [← Set.ncard_union_eq disj (Set.toFinite _) (Set.toFinite _), union, Set.ncard_univ]
    have equal : E.ncard = D.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr f]
    have mem : ∀ x : H, x ∈ (H ⊓ alternatingGroup (Fin n)).subgroupOf H ↔ sign x.val = 1 := by
      intro x
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_alternatingGroup]
      exact and_iff_right x.property
    have cardE : Nat.card ((H ⊓ alternatingGroup (Fin n)).subgroupOf H) = E.ncard := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight mem)
    -- two left cosets, so index 2, so normal
    have index : ((H ⊓ alternatingGroup (Fin n)).subgroupOf H).index = 2 := by
      refine Subgroup.index_eq_two_iff.mpr ⟨k, fun x => ?_⟩
      rw [mem, mem, Subgroup.coe_mul, Perm.sign_mul, show sign k.val = -1 from sh, mul_neg_one]
      rcases Int.units_eq_one_or (sign x.val) with a | a <;> rw [a] <;> decide
    refine ⟨?_, Subgroup.normal_of_index_eq_two index, index, fun x hx ox => odd_coset hx ox⟩
    rw [card_even, cardE]
    omega

end Arche.Lessons.CertFour.PermSign.AlternatingGroup
