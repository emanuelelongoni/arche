import Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicQuotient
import Mathlib.GroupTheory.Complement

set_option autoImplicit false

/-! `H²` of a finite cyclic group, Proof A: when the `n`-th power of a lift is a norm, a corrected
lift generates a complement. -/

namespace Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower

open Arche.Sections Arche.Lessons.LowDegree.BaerSum Shared CyclicQuotient

noncomputable section

universe u v w u' v'

/-- A complement of the kernel is mapped bijectively to the quotient; invert this map. -/
theorem splitting_of_complement {N G Q : Type*} [Group N] [Group G] [Group Q]
    (S : GroupExtension N G Q) (K : Subgroup G) (h : S.inl.range.IsComplement' K) :
    Nonempty S.Splitting := by
  have bij : Function.Bijective (S.rightHom.comp K.subtype) := by
    constructor
    · apply (injective_iff_map_eq_one _).2
      intro k hk
      have : (k : G) ∈ S.inl.range := by rw [S.range_inl_eq_ker_rightHom]; exact hk
      exact Subtype.ext (Subgroup.disjoint_def.1 h.disjoint this k.2)
    · intro q
      obtain ⟨g, rfl⟩ := S.rightHom_surjective q
      obtain ⟨⟨⟨_, m, rfl⟩, k⟩, rfl⟩ := h.2 g
      refine ⟨k, ?_⟩
      change S.rightHom k = S.rightHom (S.inl m * k)
      rw [map_mul, S.rightHom_inl, one_mul]
  let e := MulEquiv.ofBijective _ bij
  exact ⟨{ K.subtype.comp e.symm.toMonoidHom with
    rightInverse_rightHom := fun q => e.apply_symm_apply q }⟩

variable {Q : Type u} {A : Type v} [Group Q] [AddCommGroup A] [DistribMulAction Q A] [Finite Q]
  {t : Q}

omit [DistribMulAction Q A] in
/-- A lift of `t` whose `n`-th power is trivial generates a complement. -/
theorem complement_of_lift {G : Type*} [Group G] (S : GroupExtension (Multiplicative A) G Q)
    (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) {v : G} (hv : S.rightHom v = t)
    (h1 : v ^ Nat.card Q = 1) : S.inl.range.IsComplement' (Subgroup.zpowers v) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [Subgroup.disjoint_def]
    rintro _ hx ⟨k, rfl⟩
    change v ^ k ∈ _ at hx
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_zpow, hv,
      ← orderOf_dvd_iff_zpow_eq_one, order_eq ht] at hx
    obtain ⟨m, rfl⟩ := hx
    change v ^ _ = 1
    rw [zpow_mul, zpow_natCast, h1, one_zpow]
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨k, hk⟩ := ht (S.rightHom g)
    refine ⟨g * (v ^ k)⁻¹, ?_, v ^ k, ⟨k, rfl⟩, inv_mul_cancel_right _ _⟩
    change _ ∈ S.inl.range
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hv]
    exact mul_inv_eq_one.2 hk.symm

/-- Only coboundaries go to zero. -/
theorem coboundary_of_norm (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) (f : Z2 Q A)
    (h : phi t f ∈ normRange A t) : f ∈ B2 Q A := by
  obtain ⟨b, hb⟩ := h
  have hu : (Twist.ext' f).rightHom (Twist.sect f t) = t := rfl
  have power : (Twist.sect f t) ^ Nat.card Q = inc (Twist.ext' f) (norm t b) := by
    rw [section_card _ _ rfl]
    refine congrArg _ (Eq.trans ?_ hb.symm)
    exact Finset.sum_congr rfl fun k _ => Twist.factor_eq f _ _
  let v := inc (Twist.ext' f) (-b) * Twist.sect f t
  have hv : (Twist.ext' f).rightHom v = t := by
    change (Twist.ext' f).rightHom (_ * _) = t
    rw [map_mul, below, one_mul, hu]
  have h1 : v ^ Nat.card Q = 1 := by
    change (_ * _) ^ _ = _
    rw [change_lift _ hu, power, ← inc_add, map_neg, neg_add_cancel, inc_zero]
  obtain ⟨s⟩ := splitting_of_complement _ _ (complement_of_lift _ ht hv h1)
  have := class_of_splitting _ s
  rw [class_twist] at this
  exact (QuotientAddGroup.eq_zero_iff f).1 this

/-- grp.extensions.h2-of-cyclic.proof-nth-power-of-a-lift. The three items are the fields of
`Statement`; the second clause is the remark on infinite cyclic groups `P`. -/
theorem h2_of_cyclic (ht : ∀ q : Q, q ∈ Subgroup.zpowers t) :
    Statement.{u, v, w} (A := A) ht ∧
    ∀ (P : Type u') (B : Type v') [Group P] [AddCommGroup B] [DistribMulAction P B] [Infinite P]
      (p : P), (∀ q, q ∈ Subgroup.zpowers p) → ∀ h : H2 P B, h = 0 := by
  refine ⟨?_, fun P B _ _ _ _ p hp => infinite_cyclic p hp⟩
  let Θ := (QuotientAddGroup.mk' (normRange A t)).comp (phi (A := A) t)
  have surj : Function.Surjective Θ := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨carryCocycle ht a, mk_eq_of_sub (phi_carry_sub ht a)⟩
  have ker : Θ.ker = B2 Q A := by
    ext f
    have : f ∈ Θ.ker ↔ phi t f ∈ normRange A t := QuotientAddGroup.eq_zero_iff _
    rw [this]
    exact ⟨coboundary_of_norm ht f, phi_of_coboundary⟩
  exact assemble ht ((QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Θ surj)) fun f => rfl

end

end Arche.Lessons.GroupProofs.ExtensionsCohomology2.CyclicLiftPower
