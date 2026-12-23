import Mathlib

namespace Arche.Lessons.LieAlgebras.Semisimple
open LieAlgebra LieModule LieIdeal
attribute [local instance 100] LieRing.ofAssociativeRing
local notation "K" => ℂ
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]

def NoSolvable (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  ∀ I : LieIdeal ℂ L, IsSolvable I → I = ⊥

/-- Finite internal direct sums, parenthesised as a binary tree. -/
inductive Split : LieIdeal K L → Prop where
  | empty : Split ⊥
  | single (I : LieIdeal K L) : IsSimple K I → Split I
  | join (I J : LieIdeal K L) : Disjoint I J → Split I → Split J → Split (I ⊔ J)

lemma isotropic (I : LieIdeal K L)
    (h : ∀ a ∈ I, ∀ b ∈ I, killingForm K L a b = 0) : IsSolvable I := by
  let f := (ad K L).comp I.incl
  -- Apply the trace criterion to the adjoint image.
  have image : IsSolvable f.range := by
    have tr : traceForm K f.range L = 0 := by
      apply LinearMap.ext
      rintro ⟨_,a,rfl⟩
      apply LinearMap.ext
      rintro ⟨_,b,rfl⟩
      exact h a a.property b b.property
    have nil := isNilpotent_derivedSeries_of_traceForm_eq_zero tr
    let D := derivedSeries K f.range 1
    have nd : LieRing.IsNilpotent D := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := K)]
      intro x
      apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (D : LieSubalgebra K f.range) (x := x)
      exact LieAlgebra.isNilpotent_ad_of_isNilpotent (x := x.val)
        ((LieModule.isNilpotent_iff_forall' (R := K)).mp nil x)
    obtain ⟨k,hk⟩ := IsSolvable.solvable K D
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    apply IsSolvable.mk (R := K) (k := k+1)
    rw [derivedSeries_def,derivedSeriesOfIdeal_add]
    exact hk
  have ab : IsLieAbelian f.ker := by
    constructor
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    exact DFunLike.congr_fun (LieHom.mem_ker.mp x.property) y.val.val
  exact isSolvable_of_isSolvable_ideal_quotient f.ker inferInstance
    ((solvable_iff_equiv_solvable f.quotKerEquivRange).mpr image)

lemma nondeg (h : NoSolvable L) : (killingForm K L).Nondegenerate := by
  have e : killingCompl K L ⊤ = ⊥ :=
    h _ (isotropic _ fun a _ b hb => (mem_killingCompl K L ⊤).mp hb a trivial)
  apply (traceForm_isSymm K L L).isRefl.nondegenerate_iff_separatingLeft.mpr
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, ← LieIdeal.coe_killingCompl_top,e]
  rfl

omit [FiniteDimensional ℂ L] in
lemma radical (h : (killingForm K L).Nondegenerate) : NoSolvable L := by
  intro I hs
  let A := derivedAbelianOfIdeal I
  have ab : IsLieAbelian A := abelian_derivedAbelianOfIdeal I
  apply (abelian_of_solvable_ideal_eq_bot_iff I).mp
  apply eq_bot_iff.mpr
  intro a ha
  change a = 0
  apply h.1
  intro y
  let t := ad K L a * ad K L y
  have ran (z : L) : t z ∈ A := lie_mem_left K L A a _ ha
  have kill (z : L) (hz : z ∈ A) : t z = 0 := by
    have hy : ⁅y,z⁆ ∈ A := A.lie_mem hz
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial (⟨a,ha⟩ : A) (⟨_,hy⟩ : A))
  have nil : _root_.IsNilpotent t := by
    refine ⟨2,LinearMap.ext fun z => ?_⟩
    rw [sq]
    exact kill _ (ran z)
  exact (LinearMap.isNilpotent_trace_of_isNilpotent nil).eq_zero

lemma complement (h : (killingForm K L).Nondegenerate) (I : LieIdeal K L) :
    IsCompl I I.killingCompl := by
  have dis : Disjoint I I.killingCompl := by
    rw [disjoint_iff]
    apply radical h
    apply isotropic
    exact fun a ha b hb => (mem_killingCompl K L I).mp hb.2 a ha.1
  rwa [← LieSubmodule.isCompl_toSubmodule, I.toSubmodule_killingCompl,
    LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (traceForm_isSymm K L L).isRefl,
    ← I.toSubmodule_killingCompl, LieSubmodule.disjoint_toSubmodule]

/-
Copyright (c) 2021 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ideal lifting adapted from Mathlib.Algebra.Lie.Semisimple.Basic.
-/
lemma simple (h : (killingForm K L).Nondegenerate) (I : LieIdeal K L) (hI : IsAtom I) :
    IsSimple K I where
  non_abelian := fun ab => hI.1 (radical h I inferInstance)
  eq_bot_or_eq_top := by

    intro J

    let J' : LieIdeal K L :=
    { toSubmodule := J.toSubmodule.map I.incl.toLinearMap
      lie_mem := by
        rintro x _ ⟨y, hy, rfl⟩
        have hx : x ∈ I ⊔ I.killingCompl := by
          rw [(complement h I).sup_eq_top]
          trivial
        rw [LieSubmodule.mem_sup] at hx
        obtain ⟨a, ha, b, hb, rfl⟩ := hx

        simp only [Submodule.carrier_eq_coe, add_lie, SetLike.mem_coe]
        apply add_mem

        · simp only [Submodule.mem_map, LieSubmodule.mem_toSubmodule, Subtype.exists]
          erw [Submodule.coe_subtype]
          simp only [exists_and_right, exists_eq_right, ha, lie_mem_left, exists_true_left]
          exact lie_mem_right K I J ⟨a, ha⟩ y hy

        · suffices ⁅b, y.val⁆ = 0 by erw [this]; simp only [zero_mem]
          rw [← LieSubmodule.mem_bot (R := K) (L := L),
              ← (complement h I).disjoint.eq_bot]
          exact ⟨lie_mem_right K L I b y y.property, lie_mem_left _ _ _ _ _ hb⟩ }

    rw [or_iff_not_imp_right]
    intro hJ
    suffices J' = ⊥ by
      rw [eq_bot_iff] at this ⊢
      intro x hx
      suffices x ∈ J → x = 0 from this hx
      have := @this x.val
      simp only [LieIdeal.incl_coe, LieIdeal.toLieSubalgebra_toSubmodule,
        LieSubmodule.mem_mk_iff', Submodule.mem_map, LieSubmodule.mem_toSubmodule, Subtype.exists,
        LieSubmodule.mem_bot, ZeroMemClass.coe_eq_zero, forall_exists_index, and_imp, J'] at this
      exact fun _ ↦ this (↑x) x.property hx rfl

    apply hI.2
    rw [lt_iff_le_and_ne]
    constructor

    · rintro _ ⟨x, -, rfl⟩
      exact x.property

    contrapose hJ
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    rw [← hJ] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hy

open Module in
lemma splitAll (h : (killingForm K L).Nondegenerate) (I : LieIdeal K L) : Split I := by
  by_cases e : I = ⊥
  · rw [e]; exact .empty
  obtain ⟨J,hJ,hji⟩ := (eq_bot_or_exists_atom_le I).resolve_left e
  have hc := complement h J
  have eq : J ⊔ (J.killingCompl ⊓ I) = I := by
    rw [← sup_inf_assoc_of_le _ hji,hc.sup_eq_top,top_inf_eq]
  have sp := splitAll h (J.killingCompl ⊓ I)
  exact eq ▸ Split.join J _ (hc.disjoint.mono_right inf_le_left) (.single _ (simple h J hJ)) sp
termination_by finrank K I
decreasing_by
  apply Submodule.finrank_lt_finrank_of_lt
  suffices ¬I ≤ J.killingCompl by simpa
  intro hi
  exact hJ.1 (eq_bot_iff.mpr (hc.disjoint le_rfl (hji.trans hi)))

omit [FiniteDimensional ℂ L] in
lemma components (S : LieIdeal K L) (hs : IsSolvable S) {I : LieIdeal K L}
    (sp : Split I) : ∀ x ∈ I, (∀ y ∈ I, ⁅y,x⁆ ∈ S) → x = 0 := by
  induction sp with
  | empty => exact fun _ hx _ => hx
  | single I hi =>
    have perfect : derivedSeries K I 1 = ⊤ := by
      apply (IsSimple.eq_bot_or_eq_top _).resolve_left
      intro e
      have ab := (abelian_iff_derived_one_eq_bot (⊤ : LieIdeal K I)).mpr e
      exact IsSimple.non_abelian K ((lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp ab)
    have inter : LieIdeal.comap I.incl S = ⊥ := by
      apply (IsSimple.eq_bot_or_eq_top _).resolve_right
      intro e
      have le : I ≤ S := by
        intro a ha
        have m : (⟨a,ha⟩ : I) ∈ LieIdeal.comap I.incl S := by rw [e]; trivial
        exact m
      have solv := le_solvable_ideal_solvable le hs
      have : Nontrivial I := IsSimple.nontrivial K I
      exact (derivedSeries_lt_top_of_solvable K I).ne perfect
    have cen : center K I = ⊥ :=
      (IsSimple.eq_bot_or_eq_top _).resolve_right fun e =>
        IsSimple.non_abelian K ((isLieAbelian_iff_center_eq_top K I).mpr e)
    intro x hx h
    have m : (⟨x,hx⟩ : I) ∈ center K I := by
      apply (mem_maxTrivSubmodule K I I _).mpr
      intro y
      have z : ⁅y,(⟨x,hx⟩ : I)⁆ ∈ LieIdeal.comap I.incl S := h y y.property
      rw [inter] at z
      exact z
    rw [cen] at m
    exact congrArg Subtype.val (show (⟨x,hx⟩ : I) = 0 from m)
  | join I J dis _ _ ih jh =>
    intro x hx h
    rw [LieSubmodule.mem_sup] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    have cross (u : L) (hu : u ∈ I) (v : L) (hv : v ∈ J) : ⁅u,v⁆ = 0 := by
      rw [← LieSubmodule.mem_bot (R := K) (L := L), ← dis.eq_bot]
      exact ⟨lie_mem_left K L I u v hu,lie_mem_right K L J u v hv⟩
    have ea := ih a ha fun y hy => by
      have m := h y ((show I ≤ I ⊔ J from le_sup_left) hy)
      rwa [lie_add,cross y hy b hb,add_zero] at m
    have eb := jh b hb fun y hy => by
      have m := h y ((show J ≤ I ⊔ J from le_sup_right) hy)
      rwa [lie_add,← lie_skew y a,cross a ha y hy,neg_zero,zero_add] at m
    rw [ea,eb,zero_add]

/-- ring.lie.semisimple.proof. The three conditions, with finite sums by binary splits. -/
theorem equivalence :
    List.TFAE [NoSolvable L, (killingForm K L).Nondegenerate, Split (⊤ : LieIdeal K L)] := by
  tfae_have 1 → 2 := nondeg
  tfae_have 2 → 1 := radical
  tfae_have 2 → 3 := fun h => splitAll h _
  tfae_have 3 → 1 := by
    intro sp S hs
    apply eq_bot_iff.mpr
    intro x hx
    exact components S hs sp x trivial fun y _ => S.lie_mem hx
  tfae_finish

end Arche.Lessons.LieAlgebras.Semisimple
