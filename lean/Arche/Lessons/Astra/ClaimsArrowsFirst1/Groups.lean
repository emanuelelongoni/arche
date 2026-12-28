import Mathlib

namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Groups

-- Kernel sorting and cancellation adapted from the corresponding sections
-- of Arche.Lessons.Products.ProductHomomorphisms to avoid unrelated dependencies.
universe homCountingLevels

section KernelSorting

variable {L T V : Type*} [Group L] [Group T] [Group V]

abbrev InjectiveHom (L T : Type*) [Group L] [Group T] :=
  { f : L →* T // Function.Injective f }

abbrev NormalSubgroups (L : Type*) [Group L] := { N : Subgroup L // N.Normal }

def injectiveHomsBySourceIso (e : L ≃* V) : InjectiveHom L T ≃ InjectiveHom V T where
  toFun f := ⟨f.val.comp e.symm.toMonoidHom, f.property.comp e.symm.injective⟩
  invFun f := ⟨f.val.comp e.toMonoidHom, f.property.comp e.injective⟩
  left_inv f := by apply Subtype.ext; ext x; exact congrArg f.val (e.symm_apply_apply x)
  right_inv f := by apply Subtype.ext; ext x; exact congrArg f.val (e.apply_symm_apply x)

private def kernelSort (f : L →* T) : NormalSubgroups L := ⟨f.ker, inferInstance⟩

private scoped instance (N : NormalSubgroups L) : N.val.Normal := N.property

/-- Descend to the quotient by the kernel, and recover the original map by precomposition. -/
def mapsWithKernelByInjectiveQuotient (N : NormalSubgroups L) :
    { f : L →* T // kernelSort f = N } ≃ InjectiveHom (L ⧸ N.val) T where
  toFun f := by
    have equality : f.val.ker = N.val := congrArg Subtype.val f.property
    let desc := QuotientGroup.lift N.val f.val equality.ge
    refine ⟨desc, desc.ker_eq_bot_iff.mp ?_⟩
    rw [Subgroup.eq_bot_iff_forall]
    intro t ht
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.val t
    have hx : f.val x = 1 := MonoidHom.mem_ker.mp ht
    exact MonoidHom.mem_ker.mp (show x ∈ (QuotientGroup.mk' N.val).ker by
      rw [QuotientGroup.ker_mk', ← equality]
      exact MonoidHom.mem_ker.mpr hx)
  invFun g := by
    refine ⟨g.val.comp (QuotientGroup.mk' N.val), Subtype.ext ?_⟩
    change (g.val.comp (QuotientGroup.mk' N.val)).ker = N.val
    apply Eq.trans _ (QuotientGroup.ker_mk' N.val)
    ext x
    change g.val (QuotientGroup.mk' N.val x) = 1 ↔ QuotientGroup.mk' N.val x = 1
    rw [← g.val.map_one, g.property.eq_iff]
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv g := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.val q
    rfl

theorem homCountBySortingKernels [Finite L] [Finite T] [Fintype (NormalSubgroups L)] :
    Nat.card (L →* T) = ∑ N : NormalSubgroups L, Nat.card (InjectiveHom (L ⧸ N.val) T) := by
  let : Finite (L →* T) := FunLike.finite _
  calc
    Nat.card (L →* T) =
        Nat.card (Σ N : NormalSubgroups L, {f : L →* T // kernelSort f = N}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv kernelSort).symm
    _ = ∑ N : NormalSubgroups L, Nat.card {f : L →* T // kernelSort f = N} :=
      Nat.card_sigma
    _ = _ := Finset.sum_congr rfl fun N _ => Nat.card_congr (mapsWithKernelByInjectiveQuotient N)

private theorem quotientOrderStrictOfNontrivialKernel [Finite L] (N : NormalSubgroups L)
    (ne : N.val ≠ ⊥) : Nat.card (L ⧸ N.val) < Nat.card L := by
  let : Nontrivial N.val := (Subgroup.nontrivial_iff_ne_bot N.val).2 ne
  have large := (Finite.one_lt_card_iff_nontrivial (α := N.val)).2 inferInstance
  have positive : 0 < N.val.index := N.val.index_eq_card.trans_gt Nat.card_pos
  calc
    Nat.card (L ⧸ N.val) = N.val.index := N.val.index_eq_card.symm
    _ < Nat.card N.val * N.val.index := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right large positive
    _ = Nat.card L := N.val.card_mul_index

private theorem injectionCountSubtractsNontrivialKernels [Finite L] [Finite T]
    [Fintype (NormalSubgroups L)] [DecidableEq (NormalSubgroups L)] :
    Nat.card (InjectiveHom L T) = Nat.card (L →* T) -
      ∑ N ∈ Finset.univ.erase (⟨⊥, inferInstance⟩ : NormalSubgroups L),
        Nat.card (InjectiveHom (L ⧸ N.val) T) := by
  let bottom : NormalSubgroups L := ⟨⊥, inferInstance⟩
  have equality := Finset.sum_erase_add Finset.univ
    (fun N : NormalSubgroups L => Nat.card (InjectiveHom (L ⧸ N.val) T)) (Finset.mem_univ bottom)
  rw [← homCountBySortingKernels, show (Nat.card (InjectiveHom (L ⧸ bottom.val) T)) =
    Nat.card (InjectiveHom L T) from Nat.card_congr (injectiveHomsBySourceIso QuotientGroup.quotientBot)] at equality
  rw [← equality, Nat.add_sub_cancel_left]

end KernelSorting

section CountInduction

variable {G H : Type homCountingLevels} [Group G] [Group H] [Finite G] [Finite H]

theorem injectionCountsFromSmallerKernelQuotients (bound : ℕ)
    (homEqual : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ bound →
      Nat.card (L →* G) = Nat.card (L →* H)) :
    ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ bound →
      Nat.card (InjectiveHom L G) = Nat.card (InjectiveHom L H) := by
  classical
  have help (m : ℕ) : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L = m → m ≤ bound →
      Nat.card (InjectiveHom L G) = Nat.card (InjectiveHom L H) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro L _ _ card small
      let : Fintype (NormalSubgroups L) := Fintype.ofFinite _
      rw [injectionCountSubtractsNontrivialKernels, injectionCountSubtractsNontrivialKernels,
        homEqual L (card.trans_le small)]
      congr 1
      refine Finset.sum_congr rfl (fun N hN => ?_)
      have ne : N.val ≠ ⊥ := fun h =>
        (Finset.mem_erase.mp hN).1 (Subtype.ext h)
      have smaller : Nat.card (L ⧸ N.val) < m := (quotientOrderStrictOfNontrivialKernel N ne).trans_eq card
      exact ih _ smaller (L ⧸ N.val) rfl (smaller.le.trans small)
  intro L _ _ h
  exact help (Nat.card L) L rfl h

/-- The two tests with the target groups themselves give injections in both directions. -/
noncomputable def finiteGroupsIsoByKernelSortedHomCounts
    (homEqual : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ max (Nat.card G) (Nat.card H) →
      Nat.card (L →* G) = Nat.card (L →* H)) : G ≃* H := by
  classical
  have injEqual := injectionCountsFromSmallerKernelQuotients _ homEqual
  let : Finite (G →* G) := FunLike.finite _
  let : Finite (H →* H) := FunLike.finite _
  have GG : 0 < Nat.card (InjectiveHom G G) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id _, fun _ _ h => h⟩⟩, inferInstance⟩
  have HH : 0 < Nat.card (InjectiveHom H H) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id _, fun _ _ h => h⟩⟩, inferInstance⟩
  rw [injEqual G (le_max_left _ _)] at GG
  rw [← injEqual H (le_max_right _ _)] at HH
  let f := (Nat.card_pos_iff.mp GG).1.some
  let g := (Nat.card_pos_iff.mp HH).1.some
  have equal := le_antisymm (Nat.card_le_card_of_injective f.val f.property)
    (Nat.card_le_card_of_injective g.val g.property)
  let : Fintype G := Fintype.ofFinite _
  let : Fintype H := Fintype.ofFinite _
  let e : G ≃ H := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using equal)
  exact MulEquiv.ofBijective f.val ⟨f.property, f.property.surjective_of_finite e⟩

end CountInduction

section HomCountCancellation

variable {L X Y : Type*} [Group L] [Group X] [Group Y]

def homsByTargetIso (e : X ≃* Y) : (L →* X) ≃ (L →* Y) where
  toFun f := e.toMonoidHom.comp f
  invFun f := e.symm.toMonoidHom.comp f
  left_inv f := MonoidHom.ext (fun x => e.symm_apply_apply (f x))
  right_inv f := MonoidHom.ext (fun x => e.apply_symm_apply (f x))

theorem homCountOfTwoFactors :
    Nat.card (L →* (X × Y)) = Nat.card (L →* X) * Nat.card (L →* Y) := by
  let e : (L →* X × Y) ≃ (L →* X) × (L →* Y) :=
    ⟨fun f => ((MonoidHom.fst X Y).comp f, (MonoidHom.snd X Y).comp f),
      fun f => f.1.prod f.2, fun _ => MonoidHom.ext (fun _ => rfl), fun _ => rfl⟩
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

variable {A B G H : Type homCountingLevels} [Group A] [Group B] [Group G] [Group H] [Finite A] [Finite B]

noncomputable def finiteCancellationByDividingHomCounts
    (hG : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Finite (L →* G))
    (same : G ≃* H) (products : A × G ≃* B × H) : A ≃* B := by
  apply finiteGroupsIsoByKernelSortedHomCounts
  intro L _ _ _
  let : Finite (L →* G) := hG L
  have sameCount := Nat.card_congr (homsByTargetIso (L := L) same)
  have productCount := Nat.card_congr (homsByTargetIso (L := L) products)
  rw [homCountOfTwoFactors, homCountOfTwoFactors, ← sameCount] at productCount
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos productCount

end HomCountCancellation

universe u

theorem lovasz_groups {G H : Type u} [Group G] [Group H] [Finite G] [Finite H]
    (equal : ∀ (T : Type u) [Group T] [Finite T], Nat.card (T →* G) = Nat.card (T →* H)) :
    Nonempty (G ≃* H) :=
  ⟨finiteGroupsIsoByKernelSortedHomCounts (fun T _ _ _ => equal T)⟩

theorem cancel_groups {G H K : Type u} [Group G] [Group H] [Group K] [Finite G] [Finite H]
    [Finite K] (e : G × K ≃* H × K) : Nonempty (G ≃* H) :=
  ⟨finiteCancellationByDividingHomCounts (fun _ _ _ => FunLike.finite _) (MulEquiv.refl K) e⟩

abbrev R := ZMod 3

@[ext] structure Triple where
  a : R
  b : R
  c : R
  deriving DecidableEq, Fintype

instance : Group Triple where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0,0,0⟩
  inv x := ⟨-x.a,-x.b,-x.c + x.a*x.b⟩
  mul_assoc x y z := by
    refine Triple.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
    change x.c + y.c + x.a*y.b + z.c + (x.a + y.a)*z.b =
      x.c + (y.c + z.c + y.a*z.b) + x.a*(y.b + z.b)
    ring
  one_mul x := by
    refine Triple.ext (zero_add _) (zero_add _) ?_
    change 0 + x.c + 0*x.b = x.c
    ring
  mul_one x := by
    refine Triple.ext (add_zero _) (add_zero _) ?_
    change x.c + 0 + x.a*0 = x.c
    ring
  inv_mul_cancel x := by
    refine Triple.ext (neg_add_cancel _) (neg_add_cancel _) ?_
    change -x.c + x.a*x.b + x.c + -x.a*x.b = 0
    ring

private abbrev Flat := (R × R) × R × R

private def pairs : {p : Triple × Triple // p.1 * p.2 = p.2 * p.1} ≃
    {v : Flat // v.1.1 * v.2.2 = v.2.1 * v.1.2} × (R × R) where
  toFun p := (⟨((p.val.1.a,p.val.1.b),(p.val.2.a,p.val.2.b)),by
    have e := congrArg Triple.c p.property
    change p.val.1.c + p.val.2.c + p.val.1.a * p.val.2.b =
      p.val.2.c + p.val.1.c + p.val.2.a * p.val.1.b at e
    rw [add_comm p.val.2.c] at e
    exact add_left_cancel e⟩,(p.val.1.c,p.val.2.c))
  invFun v := ⟨(⟨v.1.val.1.1,v.1.val.1.2,v.2.1⟩,⟨v.1.val.2.1,v.1.val.2.2,v.2.2⟩),by
    apply Triple.ext
    · exact add_comm _ _
    · exact add_comm _ _
    · exact congrArg₂ (· + ·) (add_comm _ _) v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem two_of_27 :
    (∀ x y : Triple, x * y = ⟨x.a + y.a,x.b + y.b,x.c + y.c + x.a * y.b⟩) ∧
    Nat.card Triple = 27 ∧ (∀ x : Triple, x ^ 3 = 1) ∧
    Nat.card {p : Triple × Triple // p.1 * p.2 = p.2 * p.1} = 297 := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro x
    have zero (r : R) : 3 * r = 0 := by revert r; decide
    rw [pow_succ,sq]
    apply Triple.ext
    · change x.a + x.a + x.a = 0
      linear_combination zero x.a
    · change x.b + x.b + x.b = 0
      linear_combination zero x.b
    · change x.c + x.c + x.a*x.b + x.c + (x.a + x.a)*x.b = 0
      linear_combination zero x.c + x.b * zero x.a
  · rw [Nat.card_congr pairs,Nat.card_prod,Nat.card_prod,Nat.card_zmod,
      Nat.card_eq_fintype_card,Fintype.card_subtype]
    decide

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Groups
