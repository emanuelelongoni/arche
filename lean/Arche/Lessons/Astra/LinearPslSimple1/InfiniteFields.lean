import Arche.Lessons.Astra.LinearPslSimple1.Shared

open Matrix.SpecialLinearGroup
open scoped MatrixGroups
namespace Arche.Lessons.Astra.LinearPslSimple1.InfiniteFields

open Shared
variable {F : Type*} [Field F] {n : ℕ}

theorem center_root (F : Type*) [Field F] (hn : 2 ≤ n) :
    Nonempty (Subgroup.center SL(n,F) ≃* rootsOfUnity n F) := by
  have h := center_equiv_rootsOfUnity' (R := F) (⟨0,by omega⟩ : Fin n)
  rw [Fintype.card_fin] at h
  exact ⟨h⟩

theorem sl_iff (hn : 2 ≤ n) (hF : Good n F) :
    IsSimpleGroup SL(n,F) ↔ Subgroup.center SL(n,F) = ⊥ := by
  constructor
  · intro hs
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center SL(n,F)) with hz|hz
    · exact hz
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i ≠ j := fun he ↦ zero_ne_one (congrArg Fin.val he)
    have hm : transvection hij (1:F) ∈ Subgroup.center SL(n,F) := hz ▸ Subgroup.mem_top _
    exact (one_ne_zero ((transvection_mem_center_iff hij _).mp hm)).elim
  · intro hz
    have := simple hn hF
    exact (MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center SL(n,F)))
      ⟨(MonoidHom.ker_eq_bot_iff _).mp ((QuotientGroup.ker_mk' _).trans hz),
        QuotientGroup.mk'_surjective _⟩).isSimpleGroup

theorem center_iff (F : Type*) [Field F] (hn : 2 ≤ n) :
    Subgroup.center SL(n,F) = ⊥ ↔ ∀ a : F, a ^ n = 1 → a = 1 := by
  constructor
  · intro hz a ha
    let M : SL(n,F) := ⟨Matrix.scalar (Fin n) a, by simp [ha]⟩
    have hm : M ∈ Subgroup.center SL(n,F) := mem_center_iff.mpr
      ⟨a,by simpa using ha,rfl⟩
    rw [hz, Subgroup.mem_bot] at hm
    let i : Fin n := ⟨0,by omega⟩
    simpa [M] using congrArg (fun x : SL(n,F) ↦ x.val i i) hm
  · intro h
    apply (Subgroup.center SL(n,F)).eq_bot_iff_forall.mpr
    intro M hm
    obtain ⟨a, ha, hM⟩ := mem_center_iff.mp hm
    rw [Fintype.card_fin] at ha
    rw [h a ha, map_one] at hM
    exact Subtype.ext hM.symm

theorem infinite_psl (F : Type*) [Field F] [Infinite F] (hn : 2 ≤ n) :
    Infinite PSL(n,F) ∧ IsSimpleGroup PSL(n,F) ∧
    (IsSimpleGroup SL(n,F) ↔ ∀ a : F, a ^ n = 1 → a = 1) ∧
    Nat.card (Subgroup.center SL(n,F)) ≤ n := by
  have hg : Good n F := by simp [Good, Nat.card_eq_zero_of_infinite]

  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := fun he ↦ zero_ne_one (congrArg Fin.val he)
  have hsl : Infinite SL(n,F) := Infinite.of_injective (transvection hij) (by
    intro a b he
    simpa [transvection_coe, hij] using congrArg (fun x : SL(n,F) ↦ x.val i j) he)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e⟩ := center_root F hn
  have hc := Finite.of_equiv _ e.symm.toEquiv
  have hb : Nat.card (Subgroup.center SL(n,F)) ≤ n :=
    (Nat.card_congr e.toEquiv).trans_le (card_rootsOfUnity F n)
  refine ⟨?_, simple hn hg, (sl_iff hn hg).trans (center_iff _ hn), hb⟩
  exact ⟨fun h ↦ hsl.not_finite ((finite_iff_subgroup_quotient
    (Subgroup.center SL(n,F))).mpr ⟨hc,h⟩)⟩

theorem ordered_iff (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Infinite K] (hn : 2 ≤ n) : IsSimpleGroup SL(n,K) ↔ Odd n := by
  rw [(infinite_psl K hn).2.2.1]
  exact ⟨fun h ↦ Nat.not_even_iff_odd.mp fun he ↦
    (by norm_num : (-1:K) ≠ 1) (h _ he.neg_one_pow),
    fun ho a ha ↦ ho.pow_injective (ha.trans (one_pow _).symm)⟩

theorem all_fields (F : Type*) [Field F] [Infinite F] (hn : 2 ≤ n) :
    (Infinite PSL(n,F) ∧ IsSimpleGroup PSL(n,F) ∧
      (IsSimpleGroup SL(n,F) ↔ ∀ a : F, a ^ n = 1 → a = 1) ∧
      Nat.card (Subgroup.center SL(n,F)) ≤ n) ∧
    IsSimpleGroup PSL(2,ℚ) ∧ IsSimpleGroup PSL(2,ℝ) ∧ IsSimpleGroup PSL(2,ℂ) ∧
    (IsSimpleGroup SL(n,ℝ) ↔ Odd n) ∧ (IsSimpleGroup SL(n,ℚ) ↔ Odd n) ∧
    IsSimpleGroup SL(3,ℝ) ∧ ¬IsSimpleGroup SL(n,ℂ) := by
  refine ⟨infinite_psl F hn,(infinite_psl ℚ (le_refl 2)).2.1,
    (infinite_psl ℝ (le_refl 2)).2.1,(infinite_psl ℂ (le_refl 2)).2.1,
    ordered_iff ℝ hn,ordered_iff ℚ hn,(ordered_iff ℝ (by decide : 2 ≤ 3)).mpr ⟨1,rfl⟩,?_⟩
  intro hs
  have h := (sl_iff hn (by simp [Good, Nat.card_eq_zero_of_infinite] : Good n ℂ)).mp hs
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e⟩ := center_root ℂ hn
  have hc := Nat.card_congr e.toEquiv
  rw [Complex.card_rootsOfUnity, h, Subgroup.card_bot] at hc
  omega

end Arche.Lessons.Astra.LinearPslSimple1.InfiniteFields
