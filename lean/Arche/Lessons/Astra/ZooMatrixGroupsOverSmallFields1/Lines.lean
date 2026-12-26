import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Quotient
import Arche.Lessons.CertFour.PermSmall.NormalS4

namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines

open Matrix SpecialLinearGroup OnePoint
open Special
open Arche.Lessons.CertFour.LinIwasawa
open Arche.Lessons.CertFour.PermSmall
open Arche.Lessons.Linear.InvolutionsAndQuaternionsInSL2
open scoped MatrixGroups

abbrev L := GL (Fin 2) F
abbrev S := Equiv.Perm (Fin 4)

/-- Label the four lines by the slopes ∞, 0, 1, −1 (first coordinate over second). -/
def point : Fin 4 → OnePoint F := ![∞,↑(0:F),↑(1:F),↑(-1:F)]

noncomputable def labels : Fin 4 ≃ OnePoint F := Equiv.ofBijective point (by
  apply (Fintype.bijective_iff_injective_and_card point).mpr
  refine ⟨?_,?_⟩
  · unfold Function.Injective; decide
  · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Line.card_line]
    simp [F])

noncomputable def π : L →* S := labels.symm.permCongrHom.toMonoidHom.comp
  ((SmallFields.moeb F).comp ProjGenLinGroup.mk)

lemma kernel (g : L) : g ∈ π.ker ↔ g = 1 ∨ g = -1 := by
  have hu : Function.Injective (labels.symm.permCongrHom.toMonoidHom.comp (SmallFields.moeb F)) :=
    labels.symm.permCongrHom.injective.comp SmallFields.moeb_injective
  rw [MonoidHom.mem_ker]
  change (labels.symm.permCongrHom.toMonoidHom.comp (SmallFields.moeb F))
    (ProjGenLinGroup.mk g) = 1 ↔ _
  rw [← map_one (labels.symm.permCongrHom.toMonoidHom.comp (SmallFields.moeb F)), hu.eq_iff,
    ← ProjGenLinGroup.mk_one, Line.mk_eq]
  constructor
  · rintro ⟨u,hu⟩
    have h : u.val = 1 ∨ u.val = -1 :=
      (by decide : ∀ x : F, x ≠ 0 → x = 1 ∨ x = -1) _ u.ne_zero
    rcases h with h|h
    · left; ext i j; simpa [h] using hu i j
    · right; ext i j; simpa [h, neg_eq_iff_eq_neg] using hu i j
  · rintro (rfl|rfl)
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩

lemma kcard : Nat.card π.ker = 2 := by
  have h : (π.ker : Set L) = {1,-1} := Set.ext kernel
  change (π.ker : Set L).ncard = 2
  rw [h, Set.ncard_pair]
  exact fun e ↦ (by decide : (1:F) ≠ -1) (by simpa using congrArg (fun g : L ↦ g.val 0 0) e)

lemma onto : Function.Surjective π := by
  have hg : Nat.card L = 48 := by
    rw [Matrix.card_GL_field]
    decide
  apply MonoidHom.range_eq_top.mp
  apply π.range.eq_top_of_card_eq
  have he := Subgroup.card_ker_mul_card_range π
  rw [kcard,hg] at he
  rw [Shared.card_S4]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he

lemma quaternion : ∃ Q : Subgroup G, (Q : Set G) = signed a b ∧ Nat.card Q = 8 ∧
    ∀ x : G, x ∈ Q ↔ orderOf x ∣ 4 := by
  obtain ⟨hc,_,_,_,_,_,_,hm⟩ := table a b (by decide) (by decide) (by decide)
  obtain ⟨Q,hQ⟩ := subgroup a b hm
  refine ⟨Q,hQ,(eightElements (by decide : (2:F) ≠ 0) a b (by decide) (by decide)
    (by decide) hc Q hQ).1,?_⟩
  intro x
  have h : x ∈ Q ↔ x = 1 ∨ x = -1 ∨ orderOf x = 4 := by
    change x ∈ (Q : Set G) ↔ _ ∨ _ ∨ x ∈ ByOrder 4
    rw [hQ, sets.2.2.2.1]
    simp [signed, four, show a * b = c by decide]
  rw [h]
  have hc := orderCases x
  have ht := orderTwoOdd (by decide : (2:F) ≠ 0) x
  have ho := orderOf_eq_one_iff (x := x)
  rw [← ho,← ht]
  have ho' : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 ∨ orderOf x = 3 ∨ orderOf x = 6 := by grind
  rcases ho' with e|e|e|e|e <;> rw [e] <;> decide

lemma image (Q : Subgroup G) (hQ : ∀ x : G, x ∈ Q ↔ orderOf x ∣ 4) :
    (Q.map toGL).Normal := by
  have mem (x : L) : x ∈ Q.map toGL ↔ GeneralLinearGroup.det x = 1 ∧ orderOf x ∣ 4 := by
    constructor
    · rintro ⟨g,hg,rfl⟩
      rw [orderOf_injective _ toGL_injective, coeToGL_det]
      exact ⟨rfl, (hQ _).mp hg⟩
    · rintro ⟨hx,ho⟩
      have hm : x ∈ (toGL : G →* L).range := by rw [range_toGL_eq_ker_det]; exact hx
      obtain ⟨g,rfl⟩ := hm
      rw [orderOf_injective _ toGL_injective] at ho
      exact ⟨g,(hQ _).mpr ho,rfl⟩
  constructor
  intro x hx g
  obtain ⟨hd,ho⟩ := (mem _).mp hx
  rw [mem,map_mul,map_mul,map_inv,hd,mul_one,mul_inv_cancel]
  change _ ∧ orderOf ((MulAut.conj g).toMonoidHom x) ∣ 4
  rw [orderOf_injective _ (MulAut.conj g).injective]
  exact ⟨rfl,ho⟩

lemma two_images (Q : Subgroup G) (hq : Nat.card Q = 8) (hQ : ∀ x : G, x ∈ Q ↔ orderOf x ∣ 4) :
    (toGL : G →* L).range.map π = alternatingGroup (Fin 4) ∧
    (Q.map toGL).map π = Shared.V := by
  have hk : π.ker ≤ Q.map toGL := by
    intro x hx
    rcases (kernel _).mp hx with rfl|rfl
    · exact Subgroup.one_mem _
    · refine ⟨-1,(hQ _).mpr ?_,Units.ext rfl⟩
      rw [(orderTwoOdd (by decide : (2:F) ≠ 0) _).mpr rfl]
      decide
  have hs : π.ker ≤ (toGL : G →* L).range :=
    hk.trans (Subgroup.map_le_range _ _)
  have h₁ := Quotient.image_card π _ hs
  have h₂ := Quotient.image_card π _ hk
  rw [kcard,← Nat.card_congr (MonoidHom.ofInjective toGL_injective).toEquiv,card] at h₁
  rw [kcard,Subgroup.card_map_of_injective toGL_injective,hq] at h₂
  constructor
  · apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have hi := ((toGL : G →* L).range.map π).index_mul_card
    rw [Shared.card_S4, show Nat.card ((toGL : G →* L).range.map π) = 12 by omega] at hi
    omega
  · have hm := Subgroup.Normal.map (image Q hQ) π onto
    rcases (NormalS4.byClassSizes.1 _).mp hm with h | h | h | h
    · rw [h,Subgroup.card_bot] at h₂; omega
    · exact h
    · rw [h,Shared.card_A4] at h₂; omega
    · rw [h,Subgroup.card_top,Shared.card_S4] at h₂; omega


theorem four_lines :
    (∀ g : L, ∀ i : Fin 4, point (π g i) = g • point i) ∧
    (∀ g : L, g ∈ π.ker ↔ g = 1 ∨ g = -1) ∧
    Function.Surjective π ∧ Nonempty ((L ⧸ π.ker) ≃* S) ∧
    (toGL : G →* L).range.map π = alternatingGroup (Fin 4) ∧
    ∃ Q : Subgroup G, (Q : Set G) = {1,-1,a,-a,b,-b,c,-c} ∧
      (Q.map toGL).Normal ∧ (Q.map toGL).map π = Shared.V ∧
      Shared.V.Normal ∧ Nat.card Shared.V = 4 := by
  obtain ⟨Q,hs,hq,hQ⟩ := quaternion
  obtain ⟨ha,hv⟩ := two_images Q hq hQ
  refine ⟨?_,kernel,onto,⟨QuotientGroup.quotientKerEquivOfSurjective π onto⟩,
    ha,Q,?_,image _ hQ,hv,?_,Shared.card_V⟩
  · intro g i
    exact labels.apply_symm_apply (g • point i)
  · rw [hs,signed,show a*b = c by decide]
  · rw [← hv]
    exact Subgroup.Normal.map (image _ hQ) π onto

end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Lines
