import Arche.Lessons.Astra.LinearTransvections1.Generate
import Arche.Lessons.Astra.LinearTransvections1.Relations
import Arche.Lessons.First.W3Natural.Groups
import Arche.Lessons.CertFour.LinIwasawa.SmallFields

namespace Arche.Lessons.Astra.LinearTransvections1.Perfect
open Matrix Relations
open Matrix.SpecialLinearGroup (toGL)
open Arche.Lessons.CertFour.LinIwasawa
open scoped MatrixGroups commutatorElement

variable {F : Type*} [Field F] {n : ℕ}

private lemma sufficient (H : Subgroup SL(n+1,F))
    (h : ∀ (i j : Fin (n+1)) (e : i ≠ j) (a : F), E e a ∈ H) : H = ⊤ := by
  apply top_unique
  rw [← (Generate.byRows n F).1.1, Subgroup.closure_le]
  rintro _ ⟨⟨i,j,e,a⟩,rfl⟩
  exact h i j e a

private lemma derived (x y : SL(n,F)) : ⁅x,y⁆ ∈ commutator SL(n,F) :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private theorem sl (h : 3 ≤ n+1 ∨ ∃ a : F, a ≠ 0 ∧ a^2 ≠ 1) :
    commutator SL(n+1,F) = ⊤ := by
  apply sufficient
  intro i j e c
  rcases h with h | ⟨a,ha,hs⟩
  · obtain ⟨k,ki,kj⟩ := ENat.exists_ne_ne_of_three_le
      (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast h) i j
    simpa only [chain ki.symm kj e, mul_one] using derived (E ki.symm c) (E kj 1)
  · let D := SpecialLinearGroup.diag2n e a ha
    let x := c / (a^2-1)
    have he : ⁅D,E e x⁆ = E e c := by
      apply SpecialLinearGroup.toGL_injective
      rw [map_commutatorElement, diagComm _ _ (SpecialLinearGroup.diag2n_coe e a ha)]
      simp only [↓reduceIte, ite_eq_right e.symm, inv_inv, ← sq, x, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)]
    exact he ▸ derived D (E e x)

private theorem gl (h : 3 ≤ n+1 ∨ ∃ a : F, a ≠ 0 ∧ a ≠ 1) :
    commutator (GL (Fin (n+1)) F) =
      (toGL : SL(n+1,F) →* GL (Fin (n+1)) F).range := by
  refine le_antisymm ?_ ?_
  · rw [SpecialLinearGroup.range_toGL_eq_ker_det]
    exact Group.Abelianization.commutator_le_ker _
  · have full : (commutator (GL (Fin (n+1)) F)).comap toGL = ⊤ := by
      apply sufficient
      intro i j e c
      rw [Subgroup.mem_comap]
      rcases h with h | ⟨a,ha,hs⟩
      · obtain ⟨k,ki,kj⟩ := ENat.exists_ne_ne_of_three_le
          (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; exact_mod_cast h) i j
        have t : ⁅toGL (E ki.symm c),toGL (E kj 1)⁆ = toGL (E e c) := by
          rw [← map_commutatorElement, chain ki.symm kj e, mul_one]
        rw [← t]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      · let d : Fin (n+1) → Fˣ := fun k => if k = i then Units.mk0 a ha else 1
        let D := GeneralLinearGroup.diagonal d
        have t := diagComm D (fun k => (d k : F)) rfl e (c / (a-1))
        simp only [d, ↓reduceIte, ite_eq_right e.symm, Units.val_mk0, Units.val_one, inv_one,
          mul_one, mul_div_cancel₀ _ (sub_ne_zero.mpr hs)] at t
        rw [← t]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rintro _ ⟨x,rfl⟩
    exact show x ∈ (commutator (GL (Fin (n+1)) F)).comap toGL from full.symm ▸ Subgroup.mem_top x


private lemma outside (s : Finset F) (h : Nat.card F ≠ 2)
    (hs : s.card ≤ 2 ∨ s.card ≤ 3 ∧ Nat.card F ≠ 3) : ∃ a : F, a ∉ s := by
  classical
  by_contra! ha
  let f : F → ↥s := fun a => ⟨a,ha a⟩
  have hf : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  let := Finite.of_injective f hf
  let := Fintype.ofFinite F
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at hc
  have lb : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  omega

private lemma idx {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (commutator G).index = (commutator H).index := by
  have hs : Function.Surjective e.toMonoidHom := e.surjective
  rw [← map_commutator_of_surjective hs, Subgroup.index_map_of_bijective (f:=e.toMonoidHom) e.bijective]


private theorem three (h : Nat.card F = 3) : (commutator SL(2,F)).index = 3 := by
  classical
  let := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  let := Fintype.ofFinite F
  obtain ⟨e⟩ := (SmallFields.three h).2.2.2
  let f := QuotientGroup.mk' (Subgroup.center SL(2,F))
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have hk : f.ker ≤ commutator SL(2,F) := by
    unfold f
    rw [QuotientGroup.ker_mk']
    intro A hA
    obtain ⟨r,hr,he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    rw [Fintype.card_fin] at hr
    rcases sq_eq_one_iff.mp hr with rfl|rfl
    · have h1 : A = 1 := Subtype.ext (by simpa using he.symm)
      rw [h1]; exact one_mem _
    have hz := card_nsmul_eq_zero' (x := (1:F))
    rw [h] at hz
    have z : (3 : F) = 0 := by simpa using hz
    let i : SL(2,F) := ⟨!![0,-1;1,0],by simp [det_fin_two]⟩
    let j : SL(2,F) := ⟨!![1,1;1,-1],by simp [det_fin_two]; linear_combination -z⟩
    have rel : i*j = A*j*i := by
      apply Subtype.ext
      change (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) F) * !![1,1;1,-1] =
        A.val * !![1,1;1,-1] * !![0,-1;1,0]
      rw [← he]
      ext x y
      fin_cases x <;> fin_cases y <;> simp [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.scalar_apply, Matrix.diagonal_apply]
    have hh : ⁅i,j⁆ = A := by
      rw [commutatorElement_def,rel,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hh ▸ derived i j
  rw [← Subgroup.index_map_eq _ hf hk, map_commutator_of_surjective hf, idx e,
    ← alternatingGroup.kleinFour_eq_commutator (by simp)]
  have hc := (alternatingGroup.kleinFour (Fin 4)).card_mul_index
  rw [alternatingGroup.kleinFour_card_of_card_eq_four (by simp),
    alternatingGroup.card_of_card_eq_four (by simp)] at hc
  omega

theorem certificate (n : ℕ) (F : Type*) [Field F] :
    ((n+1 ≠ 2 ∨ (Nat.card F ≠ 2 ∧ Nat.card F ≠ 3)) → commutator SL(n+1,F) = ⊤) ∧
    ((n+1 ≠ 2 ∨ Nat.card F ≠ 2) → commutator (GL (Fin (n+1)) F) =
      (toGL : SL(n+1,F) →* GL (Fin (n+1)) F).range) ∧
    (Nat.card F = 2 → (commutator SL(2,F)).index = 2 ∧
      commutator (GL (Fin 2) F) ≠ (toGL : SL(2,F) →* GL (Fin 2) F).range) ∧
    (Nat.card F = 3 → (commutator SL(2,F)).index = 3) := by
  classical
  refine ⟨?_,?_,?_,three⟩
  · intro h
    by_cases hn : n = 0
    · subst n
      apply sufficient
      intro i j e
      exact (e (by omega)).elim
    apply sl
    by_cases h3 : 3 ≤ n+1
    · exact .inl h3
    obtain ⟨h2,h3'⟩ := h.resolve_left (by omega)
    obtain ⟨a,ha⟩ := outside ({0,1,-1} : Finset F) h2 (.inr ⟨Finset.card_le_three,h3'⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact .inr ⟨a,ha.1,fun e => (sq_eq_one_iff.mp e).elim ha.2.1 ha.2.2⟩
  · intro h
    by_cases hn : n = 0
    · subst n
      refine le_antisymm ?_ ?_
      · rw [SpecialLinearGroup.range_toGL_eq_ker_det]
        exact Group.Abelianization.commutator_le_ker _
      rintro _ ⟨x,rfl⟩
      have hx : x = 1 := by
        apply Subtype.ext
        ext i j
        fin_cases i; fin_cases j
        have t := x.2
        rw [det_fin_one] at t
        exact t
      rw [hx,map_one]; exact one_mem _
    apply gl
    by_cases h2 : Nat.card F = 2
    · left; omega
    obtain ⟨a,ha⟩ := outside ({0,1} : Finset F) h2 (.inl Finset.card_le_two)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact .inr ⟨a,ha⟩
  · intro h
    let := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
    let := Fintype.ofFinite F
    obtain ⟨_,⟨e⟩,hm,ht,-⟩ := SmallFields.two h
    have hg : (commutator (GL (Fin 2) F)).index = 2 := by
      rw [idx ((MulEquiv.ofBijective _ hm).trans e),
        Arche.Lessons.First.W3Natural.Groups.derived, alternatingGroup.index_eq_two]
    refine ⟨(idx (MulEquiv.ofBijective _ ht)).trans hg,fun eq => ?_⟩
    rw [eq, MonoidHom.range_eq_top.mpr ht.2, Subgroup.index_top] at hg
    contradiction

end Arche.Lessons.Astra.LinearTransvections1.Perfect

