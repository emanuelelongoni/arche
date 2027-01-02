import Arche.Lessons.Astra.LinearPslSimple1.Derived

open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise
open Matrix.SpecialLinearGroup MulAction

namespace Arche.Lessons.Astra.LinearPslSimple1.Iwasawa
open Shared

variable {F : Type*} [Field F] {n : ℕ}

noncomputable def line (F : Type*) [Field F] (i : Fin n) : Points n F :=
  Projectivization.mk F (Pi.single i 1 : Fin n → F) (Pi.single_ne_zero_iff.mpr one_ne_zero)

noncomputable abbrev Q (F : Type*) [Field F] (i : Fin n) : Subgroup SL(n,F) :=
  lineStab (line F i).submodule

/-- The first column stays fixed and every row other than the selected row is unchanged. -/
lemma shape (i : Fin n) (A : SL(n,F)) :
    A ∈ Q F i ↔ A • (Pi.single i 1 : Fin n → F) = Pi.single i 1 ∧
      ∀ w : Fin n → F, ∀ j, j ≠ i → (A • w) j = w j := by
  unfold Q line
  rw [Projectivization.submodule_mk]
  constructor
  · intro h
    refine ⟨lineStab_fix_of_span _ A h, ?_⟩
    intro w j hj
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h w)
    exact sub_eq_zero.mp (by simpa [hj] using (congrFun hc j).symm)
  · rintro ⟨_,h⟩ w
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(A • w) i - w i, ?_⟩
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, h w j hj]

lemma le_stab (F : Type*) [Field F] (i : Fin n) :
    Q F i ≤ stabilizer SL(n,F) (line F i) := by
  intro A h
  apply mem_stabilizer_iff.mpr
  unfold line
  rw [Projectivization.smul_mk]
  simp [((shape i A).mp h).1]

lemma normal (F : Type*) [Field F] (i : Fin n) :
    ((Q F i).subgroupOf (stabilizer SL(n,F) (line F i))).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (le_stab F i)]
  intro a g ha hg
  have h := mem_stabilizer_iff.mp hg
  have he : MulAut.conj g • Q F i = Q F i := by
    unfold Q
    rw [← lineStab_smul, ← PSL.smul_submodule, h]
  rw [← he]
  exact ⟨a,ha,rfl⟩

lemma conjugates (F : Type*) [Field F] (i : Fin n) [Nontrivial (Fin n)] :
    (⨆ g : SL(n,F), MulAut.conj g • Q F i) = ⊤ := by
  apply top_le_iff.mp
  rw [← (family (n := n) (F := F)).is_generator]
  apply iSup_le
  intro p
  obtain ⟨g,rfl⟩ := exists_smul_eq SL(n,F) (line F i) p
  rw [MulAction.IwasawaStructure.is_conj]
  exact le_iSup (fun g : SL(n,F) ↦ MulAut.conj g • Q F i) g

lemma image :
    (commutator SL(2,F)).map (QuotientGroup.mk' (Subgroup.center SL(2,F))) =
      commutator PSL(2,F) := by
  rw [commutator, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  rfl

theorem criterion (F : Type*) [Field F] (hn : 2 ≤ n) :
    IsPreprimitive SL(n,F) (Points n F) ∧
    (toPermHom SL(n,F) (Points n F)).ker = Subgroup.center SL(n,F) ∧
    (∀ i : Fin n, (∀ A : SL(n,F), A ∈ Q F i ↔
      A • (Pi.single i 1 : Fin n → F) = Pi.single i 1 ∧
      ∀ w : Fin n → F, ∀ j, j ≠ i → (A • w) j = w j) ∧
      Q F i ≤ stabilizer SL(n,F) (line F i) ∧
      ((Q F i).subgroupOf (stabilizer SL(n,F) (line F i))).Normal ∧
      IsMulCommutative (Q F i) ∧
      (⨆ g : SL(n,F), MulAut.conj g • Q F i) = ⊤) ∧
    (∀ N : Subgroup SL(n,F), N.Normal → N ≤ Subgroup.center SL(n,F) ∨
      commutator SL(n,F) ≤ N) ∧
    (Good n F → IsSimpleGroup PSL(n,F)) ∧
    (Nat.card F = 2 → Nat.card PSL(2,F) = 6 ∧ ¬IsSimpleGroup PSL(2,F) ∧
      Nat.card (commutator SL(2,F)) = 3 ∧
      ∃ N : Subgroup PSL(2,F), N.Normal ∧ Nat.card N = 3) ∧
    (Nat.card F = 3 → Nat.card PSL(2,F) = 12 ∧ ¬IsSimpleGroup PSL(2,F) ∧
      Nat.card (commutator SL(2,F)) = 8 ∧
      Subgroup.center SL(2,F) ≤ commutator SL(2,F) ∧
      Nonempty (QuaternionGroup 2 ≃* commutator SL(2,F)) ∧
      ∃ N : Subgroup PSL(2,F), N.Normal ∧ Nat.card N = 4) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine ⟨inferInstance, Projectivization.SL_mulAction_ker,
    fun i ↦ ⟨shape i, le_stab F i, normal F i, family.is_comm (line F i), conjugates F i⟩,
    fun N _ ↦ dichotomy hn N, simple hn, ?_, ?_⟩
  · intro h
    have hs := (Derived.two h).1
    refine ⟨(Small.twoCard h).1, Small.bad (.inl h), hs,
      (commutator SL(2,F)).map (QuotientGroup.mk' (Subgroup.center SL(2,F))), ?_, ?_⟩
    · rw [image]; infer_instance
    · rw [image]
      exact (Small.twoCard h).2
  · intro h
    obtain ⟨_,_,hq,hz,⟨e⟩,_⟩ := Derived.three h
    refine ⟨(Small.threeCard h).1, Small.bad (.inr h), hq,hz,⟨e⟩,
      (commutator SL(2,F)).map (QuotientGroup.mk' (Subgroup.center SL(2,F))), ?_, ?_⟩
    · rw [image]; infer_instance
    · rw [image]
      exact (Small.threeCard h).2

end Arche.Lessons.Astra.LinearPslSimple1.Iwasawa
