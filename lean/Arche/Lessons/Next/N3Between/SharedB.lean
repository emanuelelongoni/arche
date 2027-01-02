import Arche.Lessons.Galois.Correspondence

/-!
# Lists of subgroups and lists of fields

Auxiliary lemmas for `CubeRootFields` and `TenFields`: a finite table of all subgroups of a finite
group, the field that belongs to an entry, and the list of all fields in between.
-/

namespace Arche.Lessons.Next.N3Between.SharedB

open IntermediateField Module

/-- The finite set `S` is a subgroup. -/
def IsSub {G : Type*} [Group G] (S : Finset G) : Prop :=
  1 ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ ∀ a ∈ S, a⁻¹ ∈ S

instance {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Decidable (IsSub S) := by
  unfold IsSub; infer_instance

/-- The subgroup of `G` that belongs to a finite subgroup of `P` under `Φ : G ≃* P`. -/
def pull {G P : Type*} [Group G] [Group P] (Φ : G ≃* P) (S : Finset P) (h : IsSub S) :
    Subgroup G where
  carrier := {g | Φ g ∈ S}
  one_mem' := by simpa using h.1
  mul_mem' {a b} ha hb := by simpa using h.2.1 _ ha _ hb
  inv_mem' {a} ha := by simpa using h.2.2 _ ha

theorem mem_pull {G P : Type*} [Group G] [Group P] (Φ : G ≃* P) (S : Finset P) (h : IsSub S)
    (g : G) : g ∈ pull Φ S h ↔ Φ g ∈ S := Iff.rfl

theorem card_pull {G P : Type*} [Group G] [Group P] (Φ : G ≃* P) (S : Finset P) (h : IsSub S) :
    Nat.card (pull Φ S h) = S.card := by
  let e : pull Φ S h ≃ S := Φ.toEquiv.subtypeEquiv fun _ => Iff.rfl
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))

/-- If a table contains each finite set that is a subgroup exactly once, every subgroup is exactly
one entry of it. -/
theorem all_subgroups {G P : Type*} [Group G] [Group P] [Fintype P] [DecidableEq P]
    (Φ : G ≃* P) {n : ℕ} (T : Fin n → Finset P) (h : ∀ i, IsSub (T i))
    (all : ∀ S ∈ (Finset.univ : Finset P).powerset, IsSub S → ∃ i, S = T i)
    (inj : ∀ i j, T i = T j → i = j) (H : Subgroup G) : ∃! i, H = pull Φ (T i) (h i) := by
  classical
  let S : Finset P := Finset.univ.filter fun p => Φ.symm p ∈ H
  have hS (g : G) : Φ g ∈ S ↔ g ∈ H := by simp [S]
  obtain ⟨i, hi⟩ := all S (by simp) ⟨by simp [S],
    fun a ha b hb => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at *
      simpa using H.mul_mem ha hb,
    fun a ha => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at *
      simpa using H.inv_mem ha⟩
  refine ⟨i, ?_, fun j hj => inj _ _ ?_⟩
  · ext g
    rw [mem_pull, ← hi, hS]
  · rw [← hi]
    ext p
    have h1 := mem_pull Φ (T j) (h j) (Φ.symm p)
    rw [← hj, Φ.apply_symm_apply] at h1
    rw [← h1, ← hS, Φ.apply_symm_apply]

section Fields

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- If `n` automorphisms differ pairwise on the generators of a field, its degree is at least
`n`. -/
theorem images_le_degree [FiniteDimensional K E] (A : Set E) {n : ℕ} (τ : Fin n → (E ≃ₐ[K] E))
    (sep : ∀ i j, (∀ x ∈ A, τ i x = τ j x) → i = j) : n ≤ finrank K (adjoin K A) := by
  let res (i : Fin n) : adjoin K A →ₐ[K] E := ((τ i : E ≃ₐ[K] E) : E →ₐ[K] E).comp (adjoin K A).val
  have inj : Function.Injective res := fun i j h => sep i j fun x hx =>
    DFunLike.congr_fun h (⟨x, subset_adjoin K A hx⟩ : adjoin K A)
  have h := Nat.card_le_card_of_injective res inj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  exact h.trans (card_algHom_le_finrank K _ _)

/-- An entry of the table: the generators are fixed by `H`, and the degree is the index. -/
theorem entry [FiniteDimensional K E] [IsGalois K E] (H : Subgroup (E ≃ₐ[K] E)) (A : Set E)
    (fix : ∀ σ ∈ H, ∀ x ∈ A, σ x = x) {n : ℕ} (hn : H.index = n) (τ : Fin n → (E ≃ₐ[K] E))
    (sep : ∀ i j, (∀ x ∈ A, τ i x = τ j x) → i = j) :
    fixedField H = adjoin K A ∧ finrank K (adjoin K A) = n := by
  have hd : finrank K (fixedField H) = n :=
    (Arche.Lessons.Galois.Correspondence.correspondence.2.2.2.2 H).2.2.trans hn
  have hle : adjoin K A ≤ fixedField H := adjoin_le_iff.mpr fun x hx =>
    (mem_fixedField_iff H x).mpr fun σ hσ => fix σ hσ x hx
  have h := eq_of_le_of_finrank_le hle (hd.le.trans (images_le_degree A τ sep))
  exact ⟨h.symm, by rw [h, hd]⟩

/-- By the correspondence a list of all subgroups gives a list of all fields between `K` and `L`,
here for a field `L` inside a larger field `E`. -/
theorem all_fields {L : IntermediateField K E} [FiniteDimensional K L] [IsGalois K L] {n : ℕ}
    (S : Fin n → Subgroup (L ≃ₐ[K] L)) (all : ∀ H, ∃! i, H = S i)
    (F : Fin n → IntermediateField K E) (hF : ∀ i, lift (fixedField (S i)) = F i) :
    (∀ i, F i ≤ L) ∧ ∀ M ≤ L, ∃! i, M = F i := by
  obtain ⟨group_of_field, field_of_group, -⟩ :=
    Arche.Lessons.Galois.Correspondence.correspondence (K := K) (L := L)
  refine ⟨fun i => hF i ▸ lift_le _, fun M hM => ?_⟩
  obtain ⟨i, hi, uni⟩ := all (restrict hM).fixingSubgroup
  have key (j : Fin n) : M = F j ↔ (restrict hM).fixingSubgroup = S j := by
    rw [← hF j]
    constructor
    · intro h
      have : restrict hM = fixedField (S j) := lift_injective L (by rw [lift_restrict, ← h])
      rw [this]
      exact group_of_field _
    · intro h
      rw [← h, field_of_group, lift_restrict]
  exact ⟨i, (key i).mpr hi, fun j hj => uni j ((key j).mp hj)⟩

end Fields

end Arche.Lessons.Next.N3Between.SharedB
