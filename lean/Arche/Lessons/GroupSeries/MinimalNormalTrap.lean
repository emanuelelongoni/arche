import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Arche.Lessons.GroupSeries.Defs

/-!
A minimal normal subgroup lies inside a given normal subgroup, or meets it only in the identity and
then commutes with it.
-/

namespace Arche.Lessons.GroupSeries.MinimalNormalTrap

open Arche.Lessons.GroupSeries.Defs

variable {G : Type*} [Group G]

/-- `M ∩ L = 1`, the elements of `M` commute with those of `L`, and the set `ML` is a subgroup
that is the internal direct product of `M` and `L`. -/
def MeetTrivially (M L : Subgroup G) : Prop :=
  M ⊓ L = ⊥ ∧ (∀ m ∈ M, ∀ l ∈ L, m * l = l * m) ∧
    ∃ P : Subgroup G, (P : Set G) = {x | ∃ m ∈ M, ∃ l ∈ L, m * l = x} ∧ M ≤ P ∧ L ≤ P ∧
      IsDirectProduct (M.subgroupOf P) (L.subgroupOf P)

/-- The commutator `m l m⁻¹ l⁻¹` lies in both normal subgroups. -/
theorem commutator_mem {M L : Subgroup G} (hM : M.Normal) (hL : L.Normal) {m l : G} (hm : m ∈ M)
    (hl : l ∈ L) : m * l * m⁻¹ * l⁻¹ ∈ M ⊓ L := by
  refine ⟨?_, L.mul_mem (hL.conj_mem l hl m) (L.inv_mem hl)⟩
  rw [show m * l * m⁻¹ * l⁻¹ = m * (l * m⁻¹ * l⁻¹) by group]
  exact M.mul_mem hm (hM.conj_mem _ (M.inv_mem hm) l)

theorem meetTrivially_of_inf {M L : Subgroup G} (hM : M.Normal) (hL : L.Normal)
    (h : M ⊓ L = ⊥) : MeetTrivially M L := by
  refine ⟨h, fun m hm l hl => ?_, M ⊔ L, ?_, le_sup_left, le_sup_right, ?_, ?_, ?_, ?_⟩
  · have h1 := commutator_mem hM hL hm hl
    rw [h, Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  · ext x
    exact Subgroup.mem_sup_of_normal_right
  · exact hM.subgroupOf _
  · exact hL.subgroupOf _
  · refine eq_top_iff.2 fun ⟨x, hx⟩ _ => ?_
    obtain ⟨m, hm, l, hl, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    exact mul_mem (Subgroup.mem_sup_left (show (⟨m, Subgroup.mem_sup_left hm⟩ : ↥(M ⊔ L)) ∈ _ from hm))
      (Subgroup.mem_sup_right (show (⟨l, Subgroup.mem_sup_right hl⟩ : ↥(M ⊔ L)) ∈ _ from hl))
  · refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => Subtype.ext ?_
    have : (x : G) ∈ M ⊓ L := hx
    rwa [h] at this

theorem part_one {M L : Subgroup G} (hM : MinimalNormal M) (hL : L.Normal) :
    M ≤ L ∨ MeetTrivially M L := by
  have := hM.1
  rcases hM.2.2 (M ⊓ L) inferInstance inf_le_left with h | h
  · exact .inr (meetTrivially_of_inf hM.1 hL h)
  · exact .inl (inf_eq_left.1 h)

/-- grp.series.minimal-normal-subgroups-commute.proof-commutators-fall-in-the-intersection -/
theorem inside_or_meet_trivially (G : Type*) [Group G] :
    (∀ M L : Subgroup G, MinimalNormal M → L.Normal → M ≤ L ∨ MeetTrivially M L) ∧
    ∀ M₁ M₂ : Subgroup G, MinimalNormal M₁ → MinimalNormal M₂ → M₁ ≠ M₂ → MeetTrivially M₁ M₂ := by
  refine ⟨fun M L hM hL => part_one hM hL, fun M₁ M₂ h₁ h₂ hne => ?_⟩
  refine (part_one h₁ h₂.1).resolve_left fun hle => ?_
  exact (h₂.2.2 M₁ h₁.1 hle).elim h₁.2.1 hne

/-- The example after the theorem: in the dihedral group of order 8 the normal subgroups `⟨r⟩` and
`⟨r², s⟩` meet in `⟨r²⟩`, which is neither of them and not trivial. -/
theorem minimality_needed :
    let R := Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup 4)
    let V := Subgroup.closure {(DihedralGroup.r 2 : DihedralGroup 4), DihedralGroup.sr 0}
    let Z := Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)
    R.Normal ∧ V.Normal ∧ R ⊓ V = Z ∧ Z ≠ R ∧ Z ≠ V ∧ Z ≠ ⊥ := by
  intro R V Z
  let V' : Subgroup (DihedralGroup 4) :=
    { carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
      one_mem' := .inl rfl
      mul_mem' := by simp only [Set.mem_ofPred_eq]; decide
      inv_mem' := by simp only [Set.mem_ofPred_eq]; decide }
  have hV : V = V' := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
    · rintro x (rfl | rfl)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
    · have h1 : (DihedralGroup.r 2 : DihedralGroup 4) ∈ V := Subgroup.subset_closure (.inl rfl)
      have h2 : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ V := Subgroup.subset_closure (.inr rfl)
      rintro x (rfl | rfl | rfl | rfl)
      · exact V.one_mem
      · exact h1
      · exact h2
      · exact V.mul_mem h2 h1
  have mR : ∀ x, x ∈ R ↔ ∃ i : Fin 4, DihedralGroup.r 1 ^ (i : ℕ) = x := fun x =>
    ⟨fun h => by
      obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 h)
      refine ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      have := pow_mod_orderOf (DihedralGroup.r 1 : DihedralGroup 4) n
      rwa [DihedralGroup.orderOf_r_one] at this, fun ⟨i, h⟩ => h ▸ Subgroup.npow_mem_zpowers _ _⟩
  have mZ : ∀ x, x ∈ Z ↔ x = .r 0 ∨ x = .r 2 := fun x =>
    ⟨fun h => by
      obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 h)
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        have ih := ih (Subgroup.npow_mem_zpowers _ _)
        simp only [pow_succ] at ih ⊢
        rcases ih with h | h <;> rw [h] <;> decide,
     by rintro (rfl | rfl); exacts [Z.one_mem, Subgroup.mem_zpowers _]⟩
  have mV : ∀ x, x ∈ V ↔ x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2 := fun x => by
    rw [hV]; exact Iff.rfl
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [mR]; decide
  · simp only [mV]; decide
  · ext x; rw [Subgroup.mem_inf, mR, mV, mZ]; revert x; decide
  · have := (mZ (.r 1)).1 (h ▸ Subgroup.mem_zpowers _); revert this; decide
  · have := (mZ (.sr 0)).1 (h ▸ (mV _).2 (by decide)); revert this; decide
  · have : (DihedralGroup.r 2 : DihedralGroup 4) ∈ Z := Subgroup.mem_zpowers _
    rw [h, Subgroup.mem_bot] at this; revert this; decide

end Arche.Lessons.GroupSeries.MinimalNormalTrap
