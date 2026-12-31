import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects1.Presentations

inductive Law where
  | r | s | killA | killB
  deriving DecidableEq

open Law

def relation : Law → FreeGroup Bool
  | r => FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹ *
      ((FreeGroup.of true)^2)⁻¹
  | s => FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
      ((FreeGroup.of false)^2)⁻¹
  | killA => FreeGroup.of false
  | killB => FreeGroup.of true

abbrev GroupOf (L : Set Law) := PresentedGroup (relation '' L)

def killsAll (L : Set Law) : Prop :=
  (r ∈ L ∧ s ∈ L) ∨ (killA ∈ L ∧ killB ∈ L) ∨
    (r ∈ L ∧ killA ∈ L) ∨ (s ∈ L ∧ killB ∈ L)

private theorem eq_one_of_square {G : Type*} [Group G] {x : G} (h : x = x^2) : x = 1 := by
  calc
    x = x⁻¹ * x^2 := by group
    _ = x⁻¹ * x := by rw [← h]
    _ = 1 := inv_mul_cancel x

private theorem both_conjugations {G : Type*} [Group G] (a b : G)
    (hr : a*b*a⁻¹ = b^2) (hs : b*a*b⁻¹ = a^2) : a = 1 ∧ b = 1 := by
  have hh : b*a⁻¹*b⁻¹ = (a^2)⁻¹ := by
    calc
      b*a⁻¹*b⁻¹ = (b*a*b⁻¹)⁻¹ := by group
      _ = _ := congrArg Inv.inv hs
  have he : b = a⁻¹ := calc
    b = b^2*b⁻¹ := by group
    _ = a*b*a⁻¹*b⁻¹ := by rw [hr]
    _ = a*(b*a⁻¹*b⁻¹) := by group
    _ = a⁻¹ := by rw [hh]; group
  have ha : a = a^2 := by rw [he] at hs; simpa [mul_assoc] using hs
  exact ⟨eq_one_of_square ha, by rw [he, eq_one_of_square ha, inv_one]⟩

private theorem trivial_of_killsAll (L : Set Law) (h : killsAll L) : Subsingleton (GroupOf L) := by
  let a : GroupOf L := PresentedGroup.of false
  let b : GroupOf L := PresentedGroup.of true
  have hr (h : r ∈ L) : a*b*a⁻¹ = b^2 := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := relation '' L) (x := FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹)
      (y := (FreeGroup.of true)^2) (mem_image_of_mem relation h)
    simpa only [a, b, PresentedGroup.of, map_mul, map_inv, map_pow] using e
  have hs (h : s ∈ L) : b*a*b⁻¹ = a^2 := by
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := relation '' L) (x := FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹)
      (y := (FreeGroup.of false)^2) (mem_image_of_mem relation h)
    simpa only [a, b, PresentedGroup.of, map_mul, map_inv, map_pow] using e
  have ha (h : killA ∈ L) : a = 1 :=
    PresentedGroup.one_of_mem (mem_image_of_mem relation h)
  have hb (h : killB ∈ L) : b = 1 :=
    PresentedGroup.one_of_mem (mem_image_of_mem relation h)
  obtain ⟨ha', hb'⟩ : a = 1 ∧ b = 1 := by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact both_conjugations a b (hr h₁) (hs h₂)
    · exact ⟨ha h₁, hb h₂⟩
    · exact ⟨ha h₂, eq_one_of_square (by simpa [ha h₂] using hr h₁)⟩
    · exact ⟨eq_one_of_square (by simpa [hb h₂] using hs h₁), hb h₂⟩
  have hall (x : GroupOf L) : x = 1 := by
    apply Subgroup.mem_bot.mp
    apply PresentedGroup.generated_by _ _ _ x
    intro g
    cases g
    · exact Subgroup.mem_bot.mpr ha'
    · exact Subgroup.mem_bot.mpr hb'
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

private def send (survivor i : Bool) : Multiplicative ℤ :=
  if i = survivor then Multiplicative.ofAdd 1 else 1

private theorem cyclic_quotient (L : Set Law) (h : ¬ killsAll L) :
    ∃ f : GroupOf L →* Multiplicative ℤ, Function.Surjective f := by
  classical
  have hcase : (r ∉ L ∧ killB ∉ L) ∨ (s ∉ L ∧ killA ∉ L) := by
    unfold killsAll at h
    tauto
  have hex : ∃ survivor, ∀ w ∈ relation '' L, FreeGroup.lift (send survivor) w = 1 := by
    rcases hcase with ⟨hr, hb⟩ | ⟨hs, ha⟩
    · refine ⟨true, ?_⟩
      rintro _ ⟨l, hl, rfl⟩
      cases l with
      | r => exact (hr hl).elim
      | s => simp [relation, send]
      | killA => simp [relation, send]
      | killB => exact (hb hl).elim
    · refine ⟨false, ?_⟩
      rintro _ ⟨l, hl, rfl⟩
      cases l with
      | r => simp [relation, send]
      | s => exact (hs hl).elim
      | killA => exact (ha hl).elim
      | killB => simp [relation, send]
  obtain ⟨survivor, hlift⟩ := hex
  refine ⟨PresentedGroup.toGroup hlift, ?_⟩
  intro z
  refine ⟨(PresentedGroup.of survivor : GroupOf L) ^ (Multiplicative.toAdd z), ?_⟩
  rw [map_zpow, PresentedGroup.toGroup.of]
  rw [show send survivor survivor = Multiplicative.ofAdd 1 by simp [send]]
  change Multiplicative.ofAdd ((Multiplicative.toAdd z) • (1 : ℤ)) = z
  simp

theorem trade (L : Set Law) :
    (Subsingleton (GroupOf L) ↔ killsAll L) ∧
    (¬ killsAll L → Infinite (Group.Abelianization (GroupOf L))) := by
  constructor
  · refine ⟨?_, trivial_of_killsAll L⟩
    intro hs
    by_contra hn
    obtain ⟨f, hf⟩ := cyclic_quotient L hn
    have hone : (1 : Multiplicative ℤ) ≠ Multiplicative.ofAdd 1 := by decide
    obtain ⟨x, hx⟩ := hf 1
    obtain ⟨y, hy⟩ := hf (Multiplicative.ofAdd 1)
    exact hone (hx.symm.trans ((congrArg f (hs.elim x y)).trans hy))
  · intro hn
    obtain ⟨f, hf⟩ := cyclic_quotient L hn
    exact Infinite.of_surjective (Group.Abelianization.lift f) (fun z => by
      obtain ⟨x, rfl⟩ := hf z
      exact ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of f x⟩)

end Arche.Lessons.Astra.ClaimsDevTopSurgeryNoProcedureTheSuspects1.Presentations
