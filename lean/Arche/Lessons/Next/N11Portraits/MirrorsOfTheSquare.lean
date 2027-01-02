import Arche.Lessons.Next.N11Portraits.Relabelling
import Mathlib.Data.ZMod.Basic

/-!
# The two kinds of mirrors of a square

The corners of a square are numbered by `ℤ/4`. An automorphism of the group of the eight maps
`x ↦ ± x + b` exchanges the mirrors through corners with the mirrors through sides.
-/

namespace Arche.Lessons.Next.N11Portraits.MirrorsOfTheSquare

open Equiv MulAction Relabelling

/-- The group of the square: the maps `x ↦ x + b` and `x ↦ -x + b` of `ℤ/4`. -/
def D4 : Subgroup (Perm (ZMod 4)) where
  carrier := {g | (∀ x, g x = x + g 0) ∨ ∀ x, g x = -x + g 0}
  one_mem' := Or.inl fun x => by simp
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · left; intro x; simp only [Perm.mul_apply]; rw [ha (b x), hb x, ha (b 0)]; ring
    · right; intro x; simp only [Perm.mul_apply]; rw [ha (b x), hb x, ha (b 0)]; ring
    · right; intro x; simp only [Perm.mul_apply]; rw [ha (b x), hb x, ha (b 0)]; ring
    · left; intro x; simp only [Perm.mul_apply]; rw [ha (b x), hb x, ha (b 0)]; ring
  inv_mem' := by
    rintro a (ha | ha)
    · left; intro x
      have h1 := ha (a⁻¹ x)
      have h2 := ha (a⁻¹ 0)
      rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h1
      rw [show a (a⁻¹ 0) = 0 from a.apply_symm_apply 0] at h2
      linear_combination h2 - h1
    · right; intro x
      have h1 := ha (a⁻¹ x)
      have h2 := ha (a⁻¹ 0)
      rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at h1
      rw [show a (a⁻¹ 0) = 0 from a.apply_symm_apply 0] at h2
      linear_combination h1 - h2

instance : DecidablePred (· ∈ D4) := fun g =>
  inferInstanceAs (Decidable ((∀ x, g x = x + g 0) ∨ ∀ x, g x = -x + g 0))

/-- There are eight such maps. -/
theorem card_D4 : Nat.card D4 = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- The quarter turn `x ↦ x + 1`. -/
def ρ : D4 := ⟨Equiv.addRight 1, by decide⟩

/-- The reflection `x ↦ -x`. -/
def σ : D4 := ⟨Equiv.neg _, by decide⟩

/-- The rule of the automorphism: turns stay, a reflection `s` goes to `ρs`. -/
def rule (g : D4) : D4 := if ∀ x, (g : Perm (ZMod 4)) x = x + (g : Perm (ZMod 4)) 0 then g else ρ * g

/-- The automorphism of `D₄` with `ρ ↦ ρ` and `σ ↦ ρσ`. -/
noncomputable def α : MulAut D4 :=
  MulEquiv.ofBijective
    ({ toFun := rule, map_one' := by decide, map_mul' := by decide } : D4 →* D4)
    ⟨by change Function.Injective rule; decide, by change Function.Surjective rule; decide⟩

lemma α_apply (g : D4) : α g = rule g := rfl

lemma α_ρ : α ρ = ρ := by rw [α_apply]; decide

lemma α_σ : α σ = ρ * σ := by rw [α_apply]; decide

instance : IsPretransitive D4 (ZMod 4) :=
  ⟨by change ∀ x y : ZMod 4, ∃ g : D4, (g : Perm (ZMod 4)) x = y; decide⟩

lemma mem_stab (g : D4) (x : ZMod 4) :
    g ∈ stabilizer D4 x ↔ (g : Perm (ZMod 4)) x = x := Iff.rfl

/-- `σ` fixes the corners `0` and `2` and no others. -/
theorem σ_fixes (x : ZMod 4) : (σ : Perm (ZMod 4)) x = x ↔ x = 0 ∨ x = 2 := by
  revert x; decide

/-- `ρσ` is `x ↦ 1 - x`. -/
theorem ρσ_apply (x : ZMod 4) : ((ρ * σ : D4) : Perm (ZMod 4)) x = 1 - x := by
  revert x; decide

/-- `ρσ` fixes no corner, because `2x = 1` has no solution modulo `4`. -/
theorem ρσ_fixes_none (x : ZMod 4) : ((ρ * σ : D4) : Perm (ZMod 4)) x ≠ x := by
  rw [ρσ_apply]
  intro h
  have h2 : 2 * x = 1 := by linear_combination -h
  exact (by decide : ∀ x : ZMod 4, 2 * x ≠ 1) x h2

/-- The stabiliser of the corner `0` is `{e, σ}`. -/
theorem stab_zero (g : D4) : g ∈ stabilizer D4 (0 : ZMod 4) ↔ g = 1 ∨ g = σ := by
  rw [mem_stab]; revert g; decide

/-- `α` carries it to `{e, ρσ}`. -/
theorem image_zero (g : D4) : g ∈ image α (0 : ZMod 4) ↔ g = 1 ∨ g = ρ * σ := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases (stab_zero k).1 hk with rfl | rfl
    · exact Or.inl (map_one α)
    · exact Or.inr α_σ
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact ⟨σ, (stab_zero σ).2 (Or.inr rfl), α_σ⟩

/-- `{e, ρσ}` is the stabiliser of no corner. -/
theorem image_not_stab (y : ZMod 4) : image α (0 : ZMod 4) ≠ stabilizer D4 y := by
  intro h
  have : ρ * σ ∈ stabilizer D4 y := h ▸ (image_zero _).2 (Or.inr rfl)
  exact ρσ_fixes_none y this

/-- No permutation of the corners gives `α`. -/
theorem not_visible : ¬ Visible α := by
  intro h
  obtain ⟨y, hy⟩ := (visible_iff_stabilisers α).1 h 0
  exact image_not_stab y hy

/-- `σ` and `ρσ` have order `2` and reverse `ρ`: in this they are alike. -/
theorem alike : orderOf σ = 2 ∧ orderOf (ρ * σ) = 2 ∧
    σ * ρ * σ⁻¹ = ρ⁻¹ ∧ (ρ * σ) * ρ * (ρ * σ)⁻¹ = ρ⁻¹ := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    by decide, by decide⟩

/-- **`grp.portrait.false-every-automorphism-visible.witness`.** The group of the square is a
transitive group of permutations of its four corners, and its automorphism with `ρ ↦ ρ`,
`σ ↦ ρσ` is not visible, since it carries the stabiliser `{e, σ}` of `0` to `{e, ρσ}`, the
stabiliser of no corner. So the claim fails. -/
theorem witness :
    (α ρ = ρ ∧ α σ = ρ * σ ∧ (∀ g, g ∈ stabilizer D4 (0 : ZMod 4) ↔ g = 1 ∨ g = σ) ∧
      (∀ g, g ∈ image α (0 : ZMod 4) ↔ g = 1 ∨ g = ρ * σ) ∧
      (∀ y : ZMod 4, image α (0 : ZMod 4) ≠ stabilizer D4 y) ∧ ¬ Visible α) ∧
    ¬ ∀ (X : Type) [Finite X] [Nonempty X] (G : Subgroup (Perm X)) [IsPretransitive G X]
      (β : MulAut G), Visible β :=
  ⟨⟨α_ρ, α_σ, stab_zero, image_zero, image_not_stab, not_visible⟩,
    fun h => not_visible (h (ZMod 4) D4 α)⟩

end Arche.Lessons.Next.N11Portraits.MirrorsOfTheSquare
