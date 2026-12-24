import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Card

/-! The part of step 2 of `geo.riemann-surfaces.monodromy.proof` that is about groups: actions of a
group that is free on all but the last of some generators with the product `1`. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyAction
noncomputable section
open Equiv.Perm

variable {k : ℕ} {G H : Type*} [Group G] [Group H] {γ : Fin (k + 1) → G}

/-- The elements generate the group. -/
lemma generated (free : Function.Bijective (FreeGroup.lift fun i : Fin k => γ i.castSucc)) :
    Subgroup.closure (Set.range γ) = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  obtain ⟨w, rfl⟩ := free.2 g
  have : (FreeGroup.lift fun i : Fin k => γ i.castSucc).range ≤ Subgroup.closure (Set.range γ) := by
    rw [FreeGroup.range_lift_eq_closure]
    exact Subgroup.closure_mono (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  exact this ⟨w, rfl⟩

/-- Every list with the product `1` is the image of the generators under a homomorphism. -/
lemma exists_hom (prod : (List.ofFn γ).prod = 1)
    (free : Function.Bijective (FreeGroup.lift fun i : Fin k => γ i.castSucc))
    {σ : Fin (k + 1) → H} (hσ : (List.ofFn σ).prod = 1) : ∃ R : G →* H, ∀ i, R (γ i) = σ i := by
  let Φ := MulEquiv.ofBijective _ free
  let R : G →* H := (FreeGroup.lift fun i : Fin k => σ i.castSucc).comp Φ.symm.toMonoidHom
  have h (i : Fin k) : R (γ i.castSucc) = σ i.castSucc := by
    have : Φ.symm (γ i.castSucc) = FreeGroup.of i := by
      rw [MulEquiv.symm_apply_eq]; exact FreeGroup.lift_apply_of.symm
    change FreeGroup.lift _ (Φ.symm (γ i.castSucc)) = _
    rw [this, FreeGroup.lift_apply_of]
  refine ⟨R, fun i => ?_⟩
  induction i using Fin.lastCases with
  | cast i => exact h i
  | last =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton] at prod hσ
    have := congrArg R prod
    rw [map_mul, map_one, map_list_prod, List.map_ofFn] at this
    have e : (R ∘ fun i : Fin k => γ i.castSucc) = fun i => σ i.castSucc := funext h
    rw [e] at this
    exact mul_left_cancel (this.trans hσ.symm)

/-- Two transitive actions with the same stabiliser of a point are isomorphic. -/
lemma matching {A B : Type*} (α : G →* Equiv.Perm A) (β : G →* Equiv.Perm B) (a : A) (b : B)
    (ta : ∀ x, ∃ g, α g a = x) (tb : ∀ y, ∃ g, β g b = y) (h : ∀ g, α g a = a ↔ β g b = b) :
    ∃ ν : A ≃ B, ν a = b ∧ ∀ g x, ν (α g x) = β g (ν x) := by
  have key (g g' : G) : α g a = α g' a ↔ β g b = β g' b := by
    have := h (g'⁻¹ * g)
    simpa only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] using this
  choose u hu using ta
  let ν : A → B := fun x => β (u x) b
  have hν (g : G) : ν (α g a) = β g b := (key _ _).mp (hu _)
  have bij : Function.Bijective ν := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · rw [← hu x, ← hu y]; exact (key _ _).mpr e
    · obtain ⟨g, rfl⟩ := tb y; exact ⟨_, hν g⟩
  refine ⟨.ofBijective ν bij, ?_, fun g x => ?_⟩
  · have := hν 1; simpa using this
  · change ν (α g x) = β g (ν x)
    conv_lhs => rw [← hu x, ← Equiv.Perm.mul_apply, ← map_mul, hν, map_mul]
    rfl

/-- The cycles of a permutation, with fixed points as cycles of the length `1`. -/
abbrev Cycles {A : Type*} (σ : Equiv.Perm A) := Quotient (SameCycle.setoid σ)

lemma same_transfer {A B : Type*} {σ : Equiv.Perm A} {τ : Equiv.Perm B} (e : A ≃ B)
    (h : ∀ x, e (σ x) = τ (e x)) (x y : A) : σ.SameCycle x y ↔ τ.SameCycle (e x) (e y) := by
  have : τ = e.permCongr σ := by
    ext y; rw [Equiv.permCongr_apply, h, Equiv.apply_symm_apply]
  subst this
  have pw (n : ℤ) : e.permCongr σ ^ n = e.permCongr (σ ^ n) := (map_zpow e.permCongrHom σ n).symm
  refine exists_congr fun n => ?_
  rw [pw, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

/-- The cycles of isomorphic permutations correspond, with their lengths. -/
lemma cycles_transfer {A B : Type*} {σ : Equiv.Perm A} {τ : Equiv.Perm B} (e : A ≃ B)
    (h : ∀ x, e (σ x) = τ (e x)) : ∃ C : Cycles σ ≃ Cycles τ, (∀ x, C ⟦x⟧ = ⟦e x⟧) ∧
      ∀ x, {y | σ.SameCycle x y}.ncard = {y | τ.SameCycle (e x) y}.ncard := by
  refine ⟨Quotient.congr e (same_transfer e h), fun x => rfl, fun x => ?_⟩
  rw [← Set.ncard_image_of_injective _ e.injective]
  congr 1
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (same_transfer e h x y).mp hy
  · intro hy
    refine ⟨e.symm y, (same_transfer e h x _).mpr ?_, e.apply_symm_apply y⟩
    rw [e.apply_symm_apply]; exact hy

end
end Arche.Lessons.RiemannSurfaces.MonodromyAction
