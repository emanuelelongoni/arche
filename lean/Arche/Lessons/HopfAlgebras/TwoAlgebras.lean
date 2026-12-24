import Arche.Lessons.HopfAlgebras.Dual
import Arche.Lessons.HopfAlgebras.GroupLike
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! The group-like elements of `k[G]` and of the Hopf algebra of the functions on `G`. -/

namespace Arche.Lessons.HopfAlgebras.TwoAlgebras

open TensorProduct Coalgebra
open Arche.Lessons.HopfAlgebras.Dual

universe u v

section
variable {k : Type u} {G : Type v} [Field k] [Group G]

omit [Group G] in
/-- Step 1: another group-like element would be independent of the basis `G`. -/
lemma groupLike_groupAlgebra (x : MonoidAlgebra k G) :
    IsGroupLikeElem k x ↔ ∃ g : G, x = MonoidAlgebra.single g 1 := by
  have hs : ∀ g : G, IsGroupLikeElem k (MonoidAlgebra.single g 1 : MonoidAlgebra k G) :=
    fun g ↦ ⟨by simp, by simp⟩
  constructor
  · intro hx
    by_contra! hne
    have hind := GroupLike.independent (k := k) (C := MonoidAlgebra k G)
    have hsub : Set.range (MonoidAlgebra.basis G k) ⊆
        {c : MonoidAlgebra k G | IsGroupLikeElem k c} \ {x} := by
      rintro _ ⟨g, rfl⟩
      rw [MonoidAlgebra.basis_apply]
      exact ⟨hs g, fun h ↦ hne g h.symm⟩
    refine hind.notMem_span hx ?_
    refine Submodule.span_mono (Set.image_mono hsub) ?_
    rw [Set.image_id, (MonoidAlgebra.basis G k).span_eq]
    exact Submodule.mem_top
  · rintro ⟨g, rfl⟩
    exact hs g

/-- Step 2: `f` is group-like exactly if `f(uv) = f(u)f(v)` and `f(1) = 1`. -/
lemma groupLike_iff [Finite G] (f : D k (MonoidAlgebra k G)) :
    IsGroupLikeElem k f ↔ (∀ u v : G, f (MonoidAlgebra.single (u * v) 1) =
      f (MonoidAlgebra.single u 1) * f (MonoidAlgebra.single v 1)) ∧
      f (MonoidAlgebra.single 1 1) = 1 := by
  have hval : ∀ u v : G, ev2 (comul (R := k) f)
      (MonoidAlgebra.single u 1 ⊗ₜ MonoidAlgebra.single v 1) =
        f (MonoidAlgebra.single (u * v) 1) := by
    intro u v
    rw [ev2_comul, MonoidAlgebra.single_mul_single, mul_one]
  constructor
  · intro h
    refine ⟨fun u v ↦ ?_, h.counit_eq_one⟩
    rw [← hval, h.comul_eq_tmul_self, ev2_tmul]
  · rintro ⟨h, h1⟩
    refine ⟨h1, ev2.injective ?_⟩
    apply ((MonoidAlgebra.basis G k).tensorProduct (MonoidAlgebra.basis G k)).ext
    rintro ⟨u, v⟩
    simp only [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply]
    rw [hval, h, ev2_tmul]

/-- Step 2: the group-like elements of `k^G` are the homomorphisms `G → kˣ`. -/
lemma groupLike_functions [Finite G] (f : D k (MonoidAlgebra k G)) :
    IsGroupLikeElem k f ↔ ∃ χ : G →* kˣ, ∀ g, f (MonoidAlgebra.single g 1) = χ g := by
  rw [groupLike_iff]
  constructor
  · rintro ⟨h, h1⟩
    have hinv : ∀ u : G, f (MonoidAlgebra.single u 1) * f (MonoidAlgebra.single u⁻¹ 1) = 1 := by
      intro u
      rw [← h, mul_inv_cancel, h1]
    exact ⟨{ toFun := fun u ↦ ⟨f (MonoidAlgebra.single u 1), f (MonoidAlgebra.single u⁻¹ 1),
                hinv u, by rw [mul_comm, hinv]⟩
             map_one' := Units.ext h1
             map_mul' := fun u v ↦ Units.ext (h u v) }, fun g ↦ rfl⟩
  · rintro ⟨χ, h⟩
    exact ⟨fun u v ↦ by simp [h], by simp [h]⟩
end

/-- `1` is the only rational number with third power `1`. -/
lemma cube_eq_one {q : ℚ} (h : q ^ 3 = 1) : q = 1 := by
  have h0 : (q - 1) * (q ^ 2 + q + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · linarith
  · nlinarith [sq_nonneg (2 * q + 1)]

/-- Step 3: for a group of order `3`, `ℚ[G]` has three group-like elements and `ℚ^G` only one. -/
lemma not_isomorphic {G : Type v} [Group G] [Finite G] (hG : Nat.card G = 3) :
    IsEmpty (MonoidAlgebra ℚ G ≃ₐc[ℚ] D ℚ (MonoidAlgebra ℚ G)) := by
  refine ⟨fun E ↦ ?_⟩
  have hone : ∀ f : D ℚ (MonoidAlgebra ℚ G), IsGroupLikeElem ℚ f →
      ∀ g, f (MonoidAlgebra.single g 1) = 1 := by
    intro f hf g
    obtain ⟨χ, hχ⟩ := (groupLike_functions f).1 hf
    rw [hχ]
    apply cube_eq_one
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← hG, pow_card_eq_one', map_one, Units.val_one]
  have hall : ∀ g : G, g = 1 := by
    intro g
    have h1 := ((groupLike_groupAlgebra (k := ℚ) _).2 ⟨g, rfl⟩).map E
    have h2 := ((groupLike_groupAlgebra (k := ℚ) _).2 ⟨(1 : G), rfl⟩).map E
    have := E.injective (fun_ext fun u ↦ (hone _ h1 u).trans (hone _ h2 u).symm)
    exact MonoidAlgebra.single_left_injective one_ne_zero this
  have : Subsingleton G := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
  rw [Nat.card_of_subsingleton (1 : G)] at hG
  omega

/-- `x.ring.hopf.two-algebras.solution`. (a) The group-like elements of `k[G]` are the elements of
`G`, those of the algebra of functions `G → k` are the homomorphisms `G → kˣ`. (b) For a cyclic
group of order `3` the Hopf algebras `ℚ[G]` and `ℚ^G` are not isomorphic. -/
theorem two_algebras :
    (∀ (k : Type u) (G : Type v) [Field k] [Group G] [Finite G],
      (∀ x : MonoidAlgebra k G, IsGroupLikeElem k x ↔ ∃ g : G, x = MonoidAlgebra.single g 1) ∧
      ∀ f : D k (MonoidAlgebra k G),
        IsGroupLikeElem k f ↔ ∃ χ : G →* kˣ, functions f = fun g ↦ (χ g : k)) ∧
    (∀ (G : Type v) [Group G] [IsCyclic G] [Finite G], Nat.card G = 3 →
      IsEmpty (MonoidAlgebra ℚ G ≃ₐc[ℚ] D ℚ (MonoidAlgebra ℚ G))) := by
  refine ⟨fun k G _ _ _ ↦ ⟨groupLike_groupAlgebra, fun f ↦ ?_⟩, fun G _ _ _ ↦ not_isomorphic⟩
  rw [groupLike_functions]
  simp only [funext_iff, functions_apply]

end Arche.Lessons.HopfAlgebras.TwoAlgebras
