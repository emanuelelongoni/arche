import Mathlib.Tactic
import Arche.Lessons.Modules.FreeCoordinates
import Arche.Lessons.Modules.KernelFactor

set_option autoImplicit false

namespace Arche.Lessons.First.W6Modules.Presented

open Arche.Lessons.Modules.FreeCoordinates (combination combination_common combination_unit
  IsBasis Generates coordinates map_combination extend extend_basis agree_of_generates
  unitColumn standard)
open Arche.Lessons.Modules.KernelFactor (imageEquiv induced_mk)

noncomputable section

universe u v w t s

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N] {I : Type t}

variable (R) in
/-- mod.first.presented, the submodule `K` of the relations between the `x_i`. -/
def relations (x : I → M) : Submodule R (I →₀ R) where
  carrier := {c | combination x c = 0}
  zero_mem' := by simp [combination]
  add_mem' {c d} hc hd := by
    have h := combination_common x c d 1 1
    rw [show combination x c = 0 from hc, show combination x d = 0 from hd] at h
    simpa using h
  smul_mem' r c hc := by
    have h := combination_common x c 0 r 0
    rw [show combination x c = 0 from hc] at h
    simpa using h

variable (R I) in
/-- mod.first.presented.proof, the standard basis `e_i` of `R^(I)`. -/
def e (i : I) : I →₀ R := Finsupp.single i 1

/-- mod.first.presented.proof, a coefficient family is the combination of the `e_i` with itself. -/
theorem combination_e (c : I →₀ R) : combination (e R I) c = c := by
  simp [combination, e]

/-- mod.first.presented.proof, the `e_i` are a basis. -/
theorem e_basis : IsBasis R (e R I) :=
  ⟨fun c => ⟨c, combination_e c⟩, fun c h => (combination_e c).symm.trans h⟩

/-- mod.first.presented.proof steps 1 and 2, the linear map with `e_i ↦ x_i`. -/
def fromFree (x : I → M) : (I →₀ R) →ₗ[R] M := extend e_basis x

theorem fromFree_e (x : I → M) (i : I) : fromFree x (e R I i) = x i :=
  extend_basis e_basis x i

/-- mod.first.presented.proof step 1, `π(c) = ∑ c_i x_i`. -/
theorem fromFree_apply (x : I → M) (c : I →₀ R) : fromFree x c = combination x c := by
  have h := map_combination (b := e R I) (fromFree x) c
  rwa [combination_e, show fromFree x ∘ e R I = x from funext (fromFree_e x)] at h

/-- mod.first.presented.proof step 1, surjectivity. -/
theorem fromFree_surjective {x : I → M} (hx : Generates R x) :
    Function.Surjective (fromFree (R := R) x) := fun m => by
  obtain ⟨c, hc⟩ := hx m
  exact ⟨c, (fromFree_apply x c).trans hc⟩

/-- mod.first.presented.proof step 1, the kernel is `K`. -/
theorem fromFree_ker (x : I → M) : LinearMap.ker (fromFree (R := R) x) = relations R x := by
  ext c
  rw [LinearMap.mem_ker, fromFree_apply]
  rfl

/-- mod.first.presented.proof step 1, a surjection divided by its kernel (mod.kernel.image). -/
theorem divide {F : Type s} [AddCommGroup F] [Module R F] (p : F →ₗ[R] M)
    (hp : Function.Surjective p) (K : Submodule R F) (hK : LinearMap.ker p = K) :
    ∃ E : (F ⧸ K) ≃ₗ[R] M, ∀ c, E (Submodule.Quotient.mk c) = p c := by
  subst hK
  exact ⟨(imageEquiv p).trans (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hp)),
    fun c => congrArg Subtype.val (induced_mk p c)⟩

/-- mod.first.presented.proof step 1, `R^(I)/K ≅ M`. -/
theorem quotient_iso {x : I → M} (hx : Generates R x) :
    ∃ E : ((I →₀ R) ⧸ relations R x) ≃ₗ[R] M,
      ∀ c, E (Submodule.Quotient.mk c) = combination x c := by
  obtain ⟨E, hE⟩ := divide _ (fromFree_surjective hx) _ (fromFree_ker x)
  exact ⟨E, fun c => (hE c).trans (fromFree_apply x c)⟩

/-- mod.first.presented.proof step 1, the family of all elements generates. -/
theorem all_generate : Generates R (fun m : M => m) := fun m =>
  ⟨Finsupp.single m 1, combination_unit _ m⟩

/-- mod.first.presented.proof step 1, finitely generated modules and quotients of `R^n`. -/
theorem finite_iff : (∃ (n : ℕ) (x : Fin n → M), Generates R x) ↔
    ∃ (n : ℕ) (L : Submodule R (Fin n → R)), Nonempty (((Fin n → R) ⧸ L) ≃ₗ[R] M) := by
  constructor
  · rintro ⟨n, x, hx⟩
    let p : (Fin n → R) →ₗ[R] M := extend standard.1 x
    have hp : Function.Surjective p := fun m => by
      obtain ⟨c, hc⟩ := hx m
      refine ⟨combination unitColumn c, ?_⟩
      rw [map_combination, show p ∘ unitColumn = x from funext (extend_basis standard.1 x), hc]
    obtain ⟨E, _⟩ := divide p hp _ rfl
    exact ⟨n, _, ⟨E⟩⟩
  · rintro ⟨n, L, ⟨E⟩⟩
    refine ⟨n, fun j => E (L.mkQ (unitColumn j)), fun m => ?_⟩
    obtain ⟨v, hv⟩ := L.mkQ_surjective (E.symm m)
    obtain ⟨c, hc⟩ := (standard (R := R) (n := n)).1.1 v
    refine ⟨c, ?_⟩
    have h := map_combination (b := unitColumn) (E.toLinearMap ∘ₗ L.mkQ) c
    refine h.symm.trans ?_
    rw [hc]
    change E (L.mkQ v) = m
    rw [hv, E.apply_symm_apply]

/-- mod.first.presented.proof step 2, a map with the prescribed values respects the relations. -/
theorem respects {x : I → M} {y : I → N} (f : M →ₗ[R] N) (hf : ∀ i, f (x i) = y i)
    (c : I →₀ R) (hc : c ∈ relations R x) : combination y c = 0 := by
  rw [← show f ∘ x = y from funext hf, ← map_combination,
    show combination x c = 0 from hc, map_zero]

/-- mod.first.presented.proof step 2, `η(c)` depends only on `π(c)`. -/
theorem depends {x : I → M} {y : I → N} (h : ∀ c ∈ relations R x, combination y c = 0)
    (c c' : I →₀ R) (hc : fromFree x c = fromFree x c') :
    fromFree y c = fromFree y c' := by
  have hd : c - c' ∈ relations R x := by
    rw [← fromFree_ker, LinearMap.mem_ker, map_sub, hc, sub_self]
  have hz := h _ hd
  rwa [← fromFree_apply, map_sub, sub_eq_zero] at hz

/-- mod.first.presented.proof step 2, put `f(π(c)) = η(c)`. -/
theorem prescribe {x : I → M} (hx : Generates R x) {y : I → N}
    (h : ∀ c ∈ relations R x, combination y c = 0) :
    ∃ f : M →ₗ[R] N, ∀ i, f (x i) = y i := by
  choose q hq using fromFree_surjective hx
  have value (c : I →₀ R) : fromFree y (q (fromFree x c)) = fromFree y c :=
    depends h _ _ (hq _)
  refine ⟨{ toFun := fun m => fromFree y (q m), map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro m m'
    rw [← map_add, ← value (q m + q m'), map_add (fromFree x), hq, hq]
  · intro r m
    rw [RingHom.id_apply, ← map_smul, ← value (r • q m), map_smul (fromFree x), hq]
  · intro i
    change fromFree y (q (x i)) = y i
    rw [← fromFree_e (R := R) x i, value, fromFree_e]

/-- mod.first.presented.proof step 3, a generating set of relations suffices. -/
theorem fewer (x : I → M) (y : I → N) (S : Set (I →₀ R))
    (hS : Submodule.span R S = relations R x) (h : ∀ c ∈ S, combination y c = 0) :
    ∀ c ∈ relations R x, combination y c = 0 := by
  have hsub : S ⊆ LinearMap.ker (fromFree (R := R) y) := fun c hc =>
    LinearMap.mem_ker.mpr ((fromFree_apply y c).trans (h c hc))
  intro c hc
  rw [← hS] at hc
  exact (fromFree_apply y c).symm.trans (LinearMap.mem_ker.mp (Submodule.span_le.mpr hsub hc))

/-- mod.first.presented via mod.first.presented.proof steps 1–3: the isomorphism of (a), its two
consequences, (b) with uniqueness, and (c). -/
theorem presented (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] :
    (∀ {I : Type t} (x : I → M), Generates R x →
      (∃ E : ((I →₀ R) ⧸ relations R x) ≃ₗ[R] M,
        ∀ c, E (Submodule.Quotient.mk c) = combination x c) ∧
      (∀ (N : Type w) [AddCommGroup N] [Module R N] (y : I → N),
        ((∃ f : M →ₗ[R] N, ∀ i, f (x i) = y i) ↔
          ∀ c ∈ relations R x, combination y c = 0) ∧
        (∀ f f' : M →ₗ[R] N, (∀ i, f (x i) = y i) → (∀ i, f' (x i) = y i) → f = f') ∧
        ∀ S : Set (I →₀ R), Submodule.span R S = relations R x →
          ((∃ f : M →ₗ[R] N, ∀ i, f (x i) = y i) ↔ ∀ c ∈ S, combination y c = 0))) ∧
    (∃ (J : Type v) (L : Submodule R (J →₀ R)), Nonempty (((J →₀ R) ⧸ L) ≃ₗ[R] M)) ∧
    ((∃ (n : ℕ) (x : Fin n → M), Generates R x) ↔
      ∃ (n : ℕ) (L : Submodule R (Fin n → R)), Nonempty (((Fin n → R) ⧸ L) ≃ₗ[R] M)) := by
  refine ⟨fun x hx => ⟨quotient_iso hx, fun N _ _ y => ⟨?_, ?_, fun S hS => ?_⟩⟩, ?_, finite_iff⟩
  · exact ⟨fun ⟨f, hf⟩ => respects f hf, prescribe hx⟩
  · exact fun f f' hf hf' => agree_of_generates hx f f' fun i => (hf i).trans (hf' i).symm
  · exact ⟨fun ⟨f, hf⟩ c hc => respects f hf c (hS ▸ Submodule.subset_span hc),
      fun h => prescribe hx (fewer x y S hS h)⟩
  · obtain ⟨E, _⟩ := quotient_iso (all_generate (R := R) (M := M))
    exact ⟨M, _, ⟨E⟩⟩

end

end Arche.Lessons.First.W6Modules.Presented
