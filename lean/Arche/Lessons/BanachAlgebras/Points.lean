import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-!
The characters of the algebra of continuous functions on a compact Hausdorff space are its points,
so the algebra determines the space. A character is here an algebra homomorphism to the complex
numbers; continuity is not assumed.
-/

open Topology
open scoped ComplexConjugate

namespace Arche.Lessons.BanachAlgebras.Points

/-- The characters of `C(K)`. -/
def X (K : Type*) [TopologicalSpace K] := C(K, ℂ) →ₐ[ℂ] ℂ

variable {K : Type*} [TopologicalSpace K] {L : Type*} [TopologicalSpace L]

/-- A point of `X K` as a homomorphism. -/
def hom (χ : X K) : C(K, ℂ) →ₐ[ℂ] ℂ := χ

/-- The value of a character at all functions. -/
def values (χ : X K) : C(K, ℂ) → ℂ := fun f => hom χ f

/-- The coarsest topology for which `χ ↦ χ f` is continuous for each `f`. -/
noncomputable instance : TopologicalSpace (X K) := .induced values inferInstance

lemma valuesInjective : Function.Injective (values : X K → _) :=
  fun χ ψ h => (AlgHom.ext fun f => congrFun h f : hom χ = hom ψ)

instance : T2Space (X K) :=
  (IsEmbedding.mk ⟨rfl⟩ valuesInjective : IsEmbedding (values : X K → _)).t2Space

/-- Evaluation at a point. -/
def point (p : K) : X K := show C(K, ℂ) →ₐ[ℂ] ℂ from {
  toFun f := f p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl }

lemma intoX {Y : Type*} [TopologicalSpace Y] {F : Y → X K}
    (h : ∀ f, Continuous fun y => values (F y) f) : Continuous F :=
  continuous_induced_rng.2 (continuous_pi h)

lemma valueContinuous (f : C(K, ℂ)) : Continuous fun χ : X K => values χ f :=
  (continuous_apply f).comp (continuous_induced_dom : Continuous (values : X K → _))

/-- `p ↦ f p` is continuous for each `f`, so evaluation is continuous in the point. -/
lemma pointContinuous : Continuous (point : K → X K) := intoX fun f =>
  (f.continuous : Continuous fun p => f p)

section Compact
variable [CompactSpace K]

/-- Step 1. The functions killed by a character have a common zero; otherwise a finite sum of
squares would be invertible and killed. -/
lemma commonZero (χ : C(K, ℂ) →ₐ[ℂ] ℂ) : ∃ p : K, ∀ f, χ f = 0 → f p = 0 := by
  by_contra! no
  choose f zero ne using no
  obtain ⟨t, -, cover⟩ := isCompact_univ.elim_nhds_subcover (fun p => {q | f p q ≠ 0})
    fun p _ => (isOpen_ne_fun (f p).continuous continuous_const).mem_nhds (ne p)
  let g : C(K, ℂ) := ∑ p ∈ t, star (f p) * f p
  have pos : ∀ q, g q ≠ 0 := by
    intro q
    have e : g q = ((∑ p ∈ t, Complex.normSq (f p q) : ℝ) : ℂ) := by
      simp only [g, FunLike.coe_sum, Finset.sum_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun p _ => Complex.normSq_eq_conj_mul_self.symm
    obtain ⟨p, hp, hq⟩ := Set.mem_iUnion₂.1 (cover (Set.mem_univ q))
    have : 0 < ∑ p ∈ t, Complex.normSq (f p q) :=
      Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨p, hp, Complex.normSq_pos.2 hq⟩
    rw [e]
    exact_mod_cast this.ne'
  have unit : IsUnit g := (ContinuousMap.isUnit_iff_forall_ne_zero g).2 pos
  have killed : χ g = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun p _ => by rw [map_mul, zero, mul_zero]
  have := unit.map χ
  rw [killed] at this
  exact not_isUnit_zero this

variable [T2Space K]

/-- Continuous functions separate the points of a compact Hausdorff space. -/
lemma separate {p q : K} (h : p ≠ q) : ∃ f : C(K, ℂ), f p ≠ f q := by
  obtain ⟨g, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := p))
    (isClosed_singleton (x := q)) (Set.disjoint_singleton.2 h)
  refine ⟨⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩, ?_⟩
  change ((g p : ℝ) : ℂ) ≠ (g q : ℝ)
  rw [h0 rfl, h1 rfl]
  simp

/-- Step 1. Apply the common zero to `f - χ(f)`. -/
theorem character (χ : C(K, ℂ) →ₐ[ℂ] ℂ) : ∃! p : K, ∀ f, χ f = f p := by
  obtain ⟨p, hp⟩ := commonZero χ
  have val : ∀ f, χ f = f p := fun f => by
    have := hp (f - algebraMap ℂ _ (χ f)) (by
      rw [map_sub, AlgHom.commutes]; exact sub_self _)
    exact (sub_eq_zero.1 this).symm
  refine ⟨p, val, fun q hq => ?_⟩
  by_contra ne
  obtain ⟨f, hf⟩ := separate ne
  exact hf ((hq f).symm.trans (val f))

/-- Step 2. A continuous bijection from a compact space to a Hausdorff space. -/
noncomputable def pointHomeo (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    K ≃ₜ X K :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (point : K → X K) ⟨fun p q h => by
        by_contra ne
        obtain ⟨f, hf⟩ := separate ne
        exact hf (show values (point p) f = values (point q) f by rw [h]),
      fun χ => by
        obtain ⟨p, hp, -⟩ := character (K := K) χ
        exact ⟨p, valuesInjective (funext fun f => (hp f).symm)⟩⟩)
    pointContinuous

end Compact

/-- Step 2. Composition with an isomorphism of algebras, continuous in both directions by the
definition of the topology. -/
noncomputable def compose (e : C(K, ℂ) ≃ₐ[ℂ] C(L, ℂ)) : X L ≃ₜ X K where
  toFun χ := (hom χ).comp e.toAlgHom
  invFun ψ := (hom ψ).comp e.symm.toAlgHom
  left_inv χ := valuesInjective (funext fun f => congrArg (values χ) (e.apply_symm_apply f))
  right_inv ψ := valuesInjective (funext fun f => congrArg (values ψ) (e.symm_apply_apply f))
  continuous_toFun := intoX fun f => valueContinuous (e f)
  continuous_invFun := intoX fun f => valueContinuous (e.symm f)

/-- x.ana.banach-algebras.points.solution. Every character is evaluation at exactly one point,
evaluation is a homeomorphism from `K` to the space of characters, and isomorphic algebras belong
to homeomorphic spaces. -/
theorem points (K L : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace L] [CompactSpace L] [T2Space L] :
    (∀ χ : C(K, ℂ) →ₐ[ℂ] ℂ, ∃! p : K, ∀ f, χ f = f p) ∧
    IsHomeomorph (point : K → X K) ∧
    (Nonempty (C(K, ℂ) ≃ₐ[ℂ] C(L, ℂ)) → Nonempty (K ≃ₜ L)) :=
  ⟨character, (pointHomeo K).isHomeomorph, fun ⟨e⟩ =>
    ⟨(pointHomeo K).trans ((compose e).symm.trans (pointHomeo L).symm)⟩⟩

end Arche.Lessons.BanachAlgebras.Points
