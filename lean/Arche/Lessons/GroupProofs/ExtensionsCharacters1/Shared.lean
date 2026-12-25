import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
Words shared by the certificates on characters of finite groups: the inner product of two functions on a
finite group, decompositions into irreducible invariant subspaces, and the trace of a diagonal map.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared
open Module Representation Finset
open scoped ComplexConjugate

/-- The inner product `⟨a, b⟩ = |G|⁻¹ ∑ a(g) conj (b(g))` of two functions on a finite group. -/
def ip {G : Type*} [Fintype G] (a b : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g, a g * conj (b g)

lemma card_ne (G : Type*) [Group G] [Fintype G] : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

lemma ip_smul_sum {G ι : Type*} [Fintype G] (s : Finset ι) (c : ι → ℂ) (a : ι → G → ℂ) (b : G → ℂ) :
    ip (fun g => ∑ i ∈ s, c i * a i g) b = ∑ i ∈ s, c i * ip (a i) b := by
  unfold ip
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun g _ => by ring

lemma ip_sum {G ι : Type*} [Fintype G] (s : Finset ι) (a : ι → G → ℂ) (b : G → ℂ) :
    ip (fun g => ∑ i ∈ s, a i g) b = ∑ i ∈ s, ip (a i) b := by
  simpa using ip_smul_sum s (fun _ => 1) a b

/-- `⟨b, a⟩` is the complex conjugate of `⟨a, b⟩`. -/
lemma ip_conj {G : Type*} [Fintype G] (a b : G → ℂ) : conj (ip a b) = ip b a := by
  simp [ip, mul_comm]

/-- Collecting equal terms: for class functions the inner product is a sum over the conjugacy classes,
each weighted by its size. Here `r` chooses a representative of each class. -/
lemma ip_classes {G : Type*} [Group G] [Fintype G] (a b : G → ℂ)
    (ha : ∀ g h, a (h * g * h⁻¹) = a g) (hb : ∀ g h, b (h * g * h⁻¹) = b g)
    [Fintype (ConjClasses G)] (r : ConjClasses G → G) (hr : ∀ C, ConjClasses.mk (r C) = C) :
    ip a b = (Fintype.card G : ℂ)⁻¹ *
      ∑ C, (Nat.card C.carrier : ℂ) * (a (r C) * conj (b (r C))) := by
  classical
  unfold ip
  congr 1
  rw [← sum_fiberwise univ (fun g => ConjClasses.mk g)]
  refine sum_congr rfl fun C _ => ?_
  have h (g : G) (hg : g ∈ univ.filter fun g => ConjClasses.mk g = C) :
      a g * conj (b g) = a (r C) * conj (b (r C)) := by
    have e : ConjClasses.mk (r C) = ConjClasses.mk g := (hr C).trans (mem_filter.mp hg).2.symm
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp e)
    rw [← hx, ha, hb]
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext g
  simp [ConjClasses.mem_carrier_iff_mk_eq]

/-- A decomposition `V = ⨁ U i` into irreducible invariant subspaces. -/
structure IsDecomposition {F G V ι : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [DecidableEq ι] (ρ : Representation F G V) (U : ι → Subrepresentation ρ) : Prop where
  /-- Every summand is irreducible. -/
  irreducible : ∀ i, IsIrreducible (U i).toRepresentation
  /-- The space is the direct sum of the summands. -/
  internal : DirectSum.IsInternal fun i => (U i).toSubmodule

/-- (T3) A linear map that is diagonal in a basis has the sum of the diagonal entries as its trace. -/
lemma trace_diagonal {F V ι : Type*} [CommRing F] [AddCommGroup V] [Module F V] [Fintype ι]
    (b : Basis ι F V) (f : V →ₗ[F] V) (d : ι → F) (h : ∀ i, f (b i) = d i • b i) :
    LinearMap.trace F V f = ∑ i, d i := by
  classical
  rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
  exact sum_congr rfl fun i _ => by simp [LinearMap.toMatrix_apply, h]

/-- Isomorphic representations have invariant subspaces in bijection, so irreducibility passes over. -/
lemma irreducible_of_equiv {F G V W : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {ρ : Representation F G V} {σ : Representation F G W}
    (φ : ρ.Equiv σ) [IsIrreducible ρ] : IsIrreducible σ := by
  let e : Subrepresentation σ ≃o Subrepresentation ρ :=
    { toFun := fun X => ⟨X.toSubmodule.comap φ.toLinearMap, fun g v hv => by
        change φ (ρ g v) ∈ X.toSubmodule
        have := IntertwiningMap.isIntertwining _ _ φ.toIntertwiningMap g v
        exact this ▸ X.apply_mem_toSubmodule g hv⟩
      invFun := fun X => ⟨X.toSubmodule.comap φ.symm.toLinearMap, fun g v hv => by
        change φ.symm (σ g v) ∈ X.toSubmodule
        have := IntertwiningMap.isIntertwining _ _ φ.symm.toIntertwiningMap g v
        exact this ▸ X.apply_mem_toSubmodule g hv⟩
      left_inv := fun X => Subrepresentation.toSubmodule_injective <| by
        ext v
        change φ (φ.symm v) ∈ X.toSubmodule ↔ _
        rw [φ.apply_symm_apply]
      right_inv := fun X => Subrepresentation.toSubmodule_injective <| by
        ext v
        change φ.symm (φ v) ∈ X.toSubmodule ↔ _
        rw [φ.symm_apply_apply]
      map_rel_iff' := fun {X Y} => by
        refine ⟨fun h w hw => ?_, fun h v hv => h hv⟩
        have : φ.symm w ∈ X.toSubmodule.comap φ.toLinearMap := by
          change φ (φ.symm w) ∈ X.toSubmodule
          rwa [φ.apply_symm_apply]
        have := h this
        change φ (φ.symm w) ∈ Y.toSubmodule at this
        rwa [φ.apply_symm_apply] at this }
  exact e.isSimpleOrder

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared
