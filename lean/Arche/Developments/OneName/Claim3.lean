import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

set_option autoImplicit false

namespace Arche.Developments.OneName.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.bases.basis.one-name`: names and relations.

`I →₀ K` is the space of the choices of numbers `c i`, only finitely many of them not 0.
-/

variable {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The map `S` that sends a name `c` to the vector `∑ c i • b i` that it names. -/
noncomputable def S (b : I → V) : (I →₀ K) →ₗ[K] V := Finsupp.linearCombination K b

/-- If the family spans, then every vector has a name. -/
theorem S_surjective {b : I → V} (hb : Submodule.span K (Set.range b) = ⊤) :
    Function.Surjective (S (K := K) b) := by
  rw [← LinearMap.range_eq_top, S, Finsupp.range_linearCombination, hb]

/-- All names of `v` are found from one of them by adding the elements of the kernel. -/
theorem names_eq (b : I → V) (v : V) (c₀ : I →₀ K) (h₀ : S b c₀ = v) :
    {c : I →₀ K | S b c = v} = {c | ∃ r ∈ LinearMap.ker (S (K := K) b), c = c₀ + r} := by
  ext c
  constructor
  · intro hc
    refine ⟨c - c₀, ?_, (add_sub_cancel c₀ c).symm⟩
    rw [LinearMap.mem_ker, map_sub, h₀, show S b c = v from hc, sub_self]
  · rintro ⟨r, hr, rfl⟩
    change S b (c₀ + r) = v
    rw [map_add, h₀, LinearMap.mem_ker.1 hr, add_zero]

/-- The names modulo the kernel are a copy of `V`, by the map that `S` gives. -/
theorem quotient_equiv {b : I → V} (hb : Submodule.span K (Set.range b) = ⊤) :
    ∃ e : ((I →₀ K) ⧸ LinearMap.ker (S (K := K) b)) ≃ₗ[K] V,
      ∀ c : I →₀ K, e (Submodule.Quotient.mk c) = S b c := by
  have hs := S_surjective hb
  generalize S (K := K) b = T at hs ⊢
  exact ⟨T.quotKerEquivOfSurjective hs, T.quotKerEquivOfSurjective_apply_mk hs⟩

/-- The claim `m3`, for a family `b` that spans `V`. -/
theorem certificate (b : I → V) (hb : Submodule.span K (Set.range b) = ⊤) :
    -- what `S` does
    (∀ c : I →₀ K, S b c = c.sum fun i x => x • b i) ∧
    -- every vector has a name
    (∀ v : V, ∃ c : I →₀ K, S b c = v) ∧
    -- all names of `v` are found from one of them by adding the elements of the kernel
    (∀ (v : V) (c₀ : I →₀ K), S b c₀ = v →
      {c : I →₀ K | S b c = v} = {c | ∃ r ∈ LinearMap.ker (S (K := K) b), c = c₀ + r}) ∧
    -- the names modulo the kernel are a copy of `V`, by the map that `S` gives
    (∃ e : ((I →₀ K) ⧸ LinearMap.ker (S (K := K) b)) ≃ₗ[K] V,
      ∀ c : I →₀ K, e (Submodule.Quotient.mk c) = S b c) := by
  refine ⟨fun c => Finsupp.linearCombination_apply K c, S_surjective hb, names_eq b,
    quotient_equiv hb⟩

end Arche.Developments.OneName.Claim3
