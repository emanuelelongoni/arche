import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Tactic
import Arche.Lessons.InfiniteGalois.Duality

/-!
What the theories of Kummer and of Artin and Schreier have in common: continuous homomorphisms from
a Galois group of any degree to a finite cyclic group `M` with the discrete topology.
-/

namespace Arche.Lessons.InfiniteGalois.SharedCharacters

open IntermediateField Topology

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {M : Type*} [CommGroup M]

variable (K L M) in
/-- The group of the homomorphisms `Gal(L/K) → M` that are continuous for the Krull topology and
the discrete topology on `M`. -/
def characters : Subgroup (Gal(L/K) →* M) where
  carrier := {χ | Continuous[_, ⊥] χ}
  mul_mem' {χ ψ} h k := by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have h' : IsLocallyConstant χ := (IsLocallyConstant.iff_continuous _).mpr h
    have k' : IsLocallyConstant ψ := (IsLocallyConstant.iff_continuous _).mpr k
    exact (IsLocallyConstant.iff_continuous _).mp (h'.mul k')
  one_mem' := @continuous_const _ _ _ ⊥ 1
  inv_mem' {χ} h := by
    let _ : TopologicalSpace M := ⊥
    have : DiscreteTopology M := ⟨rfl⟩
    have h' : IsLocallyConstant χ := (IsLocallyConstant.iff_continuous _).mpr h
    exact (IsLocallyConstant.iff_continuous _).mp h'.inv

theorem mem_characters (χ : Gal(L/K) →* M) : χ ∈ characters K L M ↔ IsLocallyConstant χ := by
  let _ : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).symm

/-- A map that depends only on the image of one element `b` is continuous, because it depends only
on the restriction to `K(b)`. -/
theorem locallyConstant_of_orbit [Algebra.IsIntegral K L] {X : Type*} (f : Gal(L/K) → X) (b : L)
    (dep : ∀ s t : Gal(L/K), s b = t b → f s = f t) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun s =>
    ⟨(fun t => s⁻¹ * t) ⁻¹' (MulAction.stabilizer Gal(L/K) b : Set Gal(L/K)),
      (stabilizer_isOpen_of_isIntegral (K := K) b).preimage (continuous_const_mul _), by simp, ?_⟩
  intro t ht
  refine dep _ _ ?_
  have h : (s⁻¹ * t) b = b := ht
  have := congrArg s h
  rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this

/-- An automorphism of an abelian extension of exponent `n` that is killed by all continuous
homomorphisms to a cyclic group of order `n` is the identity: by duality its restriction to every
finite Galois layer is the identity. -/
theorem trivial_of_killed [IsGalois K L] [IsCyclic M] {n : ℕ} (hn : 1 ≤ n) (card : Nat.card M = n)
    (comm : ∀ s t : Gal(L/K), s * t = t * s) (exp : ∀ s : Gal(L/K), s ^ n = 1) (s : Gal(L/K))
    (killed : ∀ χ ∈ characters K L M, χ s = 1) : s = 1 := by
  ext x
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  have hx : x ∈ E.toIntermediateField :=
    FiniteGaloisIntermediateField.subset_adjoin K {x} rfl
  let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E
  have onto : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) L
  let _ : CommGroup Gal(E/K) :=
    { mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := onto a
        obtain ⟨b, rfl⟩ := onto b
        rw [← map_mul, comm, map_mul] }
  have expE (a : Gal(E/K)) : a ^ n = 1 := by
    obtain ⟨a, rfl⟩ := onto a
    rw [← map_pow, exp, map_one]
  have triv : r s = 1 := by
    by_contra ne
    obtain ⟨χ, hχ⟩ := (Duality.duality n hn M Gal(E/K) card expE).1.2 (r s) ne
    refine hχ (killed (χ.comp r) ((mem_characters _).mpr ?_))
    exact (IsLocallyConstant.of_discrete χ).comp_continuous
      (InfiniteGalois.restrictNormalHom_continuous E.toIntermediateField)
  have := AlgEquiv.restrictNormalHom_apply E.toIntermediateField s ⟨x, hx⟩
  change ((r s ⟨x, hx⟩ : E) : L) = s x at this
  rw [← this, triv]; rfl

/-- For a finite extension all homomorphisms are continuous, and by duality there are as many of
them as the degree. -/
theorem card_characters [FiniteDimensional K L] [IsGalois K L] [IsCyclic M] {n : ℕ} (hn : 1 ≤ n)
    (card : Nat.card M = n) (comm : ∀ s t : Gal(L/K), s * t = t * s)
    (exp : ∀ s : Gal(L/K), s ^ n = 1) :
    Nat.card (characters K L M) = Module.finrank K L := by
  let _ : CommGroup Gal(L/K) := { mul_comm := comm }
  have all : characters K L M = ⊤ := by
    rw [eq_top_iff]
    exact fun χ _ => (mem_characters χ).mpr (IsLocallyConstant.of_discrete χ)
  rw [all, Subgroup.card_top, ← IsGalois.card_aut_eq_finrank]
  exact (Duality.duality n hn M Gal(L/K) card exp).1.1

/-- A subfield `N` is everything if only the identity fixes it. -/
theorem all_mem_of_fixing [IsGalois K L] (N : IntermediateField K L)
    (h : ∀ s : Gal(L/K), (∀ x ∈ N, s x = x) → s = 1) (x : L) : x ∈ N := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup N, mem_fixedField_iff]
  intro s hs
  rw [h s ((IntermediateField.mem_fixingSubgroup_iff N s).mp hs)]
  rfl

end

section
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Automorphisms of `K(S)` that agree on `S` are equal. -/
theorem ext_adjoin {S : Set Ω} {s t : Gal(adjoin K S/K)}
    (h : ∀ x (hx : x ∈ S), s ⟨x, subset_adjoin K S hx⟩ = t ⟨x, subset_adjoin K S hx⟩) : s = t := by
  have : s.toAlgHom = t.toAlgHom := by
    apply algHom_ext_of_eq_adjoin (S := adjoin K S) (s := S) K rfl
    exact h
  exact AlgEquiv.ext fun x => DFunLike.congr_fun this x

/-- A field generated by separable elements whose conjugates are in the field is Galois. -/
theorem galois_adjoin [IsAlgClosure K Ω] {S : Set Ω} (sep : ∀ x ∈ S, IsSeparable K x)
    (conj : ∀ x ∈ S, ∀ s : Gal(Ω/K), s x ∈ adjoin K S) : IsGalois K (adjoin K S) := by
  have : Normal K Ω := normal_iff.mpr fun x =>
    ⟨(IsAlgClosure.isAlgebraic (R := K)).isAlgebraic x |>.isIntegral,
      have := IsAlgClosure.isAlgClosed K (K := Ω); IsAlgClosed.splits _⟩
  have : Algebra.IsSeparable K (adjoin K S) := (isSeparable_adjoin_iff_isSeparable K Ω).mpr sep
  have : Normal K (adjoin K S) := by
    refine normal_iff_forall_map_le'.mpr fun s => ?_
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact conj x hx s
  exact {}

end
end Arche.Lessons.InfiniteGalois.SharedCharacters
