import Arche.Lessons.LieAlgebras.Reducible

/-! x.ring.lie.weights.solution: a representation of `sl₂(ℂ)` in which `h` has the eigenvalues
`4,2,2,0,0,0,-2,-2,-4` is `V₄ ⊕ V₂ ⊕ V₀`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.Weights
open Module Module.End
open Sl2 (Space up down wt unitVec)
open Shared Reducible
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The vectors on which all of `sl₂(ℂ)` acts as `0`. -/
def invariants (ρ : Rep ℂ sl2 V) : Submodule ℂ V := ⨅ x, LinearMap.ker (ρ x)

lemma memInvariants {ρ : Rep ℂ sl2 V} {v : V} : v ∈ invariants ρ ↔ ∀ x, ρ x v = 0 := by
  simp [invariants]

/-- Step 2. In `V_l` with `l > 0` only `0` is sent to `0`, since `V_l` is irreducible and its dimension
is not `1`. -/
lemma noInvariants {l : ℕ} (hl : l ≠ 0) {v : Space l} (hv : ∀ x, model l x v = 0) : v = 0 := by
  by_contra ne
  rcases (modelIrreducible l).2 (Submodule.span ℂ {v}) fun x => (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_comap.mpr (by rw [hv]; exact Submodule.zero_mem _)) with h | h
  · exact ne (Submodule.span_singleton_eq_bot.mp h)
  · have := finrank_span_singleton (K := ℂ) ne
    rw [h,finrank_top,modelDim] at this
    omega

/-- On `V₀` everything acts as `0`. -/
lemma trivialModel (x : sl2) (v : Space 0) : model 0 x v = 0 := by
  rw [repExpand,model,toRep_h,toRep_e,toRep_f]
  have a : wt 0 v = 0 := by funext i; simp [wt]
  have b : up 0 v = 0 := by funext i; simp [up]
  have c : down 0 v = 0 := by funext i; simp [down]
  rw [a,b,c]
  simp

/-- The eigenvalues with their multiplicities. -/
def list : Multiset ℤ := {4,2,2,0,0,0,-2,-2,-4}

variable [FiniteDimensional ℂ V]

/-- The multiplicity as a root of the characteristic polynomial is the dimension of the eigenspace, since
`h` is diagonalisable by ring.lie.sl2-reducible. -/
lemma dimensions {ρ : Rep ℂ sl2 V} (hρ : (ρ Shared.h).charpoly.roots = list.map (Int.cast : ℤ → ℂ))
    (k : ℕ) : finrank ℂ (eigenspace (ρ Shared.h) (k:ℂ)) = list.count (k:ℤ) := by
  obtain ⟨ι,_,l,iso⟩ := exists_sum ρ
  rw [← (sumCount iso _).1,LinearMap.finrank_maxGenEigenspace_eq,← Polynomial.count_roots,hρ,
    show (k:ℂ) = ((k:ℤ):ℂ) by push_cast; rfl]
  exact Multiset.count_map_eq_count' _ _ Int.cast_injective _

/-- Step 1. The multiplicities of `0, 2, 4, 6` are `3, 2, 1, 0`, and those of the odd numbers are `0`. So
the differences are those of `V₄ ⊕ V₂ ⊕ V₀`. -/
lemma count {ρ : Rep ℂ sl2 V} (hρ : (ρ Shared.h).charpoly.roots = list.map (Int.cast : ℤ → ℂ))
    (m : ℕ) : Nat.card {j : Fin 3 // ![4,2,0] j = m} +
      finrank ℂ (eigenspace (ρ Shared.h) (m + 2 : ℂ)) =
        finrank ℂ (eigenspace (ρ Shared.h) (m : ℂ)) := by
  rw [show (m + 2 : ℂ) = (m + 2 : ℕ) by push_cast; rfl,dimensions hρ,dimensions hρ,
    Nat.card_eq_fintype_card]
  by_cases h : m < 5
  · interval_cases m <;> decide
  · have a : list.count (m:ℤ) = 0 := by
      refine Multiset.count_eq_zero.mpr fun h => ?_
      simp [list] at h
      omega
    have b : list.count ((m+2 : ℕ):ℤ) = 0 := by
      refine Multiset.count_eq_zero.mpr fun h => ?_
      simp [list] at h
      omega
    have : IsEmpty {j : Fin 3 // ![4,2,0] j = m} := ⟨fun ⟨j,hj⟩ => by
      fin_cases j <;> simp at hj <;> omega⟩
    rw [a,b,Fintype.card_eq_zero]

/-- x.ring.lie.weights.solution. Let `ρ` be a representation of `sl₂(ℂ)` of finite dimension in which the
eigenvalues of `h` with multiplicities (the roots of the characteristic polynomial) are
`4,2,2,0,0,0,-2,-2,-4`. Then the dimension is `9`, the representation is `V₄ ⊕ V₂ ⊕ V₀`, the summands in
every decomposition into irreducible ones are these three up to the order, and the space of the vectors
on which all of `sl₂(ℂ)` acts as `0` has the dimension `1`. -/
theorem weights.{v,w} (ρ : Rep ℂ sl2 V)
    (hρ : (ρ Shared.h).charpoly.roots = {4,2,2,0,0,0,-2,-2,-4}) :
    finrank ℂ V = 9 ∧
    Iso ρ (sum fun j : Fin 3 => model (![4,2,0] j)) ∧
    (∀ (ι : Type v) [Fintype ι] (U : ι → Type w) [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
      (σ : ∀ i, Rep ℂ sl2 (U i)), (∀ i, Irreducible (σ i)) → Iso (sum σ) ρ →
        ∃ e : ι ≃ Fin 3, ∀ i, Iso (σ i) (model (![4,2,0] (e i)))) ∧
    finrank ℂ (⨅ x, LinearMap.ker (ρ x) : Submodule ℂ V) = 1 := by
  have hρ' : (ρ Shared.h).charpoly.roots = list.map (Int.cast : ℤ → ℂ) := by rw [hρ]; simp [list]
  have iso := determined ρ ![4,2,0] (count hρ')
  refine ⟨?_,iso,fun ι _ U _ _ σ ir h => ?_,?_⟩
  · obtain ⟨T,_⟩ := iso
    rw [T.finrank_eq,Module.finrank_pi_fintype]
    simp [Fin.sum_univ_three]
  · obtain ⟨l,hl,iso'⟩ := summandNumbers ir h
    obtain ⟨e,he⟩ := reorder l ![4,2,0] fun k =>
      Nat.add_right_cancel ((difference iso' k).trans (count hρ' k).symm)
    exact ⟨e,fun i => he i ▸ (hl i).symm⟩
  · obtain ⟨T,hT⟩ := iso
    let P : (∀ j : Fin 3, Space (![4,2,0] j)) →ₗ[ℂ] Space 0 := LinearMap.proj (2 : Fin 3)
    let g : invariants ρ →ₗ[ℂ] Space 0 := P.comp (T.toLinearMap.comp (invariants ρ).subtype)
    have inj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v,hv⟩ h
      have each (j : Fin 3) (x : sl2) : model (![4,2,0] j) x (T v j) = 0 := by
        have := congrFun (hT x v) j
        rw [memInvariants.mp hv x,map_zero] at this
        exact this.symm
      refine Subtype.ext (T.map_eq_zero_iff.mp (funext fun j => ?_))
      fin_cases j
      · exact noInvariants (by decide) (each 0)
      · exact noInvariants (by decide) (each 1)
      · exact h
    have onto : Function.Surjective g := by
      intro y
      let z : ∀ j : Fin 3, Space (![4,2,0] j) := Pi.single (2 : Fin 3) y
      have hz (j : Fin 3) (x : sl2) : model (![4,2,0] j) x (z j) = 0 := by
        fin_cases j
        · exact map_zero _
        · exact map_zero _
        · exact trivialModel x _
      refine ⟨⟨T.symm z,memInvariants.mpr fun x => T.map_eq_zero_iff.mp ?_⟩,?_⟩
      · rw [hT,T.apply_symm_apply]
        exact funext fun j => hz j x
      · change T (T.symm z) 2 = y
        rw [T.apply_symm_apply]
        rfl
    exact (LinearEquiv.ofBijective g ⟨inj,onto⟩).finrank_eq.trans (modelDim 0)

end Arche.Lessons.LieAlgebras.Weights
