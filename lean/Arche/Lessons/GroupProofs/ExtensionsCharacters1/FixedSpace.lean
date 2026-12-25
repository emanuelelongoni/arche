import Arche.Lessons.GroupProofs.ExtensionsCharacters1.Shared

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.FixedSpace
open Module Representation Finset

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The average `P = |G|⁻¹ ∑ ρ(g)`. -/
def P : V →ₗ[ℂ] V := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g

/-- Step 1: `ρ(h)P = P`. -/
lemma step_one (h : G) : ρ h ∘ₗ P ρ = P ρ := by
  unfold P
  rw [← Module.End.mul_eq_comp, mul_smul_comm, mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h) fun g => ρ g]
  exact sum_congr rfl fun g _ => (map_mul ρ h g).symm

/-- Step 2: `P` maps into the fixed vectors. -/
lemma into (v : V) : P ρ v ∈ ρ.invariants := fun h => LinearMap.congr_fun (step_one ρ h) v

/-- Step 2: `P` fixes every fixed vector. -/
lemma fixes (v : V) (hv : v ∈ ρ.invariants) : P ρ v = v := by
  have h (g : G) : ρ g v = v := hv g
  simp [P, LinearMap.sum_apply, h, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

/-- Step 3: `V` is the direct sum of the fixed space and the kernel of `P`. -/
lemma split : IsCompl ρ.invariants (LinearMap.ker (P ρ)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro v hv hk
    rw [← fixes ρ v hv]
    exact hk
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_sup.mpr ⟨P ρ v, into ρ v, v - P ρ v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, fixes ρ _ (into ρ v), sub_self]

/-- Step 4: in a basis of the fixed space followed by one of the kernel, `P` is diagonal with entries
`1` and `0`. -/
lemma trace_P [FiniteDimensional ℂ V] : LinearMap.trace ℂ V (P ρ) = finrank ℂ ρ.invariants := by
  let b := ((finBasis ℂ ρ.invariants).prod (finBasis ℂ (LinearMap.ker (P ρ)))).map
    (Submodule.prodEquivOfIsCompl _ _ (split ρ))
  rw [Shared.trace_diagonal b (P ρ) (Sum.elim (fun _ => 1) fun _ => 0)]
  · simp
  · rintro (i | i)
    · simpa [b] using fixes ρ _ (finBasis ℂ ρ.invariants i).2
    · simp [b]

/-- Certifies `grp.extensions.fixed-space-dimension.proof-trace-of-the-averaging-projection`. -/
theorem fixed_space_dimension [FiniteDimensional ℂ V] :
    (finrank ℂ ρ.invariants : ℂ) = (Fintype.card G : ℂ)⁻¹ * ∑ g, ρ.character g ∧
    (finrank ℂ ρ.invariants : ℂ) = Shared.ip ρ.character (Representation.trivial ℂ G ℂ).character ∧
    (Representation.trivial ℂ G ℂ).character = fun _ => 1 := by
  have one : (Representation.trivial ℂ G ℂ).character = fun _ => 1 := by
    funext g
    have : Representation.trivial ℂ G ℂ g = LinearMap.id := rfl
    rw [character, this, LinearMap.trace_id]
    simp
  have first : (finrank ℂ ρ.invariants : ℂ) = (Fintype.card G : ℂ)⁻¹ * ∑ g, ρ.character g := by
    rw [← trace_P, P, map_smul, map_sum]; rfl
  exact ⟨first, by rw [first, one]; simp [Shared.ip], one⟩

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.FixedSpace
