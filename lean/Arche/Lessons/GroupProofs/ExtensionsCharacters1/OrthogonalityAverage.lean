import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterProperties

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityAverage
open Module Representation Finset
open scoped ComplexConjugate

variable {G V W : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G V) (σ : Representation ℂ G W)

/-- Step 1: the average `T♮ = |G|⁻¹ ∑ σ(g) T ρ(g)⁻¹`. -/
def average (T : V →ₗ[ℂ] W) : V →ₗ[ℂ] W := (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g ∘ₗ T ∘ₗ ρ g⁻¹

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Step 1: `σ(h)T♮ = T♮ρ(h)`, since `hg` runs through the group as `g` does. -/
lemma commutes (T : V →ₗ[ℂ] W) (h : G) : average ρ σ T ∘ₗ ρ h = σ h ∘ₗ average ρ σ T := by
  ext v
  simp only [average, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h)]
  exact sum_congr rfl fun g _ => by simp

/-- The average as a homomorphism of representations. -/
def averageHom (T : V →ₗ[ℂ] W) : IntertwiningMap ρ σ := ⟨average ρ σ T, commutes ρ σ T⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Step 2, first case, by part 1 of Schur's lemma. -/
lemma average_zero [IsIrreducible ρ] [IsIrreducible σ] (h : ¬ Nonempty (ρ.Equiv σ)) (T : V →ₗ[ℂ] W) :
    average ρ σ T = 0 := by
  rcases IsIrreducible.bijective_or_eq_zero (averageHom ρ σ T) with b | z
  · exact absurd ⟨(averageHom ρ σ T).ofBijective b⟩ h
  · exact congrArg IntertwiningMap.toLinearMap z

omit [Fintype G] in
lemma dim_ne [IsIrreducible ρ] : (finrank ℂ V : ℂ) ≠ 0 := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  exact_mod_cast finrank_pos.ne'

/-- Step 2, second case, by part 2 of Schur's lemma and by taking traces. -/
lemma average_scalar [IsIrreducible ρ] (T : V →ₗ[ℂ] V) :
    average ρ ρ T = (LinearMap.trace ℂ V T / finrank ℂ V) • LinearMap.id := by
  obtain ⟨c, hc⟩ := IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective
    (averageHom ρ ρ T)
  have scalar : average ρ ρ T = c • LinearMap.id :=
    (congrArg IntertwiningMap.toLinearMap hc).symm
  have tr : LinearMap.trace ℂ V (average ρ ρ T) = LinearMap.trace ℂ V T := by
    have each (g : G) : LinearMap.trace ℂ V (ρ g ∘ₗ T ∘ₗ ρ g⁻¹) = LinearMap.trace ℂ V T := by
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
      congr 1
      ext v; simp
    rw [average, map_smul, map_sum, sum_congr rfl fun g _ => each g, sum_const, card_univ,
      nsmul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ (Shared.card_ne G)]
  rw [scalar, map_smul, LinearMap.trace_id, smul_eq_mul] at tr
  rw [scalar, ← tr, mul_div_cancel_right₀ _ (dim_ne ρ)]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (b : Basis m ℂ V) (c : Basis n ℂ W)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Step 3: the entry `(i, l)` of the average of the map with matrix `E j k`. -/
lemma entry (i j : n) (k l : m) :
    LinearMap.toMatrix b c (average ρ σ (Matrix.toLin b c (Matrix.single j k 1))) i l =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g, LinearMap.toMatrix c c (σ g) i j * LinearMap.toMatrix b b (ρ g⁻¹) k l := by
  rw [average, map_smul, map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  rw [LinearMap.toMatrix_comp b c c, LinearMap.toMatrix_comp b b c, LinearMap.toMatrix_toLin,
    Matrix.mul_apply, sum_eq_single j]
  · simp [Matrix.mul_apply, Matrix.single_apply]
  · intro x _ hx
    simp [Matrix.mul_apply, hx.symm]
  · simp

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- Step 3, first relation. -/
lemma entries_zero [IsIrreducible ρ] [IsIrreducible σ] (h : ¬ Nonempty (ρ.Equiv σ)) (i j : n) (k l : m) :
    (Fintype.card G : ℂ)⁻¹ *
      ∑ g, LinearMap.toMatrix c c (σ g) i j * LinearMap.toMatrix b b (ρ g⁻¹) k l = 0 := by
  rw [← entry, average_zero ρ σ h, map_zero, Matrix.zero_apply]

/-- Step 3, second relation. -/
lemma entries_one [IsIrreducible ρ] (i j k l : m) :
    (Fintype.card G : ℂ)⁻¹ *
      ∑ g, LinearMap.toMatrix b b (ρ g) i j * LinearMap.toMatrix b b (ρ g⁻¹) k l =
      if i = l ∧ j = k then (finrank ℂ V : ℂ)⁻¹ else 0 := by
  have tr : LinearMap.trace ℂ V (Matrix.toLin b b (Matrix.single j k 1)) = if j = k then 1 else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_toLin]
    split_ifs with h
    · subst h; simp
    · exact Matrix.trace_single_eq_of_ne _ _ _ h
  rw [← entry, average_scalar, tr, map_smul, LinearMap.toMatrix_id, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp_all

omit [FiniteDimensional ℂ W] in
/-- Step 4: the diagonal entries sum to the inner product. -/
lemma sum_entries : Shared.ip σ.character ρ.character =
    ∑ i, ∑ k, (Fintype.card G : ℂ)⁻¹ *
      ∑ g, LinearMap.toMatrix c c (σ g) i i * LinearMap.toMatrix b b (ρ g⁻¹) k k := by
  simp_rw [← mul_sum]
  unfold Shared.ip
  congr 1
  simp_rw [← CharacterValues.inverse]
  have h (g : G) : σ.character g * ρ.character g⁻¹ =
      ∑ i, ∑ k, LinearMap.toMatrix c c (σ g) i i * LinearMap.toMatrix b b (ρ g⁻¹) k k := by
    rw [character, character, LinearMap.trace_eq_matrix_trace ℂ c, LinearMap.trace_eq_matrix_trace ℂ b,
      Matrix.trace, Matrix.trace, sum_mul_sum]
    rfl
  rw [sum_congr rfl fun g _ => h g, sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

/-- Certifies `grp.extensions.character-orthogonality.proof-average-a-linear-map-and-apply-schur`. The last
clause is the weighted form for the rows of the character table: `r` chooses a representative of each
conjugacy class. -/
theorem orthogonality_by_averaging [IsIrreducible ρ] [IsIrreducible σ] :
    (Nonempty (ρ.Equiv σ) → Shared.ip σ.character ρ.character = 1) ∧
    (¬ Nonempty (ρ.Equiv σ) → Shared.ip σ.character ρ.character = 0) ∧
    ∀ [Fintype (ConjClasses G)] (r : ConjClasses G → G), (∀ C, ConjClasses.mk (r C) = C) →
      Shared.ip σ.character ρ.character = (Fintype.card G : ℂ)⁻¹ *
        ∑ C, (Nat.card C.carrier : ℂ) * (σ.character (r C) * conj (ρ.character (r C))) := by
  refine ⟨fun ⟨φ⟩ => ?_, fun h => ?_, fun r hr => Shared.ip_classes _ _
    (CharacterProperties.class_function σ) (CharacterProperties.class_function ρ) r hr⟩
  · -- Step 5 reduces to `W = V`
    rw [← CharacterProperties.iso φ, sum_entries ρ ρ (finBasis ℂ V) (finBasis ℂ V)]
    simp_rw [entries_one]
    simp [dim_ne ρ]
  · rw [sum_entries ρ σ (finBasis ℂ V) (finBasis ℂ W)]
    simp_rw [entries_zero ρ σ _ _ h]
    simp

end Arche.Lessons.GroupProofs.ExtensionsCharacters1.OrthogonalityAverage
