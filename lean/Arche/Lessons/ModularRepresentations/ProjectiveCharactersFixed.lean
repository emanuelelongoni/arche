import Arche.Lessons.ModularRepresentations.ProjectiveCharactersTrace

/-! The fixed vectors of a projective module and of its lift. Auxiliary to
ProjectiveCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharactersFixed

open Module IsLocalRing MonoidAlgebra Shared ProjectiveCharactersReduction ProjectiveCharactersLift
  BrauerCharactersLift BrauerCharactersBasic ProjectiveCharactersTrace
noncomputable section
set_option linter.unusedSectionVars false

/-! ### Fixed vectors -/
section Fixed
variable (R : Type*) [CommRing R] (G : Type*) [Group G] (M : Type*) [AddCommGroup M] [Module R M]
  [Module R[G] M] [IsScalarTower R R[G] M]

/-- The vectors that are fixed by `G`. -/
abbrev fixed : Submodule R M := (rep R (G := G) M).invariants

variable {R G M} in
theorem mem_fixed {x : M} : x ∈ fixed R G M ↔ ∀ g : G, (single g (1 : R) : R[G]) • x = x := Iff.rfl

variable [Fintype G]

/-- The sum of the elements of `G` in the group ring. -/
def norm : R[G] := ∑ g : G, single g 1

theorem single_norm (h : G) : (single h 1 : R[G]) * norm R G = norm R G := by
  rw [norm, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [single_mul_single, one_mul]; rfl

variable {R G M} in
theorem norm_mem (y : M) : norm R G • y ∈ fixed R G M := fun h => by
  change (single h (1 : R) : R[G]) • norm R G • y = _
  rw [smul_smul, single_norm]

/-- The fixed elements of the group ring are the multiples of the sum. -/
theorem fixed_ring {a : R[G]} (h : ∀ g : G, (single g (1 : R) : R[G]) * a = a) :
    a = norm R G * single 1 (a.coeff 1) := by
  classical
  ext g
  have h1 : a.coeff g = a.coeff 1 := by
    conv_lhs => rw [← h g]
    rw [coeff_single_mul_apply, inv_mul_cancel, one_mul]
  rw [h1, norm, Finset.sum_mul]
  simp only [single_mul_single, one_mul, mul_one]
  rw [coeff_sum, sum_apply, Finset.sum_eq_single g]
  · rw [coeff_single, Finsupp.single_eq_same]
  · intro b _ hb
    rw [coeff_single, Finsupp.single_eq_of_ne (Ne.symm hb)]
  · simp

variable {R G M} in
/-- In a direct summand of a free module the fixed vectors are the multiples of `∑ g`. -/
theorem fixed_projective [Module.Projective R[G] M] {x : M} (hx : x ∈ fixed R G M) :
    ∃ y : M, x = norm R G • y := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R[G] M)
  have fix (m : M) : (s x) m = norm R G * single 1 (((s x) m).coeff 1) := by
    refine fixed_ring R G fun g => ?_
    rw [← smul_eq_mul, ← _root_.smul_apply, ← map_smul, mem_fixed.mp hx g]
  let y' : M →₀ R[G] := (s x).mapRange (fun a => single 1 (a.coeff 1)) (by simp)
  have : s x = norm R G • y' := by
    ext1 m
    rw [_root_.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact fix m
  refine ⟨Finsupp.linearCombination R[G] _root_.id y', ?_⟩
  rw [← map_smul, ← this]
  exact (LinearMap.congr_fun hs x).symm

/-- `∑ g` maps a lattice to its fixed vectors and is the multiplication by `|G|` there, so
its trace is `|G|` times their rank. -/
theorem trace_fixed [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R M] [Module.Finite R M] :
    ∑ g : G, LinearMap.trace R M (act R M g) = Fintype.card G * finrank R (fixed R G M) := by
  have app (x : M) : (∑ g : G, act R M g) x = norm R G • x := by
    rw [LinearMap.sum_apply, norm, Finset.sum_smul]; rfl
  have mem (x : M) : (∑ g : G, act R M g) x ∈ fixed R G M := by rw [app]; exact norm_mem x
  rw [← map_sum, ← LinearMap.trace_restrict_eq_of_forall_mem (fixed R G M) _ mem]
  have : (∑ g : G, act R M g).restrict (fun x _ => mem x) =
      (Fintype.card G : R) • (LinearMap.id : fixed R G M →ₗ[R] fixed R G M) := by
    ext x
    change (∑ g : G, act R M g) (x : M) = (Fintype.card G : R) • (x : M)
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun g _ => show act R M g (x : M) = x from mem_fixed.mp x.2 g,
      Finset.sum_const,
      Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]

end Fixed

/-! ### Step 4 -/
variable (p : ℕ) [Fact p.Prime] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [IsAlgClosed K] [CharP K p] {res : O →+* K} (hres : Function.Surjective res)
  {G : Type*} [Group G] [Fintype G]
  {Q : Type*} [AddCommGroup Q] [Module K Q] [Module K[G] Q] [IsScalarTower K K[G] Q]
  [FiniteDimensional K Q] [Module.Projective K[G] Q]

include hres in
/-- The fixed vectors of the lift reduce to the fixed vectors: `Q̂^G / 𝔪 Q̂^G ≅ Q^G`. -/
theorem fixed_red {L : Type*} [AddCommGroup L] [Module O L] [Module O[G] L]
    [IsScalarTower O O[G] L] [Module.Free O L]
    [Module.Finite O L] {π : L →ₛₗ[res] Q} (hπ : IsReduction G π) :
    finrank K (fixed K G Q) = finrank O (fixed O G L) := by
  have mem (x : fixed O G L) : π x ∈ fixed K G Q := fun g => by
    change (single g (1 : K) : K[G]) • π x = π x
    rw [← hπ.equiv, mem_fixed.mp x.2 g]
  let π' : fixed O G L →ₛₗ[res] fixed K G Q :=
    { toFun := fun x => ⟨π x, mem x⟩
      map_add' := fun x y => Subtype.ext (map_add π _ _)
      map_smul' := fun c x => Subtype.ext (LinearMap.map_smulₛₗ π _ _) }
  obtain ⟨ϖ, hϖ⟩ := (IsPrincipalIdealRing.principal (maximalIdeal O)).principal
  have hϖ : maximalIdeal O = Ideal.span {ϖ} := hϖ
  have ϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact IsDiscreteValuationRing.not_a_field O (by rw [hϖ]; simp)
  have red : IsRed π' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy⟩ := fixed_projective x.2
      obtain ⟨z, rfl⟩ := hπ.surj y
      refine ⟨⟨norm O G • z, norm_mem z⟩, Subtype.ext ?_⟩
      change π (norm O G • z) = x
      rw [hy, norm, norm, Finset.sum_smul, Finset.sum_smul, map_sum]
      exact Finset.sum_congr rfl fun g _ => hπ.equiv g z
    · have h := hπ.ker x (congrArg Subtype.val hx)
      rw [hϖ, Submodule.ideal_span_singleton_smul] at h
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
      have fy : y ∈ fixed O G L := fun g => by
        change (single g (1 : O) : O[G]) • y = y
        have : ϖ • ((single g (1 : O) : O[G]) • y) = ϖ • y := by
          rw [hy, ← mem_fixed.mp x.2 g, ← hy]
          exact (map_smul (act O L g) ϖ y).symm
        exact smul_right_injective L ϖ0 this
      have : x = ϖ • (⟨y, fy⟩ : fixed O G L) := Subtype.ext hy.symm
      rw [this, hϖ]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) trivial
  exact red.finrank hres

variable (Q) in
include hres in
/-- Step 4. `|G| dim Q^G = ∑ φ_Q(g)`, with the sum over the `p`-regular elements. -/
theorem dim_fixed : (Fintype.card G : O) * finrank K (fixed K G Q) =
    ∑ g : G with ¬ p ∣ orderOf g, phi p res Q g := by
  obtain ⟨n, L, π, hP, hfin, hπ⟩ := exists_lift hres (G := G) Q
  obtain ⟨h1, h2⟩ := free_of_projective (O := O) (G := G) L
  rw [fixed_red hres hπ, ← trace_fixed O G L, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs with hg
  · exact trace_irregular p hres hπ hg
  · exact trace_regular p hres hπ.toIsRed hg (act_pow O L (pow_orderOf_eq_one g)) (hπ.equiv g)

end
end Arche.Lessons.ModularRepresentations.ProjectiveCharactersFixed
