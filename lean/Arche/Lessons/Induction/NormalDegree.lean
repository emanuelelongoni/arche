import Arche.Lessons.Induction.Monomial
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# The degree divides the index of an abelian normal subgroup
(`x.grp.induction.normal-degree`)
-/
noncomputable section
namespace Arche.Lessons.Induction.NormalDegree
open Representation Module Support Clifford Monomial
open scoped Classical
attribute [local instance 2000] Fintype.ofFinite

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V)

/-- The fact that the exercise allows to use: the degree of an irreducible representation divides
the index of each central subgroup. The operator `∑ χ(g⁻¹) g` over `G/Z` is the scalar
`[G:Z]/χ(1)`, and it is integral, since it comes from the group ring over the algebraic integers. -/
theorem degree_central [IsIrreducible ρ] (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) :
    finrank ℂ V ∣ Z.index := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hd : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'
  have schur (A : V →ₗ[ℂ] V) (h : ∀ g, A ∘ₗ ρ g = ρ g ∘ₗ A) : ∃ c : ℂ, A = c • LinearMap.id := by
    obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (k := ℂ) (ρ := ρ)).2 ⟨A, h⟩
    exact ⟨c, (congrArg IntertwiningMap.toLinearMap hc).symm⟩
  -- the elements of `Z` act by scalars, so `χ(g⁻¹) g` depends only on the coset `gZ`
  let t : G → V →ₗ[ℂ] V := fun g => ρ.character g⁻¹ • ρ g
  have ht (g : G) (z : G) (hz : z ∈ Z) : t (g * z) = t g := by
    have cz (h : G) : h * z = z * h := Subgroup.mem_center_iff.mp (hZ hz) h
    obtain ⟨c, hc⟩ := schur (ρ z) fun h => by
      change ρ z * ρ h = ρ h * ρ z
      rw [← map_mul, ← map_mul, cz]
    have hc' : ρ z⁻¹ * ρ z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h1 : ρ.character (g * z)⁻¹ * c = ρ.character g⁻¹ := by
      unfold character
      rw [mul_comm, ← smul_eq_mul, ← map_smul]
      congr 1
      have h2 : ρ (g * z)⁻¹ * ρ z = ρ g⁻¹ := by
        rw [← map_mul, mul_inv_rev, mul_assoc, cz, inv_mul_cancel_left]
      rw [← h2, hc]
      ext v; simp
    change ρ.character (g * z)⁻¹ • ρ (g * z) = ρ.character g⁻¹ • ρ g
    rw [← h1, map_mul, hc, mul_smul]
    congr 1
    ext v; simp
  let q : G ⧸ Z → V →ₗ[ℂ] V := fun x => t x.out
  have hq (g : G) : q (QuotientGroup.mk g) = t g := by
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
    change t _ = _
    rw [hz, ht g z z.2]
  let A := ∑ x : G ⧸ Z, q x
  have sumG : ∑ g : G, t g = (Nat.card Z : ℂ) • A := by
    simp_rw [← hq]
    exact sum_quot Z q
  have hZ0 : (Nat.card Z : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have scal : ∃ c : ℂ, A = c • LinearMap.id := by
    obtain ⟨c, hc⟩ := schur (∑ g : G, t g) fun h => by
      change (∑ g : G, t g) * ρ h = ρ h * ∑ g : G, t g
      conv_lhs => rw [← Equiv.sum_comp (MulAut.conj h).toEquiv]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change (ρ.character (h * g * h⁻¹)⁻¹ • ρ (h * g * h⁻¹)) * ρ h = ρ h * (ρ.character g⁻¹ • ρ g)
      rw [show (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ by group, char_conj, smul_mul_assoc, mul_smul_comm,
        ← map_mul, ← map_mul, inv_mul_cancel_right]
    refine ⟨(Nat.card Z : ℂ)⁻¹ * c, ?_⟩
    rw [mul_smul, ← hc, sumG, inv_smul_smul₀ hZ0]
  obtain ⟨c, hc⟩ := scal
  have hG0 : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- the scalar is `[G:Z]/χ(1)`
  have val : c * finrank ℂ V = Z.index := by
    have h1 := congrArg (LinearMap.trace ℂ V) sumG
    rw [hc, map_sum, map_smul, map_smul, LinearMap.trace_id] at h1
    have h2 : ∑ g : G, LinearMap.trace ℂ V (t g) = Nat.card G := by
      have h3 := pr_self (irr_mem ρ)
      unfold pr at h3
      rw [inv_mul_eq_iff_eq_mul₀ hG0, mul_one] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    rw [h2, ← Z.card_mul_index] at h1
    push_cast at h1
    exact (mul_left_cancel₀ hZ0 h1).symm
  -- the operator is integral
  let O := integralClosure ℤ ℂ
  have hint (g : G) : ρ.character g ∈ O := isIntegral_character ρ g
  let Φ : MonoidAlgebra O G →ₐ[O] (V →ₗ[ℂ] V) := MonoidAlgebra.lift O _ G ρ
  have hA : A = Φ (∑ x : G ⧸ Z, MonoidAlgebra.single x.out ⟨ρ.character x.out⁻¹, hint _⟩) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Φ, MonoidAlgebra.lift_single]
    rfl
  have iA : IsIntegral O A := by
    rw [hA]
    exact (IsIntegral.of_finite O _).map Φ
  have ic : IsIntegral O c := by
    rw [hc, show c • (LinearMap.id : V →ₗ[ℂ] V) = algebraMap ℂ (V →ₗ[ℂ] V) c from
      (Algebra.algebraMap_eq_smul_one c).symm] at iA
    exact isIntegral_algebraMap_iff.mp iA
  have ic' : IsIntegral ℤ c := isIntegral_trans c ic
  have cq : c = ((Z.index / finrank ℂ V : ℚ) : ℂ) := by
    push_cast
    rw [eq_div_iff hd, val]
  rw [cq] at ic'
  have ic'' : IsIntegral ℤ (Z.index / finrank ℂ V : ℚ) :=
    (isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).mp ic'
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp ic''
  have hdq : (finrank ℂ V : ℚ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℂ) (M := V)).ne'
  rw [eq_div_iff hdq, eq_intCast] at hm
  have : (m * finrank ℂ V : ℤ) = Z.index := by exact_mod_cast hm
  exact Int.natCast_dvd_natCast.mp ⟨m, by rw [← this, mul_comm]⟩

/-- Step 1. The representation is induced from the stabiliser `T ≥ A` of a character of `A`, and
there `A` acts by scalars. -/
lemma step1 [IsIrreducible ρ] (A : Subgroup G) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ∃ (T : Subgroup G) (U : Submodule ℂ V) (σ : Representation ℂ T U) (θ : A → ℂ) (h : A ≤ T),
      IsIrreducible σ ∧ Nonempty (ρ.Equiv (coind T.subtype σ)) ∧
      ∀ (a : A) (u : U), σ ⟨a.1, h a.2⟩ u = θ a • u := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨U, hU⟩ := exists_irr (res A ρ)
  obtain ⟨hI, hE⟩ := partB A ρ U
  exact ⟨_, _, _, U.toRepresentation.character, le_stab A _, hI, hE, fun a u =>
    Subtype.ext (scalar_part ρ A hA (irr_mem _) a u.2)⟩

/-- Step 2, inside `T`: pass to the image of `T` in the invertible maps of `U`, where the image of
`A` is central. -/
lemma step2 {T U : Type*} [Group T] [Finite T] [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (σ : Representation ℂ T U) [IsIrreducible σ] (A : Subgroup T)
    (θ : A → ℂ) (h : ∀ (a : A) (u : U), σ a.1 u = θ a • u) : finrank ℂ U ∣ A.index := by
  let f : T →* σ.asGroupHom.range := σ.asGroupHom.rangeRestrict
  have hf : Function.Surjective f := σ.asGroupHom.rangeRestrict_surjective
  have : Finite σ.asGroupHom.range := Finite.of_surjective f hf
  let τ : Representation ℂ σ.asGroupHom.range U :=
    (Units.coeHom (U →ₗ[ℂ] U)).comp σ.asGroupHom.range.subtype
  have hτ (t : T) : τ (f t) = σ t := rfl
  have : IsIrreducible τ := by
    have nU : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ T) σ.asModule
    have nt : Nontrivial (Subrepresentation τ) := ⟨⊥, ⊤, fun h =>
      (bot_ne_top : (⊥ : Submodule ℂ U) ≠ ⊤) (congrArg Subrepresentation.toSubmodule h)⟩
    refine { eq_bot_or_eq_top := fun B => ?_ }
    let C : Subrepresentation σ := ⟨B.toSubmodule, fun t v hv => B.apply_mem_toSubmodule (f t) hv⟩
    rcases eq_bot_or_eq_top C with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (show B.toSubmodule = ⊥ from congrArg Subrepresentation.toSubmodule h))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (show B.toSubmodule = ⊤ from congrArg Subrepresentation.toSubmodule h))
  have cen : A.map f ≤ Subgroup.center _ := by
    rintro _ ⟨a, ha, rfl⟩
    refine Subgroup.mem_center_iff.mpr fun x => ?_
    obtain ⟨t, rfl⟩ := hf x
    apply Subtype.ext
    apply Units.ext
    change σ t * σ a = σ a * σ t
    ext u
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h ⟨a, ha⟩, h ⟨a, ha⟩, map_smul]
  exact (degree_central τ (A.map f) cen).trans (A.index_map_dvd hf)

/-- `x.grp.induction.normal-degree.solution`. The degree of an irreducible representation of a
finite group divides the index of every abelian normal subgroup. -/
theorem normalDegree [IsIrreducible ρ] (A : Subgroup G) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) : finrank ℂ V ∣ A.index := by
  obtain ⟨T, U, σ, θ, h, hσ, ⟨e⟩, hθ⟩ := step1 ρ A hA
  have h1 : finrank ℂ U ∣ (A.subgroupOf T).index :=
    step2 σ (A.subgroupOf T) (fun a => θ ⟨a.1.1, a.2⟩) fun a u => hθ ⟨a.1.1, a.2⟩ u
  have h2 : finrank ℂ V = T.index * finrank ℂ U := by
    have h3 := congrFun (char_iso e) 1
    rw [char_one, coind_character, ind_one _ T.subtype_injective, char_one,
      ← T.card_mul_index] at h3
    have hc : (Nat.card T : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    push_cast at h3
    rw [inv_mul_cancel_left₀ hc] at h3
    exact_mod_cast h3
  rw [h2, ← Subgroup.relIndex_mul_index h, mul_comm]
  exact mul_dvd_mul_right h1 _
end Arche.Lessons.Induction.NormalDegree
