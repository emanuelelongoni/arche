import Arche.Lessons.ModularRepresentations.ProjectiveCharactersReduction
import Arche.Lessons.ModularRepresentations.Projective

/-! The lift of a projective module to the valuation ring. Auxiliary to ProjectiveCharacters.lean. -/

namespace Arche.Lessons.ModularRepresentations.ProjectiveCharactersLift

open Module IsLocalRing MonoidAlgebra Shared ProjectiveCharactersReduction
noncomputable section
set_option linter.unusedSectionVars false

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] {res : O →+* K} (hres : Function.Surjective res) {G : Type*} [Group G]

/-- The `K[G]`-module `M` is identified with `L/𝔪L` for the `O[G]`-module `L`, by the map `π`. -/
structure IsReduction (G : Type*) [Group G] {L M : Type*} [AddCommGroup L] [Module O L] [Module O[G] L]
    [AddCommGroup M] [Module K M] [Module K[G] M] (π : L →ₛₗ[res] M) : Prop
    extends IsRed π where
  equiv : ∀ (g : G) (x : L), π (single g (1 : O) • x) = single g (1 : K) • π x

/-- A projective `O[G]`-module of finite rank is a direct summand of a free `O`-module of finite
rank, so it is free over `O`. -/
theorem free_of_projective [Finite G] (L : Type*) [AddCommGroup L] [Module O L] [Module O[G] L]
    [IsScalarTower O O[G] L] [Module.Finite O[G] L] [Module.Projective O[G] L] :
    Module.Finite O L ∧ Module.Free O L := by
  have : Module.Finite O O[G] := inferInstance
  have fin : Module.Finite O L := Module.Finite.trans O[G] L
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' O[G] L
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have : Module.Projective O L := Module.Projective.of_split (s.restrictScalars O)
    (f.restrictScalars O) (LinearMap.ext fun x => LinearMap.congr_fun hs x)
  exact ⟨fin, Module.free_of_flat_of_isLocalRing⟩

/-- Coefficients modulo `𝔪`, for vectors over the group ring. -/
def redVec (res : O →+* K) (G : Type*) [Group G] (n : ℕ) : (Fin n → O[G]) →ₛₗ[res] (Fin n → K[G]) where
  toFun v i := mapRingHom G res (v i)
  map_add' v w := funext fun i => map_add _ _ _
  map_smul' c v := funext fun i => by
    ext g
    simp

theorem redVec_smul (n : ℕ) (a : O[G]) (v : Fin n → O[G]) :
    redVec res G n (a • v) = mapRingHom G res a • redVec res G n v :=
  funext fun _ => map_mul (mapRingHom G res) _ _

include hres in
theorem mapRingHom_surjective : Function.Surjective (mapRingHom G res) := fun a => by
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single g c =>
    obtain ⟨d, rfl⟩ := hres c
    exact ⟨single g d, by simp⟩

include hres in
/-- Coefficients in `𝔪` are multiples of a generator `ϖ` of `𝔪`. -/
theorem divide [Finite G] {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ}) {a : O[G]}
    (ha : mapRingHom G res a = 0) : ∃ b : O[G], a = ϖ • b := by
  classical
  have := Fintype.ofFinite G
  have (g : G) : ∃ c, c * ϖ = a.coeff g := by
    refine Ideal.mem_span_singleton'.mp ?_
    rw [← hϖ, ← res_mem hres, ← coeff_mapRingHom, ha]; rfl
  choose c hc using this
  refine ⟨∑ g, single g (c g), ?_⟩
  ext g
  rw [coeff_smul_apply, coeff_sum, sum_apply, Finset.sum_eq_single g]
  · rw [coeff_single, Finsupp.single_eq_same, smul_eq_mul, mul_comm, hc]
  · intro h _ hh
    rw [coeff_single, Finsupp.single_eq_of_ne (Ne.symm hh)]
  · simp

include hres in
/-- Step 1. Every projective `K[G]`-module `P` of finite dimension has a lift, which is
`O[G]^n e` with an idempotent matrix `e` over `O[G]`. -/
theorem exists_lift [IsAdicComplete (maximalIdeal O) O] [Finite G] (P : Type*) [AddCommGroup P]
    [Module K P] [Module K[G] P] [IsScalarTower K K[G] P] [FiniteDimensional K P]
    [Module.Projective K[G] P] :
    ∃ (n : ℕ) (L : Submodule O[G] (Fin n → O[G])) (π : L →ₛₗ[res] P),
      Module.Projective O[G] L ∧ Module.Finite O[G] L ∧ IsReduction G π := by
  classical
  have : Module.Finite K[G] P := Module.Finite.of_restrictScalars_finite K K[G] P
  -- `P ≅ K[G]^n e'`
  obtain ⟨n, hn⟩ := (Projective.projective_iff (A := K[G]) P).mp inferInstance
  obtain ⟨i, s, hsi⟩ := isSummand_iff.mp hn
  have hsi (x) : s (i x) = x := LinearMap.congr_fun hsi x
  let e' : Matrix (Fin n) (Fin n) K[G] := LinearMap.toMatrixRight' (i ∘ₗ s)
  have he' (v : Fin n → K[G]) : Matrix.vecMul v e' = i (s v) := by
    have : Matrix.vecMulLinear e' = i ∘ₗ s := LinearMap.toMatrixRight'.symm_apply_apply (i ∘ₗ s)
    exact LinearMap.congr_fun this v
  have idem' : e' * e' = e' := by
    rw [← LinearMap.toMatrixRight'_comp]
    congr 1
    ext x
    simp [hsi]
  -- representatives of the entries
  let ρ : Matrix (Fin n) (Fin n) O[G] →+* Matrix (Fin n) (Fin n) K[G] :=
    (mapRingHom G res).mapMatrix
  have hρ (x) (a b : Fin n) : ρ x a b = mapRingHom G res (x a b) := rfl
  choose x₀ hx₀ using fun a b => mapRingHom_surjective hres (G := G) (e' a b)
  have hx₀ : ρ (Matrix.of x₀) = e' := by ext1 a b; exact hx₀ a b
  obtain ⟨ϖ, hϖ⟩ := (IsPrincipalIdealRing.principal (maximalIdeal O)).principal
  have hϖ : maximalIdeal O = Ideal.span {ϖ} := hϖ
  have ϖm : ϖ ∈ maximalIdeal O := by rw [hϖ]; exact Ideal.mem_span_singleton_self ϖ
  have small : Matrix.of x₀ * Matrix.of x₀ - Matrix.of x₀ ∈
      maximalIdeal O • (⊤ : Submodule O (Matrix (Fin n) (Fin n) O[G])) := by
    have h0 : ρ (Matrix.of x₀ * Matrix.of x₀ - Matrix.of x₀) = 0 := by
      rw [map_sub, map_mul, hx₀, idem', sub_self]
    choose y hy using fun a b => divide hres hϖ (a := (Matrix.of x₀ * Matrix.of x₀ - Matrix.of x₀) a b)
      (congrFun (congrFun h0 a) b)
    have : Matrix.of x₀ * Matrix.of x₀ - Matrix.of x₀ = ϖ • Matrix.of y := by
      ext1 a b; exact hy a b
    rw [this]
    exact Submodule.smul_mem_smul ϖm trivial
  -- the idempotent
  have : IsAdicComplete (maximalIdeal O) (Matrix (Fin n) (Fin n) O[G]) := complete _
  obtain ⟨e, he, hd⟩ := lift_idempotent _ small
  have hρe : ρ e = e' := by
    have h0 : ρ (e - Matrix.of x₀) = 0 := by
      refine Submodule.smul_induction_on hd (fun r hr z _ => ?_) fun x y hx hy => ?_
      · ext1 a b
        ext g
        have : mapRingHom G res (r • z a b) = 0 := by
          ext g
          simp [(res_mem hres).mpr hr]
        exact congrArg (fun t : K[G] => t.coeff g) this
      · rw [map_add, hx, hy, add_zero]
    rw [map_sub, hx₀, sub_eq_zero] at h0
    exact h0
  have compat (v : Fin n → O[G]) :
      redVec res G n (Matrix.vecMul v e) = i (s (redVec res G n v)) := by
    rw [← he', ← hρe]
    funext j
    change mapRingHom G res (∑ k, v k * e k j) = ∑ k, mapRingHom G res (v k) * _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_mul _ _ _
  -- the module `O[G]^n e`
  let L := LinearMap.range (Matrix.vecMulLinear e)
  have fix (v : L) : Matrix.vecMul (v : Fin n → O[G]) e = v := by
    obtain ⟨w, hw⟩ := v.2
    rw [← hw]
    change Matrix.vecMul (Matrix.vecMul w e) e = Matrix.vecMul w e
    rw [Matrix.vecMul_vecMul, he.eq]
  have fixR (v : L) : redVec res G n v = i (s (redVec res G n v)) := by rw [← compat, fix]
  have red_smul (g : G) (v : Fin n → O[G]) :
      redVec res G n (single g (1 : O) • v) = single g (1 : K) • redVec res G n v := by
    rw [redVec_smul, mapRingHom_single, map_one]
  let π : L →ₛₗ[res] P :=
    { toFun := fun v => s (redVec res G n v)
      map_add' := fun v w => by
        rw [Submodule.coe_add, map_add, map_add]
      map_smul' := fun c v => by
        change s (redVec res G n (c • (v : Fin n → O[G]))) = _
        rw [LinearMap.map_smulₛₗ, ← LinearMap.restrictScalars_apply K, map_smul]; rfl }
  refine ⟨n, L, π, ?_, Module.Finite.range _, ⟨⟨fun y => ?_, fun v hv => ?_⟩, fun g v => ?_⟩⟩
  · exact Module.Projective.of_split L.subtype (Matrix.vecMulLinear e).rangeRestrict
      (LinearMap.ext fun v => Subtype.ext (fix v))
  · choose w hw using fun j => mapRingHom_surjective hres (i y j)
    refine ⟨⟨_, w, rfl⟩, ?_⟩
    change s (redVec res G n (Matrix.vecMul w e)) = y
    rw [compat, show redVec res G n w = i y from funext hw, hsi, hsi]
  · have h0 : redVec res G n v = 0 := by
      rw [fixR, show s (redVec res G n v) = 0 from hv, map_zero]
    choose y hy using fun j => divide hres hϖ (congrFun h0 j)
    have : v = ϖ • (Matrix.vecMulLinear e).rangeRestrict y := by
      ext1
      rw [← fix v]
      change _ = ϖ • Matrix.vecMul y e
      rw [show (v : Fin n → O[G]) = ϖ • y from funext hy, Matrix.smul_vecMul]
    rw [this]
    exact Submodule.smul_mem_smul ϖm trivial
  · change s (redVec res G n (single g (1 : O) • (v : Fin n → O[G]))) = _
    rw [red_smul, map_smul]; rfl

end
end Arche.Lessons.ModularRepresentations.ProjectiveCharactersLift
