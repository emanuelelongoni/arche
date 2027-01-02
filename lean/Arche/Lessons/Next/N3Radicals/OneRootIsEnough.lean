import Arche.Lessons.InverseGalois.PrimeDegree
import Arche.Lessons.First.W7Symmetry.Roots

/-!
# A formula for one root is a formula for all

Certifies `fld.radical.one-root-is-enough.proof`. A chain `K = K₀ ⊆ K₁ ⊆ ⋯ ⊆ Kₘ` with
`Kᵢ = Kᵢ₋₁(aᵢ)` and a positive power of `aᵢ` in `Kᵢ₋₁` is `Galois.Radicals.Tower`, the definition in
the certificate of `fld.galois.radicals`.
-/

namespace Arche.Lessons.Next.N3Radicals.OneRootIsEnough

open Polynomial IntermediateField Module Galois.Radicals
open InverseGalois.PrimeDegree (SolvableByRadicals radicals_iff)

universe u v w
variable {K : Type u} [Field K]

section
variable {F : Type v} {E : Type w} [Field F] [Field E] [Algebra K F] [Algebra K E]

/-- A homomorphism maps a chain of radical steps to such a chain. -/
theorem tower_map (φ : F →ₐ[K] E) {M : IntermediateField K F} (h : Tower M) : Tower (M.map φ) := by
  induction h with
  | start => rw [IntermediateField.map_bot]; exact .start
  | @step M h x m hm hx ih =>
    rw [IntermediateField.map_sup, adjoin_map, Set.image_singleton]
    exact .step ih (φ x) m hm (by rw [← map_pow]; exact ⟨_, hx, rfl⟩)

/-- The same for a homomorphism that is defined on the last field only. -/
theorem tower_range {M : IntermediateField K F} (h : Tower M) :
    ∀ φ : M →ₐ[K] E, Tower φ.fieldRange := by
  induction h with
  | start =>
    intro φ
    have : φ.fieldRange = ⊥ := by
      refine bot_unique ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨c, rfl⟩ := mem_bot.mp hx
      exact (φ.commutes c) ▸ IntermediateField.algebraMap_mem _ c
    rw [this]; exact .start
  | @step M h x m hm hx ih =>
    intro φ
    have le : M ≤ M ⊔ K⟮x⟯ := le_sup_left
    have mx : x ∈ M ⊔ K⟮x⟯ := (le_sup_right : K⟮x⟯ ≤ _) (mem_adjoin_simple_self K x)
    let ψ := φ.comp (inclusion le)
    have e : φ.fieldRange = ψ.fieldRange ⊔ K⟮φ ⟨x, mx⟩⟯ := by
      apply le_antisymm
      · -- the elements with values on the right form a field that contains `M` and `x`
        let T := ((ψ.fieldRange ⊔ K⟮φ ⟨x, mx⟩⟯).comap φ).map (M ⊔ K⟮x⟯).val
        have hT : M ⊔ K⟮x⟯ ≤ T := by
          refine sup_le (fun y hy => ⟨⟨y, le hy⟩, ?_, rfl⟩) (adjoin_simple_le_iff.mpr ⟨⟨x, mx⟩, ?_, rfl⟩)
          · exact (le_sup_left : ψ.fieldRange ≤ _) ⟨⟨y, hy⟩, rfl⟩
          · exact (le_sup_right : K⟮φ ⟨x, mx⟩⟯ ≤ _) (mem_adjoin_simple_self K _)
        rintro _ ⟨y, rfl⟩
        obtain ⟨z, hz, e⟩ := hT y.2
        rw [← show z = y from Subtype.ext e]
        exact hz
      · refine sup_le ?_ (adjoin_simple_le_iff.mpr ⟨_, rfl⟩)
        rintro _ ⟨y, rfl⟩
        exact ⟨_, rfl⟩
    rw [e]
    exact .step (ih ψ) _ m hm ⟨⟨x ^ m, hx⟩, by
      change φ _ = _
      rw [← map_pow]; rfl⟩

/-- Each `aᵢ` is algebraic over `K`, so the last field has finite degree. -/
theorem tower_finite {M : IntermediateField K F} (h : Tower M) : FiniteDimensional K M := by
  induction h with
  | start => infer_instance
  | @step M h x m hm hx ih =>
    have hp : IsIntegral K (x ^ m) :=
      (Algebra.IsIntegral.isIntegral (R := K) (⟨x ^ m, hx⟩ : M)).map M.val
    have : FiniteDimensional K K⟮x⟯ :=
      adjoin.finiteDimensional (hp.of_pow (Nat.pos_of_ne_zero hm))
    infer_instance

/-- Adjoining finitely many numbers of which the `m`-th power lies in `M`, one after the other. -/
theorem tower_batch {M : IntermediateField K F} (h : Tower M) {m : ℕ} (hm : m ≠ 0) (s : Set F)
    (fin : s.Finite) (pow : ∀ x ∈ s, x ^ m ∈ M) : Tower (M ⊔ adjoin K s) := by
  induction s, fin using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert x s _ _ ih =>
    rw [Set.insert_eq, adjoin_union, sup_comm K⟮x⟯, ← sup_assoc]
    exact .step (ih fun y hy => pow _ (Set.mem_insert_of_mem _ hy)) x m hm
      ((le_sup_left : M ≤ _) (pow x (Set.mem_insert _ _)))

/-- Step 1. The images `σ(aᵢ)` of all root signs give a larger chain whose last field `N` is mapped
to itself by every element of `G = Aut(E/K)`. -/
theorem step1 [FiniteDimensional K E] {M : IntermediateField K E} (h : Tower M) :
    ∃ N : IntermediateField K E, M ≤ N ∧ Tower N ∧ ∀ τ : E ≃ₐ[K] E, N.map (τ : E →ₐ[K] E) = N := by
  suffices H : ∃ N : IntermediateField K E, M ≤ N ∧ Tower N ∧
      ∀ τ : E ≃ₐ[K] E, N.map (τ : E →ₐ[K] E) ≤ N by
    obtain ⟨N, h1, h2, h3⟩ := H
    refine ⟨N, h1, h2, fun τ => le_antisymm (h3 τ) fun x hx => ?_⟩
    exact ⟨τ.symm x, h3 τ.symm ⟨x, hx, rfl⟩, τ.apply_symm_apply x⟩
  induction h with
  | start => exact ⟨⊥, le_rfl, .start, fun τ => by rw [IntermediateField.map_bot]⟩
  | @step M h x m hm hx ih =>
    obtain ⟨N, le, tower, stable⟩ := ih
    let s := Set.range fun σ : E ≃ₐ[K] E => σ x
    refine ⟨N ⊔ adjoin K s, sup_le_sup le (adjoin_simple_le_iff.mpr (subset_adjoin K s ⟨1, rfl⟩)),
      tower_batch tower hm s (Set.finite_range _) ?_, fun τ => ?_⟩
    · -- `σ(aᵢ)^{nᵢ} = σ(aᵢ^{nᵢ})` lies in `σ(Kᵢ₋₁)`
      rintro _ ⟨σ, rfl⟩
      change σ x ^ m ∈ N
      rw [← map_pow]
      exact stable σ ⟨_, le hx, rfl⟩
    · -- the elements of `G` permute the generators
      rw [IntermediateField.map_sup, adjoin_map]
      refine sup_le_sup (stable τ) (adjoin.mono _ _ _ ?_)
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨τ * σ, rfl⟩

/-- Step 2. If `N` is mapped to itself by `G` and contains a root of `f`, it contains the splitting
field `L` of `f` in `E`. -/
theorem step2 [CharZero K] [FiniteDimensional K E] [IsGalois K E] {f : K[X]} (irr : Irreducible f)
    {N : IntermediateField K E} (stable : ∀ τ : E ≃ₐ[K] E, N.map (τ : E →ₐ[K] E) = N) {α : E}
    (hα : aeval α f = 0) (mem : α ∈ N) :
    (f.map (algebraMap K E)).Splits ∧ f.rootSet E ⊆ N := by
  -- as `E` is Galois over `K` and contains `α`, it contains the splitting field `L`
  have sp : (f.map (algebraMap K E)).Splits := by
    have h1 := IsGalois.splits K α
    rw [← minpoly.eq_of_irreducible irr hα, Polynomial.map_mul, map_C] at h1
    exact h1.of_dvd (mul_ne_zero (map_ne_zero irr.ne_zero) (C_ne_zero.mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)))))
      (dvd_mul_right _ _)
  refine ⟨sp, fun β hβ => ?_⟩
  let L := adjoin K (f.rootSet E)
  have hL : IsSplittingField K L f := adjoin_rootSet_isSplittingField sp
  have hN : Normal K L := Normal.of_isSplittingField f
  let a : L := ⟨α, subset_adjoin _ _ (mem_rootSet.mpr ⟨irr.ne_zero, hα⟩)⟩
  let b : L := ⟨β, subset_adjoin _ _ hβ⟩
  have ha : aeval a f = 0 := Subtype.val_injective ((aeval_algHom_apply L.val a f).symm.trans hα)
  have hb : aeval b f = 0 :=
    Subtype.val_injective ((aeval_algHom_apply L.val b f).symm.trans (mem_rootSet.mp hβ).2)
  -- `Aut(L/K)` carries `α` to every other root
  obtain ⟨σ, hσ⟩ := (First.W7Symmetry.Roots.step3 hL a b).mpr (by
    rw [← minpoly.eq_of_irreducible irr ha, ← minpoly.eq_of_irreducible irr hb])
  -- and its elements are restrictions of elements of `G`
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) E σ
  have e : τ α = β := by
    rw [← show ((AlgEquiv.restrictNormalHom L τ a : L) : E) = β from congrArg Subtype.val hσ]
    exact (AlgEquiv.restrictNormalHom_apply L τ a).symm
  rw [← e, ← stable τ]
  exact ⟨α, mem, rfl⟩

end

/-- The two steps together. If the last field of a chain contains one root of `f`, then in every
algebraically closed extension `A` of `K` there is a chain whose last field contains all roots. -/
theorem all_roots [CharZero K] {f : K[X]} (irr : Irreducible f) {F : Type v} [Field F] [Algebra K F]
    {M : IntermediateField K F} (h : Tower M) {α : F} (mem : α ∈ M) (hα : aeval α f = 0)
    (A : Type w) [Field A] [Algebra K A] [IsAlgClosed A] :
    ∃ N : IntermediateField K A, Tower N ∧ f.rootSet A ⊆ N := by
  have := tower_finite h
  -- `Kₘ` lies in a finite Galois extension `E` of `K`
  let E := normalClosure K M (AlgebraicClosure M)
  have : IsGalois K E := ⟨⟩
  let j : M →ₐ[K] E := IsScalarTower.toAlgHom K M E
  let a : E := j ⟨α, mem⟩
  have ha : aeval a f = 0 := by
    have : aeval (⟨α, mem⟩ : M) f = 0 :=
      Subtype.val_injective ((aeval_algHom_apply M.val _ f).symm.trans hα)
    rw [aeval_algHom_apply, this, map_zero]
  obtain ⟨N, le, tower, stable⟩ := step1 (tower_range h j)
  obtain ⟨sp, all⟩ := step2 irr stable ha (le ⟨_, rfl⟩)
  let φ : E →ₐ[K] A := IsAlgClosed.lift
  refine ⟨N.map φ, tower_map φ tower, ?_⟩
  rw [← sp.image_rootSet φ]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, all hx, rfl⟩

/-- `fld.radical.one-root-is-enough.proof`. The chain `K₀ ⊆ ⋯ ⊆ Kₘ = M` lies in any extension `F` of
`K`. If `M` contains a root of the irreducible polynomial `f`, then `f` is solvable by radicals. So
if the group of the splitting field `L` is not solvable, no such field contains a root of `f`. -/
theorem main [CharZero K] (f : K[X]) (irr : Irreducible f) :
    (∀ (F : Type v) [Field F] [Algebra K F] (M : IntermediateField K F), Tower M →
      (∃ α ∈ M, aeval α f = 0) → SolvableByRadicals f) ∧
    ∀ (L : Type w) [Field L] [Algebra K L] [IsSplittingField K L f],
      ¬ Group.IsSolvable (L ≃ₐ[K] L) →
      ∀ (F : Type v) [Field F] [Algebra K F] (M : IntermediateField K F), Tower M →
        ∀ α ∈ M, aeval α f ≠ 0 := by
  have first : ∀ (F : Type v) [Field F] [Algebra K F] (M : IntermediateField K F), Tower M →
      (∃ α ∈ M, aeval α f = 0) → SolvableByRadicals f := by
    rintro F _ _ M h ⟨α, mem, hα⟩
    obtain ⟨N, hN, all⟩ := all_roots irr h mem hα (AlgebraicClosure K)
    exact ⟨N, hN, adjoin_le_iff.mpr all⟩
  exact ⟨first, fun L _ _ _ no F _ _ M h α mem hα =>
    no ((radicals_iff (L := L) irr.degree_pos).mp (first F M h ⟨α, mem, hα⟩))⟩

end Arche.Lessons.Next.N3Radicals.OneRootIsEnough
