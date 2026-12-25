import Arche.Lessons.First.W7Embeddings.Extend

/-!
# The splitting field is unique, the isomorphism is not

Certifies `fld.embeddings.splitting-unique.proof` from `fld.embeddings.extend`. Mathlib's theorems
on splitting fields are not used.
-/

namespace Arche.Lessons.First.W7Embeddings.SplittingUnique

open Polynomial IntermediateField

/-- `L` is a splitting field of `f` over `K`: over `L` the polynomial `f` is a product of factors of
degree 1, and `L` is generated over `K` by the roots of `f`. -/
def IsSplittingFieldOf {K : Type*} [Field K] (f : K[X]) (L : Type*) [Field L] [Algebra K L] :
    Prop :=
  (f.map (algebraMap K L)).Splits ∧ adjoin K (f.rootSet L) = ⊤

section Steps

variable {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L'] [Algebra K L]
  [Algebra K' L'] (φ : K ≃+* K') {f : K[X]}

/-- The polynomial `f^φ` over `L'`. -/
theorem map_eq : f.map ((algebraMap K' L').comp φ.toRingHom) =
    (f.map φ.toRingHom).map (algebraMap K' L') := (Polynomial.map_map _ _ _).symm

/-- Step 1. There is an embedding that extends `φ`: the roots of `f` generate `L`. -/
theorem step1 (hf : 0 < f.natDegree) (hL : IsSplittingFieldOf f L)
    (hL' : IsSplittingFieldOf (f.map φ.toRingHom) L') :
    ∃ τ : L →+* L', ∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (f.rootSet L)
  let a : Fin n → L := fun i => (e.symm i : L)
  have range : Set.range a = f.rootSet L := by
    have : a = Subtype.val ∘ e.symm := rfl
    rw [this, Set.range_comp, e.symm.range_eq_univ, Set.image_univ, Subtype.range_coe]
  exact Extend.base (σ := (algebraMap K' L').comp φ.toRingHom) (a := a) (f := fun _ => f)
    (by rw [range, hL.2]) (fun _ => hf) (fun i => ((mem_rootSet_of_ne hf0).1 (e.symm i).2))
    (fun _ => by rw [map_eq]; exact hL'.1)

/-- Step 2. Carrying the factors `X - a_i` by `τ` shows that the roots of `f^φ` are the `τ(a_i)`. -/
theorem roots_carried (hL : IsSplittingFieldOf f L) (τ : L →+* L')
    (hτ : ∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c)) :
    ((f.map φ.toRingHom).map (algebraMap K' L')).roots =
      (f.map (algebraMap K L)).roots.map τ := by
  let c := (f.map (algebraMap K L)).leadingCoeff
  have product : (f.map φ.toRingHom).map (algebraMap K' L') =
      C (τ c) * (((f.map (algebraMap K L)).roots.map τ).map fun b => X - C b).prod := by
    have h1 : (f.map φ.toRingHom).map (algebraMap K' L') = (f.map (algebraMap K L)).map τ := by
      rw [← map_eq, Polynomial.map_map]
      congr 1
      exact RingHom.ext fun x => (hτ x).symm
    rw [h1]
    conv_lhs => rw [hL.1.eq_prod_roots]
    rw [Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp [c]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hc : τ c ≠ 0 := by simpa [c] using hf
  rw [product, roots_C_mul _ hc, roots_multiset_prod_X_sub_C]

/-- Step 2. Every embedding is onto. -/
theorem step2 (hL : IsSplittingFieldOf f L) (hL' : IsSplittingFieldOf (f.map φ.toRingHom) L')
    (τ : L →+* L') (hτ : ∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c)) :
    Function.Bijective τ := by
  refine ⟨τ.injective, fun y => ?_⟩
  -- the image is a field that contains `K'` and the roots
  let F : IntermediateField K' L' := τ.fieldRange.toIntermediateField fun c' =>
    ⟨algebraMap K L (φ.symm c'), by rw [hτ, φ.apply_symm_apply]⟩
  have roots : (f.map φ.toRingHom).rootSet L' ⊆ F := by
    intro b hb
    have hb' : b ∈ ((f.map φ.toRingHom).map (algebraMap K' L')).roots := by
      classical
      simpa [rootSet, aroots] using hb
    rw [roots_carried φ hL τ hτ, Multiset.mem_map] at hb'
    obtain ⟨a, -, rfl⟩ := hb'
    exact ⟨a, rfl⟩
  have : y ∈ F := adjoin_le_iff.2 roots (hL'.2 ▸ mem_top)
  exact this

/-- The isomorphisms `L → L'` that extend `φ`. -/
abbrev Iso (L L' : Type*) [Field L] [Field L'] [Algebra K L] [Algebra K' L'] : Type _ :=
  {τ : L ≃+* L' // ∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c)}

variable {φ}

/-- Step 3. The action `σ · τ = τ ∘ σ⁻¹`. -/
def act (σ : L ≃ₐ[K] L) (τ : Iso φ L L') : Iso φ L L' :=
  ⟨(σ⁻¹).toRingEquiv.trans τ.1, fun c =>
    (congrArg τ.1 ((σ⁻¹).commutes c)).trans (τ.2 c)⟩

theorem act_apply (σ : L ≃ₐ[K] L) (τ : Iso φ L L') (x : L) : (act σ τ).1 x = τ.1 (σ⁻¹ x) := rfl

theorem act_one (τ : Iso φ L L') : act 1 τ = τ := Subtype.ext (RingEquiv.ext fun _ => rfl)

theorem act_mul (σ₁ σ₂ : L ≃ₐ[K] L) (τ : Iso φ L L') : act (σ₁ * σ₂) τ = act σ₁ (act σ₂ τ) := by
  refine Subtype.ext (RingEquiv.ext fun x => ?_)
  rw [act_apply, act_apply, act_apply, mul_inv_rev, AlgEquiv.mul_apply]

/-- Step 3. The only solution of `τ' = τ σ⁻¹` is `σ = τ'⁻¹ τ`, which fixes `K`. -/
theorem solution (τ τ' : Iso φ L L') : ∃! σ : L ≃ₐ[K] L, τ' = act σ τ := by
  let σ : L ≃ₐ[K] L := AlgEquiv.ofCommutes (τ.1.trans τ'.1.symm) fun c => by
    rw [RingEquiv.trans_apply, τ.2, RingEquiv.symm_apply_eq, τ'.2]
  refine ⟨σ, Subtype.ext (RingEquiv.ext fun x => ?_), fun ρ hρ => AlgEquiv.ext fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := σ.surjective x
    rw [act_apply, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    exact τ'.1.apply_symm_apply _
  · have h : τ'.1 (ρ x) = τ.1 (ρ⁻¹ (ρ x)) := by rw [hρ, act_apply]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h
    exact (τ'.1.symm_apply_eq.2 h.symm).symm

end Steps

/-- `fld.embeddings.splitting-unique.proof`. Parts (a), (b) and (c): the action in (c) is given by
its formula, the set `I` is not empty and the group acts on it simply transitively; so `I` has as
many elements as `Aut(L/K)`. -/
theorem splitting_unique {K K' L L' : Type*} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (φ : K ≃+* K') (f : K[X]) (hf : 0 < f.natDegree)
    (hL : IsSplittingFieldOf f L) (hL' : IsSplittingFieldOf (f.map φ.toRingHom) L') :
    -- (a)
    (∃ τ : L ≃+* L', ∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c)) ∧
    -- (b)
    (∀ τ : L →+* L', (∀ c, τ (algebraMap K L c) = algebraMap K' L' (φ c)) →
      Function.Bijective τ) ∧
    -- (c)
    (∃ α : (L ≃ₐ[K] L) → Iso φ L L' → Iso φ L L',
      (∀ σ τ x, (α σ τ).1 x = τ.1 (σ⁻¹ x)) ∧
      (∀ τ, α 1 τ = τ) ∧ (∀ σ₁ σ₂ τ, α (σ₁ * σ₂) τ = α σ₁ (α σ₂ τ)) ∧
      Nonempty (Iso φ L L') ∧ ∀ τ τ', ∃! σ, τ' = α σ τ) ∧
    Nonempty ((L ≃ₐ[K] L) ≃ Iso φ L L') := by
  obtain ⟨τ, hτ⟩ := step1 φ hf hL hL'
  let τ₀ : Iso φ L L' := ⟨RingEquiv.ofBijective τ (step2 φ hL hL' τ hτ), hτ⟩
  refine ⟨⟨τ₀.1, τ₀.2⟩, step2 φ hL hL',
    ⟨act, act_apply, act_one, act_mul, ⟨τ₀⟩, solution⟩,
    ⟨Equiv.ofBijective (fun σ => act σ τ₀) ⟨fun σ ρ h => ?_, fun τ' => ?_⟩⟩⟩
  · exact (solution τ₀ (act σ τ₀)).unique rfl h
  · obtain ⟨σ, hσ, -⟩ := solution τ₀ τ'
    exact ⟨σ, hσ.symm⟩

end Arche.Lessons.First.W7Embeddings.SplittingUnique
