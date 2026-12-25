import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# When one linear map factors through another

A map `S` can be computed from the result of `T` exactly if `ker T ≤ ker S`, and it can be steered
through `T` exactly if `range S ≤ range T`. With the identity as `S` this describes injective and
surjective maps.
-/

namespace Arche.Lessons.First.L1Rank.Factor

open LinearMap Module Submodule

variable {K V Y Z : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

/-! ### Computing one map from another -/

/-- Step 1: from `T v = 0` follows `S v = R 0 = 0`. -/
lemma ker_le {T : V →ₗ[K] Y} {S : V →ₗ[K] Z} {R : Y →ₗ[K] Z} (h : S = R ∘ₗ T) :
    ker T ≤ ker S := by
  intro v hv
  rw [mem_ker] at hv ⊢
  rw [h, comp_apply, hv, map_zero]

/-- Step 2: `T v ↦ S v` is well defined and linear on the image, and it is the only map there
through which `S` factors. -/
lemma on_image {T : V →ₗ[K] Y} {S : V →ₗ[K] Z} (h : ker T ≤ ker S) :
    ∃! R₀ : range T →ₗ[K] Z, ∀ v, R₀ ⟨T v, mem_range_self T v⟩ = S v := by
  -- If `T v = T v'`, then `v - v'` is in the kernels.
  have wd : ∀ v v', T v = T v' → S v = S v' := by
    intro v v' e
    have hk : v - v' ∈ ker T := by rw [mem_ker, map_sub, e, sub_self]
    have hs := mem_ker.mp (h hk)
    rwa [map_sub, sub_eq_zero] at hs
  choose g hg using fun y : range T => mem_range.mp y.2
  have val : ∀ v, S (g ⟨T v, mem_range_self T v⟩) = S v := fun v => wd _ _ (hg _)
  -- `T v + r T v' = T (v + r v')` is sent to `S (v + r v') = S v + r S v'`.
  have lin : ∀ (r : K) (y y' : range T), S (g (y + r • y')) = S (g y) + r • S (g y') := by
    intro r y y'
    rw [← map_smul, ← map_add]
    apply wd
    rw [hg, map_add, map_smul, hg, hg]
    rfl
  have h0 : S (g 0) = 0 := by
    rw [← map_zero S]
    exact wd _ _ (by rw [hg, map_zero]; rfl)
  refine ⟨{ toFun := fun y => S (g y)
            map_add' := fun y y' => by simpa using lin 1 y y'
            map_smul' := fun r y => by simpa [h0] using lin r 0 y }, val, ?_⟩
  intro R' hR'
  ext ⟨_, v, rfl⟩
  exact (hR' v).trans (val v).symm

/-- Step 3: on `W ⊕ C` the map `y + c ↦ R₀ y + R₁ c` is linear. It is the only linear map with the
given restrictions. -/
lemma extend {W C : Submodule K Y} (hC : IsCompl W C) (R₀ : W →ₗ[K] Z) (R₁ : C →ₗ[K] Z) :
    ∃! R : Y →ₗ[K] Z, (∀ y : W, R y = R₀ y) ∧ ∀ c : C, R c = R₁ c := by
  let e := prodEquivOfIsCompl W C hC
  have he : ∀ (y : W) (c : C), e.symm ((y : Y) + c) = (y, c) := by
    intro y c
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  have formula : ∀ (y : W) (c : C),
      ((R₀.coprod R₁) ∘ₗ e.symm.toLinearMap) ((y : Y) + c) = R₀ y + R₁ c := by
    intro y c
    rw [comp_apply, LinearEquiv.coe_toLinearMap, he, coprod_apply]
  refine ⟨(R₀.coprod R₁) ∘ₗ e.symm.toLinearMap, ⟨fun y => ?_, fun c => ?_⟩, ?_⟩
  · simpa using formula y 0
  · simpa using formula 0 c
  · rintro R' ⟨h₀, h₁⟩
    ext x
    obtain ⟨⟨y, c⟩, rfl⟩ := e.surjective x
    have hx : e (y, c) = (y : Y) + c := by simp [e]
    rw [hx, formula, map_add, h₀, h₁]

/-- Certifies `lin.factor.same-loss.proof`: the equivalence, and the freedom in the choice of `R`.
Any two choices agree on the image, and on any complement `C` of the image every linear map `R₁`
occurs, for exactly one `R`. -/
theorem same_loss (T : V →ₗ[K] Y) (S : V →ₗ[K] Z) :
    ((∃ R : Y →ₗ[K] Z, S = R ∘ₗ T) ↔ ker T ≤ ker S) ∧
    (∀ R R' : Y →ₗ[K] Z, S = R ∘ₗ T → S = R' ∘ₗ T → ∀ y ∈ range T, R y = R' y) ∧
    ((∃ R : Y →ₗ[K] Z, S = R ∘ₗ T) → ∀ C : Submodule K Y, IsCompl (range T) C →
      ∀ R₁ : C →ₗ[K] Z, ∃! R : Y →ₗ[K] Z, S = R ∘ₗ T ∧ ∀ c : C, R c = R₁ c) := by
  have free : ker T ≤ ker S → ∀ C : Submodule K Y, IsCompl (range T) C →
      ∀ R₁ : C →ₗ[K] Z, ∃! R : Y →ₗ[K] Z, S = R ∘ₗ T ∧ ∀ c : C, R c = R₁ c := by
    intro h C hC R₁
    obtain ⟨R₀, h₀, u₀⟩ := on_image h
    obtain ⟨R, ⟨hR, hR₁⟩, u⟩ := extend hC R₀ R₁
    refine ⟨R, ⟨?_, hR₁⟩, ?_⟩
    · ext v
      rw [comp_apply, ← h₀ v]
      exact (hR ⟨T v, mem_range_self T v⟩).symm
    · rintro R' ⟨hS, hR'₁⟩
      refine u R' ⟨fun y => ?_, hR'₁⟩
      have := u₀ (R' ∘ₗ (range T).subtype) fun v => by rw [hS]; rfl
      exact LinearMap.congr_fun this y
  refine ⟨⟨fun ⟨R, h⟩ => ker_le h, fun h => ?_⟩, ?_, fun ⟨R, h⟩ => free (ker_le h)⟩
  · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (range T)
    obtain ⟨R, ⟨hR, _⟩, _⟩ := free h C hC 0
    exact ⟨R, hR⟩
  · rintro R R' h h' _ ⟨v, rfl⟩
    rw [← comp_apply, ← comp_apply, ← h, ← h']

/-! ### Steering one map through another -/

/-- Certifies `lin.factor.same-reach.proof`. -/
theorem same_reach (T : V →ₗ[K] Y) (S : Z →ₗ[K] Y) :
    (∃ R : Z →ₗ[K] V, S = T ∘ₗ R) ↔ range S ≤ range T := by
  constructor
  · -- Step 1: every `S z` is `T (R z)`.
    rintro ⟨R, h⟩ _ ⟨z, rfl⟩
    exact ⟨R z, by rw [h, comp_apply]⟩
  · -- Step 2: choose originals of the values at a basis and extend.
    intro h
    let z := Basis.ofVectorSpace K Z
    choose v hv using fun i => mem_range.mp (h (mem_range_self S (z i)))
    refine ⟨z.constr K v, z.ext fun i => ?_⟩
    rw [comp_apply, Basis.constr_basis, hv]

/-! ### One-sided inverses -/

/-- Certifies `lin.factor.one-sided.proof`: parts (a), (b) and (c). -/
theorem one_sided (T : V →ₗ[K] Y) :
    (Function.Injective T ↔ ∃ R : Y →ₗ[K] V, R ∘ₗ T = LinearMap.id) ∧
    (Function.Surjective T ↔ ∃ R : Y →ₗ[K] V, T ∘ₗ R = LinearMap.id) ∧
    (FiniteDimensional K V → FiniteDimensional K Y → finrank K V = finrank K Y →
      ∀ R : Y →ₗ[K] V, R ∘ₗ T = LinearMap.id ↔ T ∘ₗ R = LinearMap.id) := by
  -- Step 1
  have a : Function.Injective T ↔ ∃ R : Y →ₗ[K] V, R ∘ₗ T = LinearMap.id := by
    have h := (same_loss T (LinearMap.id : V →ₗ[K] V)).1
    rw [ker_id, le_bot_iff, ker_eq_bot] at h
    rw [← h]
    exact exists_congr fun R => eq_comm
  -- Step 2
  have b : Function.Surjective T ↔ ∃ R : Y →ₗ[K] V, T ∘ₗ R = LinearMap.id := by
    have h := same_reach T (LinearMap.id : Y →ₗ[K] Y)
    rw [range_id, top_le_iff, range_eq_top] at h
    rw [← h]
    exact exists_congr fun R => eq_comm
  refine ⟨a, b, fun _ _ dim R => ?_⟩
  -- Step 3: `T` is bijective, and composing with its inverse gives `R = T⁻¹`.
  have iff := injective_iff_surjective_of_finrank_eq_finrank (f := T) dim
  constructor
  · intro h
    have inj := a.mpr ⟨R, h⟩
    let e := LinearEquiv.ofBijective T ⟨inj, iff.mp inj⟩
    have hR : R = e.symm.toLinearMap := by
      ext y
      calc R y = (R ∘ₗ T) (e.symm y) := by
            rw [comp_apply]; exact congrArg R (e.apply_symm_apply y).symm
        _ = e.symm y := by rw [h]; rfl
    rw [hR]
    ext y
    exact e.apply_symm_apply y
  · intro h
    have sur := b.mpr ⟨R, h⟩
    let e := LinearEquiv.ofBijective T ⟨iff.mpr sur, sur⟩
    have hR : R = e.symm.toLinearMap := by
      ext y
      calc R y = e.symm (T (R y)) := (e.symm_apply_apply (R y)).symm
        _ = e.symm ((T ∘ₗ R) y) := rfl
        _ = e.symm y := by rw [h]; rfl
    rw [hR]
    ext v
    exact e.symm_apply_apply v

end Arche.Lessons.First.L1Rank.Factor
