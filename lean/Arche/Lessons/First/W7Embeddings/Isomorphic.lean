import Arche.Lessons.First.W7Embeddings.OneRoot

/-!
# When are two simple extensions the same field?

Certifies `x.fld.embeddings.isomorphic.solution`.
-/

namespace Arche.Lessons.First.W7Embeddings.Isomorphic

open Polynomial IntermediateField W7Extensions W7Extensions.OneElement
  W7Extensions.MinimalPolynomial

/-- Step 1. The criterion. -/
theorem criterion {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F]
    {a : E} {b : F} (ha : IsAlgebraic K a) (hb : IsAlgebraic K b)
    (deg : Module.finrank K K⟮a⟯ = Module.finrank K K⟮b⟯) :
    Nonempty (K⟮a⟯ ≃ₐ[K] K⟮b⟯) ↔ ∃ s : K⟮b⟯, aeval s (minpoly K a) = 0 := by
  constructor
  · -- an isomorphism over `K` is an embedding that extends `K → K(b)`
    rintro ⟨e⟩
    let τ : OneRoot.Ext (algebraMap K K⟮b⟯) a := ⟨e.toAlgHom.toRingHom, e.commutes⟩
    exact ⟨τ.1 (OneRoot.gen K a), by
      rw [aeval_def, ← eval_map]; exact OneRoot.image_root ha τ⟩
  · rintro ⟨s, hs⟩
    rw [aeval_def, ← eval_map] at hs
    obtain ⟨τ, -⟩ := OneRoot.occurs ha hs
    let φ : K⟮a⟯ →ₐ[K] K⟮b⟯ := { τ.1 with commutes' := τ.2 }
    have := finite_field (generates_minpoly ha)
    have := finite_field (generates_minpoly hb)
    -- an injective linear map between spaces of the same finite dimension is surjective
    have inj : Function.Injective φ.toLinearMap := τ.1.injective
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank deg).1 inj
    exact ⟨AlgEquiv.ofBijective φ ⟨inj, surj⟩⟩

theorem root2 : IsAlgebraic ℚ √(2 : ℝ) ∧ minpoly ℚ √(2 : ℝ) = X ^ 2 - C 2 ∧
    Module.finrank ℚ ℚ⟮√(2 : ℝ)⟯ = 2 :=
  OneRoot.square (by norm_num) (by rw [Real.sq_sqrt (by norm_num), map_ofNat])

theorem root3 : IsAlgebraic ℚ √(3 : ℝ) ∧ minpoly ℚ √(3 : ℝ) = X ^ 2 - C 3 ∧
    Module.finrank ℚ ℚ⟮√(3 : ℝ)⟯ = 2 :=
  OneRoot.square (by norm_num) (by rw [Real.sq_sqrt (by norm_num), map_ofNat])

/-- Step 2. An isomorphism of fields fixes the quotients of whole numbers. -/
theorem fixes {E F : Type*} [Field E] [Field F] [Algebra ℚ E] [Algebra ℚ F] (e : E ≃+* F) (q : ℚ) :
    e (algebraMap ℚ E q) = algebraMap ℚ F q := by
  have whole (n : ℤ) : e (algebraMap ℚ E n) = algebraMap ℚ F n := by
    rw [map_intCast, map_intCast, map_intCast]
  rw [← Rat.num_div_den q, map_div₀, map_div₀, map_div₀, whole]
  exact congrArg _ (whole q.den)

/-- Step 2. The two quadratic fields are not isomorphic. -/
theorem not_isomorphic : IsEmpty (ℚ⟮√(2 : ℝ)⟯ ≃+* ℚ⟮√(3 : ℝ)⟯) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨s, hs⟩ := (criterion root2.1 root3.1 (root2.2.2.trans root3.2.2.symm)).1
    ⟨AlgEquiv.ofCommutes e (fixes e)⟩
  have hs2 : (s : ℝ) ^ 2 = algebraMap ℚ ℝ 2 := by
    rw [root2.2.1, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hs
    exact congrArg Subtype.val hs
  -- `ℚ(s)` lies in `ℚ(√3)`, and both have degree 2
  have le : ℚ⟮(s : ℝ)⟯ ≤ ℚ⟮√(3 : ℝ)⟯ := adjoin_simple_le_iff.2 s.2
  have := finite_field (generates_minpoly root3.1)
  have eq : ℚ⟮(s : ℝ)⟯ = ℚ⟮√(3 : ℝ)⟯ := eq_of_le_of_finrank_eq le
    ((OneRoot.square (by norm_num) hs2).2.2.trans root3.2.2.symm)
  -- so `2/3` is a square
  have := Quadratic.step4 (K := ℚ) (d := 2) (e := 3) two_ne_zero (by norm_num) (by norm_num) hs2
    (by rw [Real.sq_sqrt (by norm_num), map_ofNat]) eq
  revert this
  norm_num

/-- `x.fld.embeddings.isomorphic.solution`, parts (a) and (b). -/
theorem isomorphic :
    (∀ {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] (a : E) (b : F),
      IsAlgebraic K a → IsAlgebraic K b → Module.finrank K K⟮a⟯ = Module.finrank K K⟮b⟯ →
      (Nonempty (K⟮a⟯ ≃ₐ[K] K⟮b⟯) ↔ ∃ s : K⟮b⟯, aeval s (minpoly K a) = 0)) ∧
    IsEmpty (ℚ⟮√(2 : ℝ)⟯ ≃+* ℚ⟮√(3 : ℝ)⟯) :=
  ⟨fun _ _ ha hb deg => criterion ha hb deg, not_isomorphic⟩

end Arche.Lessons.First.W7Embeddings.Isomorphic
