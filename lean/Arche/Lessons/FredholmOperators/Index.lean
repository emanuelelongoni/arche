import Arche.Lessons.FredholmOperators.Atkinson

noncomputable section
open Filter Topology Submodule Module
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.Index

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The dimension formula, with the finiteness of the source as a conclusion. -/
theorem rank_nullity (f : V →ₗ[ℂ] W) [FiniteDimensional ℂ (LinearMap.ker f)]
    [FiniteDimensional ℂ (LinearMap.range f)] : FiniteDimensional ℂ V ∧
      finrank ℂ V = finrank ℂ (LinearMap.ker f) + finrank ℂ (LinearMap.range f) := by
  have : FiniteDimensional ℂ (V ⧸ LinearMap.ker f) := f.quotKerEquivRange.symm.finiteDimensional
  have : FiniteDimensional ℂ V := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  exact ⟨this, by rw [← f.finrank_range_add_finrank_ker, add_comm]⟩

/-- The dimension of a space is that of a subspace plus its codimension. -/
theorem sub_add_quotient (U : Submodule ℂ V) [FiniteDimensional ℂ U]
    [FiniteDimensional ℂ (V ⧸ U)] : FiniteDimensional ℂ V ∧
      finrank ℂ V = finrank ℂ U + finrank ℂ (V ⧸ U) := by
  have : FiniteDimensional ℂ V := Module.Finite.of_submodule_quotient U
  exact ⟨this, by rw [← U.finrank_quotient_add_finrank, add_comm]⟩

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Step 1. With `a = dim (TH ∩ ker S)`, count the kernel and the codimension of `ST`. -/
theorem product {S T : H →L[ℂ] H} (hS : Fredholm S) (hT : Fredholm T) :
    Fredholm (S * T) ∧ index (S * T) = index S + index T := by
  have := hS.ker
  have := hS.coker
  have := hT.ker
  have := hT.coker
  let a := finrank ℂ (T.range ⊓ S.ker : Submodule ℂ H)
  have : FiniteDimensional ℂ (T.range ⊓ S.ker : Submodule ℂ H) :=
    Module.Finite.of_injective (inclusion inf_le_right) (inclusion_injective inf_le_right)
  -- `T` sends `ker (ST)` onto `TH ∩ ker S` with the kernel `ker T`
  have kernel : FiniteDimensional ℂ (S * T).ker ∧
      finrank ℂ (S * T).ker = finrank ℂ T.ker + a := by
    let f : (S * T).ker →ₗ[ℂ] H := T.toLinearMap.domRestrict (S * T).ker
    have r : LinearMap.range f = T.range ⊓ S.ker := by
      ext y
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩
        exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have le : T.ker ≤ (S * T).ker := fun x hx =>
      (congrArg S (show T x = 0 from hx)).trans (map_zero S)
    have k : LinearMap.ker f = T.ker.comap (S * T).ker.subtype := rfl
    let e : LinearMap.ker f ≃ₗ[ℂ] T.ker := (LinearEquiv.ofEq _ _ k).trans (comapSubtypeEquivOfLe le)
    have : FiniteDimensional ℂ (LinearMap.ker f) := e.symm.finiteDimensional
    have : FiniteDimensional ℂ (LinearMap.range f) := by rw [r]; infer_instance
    obtain ⟨h, c⟩ := rank_nullity f
    exact ⟨h, by rw [c, e.finrank_eq, r]⟩
  -- `(TH + ker S) / TH` is `ker S / (TH ∩ ker S)`
  let M : Submodule ℂ (H ⧸ T.range) := S.ker.map T.range.mkQ
  have middle : finrank ℂ S.ker = a + finrank ℂ M := by
    let g : S.ker →ₗ[ℂ] H ⧸ T.range := T.range.mkQ.domRestrict S.ker
    have r : LinearMap.range g = M := by
      rw [LinearMap.range_domRestrict]
    have k : LinearMap.ker g = (T.range ⊓ S.ker).comap S.ker.subtype := by
      ext x
      change T.range.mkQ x = 0 ↔ (x : H) ∈ T.range ∧ (x : H) ∈ S.ker
      rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩
    let e : LinearMap.ker g ≃ₗ[ℂ] (T.range ⊓ S.ker : Submodule ℂ H) :=
      (LinearEquiv.ofEq _ _ k).trans (comapSubtypeEquivOfLe inf_le_right)
    rw [(rank_nullity g).2, e.finrank_eq, r]
  have sum : finrank ℂ (H ⧸ T.range) = finrank ℂ M + finrank ℂ (H ⧸ T.range ⊔ S.ker) := by
    rw [(sub_add_quotient M).2, (quotientQuotientEquivQuotientSup T.range S.ker).finrank_eq]
  have : FiniteDimensional ℂ (H ⧸ T.range ⊔ S.ker) :=
    (quotientQuotientEquivQuotientSup T.range S.ker).finiteDimensional
  -- `S` induces an isomorphism from `H / (TH + ker S)` to `SH / STH`
  have le : (S * T).range ≤ S.range := by rintro _ ⟨x, rfl⟩; exact ⟨T x, rfl⟩
  let N : Submodule ℂ (H ⧸ (S * T).range) := S.range.map (S * T).range.mkQ
  let φ : H →ₗ[ℂ] H ⧸ (S * T).range := (S * T).range.mkQ ∘ₗ S.toLinearMap
  have kφ : LinearMap.ker φ = T.range ⊔ S.ker := by
    ext x
    change (S * T).range.mkQ (S x) = 0 ↔ _
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨T z, ⟨z, rfl⟩, x - T z, ?_, add_sub_cancel _ _⟩
      change S (x - T z) = 0
      rw [map_sub, sub_eq_zero]
      exact hz.symm
    · rintro ⟨_, ⟨z, rfl⟩, k, hk, rfl⟩
      refine ⟨z, ?_⟩
      change S (T z) = S (T z + k)
      rw [map_add, show S k = 0 from hk, add_zero]
  let iso : (H ⧸ T.range ⊔ S.ker) ≃ₗ[ℂ] N :=
    (quotEquivOfEq _ _ kφ.symm).trans (φ.quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_comp _ _)))
  have : FiniteDimensional ℂ N := iso.finiteDimensional
  -- the codimension of `STH` is that of `SH` plus `dim SH / STH`
  let third := quotientQuotientEquivQuotient (S * T).range S.range le
  have : FiniteDimensional ℂ ((H ⧸ (S * T).range) ⧸ N) := third.symm.finiteDimensional
  obtain ⟨cok, codim⟩ := sub_add_quotient N
  rw [← iso.finrank_eq, third.finrank_eq] at codim
  refine ⟨⟨kernel.1, cok⟩, ?_⟩
  unfold index
  rw [kernel.2, codim, sum, middle]
  push_cast
  ring

variable [CompleteSpace H]

/-- Step 2, the formula `dim H/TH = dim ker T*`: the image is closed, so `H = TH ⊕ ker T*`. -/
theorem codim_eq {T : H →L[ℂ] H} (hT : Fredholm T) :
    finrank ℂ (H ⧸ T.range) = finrank ℂ (T†).ker := by
  have closed : IsClosed (T.range : Set H) := (Atkinson.inverse hT).1
  have : CompleteSpace T.range := closed.completeSpace_coe
  have perp : T.rangeᗮ = (T†).ker := Submodule.ext (mem_orthogonal_range T)
  have dec : IsCompl T.range (T†).ker := perp ▸ T.range.isCompl_orthogonal
  exact (quotientEquivOfIsCompl _ _ dec).finrank_eq

/-- Step 2, the adjoint is a Fredholm operator, because the adjoint of an inverse up to finite
rank is one. -/
theorem adjoint_fredholm {T : H →L[ℂ] H} (hT : Fredholm T) : Fredholm (T†) := by
  obtain ⟨S, a, b, -⟩ := Atkinson.parametrix hT
  have adj (A B : H →L[ℂ] H) : (1 - A * B)† = 1 - B† * A† := by
    simp only [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_mul, star_one]
  exact Atkinson.of_finiteRank (S := S†) (adj T S ▸ b.adjoint) (adj S T ▸ a.adjoint)

/-- Step 2, the index of the adjoint. -/
theorem adjoint_index {T : H →L[ℂ] H} (hT : Fredholm T) : index (T†) = -index T := by
  have h := codim_eq (adjoint_fredholm hT)
  rw [ContinuousLinearMap.adjoint_adjoint] at h
  unfold index
  rw [h, codim_eq hT]
  ring

omit [CompleteSpace H] in
/-- Step 3. The kernel and the codimension of `1 + F` are those of its restriction to `FH`. -/
theorem one_add {F : H →L[ℂ] H} (hF : FiniteRank F) : Fredholm (1 + F) ∧ index (1 + F) = 0 := by
  let U := F.range
  have : FiniteDimensional ℂ U := hF
  let D := (1 + F).toLinearMap
  have hD (x : H) : D x = x + F x := rfl
  have back (x : H) (h : D x ∈ U) : x ∈ U := by
    have e : x = D x - F x := (add_sub_cancel_right x (F x)).symm
    rw [e]
    exact U.sub_mem h ⟨x, rfl⟩
  let B : U →ₗ[ℂ] U := D.restrict fun x hx => U.add_mem hx ⟨x, rfl⟩
  have hB (u : U) : (B u : H) = D u := rfl
  -- `ker (1 + F) = ker B`
  have kle : (1 + F).ker ≤ U := fun x hx => back x (by
    rw [show D x = 0 from hx]; exact U.zero_mem)
  have k : LinearMap.ker B = (1 + F).ker.comap U.subtype := by
    ext u
    change B u = 0 ↔ D u = 0
    rw [← hB, ZeroMemClass.coe_eq_zero]
  let e : LinearMap.ker B ≃ₗ[ℂ] (1 + F).ker :=
    (LinearEquiv.ofEq _ _ k).trans (comapSubtypeEquivOfLe kle)
  -- `U ∩ (1 + F) H = B U` and `H = (1 + F) H + U`
  let g : U →ₗ[ℂ] H ⧸ (1 + F).range := (1 + F).range.mkQ ∘ₗ U.subtype
  have kg : LinearMap.ker g = LinearMap.range B := by
    ext u
    change (1 + F).range.mkQ (u : H) = 0 ↔ _
    rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, back x ((show D x = u from hx) ▸ u.2)⟩, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have sg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨⟨-F x, U.neg_mem ⟨x, rfl⟩⟩, ?_⟩
    refine (Submodule.Quotient.eq _).mpr ⟨-x, ?_⟩
    change D (-x) = -F x - x
    rw [hD, map_neg]
    abel
  let i : (U ⧸ LinearMap.range B) ≃ₗ[ℂ] H ⧸ (1 + F).range :=
    (quotEquivOfEq _ _ kg.symm).trans (g.quotKerEquivOfSurjective sg)
  -- `dim ker B = dim U / BU`, because `U` has finite dimension
  have count : finrank ℂ (LinearMap.ker B) = finrank ℂ (U ⧸ LinearMap.range B) := by
    have h₁ := B.finrank_range_add_finrank_ker
    have h₂ := (LinearMap.range B).finrank_quotient_add_finrank
    omega
  refine ⟨⟨e.finiteDimensional, i.finiteDimensional⟩, ?_⟩
  unfold index
  rw [← e.finrank_eq, ← i.finrank_eq, count, sub_self]

/-- ana.fredholm.index.proof, parts (a), (b) and (c). -/
theorem rules :
    (∀ S T : H →L[ℂ] H, Fredholm S → Fredholm T →
      Fredholm (S * T) ∧ index (S * T) = index S + index T) ∧
    (∀ T : H →L[ℂ] H, Fredholm T → Fredholm (T†) ∧
      finrank ℂ (H ⧸ T.range) = finrank ℂ (T†).ker ∧ index (T†) = -index T) ∧
    (∀ F : H →L[ℂ] H, FiniteRank F → Fredholm (1 + F) ∧ index (1 + F) = 0) :=
  ⟨fun _ _ => product, fun _ h => ⟨adjoint_fredholm h, codim_eq h, adjoint_index h⟩,
    fun _ => one_add⟩

end Arche.Lessons.FredholmOperators.Index
