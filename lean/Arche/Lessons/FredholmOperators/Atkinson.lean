import Arche.Lessons.FredholmOperators.Shared

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace InnerProduct
namespace Arche.Lessons.FredholmOperators.Atkinson

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Step 1. Invert `V × W → H, (v, w) ↦ T v + w`, where `V` is the perpendicular complement of
the kernel and `W` is a complement of the image. -/
theorem inverse {T : H →L[ℂ] H} (hT : Fredholm T) :
    IsClosed (T.range : Set H) ∧ ∃ S : H →L[ℂ] H,
      1 - S * T = T.ker.starProjection ∧
      IsIdempotentElem (1 - T * S) ∧ (1 - T * S).ker = T.range ∧
      FiniteDimensional ℂ (1 - T * S).range ∧
      Module.finrank ℂ (1 - T * S).range = Module.finrank ℂ (H ⧸ T.range) := by
  have := hT.ker
  have := hT.coker
  let V : Submodule ℂ H := T.kerᗮ
  obtain ⟨W, hW⟩ := T.range.exists_isCompl
  let q := T.range.quotientEquivOfIsCompl W hW
  have : FiniteDimensional ℂ W := q.finiteDimensional
  -- the map of the text is continuous and bijective
  let Φ : V × W →L[ℂ] H := (T.comp V.subtypeL).coprod W.subtypeL
  have hΦ (v : V) (w : W) : Φ (v, w) = T v + w := rfl
  have split (x : H) : T x = T (V.starProjection x) := by
    have h : x - V.starProjection x ∈ T.ker := by
      have h := V.sub_starProjection_mem_orthogonal x
      rwa [show Vᗮ = T.ker from T.ker.orthogonal_orthogonal] at h
    exact sub_eq_zero.mp ((map_sub T x _).symm.trans h)
  have inj : Φ.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨v, w⟩ h
    change T v + (w : H) = 0 at h
    have hw : (w : H) = 0 := by
      refine (disjoint_def.mp hW.disjoint) _ ?_ w.2
      rw [eq_neg_of_add_eq_zero_right h]
      exact T.range.neg_mem ⟨v, rfl⟩
    rw [hw, add_zero] at h
    have hv : (v : H) = 0 := (disjoint_def.mp T.ker.orthogonal_disjoint) _ h v.2
    exact Prod.ext (Subtype.ext hv) (Subtype.ext hw)
  have sur : Φ.range = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ?_
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := mem_sup.mp (hW.sup_eq_top ▸ mem_top : y ∈ T.range ⊔ W)
    exact ⟨(⟨V.starProjection x, V.starProjection_apply_mem x⟩, ⟨w, hw⟩),
      congrArg (· + w) (split x).symm⟩
  -- so the inverse `y ↦ (A y, B y)` is continuous
  let e := ContinuousLinearEquiv.ofBijective Φ inj sur
  let A : H →L[ℂ] V := (ContinuousLinearMap.fst ℂ V W).comp e.symm.toContinuousLinearMap
  let B : H →L[ℂ] W := (ContinuousLinearMap.snd ℂ V W).comp e.symm.toContinuousLinearMap
  have dec (y : H) : T (A y) + B y = y := e.apply_symm_apply y
  have uniq (v : V) (w : W) : A (T v + w) = v ∧ B (T v + w) = w := by
    have h : e.symm (T v + w) = (v, w) := e.symm_apply_apply (v, w)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have im (x : H) : A (T x) = ⟨V.starProjection x, V.starProjection_apply_mem x⟩ ∧
      B (T x) = 0 := by
    have h := uniq ⟨V.starProjection x, V.starProjection_apply_mem x⟩ 0
    rw [ZeroMemClass.coe_zero, add_zero, ← split x] at h
    exact h
  have kerB (y : H) : B y = 0 ↔ y ∈ T.range := by
    constructor
    · intro h
      have t := dec y
      rw [h, ZeroMemClass.coe_zero, add_zero] at t
      exact ⟨A y, t⟩
    · rintro ⟨x, rfl⟩
      exact (im x).2
  have closed : IsClosed (T.range : Set H) := by
    have h : (T.range : Set H) = B ⁻¹' {0} := Set.ext fun y => (kerB y).symm
    rw [h]
    exact isClosed_singleton.preimage B.continuous
  let S : H →L[ℂ] H := V.subtypeL.comp A
  have hB (y : H) : (1 - T * S) y = B y := sub_eq_of_eq_add' (dec y).symm
  have BW (w : W) : B w = w := by simpa using (uniq 0 w).2
  have ran : (1 - T * S).range = W := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (hB x).symm ▸ (B x).2
    · intro hy
      exact ⟨y, (hB y).trans (congrArg Subtype.val (BW ⟨y, hy⟩))⟩
  refine ⟨closed, S, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change x - (A (T x) : H) = T.ker.starProjection x
    rw [(im x).1]
    change x - T.kerᗮ.starProjection x = _
    rw [starProjection_orthogonal_val, sub_sub_cancel]
  · ext y
    change (1 - T * S) ((1 - T * S) y) = (1 - T * S) y
    rw [hB y, hB, BW]
  · ext y
    change (1 - T * S) y = 0 ↔ _
    rw [hB, ZeroMemClass.coe_eq_zero, kerB]
  · rw [ran]; infer_instance
  · rw [ran]; exact q.finrank_eq.symm

omit [CompleteSpace H] in
/-- The codimension of the kernel of an operator of finite rank is its rank. -/
theorem coker_ker {F : H →L[ℂ] H} (hF : FiniteRank F) : FiniteDimensional ℂ (H ⧸ F.ker) := by
  have : FiniteDimensional ℂ F.range := hF
  exact F.toLinearMap.quotKerEquivRange.symm.finiteDimensional

/-- Step 2, first part: the identity minus a compact operator is an invertible operator minus
one of finite rank. -/
theorem factor {K : H →L[ℂ] H} (hK : Compact K) :
    ∃ R F : H →L[ℂ] H, IsUnit R ∧ FiniteRank F ∧ 1 - K = R - F := by
  obtain ⟨F, hF, h⟩ := (HilbertSpaces.CompactOperators.characterization K).mp (compactSeq hK)
    (1 / 2) (by norm_num)
  exact ⟨1 - (K - F), F, isUnit_one_sub (h.trans_lt (by norm_num)), hF, by abel⟩

/-- Step 2, second part: the kernel of `1 - K` has finite dimension and its image has finite
codimension. -/
theorem one_sub {K : H →L[ℂ] H} (hK : Compact K) : Fredholm (1 - K) := by
  obtain ⟨R, F, ⟨u, rfl⟩, hF, e⟩ := factor hK
  have ev (x : H) : (1 - K) x = (u : H →L[ℂ] H) x - F x := DFunLike.congr_fun e x
  have inv (x : H) : (↑u⁻¹ : H →L[ℂ] H) ((u : H →L[ℂ] H) x) = x := DFunLike.congr_fun u.inv_mul x
  have inv' (x : H) : (u : H →L[ℂ] H) ((↑u⁻¹ : H →L[ℂ] H) x) = x := DFunLike.congr_fun u.mul_inv x
  constructor
  · have : FiniteDimensional ℂ F.range := hF
    have le : (1 - K).ker ≤ F.range.map (↑u⁻¹ : H →L[ℂ] H).toLinearMap := by
      intro x hx
      have h : (u : H →L[ℂ] H) x = F x := sub_eq_zero.mp ((ev x).symm.trans hx)
      exact ⟨F x, ⟨x, rfl⟩, (congrArg _ h.symm).trans (inv x)⟩
    exact Module.Finite.of_injective (inclusion le) (inclusion_injective le)
  · have := coker_ker hF
    -- `x ↦ R x` sends `H / ker F` onto `H / (1 - K) H`
    let f : (H ⧸ F.ker) →ₗ[ℂ] H ⧸ (1 - K).range :=
      F.ker.mapQ (1 - K).range (u : H →L[ℂ] H).toLinearMap fun x hx =>
        ⟨x, (ev x).trans (by rw [show F x = 0 from hx, sub_zero]; rfl)⟩
    refine Module.Finite.of_surjective f fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk ((↑u⁻¹ : H →L[ℂ] H) y), congrArg Submodule.Quotient.mk (inv' y)⟩

/-- Step 3. -/
theorem of_inverses {T S S' : H →L[ℂ] H} (h : Compact (1 - S * T))
    (h' : Compact (1 - T * S')) : Fredholm T := by
  have a : Fredholm (S * T) := by simpa using one_sub h
  have b : Fredholm (T * S') := by simpa using one_sub h'
  constructor
  · have := a.ker
    have le : T.ker ≤ (S * T).ker := fun x hx =>
      (congrArg S (show T x = 0 from hx)).trans (map_zero S)
    exact Module.Finite.of_injective (inclusion le) (inclusion_injective le)
  · have := b.coker
    have le : (T * S').range ≤ T.range := by rintro _ ⟨x, rfl⟩; exact ⟨S' x, rfl⟩
    exact Module.Finite.of_surjective (Submodule.factor le)
      (Submodule.factor_surjective le)

/-- The implication from (b) to (a), as it is used later. -/
theorem of_finiteRank {T S : H →L[ℂ] H} (h : FiniteRank (1 - S * T))
    (h' : FiniteRank (1 - T * S)) : Fredholm T := of_inverses h.compact h'.compact

/-- The implication from (a) to (b), with the choice of `S` in the statement. -/
theorem parametrix {T : H →L[ℂ] H} (hT : Fredholm T) : ∃ S : H →L[ℂ] H,
    FiniteRank (1 - S * T) ∧ FiniteRank (1 - T * S) ∧
    1 - S * T = T.ker.starProjection ∧ IsIdempotentElem (1 - T * S) ∧
    Module.finrank ℂ (1 - T * S).range = Module.finrank ℂ (H ⧸ T.range) := by
  obtain ⟨-, S, p, i, -, f, r⟩ := inverse hT
  have := hT.ker
  refine ⟨S, ?_, f, p, i, r⟩
  rw [p]
  exact FiniteRank.of_le T.ker fun x => T.ker.starProjection_apply_mem x

/-- ana.fredholm.atkinson.proof. The three conditions are equivalent, and for a Fredholm operator
the image is closed and `S` can be chosen with the two projections. -/
theorem atkinson (T : H →L[ℂ] H) :
    [Fredholm T,
      ∃ S : H →L[ℂ] H, FiniteRank (1 - S * T) ∧ FiniteRank (1 - T * S),
      ∃ S S' : H →L[ℂ] H, Compact (1 - S * T) ∧ Compact (1 - T * S')].TFAE ∧
    (Fredholm T → IsClosed (T.range : Set H) ∧ ∃ S : H →L[ℂ] H,
      FiniteRank (1 - S * T) ∧ FiniteRank (1 - T * S) ∧
      1 - S * T = T.ker.starProjection ∧ IsIdempotentElem (1 - T * S) ∧
      Module.finrank ℂ (1 - T * S).range = Module.finrank ℂ (H ⧸ T.range)) := by
  refine ⟨?_, fun h => ⟨(inverse h).1, parametrix h⟩⟩
  tfae_have 1 → 2 := fun h => by
    obtain ⟨S, a, b, -⟩ := parametrix h
    exact ⟨S, a, b⟩
  tfae_have 2 → 3 := fun ⟨S, a, b⟩ => ⟨S, S, a.compact, b.compact⟩
  tfae_have 3 → 1 := fun ⟨_, _, a, b⟩ => of_inverses a b
  tfae_finish

end Arche.Lessons.FredholmOperators.Atkinson
