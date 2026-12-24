import Arche.Lessons.VectorBundles.Cocycles
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units

/-! `top.bundles.projections.proof`: the bundle of a continuous family of projections. The matrices
carry the operator norm of the Euclidean norm of `K^N`. -/

namespace Arche.Lessons.VectorBundles.Projections

open Set Topology Matrix Shared VBundle Cocycles
open scoped Matrix.Norms.L2Operator ComplexOrder

universe u v t

variable {K : Type t} [RCLike K] {X : Type u} [TopologicalSpace X] {N : ℕ}

/-! ### Step 1: the intertwining matrix -/

/-- `u = qp + (1 - q)(1 - p)`. -/
def inter (p q : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := q * p + (1 - q) * (1 - p)

lemma inter_mul {p q : Matrix (Fin N) (Fin N) K} (hp : p * p = p) (hq : q * q = q) :
    inter p q * p = q * inter p q := by
  have h1 : inter p q * p = q * p := by
    simp only [inter, add_mul, sub_mul, mul_sub, mul_assoc, hp, one_mul, mul_one]; abel
  have h2 : q * inter p q = q * p := by
    simp only [inter, mul_add, mul_sub, sub_mul, ← mul_assoc, hq, one_mul, mul_one]; abel
  rw [h1, h2]

lemma inter_sub_one {p q : Matrix (Fin N) (Fin N) K} (hq : q * q = q) :
    inter p q - 1 = (2 * q - 1) * (p - q) := by
  rw [two_mul]
  simp only [inter, sub_mul, add_mul, mul_sub, hq, one_mul, mul_one]; abel

lemma isUnit_inter {p q : Matrix (Fin N) (Fin N) K} (hq : q * q = q)
    (h : ‖2 * q - 1‖ * ‖p - q‖ < 1) : IsUnit (inter p q) := by
  have h1 : ‖1 - inter p q‖ < 1 := by
    rw [← norm_neg, neg_sub, inter_sub_one hq]
    exact (norm_mul_le _ _).trans_lt h
  simpa using isUnit_one_sub_of_norm_lt_one h1

/-- The vectors with `p v = v`; for a projection this is its image. -/
def fix (p : Matrix (Fin N) (Fin N) K) : Submodule K (Fin N → K) where
  carrier := {v | p *ᵥ v = v}
  add_mem' {v w} hv hw := by
    change p *ᵥ v = v at hv; change p *ᵥ w = w at hw
    change p *ᵥ (v + w) = v + w
    rw [Matrix.mulVec_add, hv, hw]
  zero_mem' := Matrix.mulVec_zero p
  smul_mem' a v hv := by
    change p *ᵥ v = v at hv; change p *ᵥ (a • v) = a • v
    rw [Matrix.mulVec_smul, hv]

lemma mem_fix {p : Matrix (Fin N) (Fin N) K} {v : Fin N → K} : v ∈ fix p ↔ p *ᵥ v = v := Iff.rfl

/-- An invertible `u` with `u p = q u` carries the image of `p` onto the image of `q`. -/
noncomputable def carry {p q r : Matrix (Fin N) (Fin N) K} (hr : IsUnit r) (h : r * p = q * r) :
    fix p ≃ₗ[K] fix q :=
  have hd := (isUnit_iff_isUnit_det r).1 hr
  { toFun := fun v => ⟨r *ᵥ v, by
      rw [mem_fix, Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec, mem_fix.1 v.2]⟩
    invFun := fun w => ⟨r⁻¹ *ᵥ w, by
      have h' : p * r⁻¹ = r⁻¹ * q := by
        calc p * r⁻¹ = r⁻¹ * (r * p) * r⁻¹ := by rw [← mul_assoc, nonsing_inv_mul _ hd, one_mul]
          _ = r⁻¹ * q := by rw [h, mul_assoc, mul_assoc, mul_nonsing_inv _ hd, mul_one]
      rw [mem_fix, Matrix.mulVec_mulVec, h', ← Matrix.mulVec_mulVec, mem_fix.1 w.2]⟩
    map_add' := fun v w => Subtype.ext (Matrix.mulVec_add r v.1 w.1)
    map_smul' := fun a v => Subtype.ext (Matrix.mulVec_smul r a v.1)
    left_inv := fun v => Subtype.ext (by
      change r⁻¹ *ᵥ (r *ᵥ v.1) = v.1
      rw [Matrix.mulVec_mulVec, nonsing_inv_mul _ hd, Matrix.one_mulVec])
    right_inv := fun v => Subtype.ext (by
      change r *ᵥ (r⁻¹ *ᵥ v.1) = v.1
      rw [Matrix.mulVec_mulVec, mul_nonsing_inv _ hd, Matrix.one_mulVec]) }

/-! ### Step 2: the bundle `E_p` -/

/-- The topology of `E_p` as a subspace of `X × K^N`. -/
@[instance_reducible] def projTop (p : X → Matrix (Fin N) (Fin N) K) :
    TopologicalSpace (Pt fun x => fix (p x)) :=
  .induced (fun e => (e.base, e.vec.1)) inferInstance

lemma projTop_continuous_iff {p : X → Matrix (Fin N) (Fin N) K} {Z : Type*} [TopologicalSpace Z]
    {f : Z → Pt fun x => fix (p x)} :
    (letI := projTop p; Continuous f) ↔
      Continuous (fun z => (f z).base) ∧ Continuous fun z => (f z).vec.1 :=
  continuous_induced_rng.trans continuous_prodMk

lemma continuous_inter {Z : Type*} [TopologicalSpace Z] {p q : Z → Matrix (Fin N) (Fin N) K}
    (hp : Continuous p) (hq : Continuous q) : Continuous fun z => inter (p z) (q z) :=
  (hq.mul hp).add ((continuous_const.sub hq).mul (continuous_const.sub hp))

/-- The frame `(x, v) ↦ (x, u(x)⁻¹ b(v))` near a point. -/
lemma exists_projFrame (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ k,
      letI := projTop p; Nonempty (Frame K (fun x => fix (p x)) U k) := by
  let q := p x₀
  let U : Set X := {x | ‖2 * q - 1‖ * ‖p x - q‖ < 1}
  have hU : IsOpen U := isOpen_lt
    (continuous_const.mul (p.continuous.sub continuous_const).norm) continuous_const
  have hu : ∀ x : U, IsUnit (inter (p x) q) := fun x => isUnit_inter (hp x₀) x.2
  have hc : Continuous fun x : U => inter (p x) q :=
    continuous_inter (p.continuous.comp continuous_subtypeVal) continuous_const
  let b : (Fin (Module.finrank K (fix q)) → K) ≃ₗ[K] fix q :=
    (Module.finBasis K (fix q)).equivFun.symm
  let _ := projTop p
  refine ⟨U, hU, by simp [U, q], _, ⟨{
    equiv := fun x => b.trans (carry (hu x) (inter_mul (hp x) (hp x₀))).symm
    cont := ?_
    cont_symm := ?_ }⟩⟩
  · refine projTop_continuous_iff.2 ⟨by fun_prop, ?_⟩
    exact ((continuous_inverse hc hu).comp continuous_fst).matrix_mulVec
      (continuous_subtypeVal.comp
        (b.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd))
  · have h := projTop_continuous_iff (p := p).1 continuous_id
    refine b.symm.toLinearMap.continuous_of_finiteDimensional.comp (Continuous.subtype_mk ?_ _)
    exact (hc.comp ((h.1.comp continuous_subtypeVal).subtype_mk
      fun e : {e : Pt (fun x => fix (p x)) // e.base ∈ U} => e.2)).matrix_mulVec
      (h.2.comp continuous_subtypeVal)

/-- The vector bundle `E_p = {(x, v) : p(x) v = v}`. -/
def proj (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) : VBundle K X where
  Fib x := fix (p x)
  top := projTop p
  cont_base := by
    let _ := projTop p
    exact (projTop_continuous_iff (p := p).1 continuous_id).1
  exists_frame := exists_projFrame p hp

lemma proj_continuous_iff {p : C(X, Matrix (Fin N) (Fin N) K)} {hp : ∀ x, p x * p x = p x}
    {Z : Type*} [TopologicalSpace Z] {f : Z → (proj p hp).Total} :
    Continuous f ↔ Continuous (fun z => (f z).base) ∧ Continuous fun z => (f z).vec.1 :=
  projTop_continuous_iff

/-- The family `1 - p`. -/
def compl (p : C(X, Matrix (Fin N) (Fin N) K)) : C(X, Matrix (Fin N) (Fin N) K) :=
  ⟨fun x => 1 - p x, continuous_const.sub p.continuous⟩

lemma compl_mul {p : C(X, Matrix (Fin N) (Fin N) K)} (hp : ∀ x, p x * p x = p x) (x : X) :
    compl p x * compl p x = compl p x := by
  change (1 - p x) * (1 - p x) = 1 - p x
  simp [sub_mul, mul_sub, hp]

/-- Adding the vectors is a bijection from the images of `p` and `1 - p` to `K^N`. -/
lemma bijective_add {p : Matrix (Fin N) (Fin N) K} (hp : p * p = p) :
    Function.Bijective ((fix p).subtype.coprod (fix (1 - p)).subtype) := by
  have hx : ∀ (v : fix p) (w : fix (1 - p)), p *ᵥ (v.1 + w.1) = v.1 := fun v w => by
    have hw : (1 - p) *ᵥ w.1 = w.1 := w.2
    have hv : p *ᵥ v.1 = v.1 := v.2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at hw
    rw [Matrix.mulVec_add, hv, hw, add_zero]
  constructor
  · rintro ⟨v, w⟩ ⟨v', w'⟩ h
    change v.1 + w.1 = v'.1 + w'.1 at h
    have h1 : v.1 = v'.1 := by rw [← hx v w, h, hx]
    rw [h1] at h
    exact Prod.ext (Subtype.ext h1) (Subtype.ext (add_left_cancel h))
  · intro v
    refine ⟨(⟨p *ᵥ v, ?_⟩, ⟨(1 - p) *ᵥ v, ?_⟩), ?_⟩
    · rw [mem_fix, Matrix.mulVec_mulVec, hp]
    · rw [mem_fix, Matrix.mulVec_mulVec]
      congr 1
      simp [sub_mul, mul_sub, hp]
    · change p *ᵥ v + (1 - p) *ᵥ v = v
      rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]

/-- `top.bundles.projections.proof`, part (a): `E_p ⊕ E_{1-p} ≅ N`. -/
theorem sum_compl (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x) :
    Isom ((proj p hp).sum (proj (compl p) (compl_mul hp))) (trivial K X N) := by
  let add : Hom ((proj p hp).sum (proj (compl p) (compl_mul hp))) (trivial K X N) :=
    { lin := fun x => (fix (p x)).subtype.coprod (fix (compl p x)).subtype
      cont := by
        have h := sum_continuous_iff (E := proj p hp) (F := proj (compl p) (compl_mul hp)).1
          continuous_id
        exact trivial_continuous_iff.2 ⟨(VBundle.cont_base _),
          (proj_continuous_iff.1 h.1).2.add (proj_continuous_iff.1 h.2).2⟩ }
  exact isom_of_bijective add fun x => bijective_add (hp x)

/-! ### Step 3: near families -/

/-- `top.bundles.projections.proof`, part (b). -/
theorem isom_of_near (p q : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x)
    (hq : ∀ x, q x * q x = q x) (h : ∀ x, ‖2 * q x - 1‖ * ‖p x - q x‖ < 1) :
    Isom (proj p hp) (proj q hq) := by
  let f : Hom (proj p hp) (proj q hq) :=
    { lin := fun x => (carry (isUnit_inter (hq x) (h x)) (inter_mul (hp x) (hq x))).toLinearMap
      cont := by
        have hi := proj_continuous_iff (p := p) (hp := hp).1 continuous_id
        have hm : Continuous fun e : (proj p hp).Total => inter (p e.base) (q e.base) *ᵥ e.vec.1 :=
          ((continuous_inter p.continuous q.continuous).comp hi.1).matrix_mulVec hi.2
        exact proj_continuous_iff.2 ⟨hi.1, hm⟩ }
  exact isom_of_bijective f fun x => LinearEquiv.bijective _

/-! ### Step 4: the image of a bundle -/

/-- The matrix of the orthogonal projection of `K^N`, with the Euclidean inner product, onto `S`. -/
noncomputable def orth (S : Submodule K (Fin N → K)) : Matrix (Fin N) (Fin N) K :=
  (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)).symm
    (S.map (WithLp.linearEquiv 2 K (Fin N → K)).symm.toLinearMap).starProjection

/-- A matrix that is equal to its square and to its adjoint and has the image `S` is the matrix of
the orthogonal projection onto `S`. -/
lemma eq_orth {S : Submodule K (Fin N → K)} {P : Matrix (Fin N) (Fin N) K} (h2 : P * P = P)
    (hs : Pᴴ = P) (h : fix P = S) : P = orth S := by
  rw [orth, StarAlgEquiv.eq_symm_apply]
  ext1 v
  refine Eq.symm <| Submodule.eq_starProjection_of_mem_orthogonal
    (K := S.map (WithLp.linearEquiv 2 K (Fin N → K)).symm.toLinearMap) ?_ ?_
  · refine ⟨P *ᵥ v.ofLp, ?_, rfl⟩
    rw [← h]
    change P *ᵥ (P *ᵥ v.ofLp) = _
    rw [Matrix.mulVec_mulVec, h2]
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, hw, rfl⟩
    rw [← h] at hw
    have hw : P *ᵥ w = w := hw
    change inner K (WithLp.toLp 2 w) (v - Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P v) = 0
    have e : WithLp.toLp 2 w = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P (WithLp.toLp 2 w) := by
      rw [toEuclideanCLM_toLp, hw]
    have hadj : star (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P) =
        Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P := by
      rw [← map_star]; exact congrArg _ hs
    have hsq : ∀ y, Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P
        (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P y) =
        Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) P y := fun y => by
      have := congrArg (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)) h2
      rw [map_mul] at this
      exact DFunLike.congr_fun this y
    rw [e]
    nth_rw 1 [← hadj]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, map_sub,
      hsq, sub_self, inner_zero_right]

/-- `A (A^* A)⁻¹ A^*` for an injective `A`: the inverse exists, and this is the orthogonal
projection onto the image of `A`. -/
lemma isUnit_gram {k : ℕ} {A : Matrix (Fin N) (Fin k) K} (hA : Function.Injective A.mulVec) :
    IsUnit (Aᴴ * A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w h
  have h0 : (Aᴴ * A) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 h
  rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
  exact hA (sub_eq_zero.1 h0)

lemma gram_eq_orth {k : ℕ} {A : Matrix (Fin N) (Fin k) K} (hA : Function.Injective A.mulVec) :
    A * (Aᴴ * A)⁻¹ * Aᴴ = orth (LinearMap.range A.mulVecLin) := by
  have hd := (isUnit_iff_isUnit_det _).1 (isUnit_gram hA)
  have hPA : A * (Aᴴ * A)⁻¹ * Aᴴ * A = A := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  refine eq_orth ?_ ?_ ?_
  · calc A * (Aᴴ * A)⁻¹ * Aᴴ * (A * (Aᴴ * A)⁻¹ * Aᴴ)
        = A * (Aᴴ * A)⁻¹ * Aᴴ * A * (Aᴴ * A)⁻¹ * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPA]
  · simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
      Matrix.mul_assoc]
  · ext v
    rw [mem_fix, LinearMap.mem_range]
    constructor
    · intro h
      exact ⟨((Aᴴ * A)⁻¹ * Aᴴ) *ᵥ v, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]; exact h⟩
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPA]

variable {E : VBundle.{u, v} K X}

/-- Over the domain of a frame the orthogonal projections are `A (A^* A)⁻¹ A^*`, where `A(x)` is the
matrix of `ι` in the frame. -/
lemma continuous_orth (f : Hom E (trivial K X N)) (h : ∀ x, Function.Injective (f.lin x)) :
    Continuous fun x => orth (LinearMap.range (f.lin x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, hx, k, ⟨φ⟩⟩ := E.exists_frame x
  let A := matrixOf f φ ((trivialFrame K X N).restrict (subset_univ U))
  have hA : ∀ (x : U) v, f.lin x (φ.equiv x v) = A x *ᵥ v :=
    matrixOf_spec f φ ((trivialFrame K X N).restrict (subset_univ U))
  have hc : Continuous A := continuous_matrixOf _ _ _
  have hinj : ∀ x, Function.Injective (A x).mulVec := fun x v w hvw => by
    refine (φ.equiv x).injective (h x ?_)
    rw [hA, hA]; exact hvw
  have hr : ∀ x : U, LinearMap.range (f.lin x) = LinearMap.range (A x).mulVecLin := fun x => by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨(φ.equiv x).symm e, by
        rw [Matrix.mulVecLin_apply, ← hA, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨φ.equiv x w, hA x w⟩
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs : Continuous fun x => (A x)ᴴ := hc.matrix_conjTranspose
  refine ((hc.matrix_mul (continuous_inverse (hs.matrix_mul hc)
    fun x => isUnit_gram (hinj x))).matrix_mul hs).congr fun x => ?_
  rw [gram_eq_orth (hinj x), ← hr x]; rfl

/-- The matrix of an orthogonal projection is equal to its square, and its image is `S`. -/
lemma orth_spec (S : Submodule K (Fin N → K)) :
    orth S * orth S = orth S ∧ (orth S)ᴴ = orth S ∧ fix (orth S) = S := by
  let T := S.map (WithLp.linearEquiv 2 K (Fin N → K)).symm.toLinearMap
  have hT : Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (orth S) = T.starProjection :=
    StarAlgEquiv.apply_symm_apply _ _
  have hp : IsStarProjection T.starProjection := isStarProjection_starProjection
  refine ⟨?_, ?_, ?_⟩
  · apply (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)).injective
    change Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (orth S * orth S) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (orth S)
    rw [map_mul, hT]; exact hp.isIdempotentElem
  · apply (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K)).injective
    change Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (star (orth S)) =
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := K) (orth S)
    rw [map_star, hT]; exact hp.isSelfAdjoint
  · ext v
    rw [mem_fix]
    have h1 : orth S *ᵥ v = v ↔ T.starProjection (WithLp.toLp 2 v) = WithLp.toLp 2 v := by
      rw [← hT, toEuclideanCLM_toLp]
      exact (WithLp.toLp_injective 2).eq_iff.symm
    rw [h1, Submodule.starProjection_eq_self_iff]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (WithLp.toLp_injective 2 he) ▸ hw
    · exact fun hv => ⟨v, hv, rfl⟩

/-- `top.bundles.projections.proof`, part (c): the orthogonal projections onto the images of the
fibres are continuous, and `ι` is an isomorphism from `E` to `E_p`. -/
theorem isom_orth (f : Hom E (trivial K X N)) (h : ∀ x, Function.Injective (f.lin x)) :
    ∃ hc : Continuous fun x => orth (LinearMap.range (f.lin x)),
      ∃ g : Iso E (proj ⟨_, hc⟩ fun x => (orth_spec (LinearMap.range (f.lin x))).1),
        ∀ x e, (g.lin x e).1 = f.lin x e := by
  have hc := continuous_orth f h
  let g : Hom E (proj ⟨_, hc⟩ fun x => (orth_spec (LinearMap.range (f.lin x))).1) :=
    { lin := fun x => (f.lin x).codRestrict (fix (orth (LinearMap.range (f.lin x)))) fun e => by
        rw [(orth_spec _).2.2]; exact LinearMap.mem_range_self _ e
      cont := proj_continuous_iff.2 ⟨E.cont_base, (trivial_continuous_iff.1 f.cont).2⟩ }
  obtain ⟨i, hi⟩ := iso_of_bijective g fun x => by
    constructor
    · exact fun e e' he => h x (congrArg Subtype.val he)
    · intro y
      have hy := y.2
      change y.1 ∈ fix (orth (LinearMap.range (f.lin x))) at hy
      rw [(orth_spec _).2.2] at hy
      obtain ⟨e, he⟩ := hy
      exact ⟨e, Subtype.ext he⟩
  exact ⟨hc, i, fun x e => congrArg Subtype.val (hi x e)⟩

/-- `top.bundles.projections.proof`: parts (a), (b) and (c). That `E_p` is a vector bundle is the
definition `proj`, with the frames of `exists_projFrame`. -/
theorem projections (K : Type t) [RCLike K] (X : Type u) [TopologicalSpace X] (N : ℕ) :
    (∀ (p : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x),
      Isom ((proj p hp).sum (proj (compl p) (compl_mul hp))) (trivial K X N)) ∧
    (∀ (p q : C(X, Matrix (Fin N) (Fin N) K)) (hp : ∀ x, p x * p x = p x)
      (hq : ∀ x, q x * q x = q x), (∀ x, ‖2 * q x - 1‖ * ‖p x - q x‖ < 1) →
        Isom (proj p hp) (proj q hq)) ∧
    ∀ (E : VBundle.{u, v} K X) (f : Hom E (trivial K X N)), (∀ x, Function.Injective (f.lin x)) →
      ∃ hc : Continuous fun x => orth (LinearMap.range (f.lin x)),
        ∃ g : Iso E (proj ⟨_, hc⟩ fun x => (orth_spec (LinearMap.range (f.lin x))).1),
          ∀ x e, (g.lin x e).1 = f.lin x e :=
  ⟨sum_compl, isom_of_near, fun _ => isom_orth⟩

end Arche.Lessons.VectorBundles.Projections
