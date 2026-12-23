import Arche.Lessons.BanachAlgebras.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
From a state to a Hilbert space with a cyclic vector, and uniqueness up to a unique unitary map.
Mathlib's GNS construction is not used.
-/

open Complex UniformSpace
open scoped ComplexConjugate InnerProductSpace

namespace Arche.Lessons.BanachAlgebras.States

universe u w

/-- A state: a linear function with real nonnegative values at `a* a` and the value 1 at 1. -/
structure IsState {A : Type u} [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ) : Prop where
  real : ∀ a, (ω (star a * a)).im = 0
  nonneg : ∀ a, 0 ≤ (ω (star a * a)).re
  one : ω 1 = 1

/-- A representation `π` with a unit vector `v` whose orbit is dense, giving back `ω`. In Mathlib
the inner product is linear in the second place, so `⟪v, π a v⟫` is the `⟨π(a)v, v⟩` of the text. -/
structure IsCyclicFor {A : Type u} [CStarAlgebra A] (ω : A →ₗ[ℂ] ℂ) {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : Prop where
  unit : ‖v‖ = 1
  value : ∀ a, ω a = ⟪v, π a v⟫_ℂ
  dense : DenseRange fun a => π a v

variable {A : Type u} [CStarAlgebra A] {ω : A →ₗ[ℂ] ℂ}

/-- Step 1. Polarise with `λ = 1` and `λ = i`. -/
lemma symm (h : IsState ω) (a b : A) : conj (ω (star b * a)) = ω (star a * b) := by
  have e1 := h.real (a + b)
  have e2 := h.real (a + I • b)
  have ha := h.real a
  have hb := h.real b
  have c : star I = -I := conj_I
  simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
    map_smul, smul_eq_mul, c, add_im, mul_im, neg_re, neg_im, I_re, I_im, mul_re] at e1 e2
  apply Complex.ext <;> simp only [conj_re, conj_im] <;> linarith

/-- The space of the algebra with the inner product of `ω`; as a vector space it is `A`. -/
@[nolint unusedArguments]
def Pre (_ : IsState ω) : Type u := A

instance (h : IsState ω) : AddCommGroup (Pre h) := inferInstanceAs (AddCommGroup A)
instance (h : IsState ω) : Module ℂ (Pre h) := inferInstanceAs (Module ℂ A)

/-- The identity from `A` to the space. -/
noncomputable def cls (h : IsState ω) : A ≃ₗ[ℂ] Pre h := LinearEquiv.refl ℂ A

/-- Step 1. The inner product `⟨a, b⟩ = ω(b* a)`; it need not be definite. -/
noncomputable abbrev core (h : IsState ω) : PreInnerProductSpace.Core ℂ (Pre h) where
  inner x y := ω (star ((cls h).symm x) * (cls h).symm y)
  conj_inner_symm x y := symm h _ _
  re_inner_nonneg x := h.nonneg _
  add_left x y z := by simp only [map_add, star_add, add_mul]
  smul_left x y r := by
    simp only [map_smul, star_smul, smul_mul_assoc, smul_eq_mul]; rfl

noncomputable instance (h : IsState ω) : SeminormedAddCommGroup (Pre h) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := core h)
noncomputable instance (h : IsState ω) : InnerProductSpace ℂ (Pre h) :=
  InnerProductSpace.ofCore (core h)

lemma innerCls (h : IsState ω) (a b : A) : ⟪cls h a, cls h b⟫_ℂ = ω (star a * b) := rfl

lemma normCls (h : IsState ω) (a : A) : ‖cls h a‖ ^ 2 = (ω (star a * a)).re := by
  rw [← innerCls h, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl

/-- Step 1. The null space, described twice by the inequality of Cauchy and Schwarz. -/
lemma nullSpace (h : IsState ω) (a : A) :
    ω (star a * a) = 0 ↔ ∀ b, ω (star b * a) = 0 := by
  refine ⟨fun h0 b => ?_, fun k => k a⟩
  have n : ‖cls h a‖ = 0 := by
    have := normCls h a
    rw [h0] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have cs := norm_inner_le_norm (𝕜 := ℂ) (cls h b) (cls h a)
  rw [n, mul_zero, innerCls] at cs
  exact norm_le_zero_iff.1 cs

section Bounded
variable [Nontrivial A]

/-- Step 2. `‖a‖² - a* a` is the square of a self-adjoint element, by the calculus. -/
lemma root (a : A) : ∃ k : A, star k = k ∧ k * k = algebraMap ℂ A (‖a‖ ^ 2 : ℝ) - star a * a := by
  set c : A := star a * a with hc
  have sc : star c = c := by simp [hc]
  obtain ⟨Θ, ⟨-, id⟩, -, -⟩ := Calculus.calculus c (by rw [sc])
  let g : C(spectrum ℂ c, ℂ) := ⟨fun z => (√(‖a‖ ^ 2 - (z : ℂ).re) : ℝ), by fun_prop⟩
  have sg : star g = g := ContinuousMap.ext fun z => conj_ofReal _
  have gg : g * g = algebraMap ℂ _ ((‖a‖ ^ 2 : ℝ) : ℂ) - Calculus.ident c := by
    ext z
    have im : (z : ℂ).im = 0 := CStar.realSpectrum sc z.2
    have le : (z : ℂ).re ≤ ‖a‖ ^ 2 := calc
      (z : ℂ).re ≤ ‖(z : ℂ)‖ := re_le_norm _
      _ ≤ ‖c‖ := spectrum.norm_le_norm_of_mem z.2
      _ = ‖a‖ ^ 2 := by rw [hc, CStarRing.norm_star_mul_self, sq]
    change ((√(‖a‖ ^ 2 - (z : ℂ).re) : ℝ) : ℂ) * ((√(‖a‖ ^ 2 - (z : ℂ).re) : ℝ) : ℂ)
      = ((‖a‖ ^ 2 : ℝ) : ℂ) - (z : ℂ)
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith), ofReal_sub]
    congr 1
    exact Complex.ext (by simp) (by simp [im])
  refine ⟨Θ g, by rw [← map_star, sg], ?_⟩
  rw [← map_mul, gg, map_sub, id, AlgHomClass.commutes]

/-- Step 2. `ω(b* a* a b) ≤ ‖a‖² ω(b* b)`. -/
lemma bound (h : IsState ω) (a b : A) :
    (ω (star (a * b) * (a * b))).re ≤ ‖a‖ ^ 2 * (ω (star b * b)).re := by
  obtain ⟨k, sk, kk⟩ := root a
  have e : star (k * b) * (k * b)
      = ((‖a‖ ^ 2 : ℝ) : ℂ) • (star b * b) - star (a * b) * (a * b) := by
    calc star (k * b) * (k * b) = star b * (k * k) * b := by
          rw [star_mul, sk]; simp only [mul_assoc]
      _ = _ := by
          rw [kk, mul_sub, sub_mul, star_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
            mul_one, smul_mul_assoc]
          simp only [mul_assoc]
  have p := h.nonneg (k * b)
  rw [e, map_sub, map_smul, smul_eq_mul, sub_re, re_ofReal_mul] at p
  linarith

/-- Step 3. Left multiplication by `a`, bounded by `‖a‖`. In particular it preserves the null
space. -/
noncomputable def left (h : IsState ω) (a : A) : Pre h →L[ℂ] Pre h :=
  LinearMap.mkContinuous
    ((cls h).toLinearMap ∘ₗ LinearMap.mulLeft ℂ a ∘ₗ (cls h).symm.toLinearMap) ‖a‖ fun x => by
      obtain ⟨b, rfl⟩ := (cls h).surjective x
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, normCls]
      exact (normCls h (a * b)).trans_le (bound h a b)

lemma leftCls (h : IsState ω) (a b : A) : left h a (cls h b) = cls h (a * b) := rfl

/-- Step 3. The Hilbert space: the completion, which also divides out the null space. -/
abbrev Hil (h : IsState ω) : Type u := Completion (Pre h)

/-- The class of `b` in the Hilbert space. -/
noncomputable def vec (h : IsState ω) (b : A) : Hil h := ((cls h b : Pre h) : Hil h)

omit [Nontrivial A] in
lemma vecDense (h : IsState ω) : DenseRange (vec h) := by
  have d : DenseRange (fun x : Pre h => (x : Hil h)) := Completion.denseRange_coe
  exact d

omit [Nontrivial A] in
lemma vecInner (h : IsState ω) (a b : A) : ⟪vec h a, vec h b⟫_ℂ = ω (star a * b) :=
  Completion.inner_coe _ _

/-- Step 3. The operator `π(a)` on the completion. -/
noncomputable def op (h : IsState ω) (a : A) : Hil h →L[ℂ] Hil h := (left h a).completion

lemma opVec (h : IsState ω) (a b : A) : op h a (vec h b) = vec h (a * b) :=
  ContinuousLinearMap.completion_apply_coe _ _

omit [Nontrivial A] in
lemma opExt (h : IsState ω) {S T : Hil h →L[ℂ] Hil h} (e : ∀ b, S (vec h b) = T (vec h b)) :
    S = T :=
  ContinuousLinearMap.ext fun x =>
    congrFun ((vecDense h).equalizer S.continuous T.continuous (funext e)) x

omit [Nontrivial A] in
lemma vecAdd (h : IsState ω) (a b : A) : vec h (a + b) = vec h a + vec h b :=
  Completion.coe_add _ _

omit [Nontrivial A] in
lemma vecSmul (h : IsState ω) (r : ℂ) (b : A) : vec h (r • b) = r • vec h b :=
  (Completion.toComplₗᵢ (𝕜 := ℂ) (E := Pre h)).map_smul r (cls h b)

/-- Step 3. The representation. The adjoint is computed on the dense set of classes. -/
noncomputable def rep (h : IsState ω) : A →⋆ₐ[ℂ] (Hil h →L[ℂ] Hil h) where
  toFun := op h
  map_one' := opExt h fun b => by rw [opVec, one_mul]; rfl
  map_mul' a a' := opExt h fun b => by
    change _ = op h a (op h a' (vec h b))
    rw [opVec, opVec, opVec, mul_assoc]
  map_zero' := opExt h fun b => by
    rw [opVec, zero_mul]; exact Completion.coe_zero
  map_add' a a' := opExt h fun b => by
    change _ = op h a (vec h b) + op h a' (vec h b)
    rw [opVec, opVec, opVec, add_mul, vecAdd]
  commutes' r := opExt h fun b => by
    rw [opVec, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, vecSmul]; rfl
  map_star' a := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
    refine (vecDense h).induction_on₂ (p := fun x y =>
      ⟪op h (star a) x, y⟫_ℂ = ⟪x, op h a y⟫_ℂ) ?_ (fun b c => ?_) x y
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · rw [opVec, opVec, vecInner, vecInner, star_mul, star_star, mul_assoc]

/-- Step 3. The class of 1 is the cyclic vector. -/
theorem repCyclic (h : IsState ω) : IsCyclicFor ω (rep h) (vec h 1) where
  unit := by
    have : ‖vec h 1‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), vecInner, star_one, one_mul, h.one]; simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  value a := by
    change _ = ⟪vec h 1, op h a (vec h 1)⟫_ℂ
    rw [opVec, vecInner, star_one, one_mul, mul_one]
  dense := by
    have : (fun a => rep h a (vec h 1)) = vec h := funext fun a => by
      change op h a (vec h 1) = _
      rw [opVec, mul_one]
    rw [this]; exact vecDense h

end Bounded

section Unique
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {v : H} {π' : A →⋆ₐ[ℂ] (H' →L[ℂ] H')} {v' : H'}

/-- The linear map `a ↦ π(a) v`. -/
def orbit (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H) : A →ₗ[ℂ] H where
  toFun a := π a v
  map_add' a b := by rw [map_add]; rfl
  map_smul' r a := by rw [map_smul]; rfl

/-- Step 4. `‖π(a)v‖² = ω(a* a)`. -/
lemma orbitNorm (c : IsCyclicFor ω π v) (a : A) : ‖orbit π v a‖ ^ 2 = (ω (star a * a)).re := by
  have split : (star (π a) * π a) v = star (π a) (π a v) := rfl
  rw [c.value, map_mul, map_star, split, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

/-- Step 4. The map `π(a)v ↦ π'(a)v'` preserves lengths and extends to the closure. -/
theorem uniqueUnitary (c : IsCyclicFor ω π v) (c' : IsCyclicFor ω π' v') :
    ∃! U : H ≃ₗᵢ[ℂ] H', U v = v' ∧ ∀ a x, U (π a x) = π' a (U x) := by
  have len : ∀ a, ‖orbit π' v' (LinearEquiv.refl ℂ A a)‖ = ‖orbit π v a‖ := fun a =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((orbitNorm c' a).trans (orbitNorm c a).symm)
  let U : H ≃ₗᵢ[ℂ] H' := (LinearEquiv.refl ℂ A).extendOfIsometry (orbit π v) (orbit π' v')
    c.dense c'.dense len
  have hU : ∀ a, U (π a v) = π' a v' := fun a =>
    LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ A) (orbit π v) (orbit π' v')
      c.dense c'.dense len a
  refine ⟨U, ⟨by simpa using hU 1, fun a x => ?_⟩, fun V ⟨h1, h2⟩ => ?_⟩
  · refine congrFun (c.dense.equalizer (U.continuous.comp (π a).continuous)
      ((π' a).continuous.comp U.continuous) (funext fun b => ?_)) x
    change U (π a (π b v)) = π' a (U (π b v))
    have m : π a (π b v) = π (a * b) v := by rw [map_mul]; rfl
    rw [m, hU, hU, map_mul]; rfl
  · refine LinearIsometryEquiv.ext fun x => congrFun (c.dense.equalizer V.continuous U.continuous
      (funext fun b => ?_)) x
    change V (π b v) = U (π b v)
    rw [h2, h1, hU]

end Unique

/-- ana.banach-algebras.states.proof. Every state comes from a cyclic representation, and any
other one with the same properties is unitarily equivalent to it by exactly one unitary map. -/
theorem states [Nontrivial A] (h : IsState ω) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : H), IsCyclicFor ω π v ∧
      ∀ (H' : Type w) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
        (_ : CompleteSpace H') (π' : A →⋆ₐ[ℂ] (H' →L[ℂ] H')) (v' : H'), IsCyclicFor ω π' v' →
        ∃! U : H ≃ₗᵢ[ℂ] H', U v = v' ∧ ∀ a x, U (π a x) = π' a (U x) :=
  ⟨Hil h, inferInstance, inferInstance, inferInstance, rep h, vec h 1, repCyclic h,
    fun _ _ _ _ _ _ c' => uniqueUnitary (repCyclic h) c'⟩

end Arche.Lessons.BanachAlgebras.States
