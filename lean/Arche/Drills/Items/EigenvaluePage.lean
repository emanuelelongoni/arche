import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.EigenvaluePage

/-!
Certificates for the drills of `library/drills/lin.invariant.roots.yaml`.

Coordinates are counted from `0`, and `Matrix.mulVecLin A` is the operator that applies `A` to columns.
-/

open Module Polynomial

/-- The number `c` is an eigenvalue of `T`: `T v = c v` for some `v ≠ 0`. -/
def IsEig {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (c : K) : Prop :=
  ∃ v : V, v ≠ 0 ∧ T v = c • v

/-- `IsEig` is the notion of Mathlib. -/
theorem isEig_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (c : K) :
    IsEig T c ↔ End.HasEigenvalue T c := by
  constructor
  · rintro ⟨v, h0, h⟩
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 h, h0⟩
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, End.mem_eigenspace_iff.1 hv.1⟩

/-- The value of the characteristic polynomial at `t` is `det (t I - A)`. -/
theorem eval_charpoly {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K) (t : K) :
    A.charpoly.eval t = (t • (1 : Matrix n n K) - A).det := by
  rw [Matrix.eval_charpoly, Matrix.smul_one_eq_diagonal]
  rfl

/-- The eigenvalues of a square matrix are the numbers `t` with `det (t I - A) = 0`. -/
theorem isEig_matrix {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (A : Matrix n n K) (t : K) :
    IsEig (Matrix.mulVecLin A) t ↔ (t • (1 : Matrix n n K) - A).det = 0 := by
  rw [← eval_charpoly, isEig_iff, End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]
  rfl

/-! ### Find the numbers -/

/-- The number `c` is an eigenvalue of some linear map `T` from a real vector space to itself with
`T (T v) = T v + 6 v` for every `v`. -/
def CanOccur.{u} (c : ℝ) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℝ V) (T : V →ₗ[ℝ] V),
    (∀ v, T (T v) = T v + (6 : ℝ) • v) ∧ IsEig T c

/-- Drill `lin.invariant.roots/from-a-law`. Of the four numbers `-2` and `3` can occur, `2` and `6`
cannot. An eigenvalue `c` satisfies `(c - 3) (c + 2) = 0`, and on every real vector space the
multiplications by `3` and by `-2` satisfy the law, with these eigenvalues if the space is not `0`. -/
theorem from_a_law.{u} :
    (CanOccur.{u} (-2) ∧ ¬ CanOccur.{u} 2 ∧ ¬ CanOccur.{u} 6 ∧ CanOccur.{u} 3) ∧
    (∀ c, CanOccur.{u} c ↔ c = 3 ∨ c = -2) ∧
    (∀ c, CanOccur.{u} c → c ^ 2 - c - 6 = 0) ∧
    (∀ c : ℝ, c ^ 2 - c - 6 = (c - 3) * (c + 2)) ∧
    ∀ (V : Type u) [AddCommGroup V] [Module ℝ V] (c : ℝ), c = 3 ∨ c = -2 →
      (∀ v : V, (c • LinearMap.id : V →ₗ[ℝ] V) ((c • LinearMap.id : V →ₗ[ℝ] V) v) =
        (c • LinearMap.id : V →ₗ[ℝ] V) v + (6 : ℝ) • v) ∧
      (Nontrivial V → IsEig (c • LinearMap.id : V →ₗ[ℝ] V) c) := by
  have h1 (c : ℝ) : CanOccur.{u} c → c ^ 2 - c - 6 = 0 := by
    rintro ⟨V, _, _, T, hT, v, h0, hv⟩
    have h := hT v
    rw [hv, map_smul, hv, smul_smul, ← add_smul] at h
    have : c * c = c + 6 := smul_left_injective ℝ h0 h
    linarith
  have h2 (V : Type u) [AddCommGroup V] [Module ℝ V] (c : ℝ) (hc : c = 3 ∨ c = -2) :
      (∀ v : V, (c • LinearMap.id : V →ₗ[ℝ] V) ((c • LinearMap.id : V →ₗ[ℝ] V) v) =
        (c • LinearMap.id : V →ₗ[ℝ] V) v + (6 : ℝ) • v) ∧
      (Nontrivial V → IsEig (c • LinearMap.id : V →ₗ[ℝ] V) c) := by
    constructor
    · intro v
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← add_smul]
      congr 1
      rcases hc with rfl | rfl <;> norm_num
    · intro _
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, rfl⟩
  have h3 (c : ℝ) : CanOccur.{u} c ↔ c = 3 ∨ c = -2 := by
    constructor
    · intro h
      have : (c - 3) * (c + 2) = 0 := by linarith [h1 c h]
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · intro h
      have := h2 (ULift.{u} ℝ) c h
      exact ⟨ULift.{u} ℝ, inferInstance, inferInstance, _, this.1, this.2 inferInstance⟩
  refine ⟨?_, h3, h1, fun c => by ring, fun V _ _ c hc => h2 V c hc⟩
  simp only [h3]
  norm_num

/-- The matrix of the drill `triangular-matrix`. -/
def tri : Matrix (Fin 3) (Fin 3) ℝ := !![2, 5, 1; 0, -1, 4; 0, 0, 2]

/-- Drill `lin.invariant.roots/triangular-matrix`. The operator has `2` different eigenvalues, the
smallest is `-1`, and the space of all `v` with `T v = 2 v` has dimension `1`. The polynomial is
`(t - 2) ^ 2 (t + 1)`; `T v = 2 v` says `5 y + z = 0` and `-3 y + 4 z = 0`, and it holds exactly for the
multiples of `(1, 0, 0)`. -/
theorem triangular_matrix :
    {c | IsEig (Matrix.mulVecLin tri) c}.ncard = 2 ∧
    IsLeast {c | IsEig (Matrix.mulVecLin tri) c} (-1) ∧
    finrank ℝ (End.eigenspace (Matrix.mulVecLin tri) 2) = 1 ∧
    (∀ v, v ∈ End.eigenspace (Matrix.mulVecLin tri) 2 ↔ Matrix.mulVecLin tri v = (2 : ℝ) • v) ∧
    (∀ t : ℝ, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - tri).det = (t - 2) ^ 2 * (t + 1)) ∧
    {c | IsEig (Matrix.mulVecLin tri) c} = {2, -1} ∧
    (∀ x y z : ℝ, Matrix.mulVecLin tri ![x, y, z] = (2 : ℝ) • ![x, y, z] ↔
      5 * y + z = 0 ∧ -3 * y + 4 * z = 0) ∧
    (∀ v, Matrix.mulVecLin tri v = (2 : ℝ) • v ↔ ∃ a : ℝ, v = a • ![1, 0, 0]) := by
  have hd (t : ℝ) : (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - tri).det = (t - 2) ^ 2 * (t + 1) := by
    rw [Matrix.det_fin_three]
    simp [tri]
    ring
  have hs : {c | IsEig (Matrix.mulVecLin tri) c} = {2, -1} := by
    ext c
    simp only [Set.mem_ofPred_eq, isEig_matrix, hd, Set.mem_insert_iff, Set.mem_singleton_iff,
      mul_eq_zero, pow_eq_zero_iff (two_ne_zero), sub_eq_zero, add_eq_zero_iff_eq_neg]
  have he (x y z : ℝ) : Matrix.mulVecLin tri ![x, y, z] = (2 : ℝ) • ![x, y, z] ↔
      5 * y + z = 0 ∧ -3 * y + 4 * z = 0 := by
    rw [funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp [tri, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hv (v : Fin 3 → ℝ) : Matrix.mulVecLin tri v = (2 : ℝ) • v ↔ ∃ a : ℝ, v = a • ![1, 0, 0] := by
    have h3 : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    constructor
    · intro h
      rw [h3, he] at h
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp; linarith
      · simp; linarith
    · rintro ⟨a, rfl⟩
      have : a • ![(1 : ℝ), 0, 0] = ![a, 0, 0] := by simp
      rw [this, he]
      simp
  refine ⟨?_, ?_, ?_, fun v => End.mem_eigenspace_iff, hd, hs, he, hv⟩
  · rw [hs, Set.ncard_pair (by norm_num)]
  · rw [hs]
    refine ⟨by simp, ?_⟩
    rintro c (rfl | rfl) <;> norm_num
  · have : End.eigenspace (Matrix.mulVecLin tri) 2 = Submodule.span ℝ {![1, 0, 0]} := by
      ext v
      rw [End.mem_eigenspace_iff, hv, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
    rw [this, finrank_span_singleton]
    intro h
    simpa using congrFun h 0

/-- The map `T` sends `e₁ → e₂ → e₃ → e₁`, `e₄ → e₅ → e₄` and `e₆ → e₆`. -/
def Cycles {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis (Fin 6) K V)
    (T : V →ₗ[K] V) : Prop :=
  T (e 0) = e 1 ∧ T (e 1) = e 2 ∧ T (e 2) = e 0 ∧ T (e 3) = e 4 ∧ T (e 4) = e 3 ∧ T (e 5) = e 5

section Cycles

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {e : Basis (Fin 6) K V}
  {T : V →ₗ[K] V}

/-- The coordinates of `T v`. -/
theorem Cycles.repr (h : Cycles e T) (v : V) (i : Fin 6) :
    e.repr (T v) i = e.repr v ((![2, 0, 1, 4, 3, 5] : Fin 6 → Fin 6) i) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have : e.coord i ∘ₗ T = e.coord ((![2, 0, 1, 4, 3, 5] : Fin 6 → Fin 6) i) := by
    refine e.ext fun j => ?_
    fin_cases j <;> simp [h0, h1, h2, h3, h4, h5, Finsupp.single_apply] <;> fin_cases i <;> simp
  exact LinearMap.congr_fun this v

/-- What `T v = c v` says about the coordinates of `v`. -/
theorem Cycles.eq_iff (h : Cycles e T) (v : V) (c : K) : T v = c • v ↔
    e.repr v 2 = c * e.repr v 0 ∧ e.repr v 0 = c * e.repr v 1 ∧ e.repr v 1 = c * e.repr v 2 ∧
    e.repr v 4 = c * e.repr v 3 ∧ e.repr v 3 = c * e.repr v 4 ∧ e.repr v 5 = c * e.repr v 5 := by
  rw [e.ext_elem_iff]
  simp only [h.repr, map_smul, smul_apply, smul_eq_mul]
  simp [Fin.forall_fin_succ]

/-- The eigenvalues of `T`, over any field. -/
theorem Cycles.isEig (h : Cycles e T) (c : K) :
    IsEig T c ↔ c ^ 3 = 1 ∨ c ^ 2 = 1 ∨ c = 1 := by
  constructor
  · rintro ⟨v, h0, hv⟩
    obtain ⟨a, b, d, f, g, k⟩ := (h.eq_iff v c).1 hv
    by_contra hc
    push Not at hc
    obtain ⟨c3, c2, c1⟩ := hc
    have z0 : e.repr v 0 = 0 := by
      have : (c ^ 3 - 1) * e.repr v 0 = 0 := by linear_combination -b - c * d - c ^ 2 * a
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c3)
    have z3 : e.repr v 3 = 0 := by
      have : (c ^ 2 - 1) * e.repr v 3 = 0 := by linear_combination -g - c * f
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c2)
    have z5 : e.repr v 5 = 0 := by
      have : (c - 1) * e.repr v 5 = 0 := by linear_combination -k
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c1)
    rw [z0, mul_zero] at a
    rw [a, mul_zero] at d
    rw [z3, mul_zero] at f
    refine h0 (e.ext_elem fun i => ?_)
    fin_cases i <;> simp [z0, z3, z5, a, d, f]
  · have key (x : Fin 6 → K) (hx : x ≠ 0) (hh : x 2 = c * x 0 ∧ x 0 = c * x 1 ∧ x 1 = c * x 2 ∧
        x 4 = c * x 3 ∧ x 3 = c * x 4 ∧ x 5 = c * x 5) : IsEig T c := by
      refine ⟨e.equivFun.symm x, e.equivFun.symm.map_ne_zero_iff.2 hx, (h.eq_iff _ c).2 ?_⟩
      have (i : Fin 6) : e.repr (e.equivFun.symm x) i = x i := by
        rw [← e.equivFun_apply, LinearEquiv.apply_symm_apply]
      simpa only [this] using hh
    rintro (hc | hc | hc)
    · refine key ![1, c ^ 2, c, 0, 0, 0] (fun h => by simpa using congrFun h 0) ?_
      simp
      exact ⟨by linear_combination -hc, by ring⟩
    · refine key ![0, 0, 0, 1, c, 0] (fun h => by simpa using congrFun h 3) ?_
      simp
      linear_combination -hc
    · refine key ![0, 0, 0, 0, 0, 1] (fun h => by simpa using congrFun h 5) ?_
      simp [hc]

/-- A vector is kept exactly when its coordinates are equal along each cycle. -/
theorem Cycles.fixed_iff (h : Cycles e T) (v : V) : T v = v ↔
    e.repr v 0 = e.repr v 1 ∧ e.repr v 1 = e.repr v 2 ∧ e.repr v 3 = e.repr v 4 := by
  have := h.eq_iff v 1
  simp only [one_smul, one_mul, and_true] at this
  rw [this]
  constructor
  · rintro ⟨-, h1, h2, -, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(h1.trans h2).symm, h1, h2, h3.symm, h3⟩

/-- The kept vectors form a space of dimension `3`, over any field. -/
theorem Cycles.finrank_fixed (h : Cycles e T) : finrank K (End.eigenspace T 1) = 3 := by
  let f : End.eigenspace T 1 ≃ₗ[K] (Fin 3 → K) :=
    { toFun v := ![e.repr v.1 0, e.repr v.1 3, e.repr v.1 5]
      map_add' v w := by ext i; fin_cases i <;> simp
      map_smul' c v := by ext i; fin_cases i <;> simp
      invFun u := ⟨e.equivFun.symm ![u 0, u 0, u 0, u 1, u 1, u 2], by
        rw [End.mem_eigenspace_iff, one_smul, h.fixed_iff]
        simp only [← e.equivFun_apply, LinearEquiv.apply_symm_apply]
        simp⟩
      left_inv v := by
        have hv := End.mem_eigenspace_iff.1 v.2
        rw [one_smul, h.fixed_iff] at hv
        obtain ⟨h1, h2, h3⟩ := hv
        refine Subtype.ext (e.equivFun.injective ?_)
        rw [LinearEquiv.apply_symm_apply]
        ext i
        fin_cases i <;> simp [h1, h2, h3]
      right_inv u := by
        simp only [← e.equivFun_apply, LinearEquiv.apply_symm_apply]
        ext i; fin_cases i <;> simp }
  rw [f.finrank_eq, finrank_fin_fun]

end Cycles

/-- Drill `lin.invariant.roots/two-cycles`. On a complex space `T` has `4` different eigenvalues, on a
real space `2`, and over any field the kept vectors form a space of dimension `3`. The eigenvalues are
the numbers with `c ^ 3 = 1`, with `c ^ 2 = 1`, and `1`: over the complex numbers `1`, `-1` and two that
are not real, over the real numbers `1` and `-1`. A vector is kept exactly when its coordinates are
equal along each cycle. Such a `T` exists for every basis. -/
theorem two_cycles :
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (e : Basis (Fin 6) ℂ V) (T : V →ₗ[ℂ] V),
      Cycles e T → {c | IsEig T c}.ncard = 4 ∧
        ∃ w w' : ℂ, w.im ≠ 0 ∧ w'.im ≠ 0 ∧ {c | IsEig T c} = {1, -1, w, w'}) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 6) ℝ V) (T : V →ₗ[ℝ] V),
      Cycles e T → {c | IsEig T c}.ncard = 2 ∧ {c | IsEig T c} = {1, -1}) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis (Fin 6) K V)
      (T : V →ₗ[K] V), Cycles e T → finrank K (End.eigenspace T 1) = 3 ∧
        (∀ v, v ∈ End.eigenspace T 1 ↔ T v = v) ∧
        (∀ c, IsEig T c ↔ c ^ 3 = 1 ∨ c ^ 2 = 1 ∨ c = 1) ∧
        ∀ v, T v = v ↔ e.repr v 0 = e.repr v 1 ∧ e.repr v 1 = e.repr v 2 ∧
          e.repr v 3 = e.repr v 4) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis (Fin 6) K V),
      ∃ T : V →ₗ[K] V, Cycles e T) := by
  refine ⟨fun {V} _ _ e T h => ?_, fun {V} _ _ e T h => ?_, fun {K V} _ _ _ e T h =>
    ⟨h.finrank_fixed, fun v => ?_, h.isEig, h.fixed_iff⟩, fun {K V} _ _ _ e => ?_⟩
  · have hq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hp : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    set w : ℂ := -1 / 2 + (√3 : ℝ) / 2 * Complex.I with hw
    set w' : ℂ := -1 / 2 - (√3 : ℝ) / 2 * Complex.I with hw'
    have i1 : w.im = √3 / 2 := by simp [hw]
    have i2 : w'.im = -(√3 / 2) := by simp [hw']
    have hf (c : ℂ) : c ^ 3 - 1 = (c - 1) * ((c - w) * (c - w')) := by
      rw [hw, hw']
      linear_combination (c - 1) / 4 * Complex.I ^ 2 * hq + 3 / 4 * (c - 1) * Complex.I_sq
    have hs : {c | IsEig T c} = {1, -1, w, w'} := by
      ext c
      simp only [Set.mem_ofPred_eq, h.isEig, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← sub_eq_zero (a := c ^ 3), hf, sq_eq_one_iff]
      simp only [mul_eq_zero, sub_eq_zero]
      tauto
    refine ⟨?_, w, w', by rw [i1]; positivity, by rw [i2]; simp, hs⟩
    have n1 : (1 : ℂ) ≠ w := fun h => by
      have := congrArg Complex.im h
      rw [i1, Complex.one_im] at this
      linarith
    have n2 : (1 : ℂ) ≠ w' := fun h => by
      have := congrArg Complex.im h
      rw [i2, Complex.one_im] at this
      linarith
    have n3 : (-1 : ℂ) ≠ w := fun h => by
      have := congrArg Complex.im h
      rw [i1, Complex.neg_im, Complex.one_im] at this
      linarith
    have n4 : (-1 : ℂ) ≠ w' := fun h => by
      have := congrArg Complex.im h
      rw [i2, Complex.neg_im, Complex.one_im] at this
      linarith
    have n5 : w ≠ w' := fun h => by
      have := congrArg Complex.im h; rw [i1, i2] at this; linarith
    have n6 : (1 : ℂ) ≠ -1 := by norm_num
    rw [hs, Set.ncard_insert_of_notMem (by simp [n1, n2, n6]),
      Set.ncard_insert_of_notMem (by simp [n3, n4]), Set.ncard_pair n5]
  · have hs : {c | IsEig T c} = {1, -1} := by
      ext c
      simp only [Set.mem_ofPred_eq, h.isEig, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | h | h)
        · left
          have : (c - 1) * (c ^ 2 + c + 1) = 0 := by linear_combination h
          rcases mul_eq_zero.1 this with h | h
          · linarith
          · nlinarith [sq_nonneg (c + 1 / 2)]
        · exact sq_eq_one_iff.1 h
        · exact Or.inl h
      · rintro (rfl | rfl) <;> norm_num
    exact ⟨by rw [hs, Set.ncard_pair (by norm_num)], hs⟩
  · rw [End.mem_eigenspace_iff, one_smul]
  · refine ⟨e.constr K ![e 1, e 2, e 0, e 4, e 3, e 5], ?_⟩
    simp [Cycles]

/-! ### Follow the chain -/

/-- Drill `lin.invariant.roots/turn-the-knob`. Let the real `3` by `3` matrix `A` have exactly the
eigenvalues `1`, `2` and `5`. There are `3` numbers `c` for which `A v - c v = b` has no solution for some
`b`, namely the eigenvalues, and for `c = 4` and `b = (7, 0, 1)` there is exactly one solution. For every
`c` that is not an eigenvalue there is exactly one solution for each `b`. Such a matrix exists. -/
theorem turn_the_knob :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ c, IsEig (Matrix.mulVecLin A) c ↔ c = 1 ∨ c = 2 ∨ c = 5) →
      {c : ℝ | ∃ b, ¬ ∃ v, A.mulVec v - c • v = b}.ncard = 3 ∧
      (∃! v, A.mulVec v - (4 : ℝ) • v = ![7, 0, 1]) ∧
      (∀ b, ∃! v, A.mulVec v - (4 : ℝ) • v = b)) ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ),
      ((∃ b, ¬ ∃ v, A.mulVec v - c • v = b) ↔ IsEig (Matrix.mulVecLin A) c) ∧
      (¬ IsEig (Matrix.mulVecLin A) c → ∀ b, ∃! v, A.mulVec v - c • v = b)) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ c, IsEig (Matrix.mulVecLin A) c ↔ c = 1 ∨ c = 2 ∨ c = 5 := by
  have hi (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) : IsEig (Matrix.mulVecLin A) c ↔
      ¬ Function.Injective
        (Matrix.mulVecLin A - c • (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, IsEig]
    push Not
    exact ⟨fun ⟨v, a, b⟩ => ⟨v, b, a⟩, fun ⟨v, a, b⟩ => ⟨v, b, a⟩⟩
  have hu (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (h : ¬ IsEig (Matrix.mulVecLin A) c) (b : Fin 3 → ℝ) :
      ∃! v, A.mulVec v - c • v = b := by
    rw [hi, not_not] at h
    exact (show Function.Bijective
      (Matrix.mulVecLin A - c • (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))) from
      ⟨h, LinearMap.injective_iff_surjective.1 h⟩).existsUnique b
  have hn (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
      (∃ b, ¬ ∃ v, A.mulVec v - c • v = b) ↔ IsEig (Matrix.mulVecLin A) c := by
    rw [hi, LinearMap.injective_iff_surjective]
    simp only [Function.Surjective, not_forall]
    rfl
  refine ⟨fun A hA => ?_, fun A c => ⟨hn A c, hu A c⟩, Matrix.diagonal ![1, 2, 5], fun c => ?_⟩
  · have h4 : ¬ IsEig (Matrix.mulVecLin A) 4 := by rw [hA]; norm_num
    refine ⟨?_, hu A 4 h4 _, hu A 4 h4⟩
    have : {c : ℝ | ∃ b, ¬ ∃ v, A.mulVec v - c • v = b} = {1, 2, 5} := by
      ext c
      simp only [Set.mem_ofPred_eq, hn, hA, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [this, Set.ncard_eq_three]
    exact ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, rfl⟩
  · rw [isEig_matrix, Matrix.det_fin_three]
    simp [sub_eq_zero, or_assoc]

/-- The quarter turn of the plane, `(x, y) ↦ (-y, x)`. -/
noncomputable def turn : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin !![0, -1; 1, 0]

/-- The formula for the quarter turn. -/
theorem turn_apply (v : Fin 2 → ℝ) : turn v = ![-v 1, v 0] := by
  ext i
  fin_cases i <;> simp [turn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The real polynomial `p` is `c (t - a₁) ⋯ (t - aₘ)` with real numbers `aᵢ` and `c ≠ 0`. -/
def IsProduct (p : ℝ[X]) : Prop :=
  ∃ (c : ℝ) (s : List ℝ), c ≠ 0 ∧ p = C c * (s.map fun a => X - C a).prod

/-- Drill `lin.invariant.roots/a-real-one`. The claim is false. The first two lines hold for every
operator on a real space of finite dimension: the `n + 1` vectors are dependent, so there is `p ≠ 0` with
`p(T) v = 0`, and no such `p` is constant. The third line does not follow: for the quarter turn, where
`T (T v) = -v`, each `p ≠ 0` of degree at most `2` with `p(T) v = 0` is a multiple of `t ^ 2 + 1`, and it
is no product of real factors `t - a`. The last line follows from the third. -/
theorem a_real_one :
    (¬ ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
      (T : V →ₗ[ℝ] V), ∃ c, IsEig T c) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) (v : V),
      ¬ LinearIndependent ℝ fun i : Fin (finrank ℝ V + 1) => (T ^ (i : ℕ)) v) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (v : V) (n : ℕ), v ≠ 0 →
      (¬ LinearIndependent ℝ fun i : Fin (n + 1) => (T ^ (i : ℕ)) v) →
      (∃ p : ℝ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ aeval T p v = 0) ∧
      ∀ p : ℝ[X], p ≠ 0 → aeval T p v = 0 → 0 < p.natDegree) ∧
    (finrank ℝ (Fin 2 → ℝ) = 2 ∧ (∀ v, turn (turn v) = -v) ∧ (¬ ∃ c, IsEig turn c) ∧
      (∀ v, aeval turn (X ^ 2 + 1 : ℝ[X]) v = 0) ∧
      ∀ v ≠ 0, ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ 2 → aeval turn p v = 0 →
        (∃ c, p = C c * (X ^ 2 + 1)) ∧ ¬ IsProduct p) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V) (v : V) (c : ℝ) (s : List ℝ),
      v ≠ 0 → c ≠ 0 → aeval T (C c * (s.map fun a => X - C a).prod) v = 0 →
      ∃ a ∈ s, IsEig T a) := by
  have tt (v : Fin 2 → ℝ) : turn (turn v) = -v := by
    rw [turn_apply, turn_apply]
    ext i; fin_cases i <;> simp
  have hne : ¬ ∃ c, IsEig turn c := by
    rintro ⟨c, v, h0, hv⟩
    have h := tt v
    rw [hv, map_smul, hv, smul_smul, ← neg_one_smul ℝ v] at h
    have : c * c = -1 := smul_left_injective ℝ h0 h
    nlinarith [mul_self_nonneg c]
  refine ⟨fun h => hne (h _ turn), fun {V} _ _ _ T v h => ?_, fun {V} _ _ T v n h0 hd => ⟨?_, ?_⟩,
    ⟨finrank_fin_fun ℝ, tt, hne, fun v => ?_, fun v h0 p hp hdeg hv => ?_⟩,
    fun {V} _ _ T v c s h0 hc h => ?_⟩
  · have := h.fintype_card_le_finrank
    simp at this
  · rw [Fintype.not_linearIndependent_iff] at hd
    obtain ⟨g, hg, i, hi⟩ := hd
    refine ⟨∑ j : Fin (n + 1), monomial (j : ℕ) (g j), fun h => hi ?_, ?_, ?_⟩
    · have := congrArg (fun q : ℝ[X] => q.coeff (i : ℕ)) h
      simpa [finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using this
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_monomial_le _).trans (by omega)
    · simpa [map_sum, aeval_monomial, LinearMap.sum_apply] using hg
  · intro p hp h
    by_contra hz
    have hz' : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hz'] at h hp
    simp only [aeval_C, Module.algebraMap_end_apply, smul_eq_zero, h0, or_false] at h
    exact hp (by rw [h, C_0])
  · simp [pow_two, tt]
  · have e2 := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.1 hdeg)
    set a := p.coeff 2
    set b := p.coeff 1
    set d := p.coeff 0
    have hv' : a • turn (turn v) + b • turn v + d • v = 0 := by
      rw [e2] at hv
      simpa [pow_two] using hv
    rw [tt, turn_apply] at hv'
    have q0 : a * -v 0 + b * -v 1 + d * v 0 = 0 := congrFun hv' 0
    have q1 : a * -v 1 + b * v 0 + d * v 1 = 0 := congrFun hv' 1
    have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      have z0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have z1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact h0 (by ext i; fin_cases i <;> simp [z0, z1])
    have hb : b = 0 := by
      have : b * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * q1 - v 1 * q0
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
    have hd : d = a := by
      have : (d - a) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * q0 + v 1 * q1
      linarith [(mul_eq_zero.1 this).resolve_right hpos.ne']
    have hpa : p = C a * (X ^ 2 + 1) := by
      rw [e2, hb, hd, C_0]; ring
    have ha : a ≠ 0 := fun h => hp (by rw [hpa, h, C_0, zero_mul])
    refine ⟨⟨a, hpa⟩, ?_⟩
    rintro ⟨c, s, hc, hs⟩
    have hr (x : ℝ) : p.eval x ≠ 0 := by
      rw [hpa]
      simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
      exact mul_ne_zero ha (by positivity)
    cases s with
    | nil =>
      have h1 := congrArg (eval 0) hs
      have h2 := congrArg (eval 1) hs
      rw [hpa] at h1 h2
      simp at h1 h2
      apply ha
      linarith
    | cons x s => exact hr x (by rw [hs]; simp)
  · by_contra hcon
    push Not at hcon
    have key : ∀ s : List ℝ, (∀ a ∈ s, ¬ IsEig T a) →
        aeval T (s.map fun a => X - C a).prod v ≠ 0 := by
      intro s
      induction s with
      | nil => intro _; simpa using h0
      | cons a s ih =>
        intro hs hz
        have h1 := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
        refine hs a List.mem_cons_self ⟨_, h1, ?_⟩
        rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp] at hz
        simpa [sub_eq_zero] using hz
    rw [map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply, smul_eq_zero] at h
    exact key s hcon (h.resolve_left hc)

/-- The matrix that arises from `A` when `c` times row `j` is added to row `i`. -/
def addRow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (c : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := A.updateRow i (A i + c • A j)

/-- Drill `lin.invariant.roots/row-operation`. The eigenvalues need not stay the same, although the
determinant always does. The matrix with the rows `(0, 1)` and `(1, 0)` has the eigenvalues `1` and `-1`.
Adding its second row to the first gives the rows `(1, 1)` and `(1, 0)`, with the polynomial
`t ^ 2 - t - 1`, and neither `1` nor `-1` is an eigenvalue. -/
theorem row_operation :
    (¬ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (c : ℝ), i ≠ j →
      ∀ t, IsEig (Matrix.mulVecLin (addRow A i j c)) t ↔ IsEig (Matrix.mulVecLin A) t) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) (c : ℝ), i ≠ j →
      (addRow A i j c).det = A.det) ∧
    (∀ t, IsEig (Matrix.mulVecLin !![0, 1; 1, 0]) t ↔ t = (1 : ℝ) ∨ t = -1) ∧
    addRow !![0, 1; 1, 0] 0 1 1 = !![1, 1; 1, 0] ∧
    (∀ t : ℝ, (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 1; 1, 0]).det = t ^ 2 - t - 1) ∧
    ¬ IsEig (Matrix.mulVecLin !![1, 1; 1, 0]) (1 : ℝ) ∧
    ¬ IsEig (Matrix.mulVecLin !![1, 1; 1, 0]) (-1 : ℝ) := by
  have h1 (t : ℝ) : IsEig (Matrix.mulVecLin !![0, 1; 1, 0]) t ↔ t = (1 : ℝ) ∨ t = -1 := by
    rw [isEig_matrix, Matrix.det_fin_two]
    simp [sub_eq_zero, mul_self_eq_one_iff]
  have h2 : addRow !![0, 1; 1, 0] 0 1 1 = !![1, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [addRow, Matrix.updateRow_apply]
  have h3 (t : ℝ) : (t • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1, 1; 1, 0]).det = t ^ 2 - t - 1 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  have h4 : ¬ IsEig (Matrix.mulVecLin !![1, 1; 1, 0]) (1 : ℝ) := by
    rw [isEig_matrix, h3]; norm_num
  refine ⟨fun h => h4 ?_, fun n A i j c hij => ?_, h1, h2, h3, h4, ?_⟩
  · have := (h 2 !![0, 1; 1, 0] 0 1 1 (by decide) 1).2 ((h1 1).2 (Or.inl rfl))
    rwa [h2] at this
  · exact Matrix.det_updateRow_add_smul_self A hij c
  · rw [isEig_matrix, h3]; norm_num

/-! ### What the polynomial knows -/

/-- There is a basis of eigenvectors of `A`. -/
def HasEigenbasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ b : Basis (Fin n) ℝ (Fin n → ℝ), ∀ i, ∃ c : ℝ, A.mulVec (b i) = c • b i

/-- Drill `lin.invariant.roots/what-it-knows`. Two real square matrices with the same polynomial
`det (t I - A)` have the same size, the same determinant and the same trace, and both or none can be
inverted. The polynomial has the degree `n`, its value at `0` is `det (-A) = (-1) ^ n det A`, and for
`n ≥ 1` the coefficient below the highest is `-1` times the trace. The identity and the matrix with the
rows `(1, 1)` and `(0, 1)` have the same polynomial, and only the first has a basis of eigenvectors. -/
theorem what_it_knows :
    (∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ),
      A.charpoly = B.charpoly →
        n = m ∧ A.det = B.det ∧ A.trace = B.trace ∧ (IsUnit A ↔ IsUnit B)) ∧
    (¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.charpoly = B.charpoly →
      (HasEigenbasis A ↔ HasEigenbasis B)) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ t, A.charpoly.eval t = (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det) ∧
      A.charpoly.natDegree = n ∧ A.charpoly.eval 0 = (-A).det ∧ (-A).det = (-1) ^ n * A.det ∧
      (1 ≤ n → A.charpoly.coeff (n - 1) = -A.trace)) ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly ∧
    HasEigenbasis (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ HasEigenbasis (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdeg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : (-A).det = (-1) ^ n * A.det := by
    rw [Matrix.det_neg, Fintype.card_fin]
  have h0 (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : A.charpoly.eval 0 = (-A).det := by
    rw [eval_charpoly, zero_smul, zero_sub]
  have hc : (1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly := by
    rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, C_add, C_1]
  have hy : HasEigenbasis (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨Pi.basisFun ℝ (Fin 2), fun i => ⟨1, by rw [Matrix.one_mulVec, one_smul]⟩⟩
  have hno : ¬ HasEigenbasis (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rintro ⟨b, hb⟩
    have h1 (i : Fin 2) : b i 1 = 0 := by
      obtain ⟨c, hc⟩ := hb i
      have e0 : b i 0 + b i 1 = c * b i 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
      have e1 : b i 1 = c * b i 1 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -left_eq_mul₀] using congrFun hc 1
      by_contra h
      have h1 : c = 1 := mul_right_cancel₀ h (by rw [← e1, one_mul])
      rw [h1] at e0
      exact h (by linarith)
    have : (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) = 0 := b.ext fun i => by simp [h1]
    simpa using LinearMap.congr_fun this ![0, 1]
  refine ⟨fun n m A B h => ?_, fun h => hno ((h 2 _ _ hc).1 hy),
    fun n A => ⟨eval_charpoly A, hdeg n A, h0 n A, hneg n A, fun hn => ?_⟩, hc, hy, hno⟩
  · have hnm : n = m := by rw [← hdeg n A, h, hdeg]
    subst hnm
    have hd : A.det = B.det := by
      have := h0 n A
      rw [h, h0, hneg, hneg] at this
      exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num)) this).symm
    refine ⟨rfl, hd, ?_, ?_⟩
    · rw [Matrix.trace_eq_neg_charpoly_nextCoeff, h, ← Matrix.trace_eq_neg_charpoly_nextCoeff]
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hd]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, neg_neg]

/-- Drill `lin.invariant.roots/three-values`. For every real `3` by `3` matrix `A` with
`det (t I - A) = (t - 1) (t - 2) (t + 2)`: the determinant is `-4`, `det (A - 3 I) = -10`, and `A ^ 2` has
`2` different eigenvalues, `1` and `4`. The eigenvalues of `A` are `1`, `2`, `-2`, and there is a basis of
eigenvectors, which `A` multiplies by `1, 2, -2`, `A - 3 I` by `-2, -1, -5` and `A ^ 2` by `1, 4, 4`. Such
a matrix exists. -/
theorem three_values :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ t : ℝ, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = (t - 1) * (t - 2) * (t + 2)) →
      A.det = -4 ∧ (A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -10 ∧
      {c | IsEig (Matrix.mulVecLin (A ^ 2)) c}.ncard = 2 ∧
      {c | IsEig (Matrix.mulVecLin (A ^ 2)) c} = {1, 4} ∧
      {c | IsEig (Matrix.mulVecLin A) c} = {1, 2, -2} ∧
      ∃ b : Basis (Fin 3) ℝ (Fin 3 → ℝ), ∀ i,
        A.mulVec (b i) = (![1, 2, -2] : Fin 3 → ℝ) i • b i ∧
        (A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec (b i) =
          (![-2, -1, -5] : Fin 3 → ℝ) i • b i ∧
        (A ^ 2).mulVec (b i) = (![1, 4, 4] : Fin 3 → ℝ) i • b i) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      ∀ t : ℝ, (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A).det = (t - 1) * (t - 2) * (t + 2) := by
  refine ⟨fun A hA => ?_, Matrix.diagonal ![1, 2, -2], fun t => ?_⟩
  swap
  · rw [Matrix.det_fin_three]
    simp
  have hdet : A.det = -4 := by
    have := hA 0
    rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin] at this
    linarith
  have hdet3 : (A - (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = -10 := by
    have := hA 3
    rw [← neg_sub, Matrix.det_neg, Fintype.card_fin] at this
    linarith
  have he (c : ℝ) : IsEig (Matrix.mulVecLin A) c ↔ c = 1 ∨ c = 2 ∨ c = -2 := by
    rw [isEig_matrix, hA]
    simp [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]
  have hd (i : Fin 3) : IsEig (Matrix.mulVecLin A) ((![1, 2, -2] : Fin 3 → ℝ) i) := by
    rw [he]; fin_cases i <;> simp
  choose v hv0 hv using hd
  have hinj : Function.Injective (![1, 2, -2] : Fin 3 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h)
  have hli : LinearIndependent ℝ v :=
    End.eigenvectors_linearIndependent' (Matrix.mulVecLin A) _ hinj v
      fun i => ⟨End.mem_eigenspace_iff.2 (hv i), hv0 i⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb (i : Fin 3) : b i = v i := by simp [b]
  have hb1 (i : Fin 3) : A.mulVec (b i) = (![1, 2, -2] : Fin 3 → ℝ) i • b i := by
    rw [hb]; exact hv i
  have hb2 (i : Fin 3) : (A ^ 2).mulVec (b i) = (![1, 4, 4] : Fin 3 → ℝ) i • b i := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hb1, Matrix.mulVec_smul, hb1, smul_smul]
    congr 1
    fin_cases i <;> norm_num
  have hs : {c | IsEig (Matrix.mulVecLin (A ^ 2)) c} = {1, 4} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, h0, hw⟩
      by_contra hc
      push Not at hc
      refine h0 (b.ext_elem fun i => ?_)
      have hl : b.coord i ∘ₗ Matrix.mulVecLin (A ^ 2) =
          (![1, 4, 4] : Fin 3 → ℝ) i • b.coord i := by
        refine b.ext fun j => ?_
        have hj : (A ^ 2).mulVecLin (b j) = (![1, 4, 4] : Fin 3 → ℝ) j • b j := hb2 j
        rw [LinearMap.comp_apply, hj]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
      have := LinearMap.congr_fun hl w
      simp only [LinearMap.comp_apply, hw] at this
      simp at this
      rcases this with h | h
      · exfalso
        fin_cases i
        · exact hc.1 h
        · exact hc.2 h
        · exact hc.2 h
      · simpa using h
    · rintro (rfl | rfl)
      · exact ⟨b 0, b.ne_zero 0, hb2 0⟩
      · exact ⟨b 1, b.ne_zero 1, hb2 1⟩
  refine ⟨hdet, hdet3, by rw [hs, Set.ncard_pair (by norm_num)], hs, ?_,
    b, fun i => ⟨hb1 i, ?_, hb2 i⟩⟩
  · ext c; simp [he]
  · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hb1, ← sub_smul]
    congr 1
    fin_cases i <;> norm_num

/-- Drill `lin.invariant.roots/zero-diagonal`. A real matrix with only `0` on the diagonal can have the
eigenvalue `5`: the one with the rows `(0, 5)` and `(5, 0)` sends `(1, 1)` to `(5, 5)`. The eigenvalues of
a triangular matrix are the entries on its diagonal. For every real square matrix the sum of the diagonal
is the sum of the complex roots of its polynomial, each taken as often as it is a root. -/
theorem zero_diagonal :
    (∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i, A i i = 0) ∧ IsEig (Matrix.mulVecLin A) 5) ∧
    (∀ i, (!![0, 5; 5, 0] : Matrix (Fin 2) (Fin 2) ℝ) i i = 0) ∧
    (!![0, 5; 5, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = ![5, 5] ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, j < i → A i j = 0) ∨ (∀ i j, i < j → A i j = 0) →
      ∀ c, IsEig (Matrix.mulVecLin A) c ↔ ∃ i, A i i = c) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      ((∑ i, A i i : ℝ) : ℂ) = (A.charpoly.map (algebraMap ℝ ℂ)).roots.sum) := by
  have h1 : ∀ i, (!![0, 5; 5, 0] : Matrix (Fin 2) (Fin 2) ℝ) i i = 0 := by
    intro i; fin_cases i <;> rfl
  have h2 : (!![0, 5; 5, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![1, 1] = ![5, 5] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨2, _, h1, ![1, 1], fun h => by simpa using congrFun h 0, ?_⟩, h1, h2,
    fun n A h c => ?_, fun n A => ?_⟩
  · rw [Matrix.mulVecLin_apply, h2]
    simp
  · have hd : (c • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det = ∏ i, (c - A i i) := by
      rcases h with h | h
      · rw [Matrix.det_of_isUpperTriangular]
        · simp
        · intro i j hij
          have hij' : j < i := hij
          simp [h i j hij', Matrix.one_apply_ne hij'.ne']
      · rw [Matrix.det_of_isLowerTriangular]
        · simp
        · intro i j hij
          have hij' : i < j := hij
          simp [h i j hij', Matrix.one_apply_ne hij'.ne]
    rw [isEig_matrix, hd, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  · have := Matrix.trace_eq_sum_roots_charpoly (A.map (algebraMap ℝ ℂ))
    rw [Matrix.charpoly_map] at this
    rw [← this]
    simp [Matrix.trace]

end Arche.Drills.Items.EigenvaluePage
