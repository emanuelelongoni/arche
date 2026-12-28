import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! Certificates for claims on the page of `lin.invariant.roots`. -/

set_option autoImplicit false

namespace Arche.Drills.Claims.EigenvaluePageA

open Polynomial Filter Topology

/-- The number `r` is an eigenvalue of `T`: some vector other than `0` is sent to `r` times itself. -/
def IsEig {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (r : K) : Prop :=
  ∃ v : V, v ≠ 0 ∧ T v = r • v

/-! ### The knob -/

/-- The matrix with the rows `(1, 2)` and `(2, 1)`. -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

/-- The equation `Av - rv = b`, written as two equations. -/
theorem knob_iff (r x y b₁ b₂ : ℝ) :
    A.mulVec ![x, y] - r • ![x, y] = ![b₁, b₂] ↔
      (1 - r) * x + 2 * y = b₁ ∧ 2 * x + (1 - r) * y = b₂ := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- `lin.invariant.roots#knob`: the equation `Av - rv = b` for `r` other than `-1` and `3`, its
solution for `b = (1, 0)`, how this solution grows near `3`, and what happens at `3`. -/
theorem knob :
    (∀ r : ℝ, r ≠ -1 → r ≠ 3 →
      (∀ b : Fin 2 → ℝ, ∃! v : Fin 2 → ℝ, A.mulVec v - r • v = b) ∧
      ∀ v : Fin 2 → ℝ, A.mulVec v - r • v = ![1, 0] ↔
        v = ![(1 - r) / ((1 - r) ^ 2 - 4), -2 / ((1 - r) ^ 2 - 4)]) ∧
    (![(1 - 0) / ((1 - 0) ^ 2 - 4), -2 / ((1 - 0) ^ 2 - 4)] : Fin 2 → ℝ) = ![-1 / 3, 2 / 3] ∧
    Tendsto (fun r : ℝ => |(1 - r) / ((1 - r) ^ 2 - 4)|) (𝓝[≠] 3) atTop ∧
    (∀ b₁ b₂ : ℝ, b₁ + b₂ ≠ 0 →
      ¬ ∃ v : Fin 2 → ℝ, A.mulVec v - (3 : ℝ) • v = ![b₁, b₂]) ∧
    (¬ ∃ v : Fin 2 → ℝ, A.mulVec v - (3 : ℝ) • v = ![1, 0]) ∧
    (∀ b₁ b₂ : ℝ, b₁ + b₂ = 0 →
      {v : Fin 2 → ℝ | A.mulVec v - (3 : ℝ) • v = ![b₁, b₂]}.Infinite) ∧
    {v : Fin 2 → ℝ | A.mulVec v - (3 : ℝ) • v = ![1, -1]}.Infinite ∧
    A.mulVec ![1, 1] = (3 : ℝ) • ![1, 1] := by
  have eta : ∀ v : Fin 2 → ℝ, v = ![v 0, v 1] := fun v => by ext i; fin_cases i <;> rfl
  have sol : ∀ r : ℝ, r ≠ -1 → r ≠ 3 → ∀ (b₁ b₂ : ℝ) (v : Fin 2 → ℝ),
      A.mulVec v - r • v = ![b₁, b₂] ↔
        v = ![((1 - r) * b₁ - 2 * b₂) / ((1 - r) ^ 2 - 4),
          ((1 - r) * b₂ - 2 * b₁) / ((1 - r) ^ 2 - 4)] := by
    intro r h₁ h₃ b₁ b₂ v
    have hd : (1 - r) ^ 2 - 4 ≠ 0 := by
      rw [show (1 - r) ^ 2 - 4 = (r + 1) * (r - 3) by ring]
      exact mul_ne_zero (fun h => h₁ (by linarith)) (sub_ne_zero.2 h₃)
    constructor
    · intro h
      rw [eta v, knob_iff] at h
      obtain ⟨h, k⟩ := h
      rw [eta v]
      congr 1
      · rw [eq_div_iff hd]
        linear_combination (1 - r) * h - 2 * k
      · congr 1
        rw [eq_div_iff hd]
        linear_combination (1 - r) * k - 2 * h
    · rintro rfl
      rw [knob_iff]
      constructor <;> field_simp <;> ring
  have none : ∀ b₁ b₂ : ℝ, b₁ + b₂ ≠ 0 →
      ¬ ∃ v : Fin 2 → ℝ, A.mulVec v - (3 : ℝ) • v = ![b₁, b₂] := by
    rintro b₁ b₂ h ⟨v, hv⟩
    rw [eta v, knob_iff] at hv
    exact h (by linarith [hv.1, hv.2])
  have many : ∀ b₁ b₂ : ℝ, b₁ + b₂ = 0 →
      {v : Fin 2 → ℝ | A.mulVec v - (3 : ℝ) • v = ![b₁, b₂]}.Infinite := by
    intro b₁ b₂ h
    refine Set.infinite_of_injective_forall_mem (f := fun x : ℝ => ![x, x + b₁ / 2]) ?_ ?_
    · exact fun x y e => congrFun e 0
    · intro x
      rw [Set.mem_ofPred_eq, knob_iff]
      constructor <;> linarith
  refine ⟨fun r h₁ h₃ => ⟨fun b => ?_, fun v => ?_⟩, ?_, ?_, none, none 1 0 (by norm_num), many,
    many 1 (-1) (by norm_num), ?_⟩
  · rw [eta b]
    exact ⟨_, (sol r h₁ h₃ _ _ _).2 rfl, fun v hv => (sol r h₁ h₃ _ _ _).1 hv⟩
  · rw [sol r h₁ h₃]
    norm_num
  · norm_num
  · have h₀ : Tendsto (fun r : ℝ => |(1 - r) ^ 2 - 4|) (𝓝[≠] 3) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun r : ℝ => |(1 - r) ^ 2 - 4| := by fun_prop
        have := (this.tendsto 3).mono_left (nhdsWithin_le_nhds (s := {3}ᶜ))
        norm_num at this
        exact this
      · have : ∀ᶠ r : ℝ in 𝓝[≠] 3, r ≠ -1 :=
          nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num))
        filter_upwards [this, self_mem_nhdsWithin] with r h₁ h₃
        refine Set.mem_Ioi.2 (abs_pos.2 ?_)
        rw [show (1 - r) ^ 2 - 4 = (r + 1) * (r - 3) by ring]
        exact mul_ne_zero (fun h => h₁ (by linarith)) (sub_ne_zero.2 h₃)
    have h₁ : Tendsto (fun r : ℝ => |1 - r|) (𝓝[≠] 3) (𝓝 2) := by
      have : Continuous fun r : ℝ => |1 - r| := by fun_prop
      have := (this.tendsto 3).mono_left (nhdsWithin_le_nhds (s := {3}ᶜ))
      norm_num at this
      exact this
    simp only [abs_div]
    simp only [div_eq_mul_inv]
    exact h₁.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp h₀)
  · ext i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### The table -/

/-- The operator of `ℂⁿ` with `(Ta)(i) = a(i - 1)`, indices modulo `n`. -/
def cycle (n : ℕ) [NeZero n] : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun i => i - 1

/-- The number `r` is an eigenvalue of `cycle n` exactly if `r ^ n = 1`. -/
theorem cycle_eig (n : ℕ) [NeZero n] (r : ℂ) : IsEig (cycle n) r ↔ r ^ n = 1 := by
  constructor
  · rintro ⟨v, hv, h⟩
    have step : ∀ j, v j = r * v (j + 1) := fun j => by
      simpa [cycle, LinearMap.funLeft_apply] using congrFun h (j + 1)
    have it : ∀ (k : ℕ) (j : Fin n), v j = r ^ k * v (j + Fin.ofNat n k) := by
      intro k
      induction k with
      | zero =>
        intro j
        rw [show Fin.ofNat n 0 = 0 from rfl, add_zero, pow_zero, one_mul]
      | succ k ih =>
        intro j
        have : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
          ext
          simp [Fin.val_add, Nat.add_mod]
        rw [ih j, step (j + Fin.ofNat n k), pow_succ, mul_assoc, this, add_assoc]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have := it n j
    rw [show Fin.ofNat n n = 0 by ext; simp, add_zero] at this
    exact mul_right_cancel₀ hj (by rw [one_mul]; exact this.symm)
  · intro h
    have hr : r ≠ 0 := by
      rintro rfl
      simp [NeZero.ne n] at h
    have hi : r⁻¹ ^ n = 1 := by rw [inv_pow, h, inv_one]
    refine ⟨fun i => r⁻¹ ^ i.val, fun e => ?_, funext fun i => ?_⟩
    · have := congrFun e 0
      simp at this
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp⟩
      have : r⁻¹ ^ (j + 1).val = r⁻¹ ^ (j.val + 1) := by
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← pow_eq_pow_mod _ hi]
      simp only [cycle, LinearMap.funLeft_apply, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul,
        this, pow_succ]
      field_simp

/-- `lin.invariant.roots#table`: the eigenvalues of a triangular matrix, of an operator with
`T² = T`, with `T² = 1`, with `Tᵏ = 0`, of a turn of the real plane, and of the operator that sends
each vector of the standard basis of `ℂⁿ` to the next one. -/
theorem table :
    (∀ {K : Type*} [Field K] (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
      (∀ i j, j < i → M i j = 0) → ∀ r : K, IsEig M.mulVecLin r ↔ ∃ i, r = M i i) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V),
      T ^ 2 = T → T ≠ 0 → T ≠ 1 → ∀ r : K, IsEig T r ↔ r = 0 ∨ r = 1) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] V),
      T ^ 2 = 1 → T ≠ 1 → T ≠ -1 → ∀ r : ℝ, IsEig T r ↔ r = 1 ∨ r = -1) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V] (T : V →ₗ[K] V)
      (k : ℕ), T ^ k = 0 → ∀ r : K, IsEig T r ↔ r = 0) ∧
    (∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 → s ≠ 0 → ∀ r : ℝ, ¬ IsEig (!![c, -s; s, c]).mulVecLin r) ∧
    (∀ (n : ℕ) [NeZero n], (∀ i, cycle n (Pi.single i 1) = Pi.single (i + 1) 1) ∧
      (∀ r : ℂ, IsEig (cycle n) r ↔ r ^ n = 1) ∧ {r : ℂ | IsEig (cycle n) r}.ncard = n) ∧
    (∀ x : ℝ, IsEig (cycle 5) (x : ℂ) ↔ x = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K _ n M hM r
    have h₁ : IsEig M.mulVecLin r ↔ ∃ v, v ≠ 0 ∧ (M - Matrix.scalar (Fin n) r).mulVec v = 0 := by
      refine exists_congr fun v => and_congr_right fun _ => ?_
      rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.mulVecLin_apply, Matrix.scalar_apply,
        ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h₂ : (M - Matrix.scalar (Fin n) r).BlockTriangular id := by
      intro i j hij
      have hij : j < i := hij
      simp [hM i j hij, hij.ne']
    rw [h₁, Matrix.exists_mulVec_eq_zero_iff, Matrix.det_of_isUpperTriangular h₂,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  · intro K V _ _ _ T h h0 h1 r
    have hT : ∀ v, T (T v) = T v := fun v => by
      simpa [pow_two] using LinearMap.congr_fun h v
    constructor
    · rintro ⟨v, hv, e⟩
      have := hT v
      rw [e, map_smul, e, smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_left hv] at this
      rcases mul_eq_zero.1 (by linear_combination this : r * (r - 1) = 0) with h | h
      · exact .inl h
      · exact .inr (sub_eq_zero.1 h)
    · rintro (rfl | rfl)
      · by_contra hn
        refine h1 (LinearMap.ext fun v => ?_)
        by_contra hv
        exact hn ⟨T v - v, sub_ne_zero.2 hv, by simp [hT]⟩
      · by_contra hn
        refine h0 (LinearMap.ext fun v => ?_)
        by_contra hv
        exact hn ⟨T v, hv, by simp [hT]⟩
  · intro V _ _ T h h1 h2 r
    have hT : ∀ v, T (T v) = v := fun v => by
      simpa [pow_two] using LinearMap.congr_fun h v
    constructor
    · rintro ⟨v, hv, e⟩
      have := hT v
      rw [e, map_smul, e, smul_smul, ← sub_eq_zero] at this
      nth_rewrite 2 [← one_smul ℝ v] at this
      rw [← sub_smul, smul_eq_zero_iff_left hv, sub_eq_zero] at this
      exact mul_self_eq_one_iff.1 this
    · rintro (rfl | rfl)
      · by_contra hn
        refine h2 (LinearMap.ext fun v => ?_)
        by_contra hv
        refine hn ⟨T v + v, fun e => hv (eq_neg_of_add_eq_zero_left e), ?_⟩
        rw [map_add, hT, one_smul, add_comm]
      · by_contra hn
        refine h1 (LinearMap.ext fun v => ?_)
        by_contra hv
        refine hn ⟨T v - v, sub_ne_zero.2 hv, ?_⟩
        rw [map_sub, hT, neg_one_smul, neg_sub]
  · intro K V _ _ _ _ T k h r
    constructor
    · rintro ⟨v, hv, e⟩
      have : ∀ m : ℕ, (T ^ m) v = r ^ m • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, e, smul_smul, pow_succ]
      have := this k
      rw [h, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hv] at this
      exact eq_zero_of_pow_eq_zero this
    · rintro rfl
      by_contra hn
      have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v e => by
        by_contra hv
        exact hn ⟨v, hv, by simp [e]⟩
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine hv (inj.iterate k ?_)
      rw [← FunLike.coe_pow_eq_iterate, h]
      simp
  · rintro c s - hs r ⟨v, hv, e⟩
    have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      at e₀ e₁
    have : s * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * e₁ - v 1 * e₀
    have := (mul_eq_zero.1 this).resolve_left hs
    refine hv (funext fun i => ?_)
    fin_cases i
    · exact (pow_eq_zero_iff two_ne_zero).1
        (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 0 ^ 2 = 0)
    · exact (pow_eq_zero_iff two_ne_zero).1
        (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)] : v 1 ^ 2 = 0)
  · intro n _
    refine ⟨fun i => ?_, cycle_eig n, ?_⟩
    · ext j
      simp [cycle, LinearMap.funLeft_apply, Pi.single_apply, sub_eq_iff_eq_add]
    · have : {r : ℂ | IsEig (cycle n) r} = (nthRootsFinset n (1 : ℂ) : Set ℂ) := by
        ext r
        simp [cycle_eig, mem_nthRootsFinset (NeZero.pos n)]
      rw [this, Set.ncard_coe_finset,
        (Complex.isPrimitiveRoot_exp n (NeZero.ne n)).card_nthRootsFinset]
  · intro x
    rw [cycle_eig]
    norm_cast
    exact pow_eq_one_iff_of_ne_zero (by norm_num) |>.trans (by simp [show ¬ Even 5 by decide])

/-! ### The two shifts -/

/-- Deleting the first number of a sequence. -/
def S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := a (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Putting a `0` in front of a sequence. -/
def R : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a n := Nat.casesOn n 0 a
  map_add' a b := by ext n; cases n <;> simp
  map_smul' r a := by ext n; cases n <;> simp

/-- `lin.invariant.roots#shifts`: every real number is an eigenvalue of `S`, and `S - r` is
surjective for every `r`; `R` has no real eigenvalue, is injective and is not surjective; `S` after
`R` changes nothing, and `R` after `S` sends `(1, 0, 0, …)` to `0`. -/
theorem shifts :
    (∀ a n, S a n = a (n + 1)) ∧ (∀ a, R a 0 = 0) ∧ (∀ a n, R a (n + 1) = a n) ∧
    (∀ r, IsEig S r) ∧ (∀ r : ℝ, Function.Surjective fun a => S a - r • a) ∧
    (∀ r, ¬ IsEig R r) ∧ Function.Injective R ∧ ¬ Function.Surjective R ∧
    (∀ a, S (R a) = a) ∧ R (S (Pi.single 0 1)) = 0 := by
  have inj : Function.Injective R := Function.LeftInverse.injective (g := S) fun _ => rfl
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun r => ?_, fun r b => ?_, ?_, inj,
    fun h => ?_, fun _ => rfl, ?_⟩
  · refine ⟨fun n => r ^ n, fun e => by simpa using congrFun e 0, funext fun n => ?_⟩
    exact pow_succ' r n
  · refine ⟨fun n => Nat.rec 0 (fun m x => r * x + b m) n, funext fun n => ?_⟩
    simp [S]
  · rintro r ⟨a, ha, e⟩
    have e₀ : 0 = r * a 0 := congrFun e 0
    have e₁ : ∀ n, a n = r * a (n + 1) := fun n => congrFun e (n + 1)
    refine ha (funext fun n => ?_)
    by_cases hr : r = 0
    · rw [e₁ n, hr, zero_mul, Pi.zero_apply]
    · induction n with
      | zero => exact (mul_eq_zero.1 e₀.symm).resolve_left hr
      | succ n ih => exact (mul_eq_zero.1 ((e₁ n).symm.trans ih)).resolve_left hr
  · obtain ⟨a, ha⟩ := h (Pi.single 0 1)
    have := congrFun ha 0
    simp [R] at this
  · ext n
    cases n <;> simp [R, S]

/-! ### There is always one -/

/-- If `p(T)v = 0` for a vector `v ≠ 0` and a complex polynomial `p ≠ 0`, then some root of `p` is an
eigenvalue of `T`. The dimension may be infinite. -/
theorem root_of_vector {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) {v : V}
    (hv : v ≠ 0) (d : ℕ) : ∀ p : ℂ[X], p.natDegree = d → p ≠ 0 → aeval T p v = 0 →
      ∃ r, p.IsRoot r ∧ IsEig T r := by
  induction d with
  | zero =>
    intro p hd hp h
    rw [eq_C_of_natDegree_eq_zero hd] at h hp
    rw [aeval_C, Module.algebraMap_end_apply, smul_eq_zero_iff_left hv] at h
    exact absurd (by rw [h, C_0]) hp
  | succ d ih =>
    intro p hd hp h
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p fun e => by
      have := natDegree_eq_zero_iff_degree_le_zero.2 e.le
      omega
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hr
    have hq : q ≠ 0 := right_ne_zero_of_mul hp
    by_cases hw : aeval T q v = 0
    · rw [natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C] at hd
      obtain ⟨s, hs, hs'⟩ := ih q (by omega) hq hw
      exact ⟨s, hs.dvd (dvd_mul_left _ _), hs'⟩
    · refine ⟨r, hr, _, hw, ?_⟩
      rw [map_mul, mul_apply_eq_comp] at h
      simpa [sub_eq_zero] using h

/-- In dimension `n` each vector `v` satisfies `p(T)v = 0` for a polynomial `p ≠ 0` of degree at
most `n`. -/
theorem polynomial_of_vector {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (v : V) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ Module.finrank ℂ V ∧ aeval T p v = 0 := by
  let f : degreeLT ℂ (Module.finrank ℂ V + 1) →ₗ[ℂ] V :=
    (LinearMap.applyₗ v ∘ₗ (aeval T).toLinearMap) ∘ₗ Submodule.subtype _
  have := (degreeLTEquiv ℂ (Module.finrank ℂ V + 1)).symm.finiteDimensional
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [(degreeLTEquiv ℂ (Module.finrank ℂ V + 1)).finrank_eq]
    simp)
  obtain ⟨p, hp, h0⟩ := (Submodule.ne_bot_iff _).1 hf
  have h1 : p.1 ≠ 0 := fun h => h0 (Subtype.ext h)
  exact ⟨p.1, h1, Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt h1).2 (mem_degreeLT.1 p.2)), hp⟩

/-- `lin.invariant.roots#always-one`: an operator on a complex space of finite dimension at least `1`
has an eigenvalue; in any dimension, if `p(T)v = 0` with `v ≠ 0` and `p ≠ 0`, some root of `p` is an
eigenvalue; in dimension `n` there is such a `p` of degree at most `n` for each `v`. -/
theorem always_one :
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V),
      1 ≤ Module.finrank ℂ V → ∃ r, IsEig T r) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) (v : V) (p : ℂ[X]),
      v ≠ 0 → p ≠ 0 → aeval T p v = 0 → ∃ r, p.IsRoot r ∧ IsEig T r) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) (v : V),
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ Module.finrank ℂ V ∧ aeval T p v = 0) := by
  refine ⟨fun {V} _ _ _ T h => ?_, fun T v p hv hp h => root_of_vector T hv _ p rfl hp h,
    fun T v => polynomial_of_vector T v⟩
  have := Module.nontrivial_of_finrank_pos (R := ℂ) (M := V) h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨p, hp, -, e⟩ := polynomial_of_vector T v
  obtain ⟨r, -, hr⟩ := root_of_vector T hv _ p rfl hp e
  exact ⟨r, hr⟩

end Arche.Drills.Claims.EigenvaluePageA
