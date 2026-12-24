import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-! Definitions of `ana.semigroups.semigroup`: contraction semigroups on a normed space over
`ℝ` or `ℂ`, partially defined operators (Mathlib's `LinearPMap`: a subspace `A.domain` with a
linear map on it), generators, resolvents. Real numbers act through `NormedSpace ℝ X`, which is
compatible with `𝕜` by `IsScalarTower ℝ 𝕜 X`; this is no restriction. -/

open Filter Topology Set MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Basic

variable (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A contraction semigroup. The values `T t` for `t < 0` are never used. -/
structure ContractionSemigroup where
  T : ℝ → X →L[𝕜] X
  zero : T 0 = 1
  add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ x, T (s + t) x = T s (T t x)
  contr : ∀ {t : ℝ}, 0 ≤ t → ∀ x, ‖T t x‖ ≤ ‖x‖
  cont : ∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x)

variable {𝕜 X} [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- `y` is the limit of `(T t x - x) / t` for `t → 0`, `t > 0`. -/
def HasGen (S : ContractionSemigroup 𝕜 X) (x y : X) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (S.T t x - x)) (𝓝[>] 0) (𝓝 y)

lemma HasGen.unique {S : ContractionSemigroup 𝕜 X} {x y z : X} (h : HasGen S x y)
    (k : HasGen S x z) : y = z := tendsto_nhds_unique h k

lemma HasGen.add {S : ContractionSemigroup 𝕜 X} {x y x' y' : X} (h : HasGen S x y)
    (k : HasGen S x' y') : HasGen S (x + x') (y + y') := by
  refine (Tendsto.add h k).congr fun t => ?_
  rw [← smul_add, map_add]; congr 1; abel

lemma HasGen.smul {S : ContractionSemigroup 𝕜 X} {x y : X} (c : 𝕜) (h : HasGen S x y) :
    HasGen S (c • x) (c • y) := by
  refine (Tendsto.const_smul h c).congr fun t => ?_
  rw [map_smul, ← smul_sub, smul_comm]

/-- The generator, defined on all `x` for which the limit exists. -/
def generator (S : ContractionSemigroup 𝕜 X) : X →ₗ.[𝕜] X where
  domain :=
    { carrier := {x | ∃ y, HasGen S x y}
      zero_mem' := ⟨0, by simp [HasGen]⟩
      add_mem' := fun ⟨y, h⟩ ⟨z, k⟩ => ⟨y + z, h.add k⟩
      smul_mem' := fun c _ ⟨y, h⟩ => ⟨c • y, h.smul c⟩ }
  toFun :=
    { toFun := fun x => x.2.choose
      map_add' := fun x y =>
        (x + y).2.choose_spec.unique (x.2.choose_spec.add y.2.choose_spec)
      map_smul' := fun c x => (c • x).2.choose_spec.unique (x.2.choose_spec.smul c) }

lemma generator_spec (S : ContractionSemigroup 𝕜 X) (x : (generator S).domain) :
    HasGen S x (generator S x) := x.2.choose_spec

/-- The graph of the generator: `x ∈ D(A)` and `A x = y`. -/
lemma mem_graph {S : ContractionSemigroup 𝕜 X} {x y : X} :
    (x, y) ∈ (generator S).graph ↔ HasGen S x y := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, rfl⟩; exact generator_spec S z
  · intro h; exact ⟨⟨x, y, h⟩, rfl, (generator_spec S _).unique h⟩

/-- `A` is closed: if `x n → x` and `A (x n) → y`, then `x ∈ D(A)` and `A x = y`. -/
def ClosedOp (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ (u : ℕ → A.domain) (x y : X), Tendsto (fun n => (u n : X)) atTop (𝓝 x) →
    Tendsto (fun n => A (u n)) atTop (𝓝 y) → ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y

/-- `R` is the inverse of `lam - A : D(A) → X`. -/
def IsResolvent (A : X →ₗ.[𝕜] X) (lam : ℝ) (R : X →L[𝕜] X) : Prop :=
  (∀ x, ∃ h : R x ∈ A.domain, lam • R x - A ⟨R x, h⟩ = x) ∧
    ∀ x : A.domain, R (lam • (x : X) - A x) = x

lemma IsResolvent.bijective {A : X →ₗ.[𝕜] X} {lam : ℝ} {R : X →L[𝕜] X}
    (h : IsResolvent A lam R) :
    Function.Bijective fun x : A.domain => lam • (x : X) - A x :=
  ⟨fun x y e => Subtype.ext (by rw [← h.2 x, ← h.2 y]; exact congrArg R e),
    fun x => ⟨⟨R x, (h.1 x).1⟩, (h.1 x).2⟩⟩

/-- A surjective `lam - A` that is bounded below by `c` has a bounded inverse. -/
lemma exists_resolvent {A : X →ₗ.[𝕜] X} {lam c : ℝ} (hc : 0 < c)
    (surj : Function.Surjective fun x : A.domain => lam • (x : X) - A x)
    (low : ∀ x : A.domain, c * ‖(x : X)‖ ≤ ‖lam • (x : X) - A x‖) :
    ∃ R : X →L[𝕜] X, IsResolvent A lam R ∧ ‖R‖ ≤ 1 / c := by
  let L : A.domain →ₗ[𝕜] X :=
    { toFun := fun x => lam • (x : X) - A x
      map_add' := fun x y => by rw [LinearPMap.map_add, Submodule.coe_add, smul_add]; abel
      map_smul' := fun a x => by
        rw [LinearPMap.map_smul, Submodule.coe_smul, smul_comm, ← smul_sub]; rfl }
  have inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have := low x
    change c * _ ≤ ‖L x‖ at this
    rw [hx, norm_zero] at this
    have : ‖(x : X)‖ ≤ 0 := by
      by_contra h; push Not at h; have := mul_pos hc h; linarith
    exact Subtype.ext (norm_le_zero_iff.1 this)
  let e := LinearEquiv.ofBijective L ⟨inj, surj⟩
  have he (x) : L (e.symm x) = x := e.apply_symm_apply x
  let R := (A.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous (1 / c) fun x => by
    have := low (e.symm x)
    change c * _ ≤ ‖L _‖ at this
    rw [he] at this
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact this
  refine ⟨R, ⟨fun x => ⟨(e.symm x).2, he x⟩, fun x => ?_⟩,
    LinearMap.mkContinuous_norm_le _ (by positivity) _⟩
  exact congrArg Subtype.val (e.symm_apply_apply x)

variable (S : ContractionSemigroup 𝕜 X)

lemma T_zero (x : X) : S.T 0 x = x := by rw [S.zero]; rfl

lemma T_comm {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    S.T s (S.T t x) = S.T t (S.T s x) := by
  rw [← S.add hs ht, add_comm, S.add ht hs]

lemma norm_T {t : ℝ} (ht : 0 ≤ t) : ‖S.T t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using S.contr ht x

/-- The estimate for orbits: `‖T t x - T s x‖ ≤ ‖T (t - s) x - x‖` for `0 ≤ s ≤ t`. -/
lemma orbit_step {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) (x : X) :
    ‖S.T t x - S.T s x‖ ≤ ‖S.T (t - s) x - x‖ := by
  have : S.T t x = S.T s (S.T (t - s) x) := by
    rw [← S.add hs (by linarith)]; congr 2; ring
  rw [this, ← map_sub]; exact S.contr hs _

end Arche.Lessons.OperatorSemigroups.Basic
