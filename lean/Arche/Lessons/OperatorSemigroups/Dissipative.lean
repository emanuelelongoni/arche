import Arche.Lessons.OperatorSemigroups.HilleYosida
import Mathlib.Analysis.InnerProductSpace.Basic

/-! `ana.semigroups.dissipative.proof`: the theorem of Lumer and Phillips in a Hilbert space. -/

open Filter Topology Set
noncomputable section
set_option linter.unusedSectionVars false
namespace Arche.Lessons.OperatorSemigroups.Dissipative
open Basic Arche.Lessons.OperatorSemigroups.Semigroup

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]

lemma re_smul (r : ℝ) (x y : H) :
    RCLike.re (inner 𝕜 (r • x) y) = r * RCLike.re (inner 𝕜 x y) := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), inner_smul_left]; simp

lemma re_self (x : H) : RCLike.re (inner 𝕜 x x) = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq]

/-- Step 1: `Re ⟨T t x - x, x⟩ ≤ 0`; divide by `t`. -/
lemma re_generator {S : ContractionSemigroup 𝕜 H} {x y : H} (h : HasGen S x y) :
    RCLike.re (inner 𝕜 y x) ≤ 0 := by
  have h1 : Tendsto (fun t : ℝ => RCLike.re (inner 𝕜 (t⁻¹ • (S.T t x - x)) x)) (𝓝[>] 0)
      (𝓝 (RCLike.re (inner 𝕜 y x))) :=
    (RCLike.continuous_re.tendsto _).comp (Tendsto.inner h tendsto_const_nhds)
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [re_smul, inner_sub_left, map_sub, re_self]
  have := (re_inner_le_norm (𝕜 := 𝕜) (S.T t x) x).trans
    (mul_le_mul_of_nonneg_right (S.contr ht'.le x) (norm_nonneg x))
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)

section
variable {A : H →ₗ.[𝕜] H} (neg : ∀ x : A.domain, RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0)

include neg in
/-- Step 2: `‖(lam - A) x‖ ≥ lam ‖x‖`. -/
lemma bound_below (lam : ℝ) (x : A.domain) : lam * ‖(x : H)‖ ≤ ‖lam • (x : H) - A x‖ := by
  have h1 := re_inner_le_norm (𝕜 := 𝕜) (lam • (x : H) - A x) x
  rw [inner_sub_left, map_sub, re_smul, re_self] at h1
  have h2 := neg x
  rcases (norm_nonneg (x : H)).eq_or_lt with h | h
  · rw [← h]; simp
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc h]

/-- Step 2: `A` is closed. -/
lemma closed_of_resolvent {R : H →L[𝕜] H} (h : IsResolvent A 1 R) : ClosedOp A := by
  intro u x y hx hy
  have h1 : Tendsto (fun n => (u n : H)) atTop (𝓝 (R (x - y))) :=
    ((R.continuous.tendsto _).comp (hx.sub hy)).congr fun n => by
      simpa using h.2 (u n)
  have e := tendsto_nhds_unique hx h1
  obtain ⟨hz, ez⟩ := h.1 (x - y)
  simp only [one_smul, ← e] at hz ez
  exact ⟨hz, sub_right_injective ez⟩

include neg in
/-- Step 3: from `mu` to all `lam` with `0 < lam < 2 mu`, by the geometric series. -/
lemma surjective_step [CompleteSpace H] {mu lam : ℝ} (hm : 0 < mu) (hl : 0 < lam)
    (h : lam < 2 * mu) (surj : Function.Surjective fun x : A.domain => mu • (x : H) - A x) :
    Function.Surjective fun x : A.domain => lam • (x : H) - A x := by
  obtain ⟨R, hR, nR⟩ := exists_resolvent hm surj (bound_below neg mu)
  have small : ‖((mu - lam : ℝ) : 𝕜) • R‖ < 1 := by
    rw [norm_smul, RCLike.norm_ofReal]
    calc _ ≤ |mu - lam| * (1 / mu) := by gcongr
      _ < 1 := by
        rw [mul_one_div, div_lt_one hm, abs_lt]; constructor <;> linarith
  obtain ⟨V, hV⟩ := (isUnit_one_sub_of_norm_lt_one small).exists_right_inv
  intro y
  obtain ⟨hx, e⟩ := hR.1 (V y)
  refine ⟨⟨R (V y), hx⟩, ?_⟩
  have h1 : V y - ((mu - lam : ℝ) : 𝕜) • R (V y) = y :=
    congrArg (fun B : H →L[𝕜] H => B y) hV
  rw [← RCLike.real_smul_eq_coe_smul, sub_smul] at h1
  nth_rewrite 1 [← e] at h1
  refine Eq.trans ?_ h1
  simp only; abel

include neg in
/-- Beginning with `1` one reaches all positive numbers. -/
lemma surjective_all [CompleteSpace H]
    (surj : Function.Surjective fun x : A.domain => (1 : ℝ) • (x : H) - A x)
    {lam : ℝ} (hl : 0 < lam) : Function.Surjective fun x : A.domain => lam • (x : H) - A x := by
  have pow (n : ℕ) :
      Function.Surjective fun x : A.domain => ((3 / 2 : ℝ) ^ n) • (x : H) - A x := by
    induction n with
    | zero => simpa using surj
    | succ n ih =>
      have : (0 : ℝ) < (3 / 2) ^ n := by positivity
      exact surjective_step neg this (by positivity) (by rw [pow_succ]; linarith) ih
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt lam (by norm_num : (1 : ℝ) < 3 / 2)
  exact surjective_step neg (by positivity) hl (by linarith) (pow n)
end

/-- `ana.semigroups.dissipative.proof` (Lumer and Phillips). -/
theorem dissipative [CompleteSpace H] (A : H →ₗ.[𝕜] H) (dense : Dense (A.domain : Set H)) :
    (∃ S : ContractionSemigroup 𝕜 H, generator S = A) ↔
      (∀ x : A.domain, RCLike.re (inner 𝕜 (A x) (x : H)) ≤ 0) ∧
        Function.Surjective fun x : A.domain => (x : H) - A x := by
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨fun x => re_generator (generator_spec S x), ?_⟩
    simpa using (isResolvent S one_pos).bijective.2
  · rintro ⟨neg, surj⟩
    have surj1 : Function.Surjective fun x : A.domain => (1 : ℝ) • (x : H) - A x := by
      simpa using surj
    have res (lam : ℝ) (hl : 0 < lam) : ∃ R : H →L[𝕜] H, IsResolvent A lam R ∧ ‖R‖ ≤ 1 / lam :=
      exists_resolvent hl (surjective_all neg surj1 hl) (bound_below neg lam)
    obtain ⟨R, hR, -⟩ := res 1 one_pos
    obtain ⟨S, hS, -⟩ := (HilleYosida.hille_yosida A).1 dense (closed_of_resolvent hR) res
    exact ⟨S, hS⟩

end Arche.Lessons.OperatorSemigroups.Dissipative
