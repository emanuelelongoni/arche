import Arche.Lessons.OperatorSemigroups.Chernoff

/-! Implicit small steps and alternating small steps, both from Chernoff's product formula. -/

namespace Arche.Lessons.OperatorSemigroups.Products

open Filter Topology Basic Set Chernoff Arche.Lessons.OperatorSemigroups.Semigroup

set_option linter.unusedSectionVars false

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]

/-- The implicit step: `(1 - sA)⁻¹ = s⁻¹ R(s⁻¹)` for `s > 0`, and the identity for `s = 0`. -/
noncomputable def implicit (S : ContractionSemigroup 𝕜 X) (s : ℝ) : X →L[𝕜] X :=
  if h : 0 < s then ((s⁻¹ : ℝ) : 𝕜) • resolvent S s⁻¹ (inv_pos.2 h) else 1

lemma implicit_apply (S : ContractionSemigroup 𝕜 X) {s : ℝ} (h : 0 < s) (x : X) :
    implicit S s x = s⁻¹ • resolvent S s⁻¹ (inv_pos.2 h) x := by
  rw [implicit, dite_eq_left h, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rfl

lemma implicit_zero (S : ContractionSemigroup 𝕜 X) : implicit S 0 = 1 :=
  dite_eq_right (lt_irrefl _)

lemma implicit_norm (S : ContractionSemigroup 𝕜 X) (s : ℝ) : ‖implicit S s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  by_cases h : 0 < s
  · have := (resolvent S s⁻¹ (inv_pos.2 h)).le_of_opNorm_le (norm_resolvent S (inv_pos.2 h)) x
    rw [implicit_apply S h, norm_smul, Real.norm_of_nonneg (inv_pos.2 h).le]
    refine (mul_le_mul_of_nonneg_left this (inv_pos.2 h).le).trans (le_of_eq ?_)
    field_simp
  · rw [implicit, dite_eq_right h]; rfl

/-- `J = (1 - sA)⁻¹` takes values in the domain and `J x - s A (J x) = x`. -/
lemma implicit_gen (S : ContractionSemigroup 𝕜 X) {s : ℝ} (h : 0 < s) (x : X) :
    HasGen S (implicit S s x) (s⁻¹ • (implicit S s x - x)) := by
  have := (hasGen_resolvent S (inv_pos.2 h) x).smul ((s⁻¹ : ℝ) : 𝕜)
  rwa [← RCLike.real_smul_eq_coe_smul, ← RCLike.real_smul_eq_coe_smul,
    ← implicit_apply S h] at this

/-- `J (x - s A x) = x` for `x` in the domain. -/
lemma implicit_left {S : ContractionSemigroup 𝕜 X} {s : ℝ} (h : 0 < s) {x y : X}
    (hx : HasGen S x y) : implicit S s (x - s • y) = x := by
  have r := (isResolvent S (inv_pos.2 h)).2 ⟨x, _, hx⟩
  rw [(generator_spec S ⟨x, _, hx⟩).unique hx] at r
  rw [implicit_apply S h, ← ContinuousLinearMap.map_smul_of_tower, smul_sub, smul_smul,
    inv_mul_cancel₀ h.ne', one_smul]
  exact r

/-- `(F(s) x - x) / s = F(s) A x` for `x` in the domain. -/
lemma implicit_quot {S : ContractionSemigroup 𝕜 X} {s : ℝ} (h : 0 < s) {x y : X}
    (hx : HasGen S x y) : s⁻¹ • (implicit S s x - x) = implicit S s y := by
  have e := implicit_left h hx
  rw [map_sub, ContinuousLinearMap.map_smul_of_tower] at e
  have : implicit S s x - x = s • implicit S s y := by
    nth_rewrite 2 [← e]; abel
  rw [this, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

/-- `F(s) y → y` for all `y`. -/
lemma implicit_cont (S : ContractionSemigroup 𝕜 X) (y : X) :
    Tendsto (fun s => implicit S s y) (𝓝[>] 0) (𝓝 y) := by
  refine tendsto_of_dense (L₀ := 1) (Eventually.of_forall fun s => implicit_norm S s)
    ContinuousLinearMap.norm_id_le (domain_dense S) (fun x hx => ?_) y
  obtain ⟨z, hz⟩ := hx
  have l : Tendsto (fun s : ℝ => s * ‖z‖) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => s * ‖z‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : 0 < s := hs
  have e : implicit S s x - x = s • implicit S s z := by
    rw [← implicit_quot hs hz, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  change ‖implicit S s x - x‖ ≤ _
  rw [e, norm_smul, Real.norm_of_nonneg hs.le]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  simpa using (implicit S s).le_of_opNorm_le (implicit_norm S s) z

/-- Step 1, part (a). For `s > 0` the operator `implicit S s` is the inverse of
`1 - sA : D(A) → X`, and `(1 - (t/n) A)^{-n} x → S(t) x`. -/
theorem partA (S : ContractionSemigroup 𝕜 X) :
    (∀ s : ℝ, 0 < s →
      (∀ x, ∃ h : implicit S s x ∈ (generator S).domain,
        implicit S s x - s • generator S ⟨implicit S s x, h⟩ = x) ∧
      ∀ x : (generator S).domain, implicit S s ((x : X) - s • generator S x) = x) ∧
    ∀ (x : X) (t : ℝ), 0 ≤ t →
      Tendsto (fun n : ℕ => (implicit S (t / n) ^ n) x) atTop (𝓝 (S.T t x)) := by
  refine ⟨fun s hs => ⟨fun x => ?_, fun x => implicit_left hs (generator_spec S x)⟩, ?_⟩
  · have h := implicit_gen S hs x
    refine ⟨⟨_, h⟩, ?_⟩
    rw [(generator_spec S ⟨_, _, h⟩).unique h, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  · intro x t ht
    refine chernoff S (generator S).domain le_rfl ?_ (implicit S) (fun s _ => implicit_norm S s)
      (implicit_zero S) (fun x hx => ?_) x ht
    · refine dense_univ.mono fun z _ => ?_
      obtain ⟨⟨x, hx⟩, e⟩ := (isResolvent S one_pos).bijective.2 z
      exact ⟨x, hx, by simpa using e.symm⟩
    · refine (implicit_cont S _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (implicit_quot hs (generator_spec S ⟨x, hx⟩)).symm

/-- Step 2, part (b), Trotter's formula. The hypothesis `closure` says that the generator `C` of
`V` is the closure of `A + B` on `D(A) ∩ D(B)`. -/
theorem partB (S T V : ContractionSemigroup 𝕜 X)
    (_dense : Dense (((generator S).domain ⊓ (generator T).domain : Submodule 𝕜 X) : Set X))
    (closure : ∀ x y : X, (x, y) ∈ (generator V).graph ↔
      ∃ (u : ℕ → X) (hA : ∀ n, u n ∈ (generator S).domain) (hB : ∀ n, u n ∈ (generator T).domain),
        Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n => generator S ⟨u n, hA n⟩ + generator T ⟨u n, hB n⟩) atTop (𝓝 y))
    (x : X) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => ((S.T (t / n) * T.T (t / n)) ^ n) x) atTop (𝓝 (V.T t x)) := by
  have sum (x : X) (hx : x ∈ (generator S).domain ⊓ (generator T).domain) :
      HasGen V x (generator S ⟨x, hx.1⟩ + generator T ⟨x, hx.2⟩) :=
    mem_graph.1 ((closure _ _).2 ⟨fun _ => x, fun _ => hx.1, fun _ => hx.2, tendsto_const_nhds,
      tendsto_const_nhds⟩)
  have le : (generator S).domain ⊓ (generator T).domain ≤ (generator V).domain :=
    fun x hx => ⟨_, sum x hx⟩
  refine chernoff V _ le ?_ (fun s => S.T s * T.T s) (fun s hs => ?_) ?_ (fun x hx => ?_) x ht
  · intro z
    obtain ⟨⟨x, hx⟩, e⟩ := (isResolvent V one_pos).bijective.2 z
    obtain ⟨u, hA, hB, l, l'⟩ := (closure x _).1 (mem_graph.2 (generator_spec V ⟨x, hx⟩))
    have := l.sub l'
    simp only [one_smul] at e
    rw [e] at this
    refine mem_closure_of_tendsto this (Eventually.of_forall fun n => ⟨u n, ⟨hA n, hB n⟩, ?_⟩)
    rw [(generator_spec V ⟨u n, le ⟨hA n, hB n⟩⟩).unique (sum (u n) ⟨hA n, hB n⟩)]
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (S.contr hs _).trans (T.contr hs x)
  · simp [S.zero, T.zero]
  · rw [(generator_spec V ⟨x, le hx⟩).unique (sum x hx), add_comm]
    have hS := generator_spec S ⟨x, hx.1⟩
    have hT := generator_spec T ⟨x, hx.2⟩
    set a := generator S ⟨x, hx.1⟩
    set b := generator T ⟨x, hx.2⟩
    have l1 : Tendsto (fun s : ℝ => S.T s (s⁻¹ • (T.T s x - x) - b)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.1 hT)
      filter_upwards [self_mem_nhdsWithin] with s hs using S.contr (le_of_lt hs) _
    have l := (l1.add (S.cont b)).add hS
    rw [zero_add] at l
    refine l.congr fun s => ?_
    rw [← map_add, sub_add_cancel, ContinuousLinearMap.map_smul_of_tower, ← smul_add, map_sub]
    congr 1
    change _ = S.T s (T.T s x) - x
    abel

/-- `ana.semigroups.products.proof`. Both formulas. -/
theorem products (S T : ContractionSemigroup 𝕜 X) :
    ((∀ s : ℝ, 0 < s →
      (∀ x, ∃ h : implicit S s x ∈ (generator S).domain,
        implicit S s x - s • generator S ⟨implicit S s x, h⟩ = x) ∧
      ∀ x : (generator S).domain, implicit S s ((x : X) - s • generator S x) = x) ∧
    ∀ (x : X) (t : ℝ), 0 ≤ t →
      Tendsto (fun n : ℕ => (implicit S (t / n) ^ n) x) atTop (𝓝 (S.T t x))) ∧
    (Dense (((generator S).domain ⊓ (generator T).domain : Submodule 𝕜 X) : Set X) →
      ∀ V : ContractionSemigroup 𝕜 X,
      (∀ x y : X, (x, y) ∈ (generator V).graph ↔
        ∃ (u : ℕ → X) (hA : ∀ n, u n ∈ (generator S).domain)
          (hB : ∀ n, u n ∈ (generator T).domain), Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun n => generator S ⟨u n, hA n⟩ + generator T ⟨u n, hB n⟩) atTop (𝓝 y)) →
      ∀ (x : X) (t : ℝ), 0 ≤ t →
        Tendsto (fun n : ℕ => ((S.T (t / n) * T.T (t / n)) ^ n) x) atTop (𝓝 (V.T t x))) :=
  ⟨partA S, fun d V c x _ ht => partB S T V d c x ht⟩

end Arche.Lessons.OperatorSemigroups.Products
