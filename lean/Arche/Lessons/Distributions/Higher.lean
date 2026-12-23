import Arche.Lessons.Distributions.Shared
open Set Filter TopologicalSpace Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
namespace Arche.Lessons.Distributions.Higher

/-!
# Higher derivatives of distributions, monomials and cut-off functions
-/

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] {U : Opens E}

noncomputable instance (N : ℕ) : Fintype {α : Fin n → ℕ // order α ≤ N} := Fintype.ofFinite _

/-- `∂^α` on test functions. -/
noncomputable def DT (α : Fin n → ℕ) (φ : Test U) : Test U := (word α).foldr (fun i ψ => dT i ψ) φ

/-- `∂^α T = ∂₁^{α₁} ⋯ ∂ₙ^{αₙ} T` for a distribution `T`. -/
noncomputable def DD (α : Fin n → ℕ) (T : Distr U) : Distr U :=
  (word α).foldr (fun i S => dD i S) T

lemma foldr_coe (w : List (Fin n)) (φ : Test U) :
    (w.foldr (fun i ψ => dT i ψ) φ : Test U).1 = W w φ := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [List.foldr_cons, W_cons, ← ih]; rfl

@[simp] lemma DT_coe (α : Fin n → ℕ) (φ : Test U) : (DT α φ : E → ℂ) = D α φ := foldr_coe _ _

lemma foldr_apply (w : List (Fin n)) (T : Distr U) (φ : Test U) :
    (w.foldr (fun i S => dD i S) T : Distr U) φ =
      (-1) ^ w.length * T (w.reverse.foldr (fun i ψ => dT i ψ) φ) := by
  induction w generalizing φ with
  | nil => simp
  | cons i w ih =>
    rw [List.foldr_cons, dD_apply, ih, List.reverse_cons, List.foldr_append, List.length_cons,
      pow_succ]
    simp

/-- `(∂^α T)(φ) = (-1)^{|α|} T(∂^α φ)`. -/
lemma DD_apply (α : Fin n → ℕ) (T : Distr U) (φ : Test U) :
    DD α T φ = (-1) ^ order α * T (DT α φ) := by
  rw [DD, foldr_apply, length_word]
  congr 2
  apply Subtype.ext
  rw [foldr_coe, DT, foldr_coe]
  exact eq_of_eqOn_univ (W_perm isOpen_univ φ.smooth.contDiffOn (List.reverse_perm _))

/-- `∂^α ∂^β = ∂^{α+β}`. -/
lemma D_D {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (α β : Fin n → ℕ) : D α (D β f) = D (α + β) f := by
  have := eq_of_eqOn_univ (D_eq_W isOpen_univ hf.contDiffOn (α := α + β) (w := word α ++ word β)
    fun i => by simp [count_word])
  rw [this, W_append]; rfl

/-! ### Monomials -/

/-- The monomial `x^α / α!`. -/
noncomputable def mono (α : Fin n → ℕ) (x : E) : ℂ := ∏ i, (coord i x : ℂ) ^ α i / (α i).factorial

lemma mono_smooth [FiniteDimensional ℝ E] (α : Fin n → ℕ) : ContDiff ℝ ∞ (mono α : E → ℂ) := by
  refine contDiff_prod fun i _ => ContDiff.div_const (ContDiff.pow ?_ _) _
  exact Complex.ofRealCLM.contDiff.comp (LinearMap.toContinuousLinearMap (coord i)).contDiff

/-- `∂_i (x^α/α!) = x^{α-e_i}/(α-e_i)!`, and `0` if `α_i = 0`. -/
lemma pd_mono [FiniteDimensional ℝ E] (α : Fin n → ℕ) (i : Fin n) :
    pd i (mono α : E → ℂ) = if α i = 0 then 0 else mono (α - Pi.single i 1) := by
  ext x
  have h1 : pd i (mono α) x = lineDeriv ℝ (mono α : E → ℂ) x (e i) :=
    (((mono_smooth α).differentiable (by simp) x).lineDeriv_eq_fderiv).symm
  let P : ℂ := ∏ j ∈ Finset.univ.erase i, (coord j x : ℂ) ^ α j / (α j).factorial
  have h2 (t : ℝ) : mono α (x + t • e i : E) = (((coord i x : ℂ) + t) ^ α i / (α i).factorial) * P := by
    rw [mono, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [coord_e]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [coord_e, (Finset.ne_of_mem_erase hj)]
  have h3 : HasDerivAt (fun t : ℝ => (((coord i x : ℂ) + t) ^ α i / (α i).factorial) * P)
      ((α i * (coord i x : ℂ) ^ (α i - 1) / (α i).factorial) * P) 0 := by
    have a : HasDerivAt (fun t : ℝ => (coord i x : ℂ) + t) 1 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add _
    simpa using ((a.pow (α i)).div_const _).mul_const P
  rw [h1, lineDeriv, funext h2, h3.deriv]
  split_ifs with h
  · simp [h]
  · rw [mono, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      have : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have h' : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      simp only [hk, Pi.sub_apply, Pi.single_eq_same, Nat.succ_eq_add_one, Nat.add_sub_cancel,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]

lemma W_zero_fun (w : List (Fin n)) : W w (0 : E → ℂ) = 0 := by
  simpa using W_const_smul 0 (0 : E → ℂ) w

lemma W_mono [FiniteDimensional ℝ E] (w : List (Fin n)) : ∀ α : Fin n → ℕ,
    W w (mono α : E → ℂ) 0 = if (fun i => w.count i) = α then 1 else 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    intro α
    split_ifs with h
    · subst h; simp [mono]
    · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra! H; exact h (by ext i; simp [H i])
      rw [W_nil, mono]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | append_singleton w i ih =>
    intro α
    rw [W_append, W_cons, W_nil, pd_mono]
    have hc (j : Fin n) : (w ++ [i]).count j = w.count j + Pi.single (M := fun _ => ℕ) i 1 j := by
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    by_cases h : α i = 0
    · rw [ite_eq_left h, W_zero_fun, ite_eq_right]
      · rfl
      · intro H
        have := congrFun H i
        simp only [hc, Pi.single_eq_same] at this
        omega
    · rw [ite_eq_right h, ih]
      congr 1
      apply propext
      constructor
      · intro H; ext j
        have := congrFun H j
        simp only [hc, Pi.sub_apply] at this ⊢
        rw [this]
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Pi.single_eq_of_ne hj]
      · intro H; ext j
        rw [← H]; simp only [hc, Pi.sub_apply, Nat.add_sub_cancel]

/-- `∂^β (x^α/α!)` at `0` is `1` for `β = α` and `0` for `β ≠ α`. -/
lemma D_mono [FiniteDimensional ℝ E] (α β : Fin n → ℕ) :
    D β (mono α : E → ℂ) 0 = if β = α then 1 else 0 := by
  rw [D, W_mono]; simp [count_word]

/-! ### Cut-off functions -/

/-- There is a test function `χ` with `χ = 1` for `|x| ≤ 1` and `χ = 0` for `|x| ≥ 2`. -/
theorem exists_cutoff [FiniteDimensional ℝ E] : ∃ χ : Test (⊤ : Opens E),
    (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ ∀ x, 2 ≤ ‖x‖ → χ x = 0 := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  have h2 (x : E) (hx : 2 ≤ ‖x‖) : (b x : ℂ) = 0 := by
    rw [b.zero_of_le_dist (by simpa using hx)]; simp
  have hs : ContDiff ℝ ∞ fun x => (b x : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨mkTest (fun x => (b x : ℂ)) hs.contDiffOn
    (closedBall 0 2) (isCompact_closedBall _ _) (fun _ _ => trivial)
    fun x hx => h2 x (by simp at hx; exact hx.le), fun x hx => ?_, h2⟩
  change (b x : ℂ) = 1
  rw [b.one_of_mem_closedBall (by simpa using hx)]; simp

/-- The test function `(x^α/α!) χ`. -/
noncomputable def cutMono [FiniteDimensional ℝ E] (χ : Test (⊤ : Opens E)) (α : Fin n → ℕ) :
    Test (⊤ : Opens E) := mT (mono α) (mono_smooth α).contDiffOn χ

/-- `∂^β ((x^α/α!) χ)` at `0` is `1` for `β = α` and `0` for `β ≠ α`. -/
lemma D_cutMono [FiniteDimensional ℝ E] {χ : Test (⊤ : Opens E)} (h : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (α β : Fin n → ℕ) : D β (cutMono χ α) 0 = if β = α then 1 else 0 := by
  rw [← D_mono (E := E)]
  refine W_congr isOpen_ball (U := ball (0 : E) 1) (fun x hx => ?_) _ (mem_ball_self one_pos)
  rw [cutMono, mT_apply, h x (by simpa using (mem_ball.1 hx).le), mul_one]

end Arche.Lessons.Distributions.Higher
