import Arche.Lessons.Control.Shared
import Arche.Lessons.LinearOde.ConstantCoefficients
/-!
# Zeros of sums of polynomials times real exponential functions

Step 4 of `ana.control.bang-bang.proof`: a function `ηᵀe^{tM}b`, for a real matrix `M` with only
real eigenvalues, has this form, and Rolle's theorem bounds the number of its zeros.
-/
open Matrix NormedSpace Set Polynomial
open scoped Matrix.Norms.Operator ContDiff
noncomputable section
namespace Arche.Lessons.Control.ExpPoly
open Shared LinearOde.ConstantCoefficients

/-- `deg p + 1`, and `0` for `p = 0`. -/
def weight' (p : ℝ[X]) : ℕ := if p = 0 then 0 else p.natDegree + 1

variable {ι : Type*} [Fintype ι]

/-- The function `Σⱼ pⱼ(t)e^{μⱼt}`. -/
def form (μ : ι → ℝ) (p : ι → ℝ[X]) (t : ℝ) : ℝ := ∑ j, (p j).eval t * Real.exp (μ j * t)

/-- By Rolle's theorem a function has at most one zero more than its derivative. -/
lemma rolle {g g' : ℝ → ℝ} (d : ∀ t, HasDerivAt g (g' t) t) (Z : Finset ℝ) (hZ : ∀ t ∈ Z, g t = 0) :
    ∃ Z' : Finset ℝ, (∀ t ∈ Z', g' t = 0) ∧ Z.card ≤ Z'.card + 1 := by
  rcases h : Z.card with _ | k
  · exact ⟨∅, by simp, by simp⟩
  let z := Z.orderEmbOfFin h
  have ex (i : Fin k) : ∃ c ∈ Ioo (z i.castSucc) (z i.succ), g' c = 0 := by
    refine exists_hasDerivAt_eq_zero (z.strictMono i.castSucc_lt_succ)
      (fun t _ => (d t).continuousAt.continuousWithinAt) ?_ fun t _ => d t
    rw [hZ _ (Z.orderEmbOfFin_mem h _), hZ _ (Z.orderEmbOfFin_mem h _)]
  choose c hc h0 using ex
  have mono : StrictMono c := fun i j hij =>
    (hc i).2.trans_le ((z.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hc j).1.le)
  exact ⟨Finset.univ.map ⟨c, mono.injective⟩, by simpa using h0, by simp⟩

/-- Such a function that is not `0` has at most `N-1` zeros, by induction on the sum `N` of the
numbers `deg pⱼ + 1`. -/
lemma count (μ : ι → ℝ) : ∀ (N : ℕ) (p : ι → ℝ[X]), ∑ j, weight' (p j) ≤ N →
    (∃ t, form μ p t ≠ 0) → ∀ Z : Finset ℝ, (∀ t ∈ Z, form μ p t = 0) → Z.card + 1 ≤ N := by
  classical
  intro N
  induction N with
  | zero =>
    rintro p hp ⟨t, ht⟩
    refine absurd (Finset.sum_eq_zero fun j _ => ?_) ht
    have : weight' (p j) = 0 := by
      have := Finset.single_le_sum (f := fun j => weight' (p j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    have : p j = 0 := by by_contra ne; simp [weight', ne] at this
    simp [this]
  | succ N ih =>
    rintro p hp ⟨t₀, ht₀⟩ Z hZ
    obtain ⟨l, hl⟩ : ∃ l, p l ≠ 0 := by
      by_contra! no
      exact ht₀ (by simp [form, no])
    -- multiply by `e^{-μₗt}`, and differentiate
    let g : ℝ → ℝ := form (fun j => μ j - μ l) p
    let q : ι → ℝ[X] := fun j => derivative (p j) + C (μ j - μ l) * p j
    have mul (r : ι → ℝ[X]) (t : ℝ) :
        form (fun j => μ j - μ l) r t = Real.exp (-μ l * t) * form μ r t := by
      simp only [form, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, ← Real.exp_add]; ring_nf
    have d (t) : HasDerivAt g (form (fun j => μ j - μ l) q t) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      convert ((p j).hasDerivAt t).fun_mul
        (((hasDerivAt_id' t).const_mul (μ j - μ l)).exp) using 1
      simp only [q, eval_add, eval_mul, eval_C]; ring
    have gz (t) : g t = 0 ↔ form μ p t = 0 := by
      simp only [g, mul, mul_eq_zero, (Real.exp_pos _).ne', false_or]
    -- the sum becomes smaller by one
    have small : ∑ j, weight' (q j) ≤ N := by
      have le (j) : weight' (q j) ≤ weight' (p j) := by
        by_cases h : p j = 0
        · simp [q, h, weight']
        · by_cases hq : q j = 0
          · simp [hq, weight']
          · simp only [weight', h, hq, ite_false, add_le_add_iff_right]
            exact natDegree_add_le_of_degree_le ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
              (natDegree_C_mul_le _ _)
      have lt : weight' (q l) < weight' (p l) := by
        have e : q l = derivative (p l) := by simp [q]
        rw [e]
        by_cases h : derivative (p l) = 0
        · simp [weight', h, hl]
        · simp only [weight', h, hl, ite_false, add_lt_add_iff_right]
          refine natDegree_derivative_lt fun h0 => h ?_
          rw [eq_C_of_natDegree_eq_zero h0, derivative_C]
      have := Finset.sum_lt_sum (fun j _ => le j) ⟨l, Finset.mem_univ l, lt⟩
      omega
    by_cases h : ∃ t, form μ q t ≠ 0
    · obtain ⟨Z', h', c⟩ := rolle d Z fun t ht => (gz t).mpr (hZ t ht)
      have := ih q small h Z' fun t ht => by
        have := h' t ht
        rwa [mul, mul_eq_zero, or_iff_right (Real.exp_pos _).ne'] at this
      omega
    · -- the derivative is `0`, and the function is a constant different from `0`
      push Not at h
      have cst (t) : g t = g t₀ := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
        (fun s => by rw [(d s).deriv, mul, h, mul_zero]) t t₀
      have : Z = ∅ := Finset.eq_empty_of_forall_notMem fun t ht =>
        ht₀ ((gz t₀).mp ((cst t).symm.trans ((gz t).mpr (hZ t ht))))
      simp [this]

/-! ### The functions `ηᵀe^{tM}b` -/

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (η b : V n)

/-- The function `ηᵀe^{tM}b`. -/
def orbit (t : ℝ) : ℝ := η ⬝ᵥ exp (t • M) *ᵥ b

/-- The linear map `N ↦ ηᵀNb`. -/
def pair : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun N => η ⬝ᵥ N *ᵥ b
    map_add' := fun N N' => by rw [add_mulVec, dotProduct_add]
    map_smul' := fun c N => by rw [smul_mulVec, dotProduct_smul]; rfl }

lemma analytic (N : Matrix (Fin n) (Fin n) ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => pair η b (N * exp (t • M))) univ := by
  intro t _
  have e : AnalyticAt ℝ (fun t : ℝ => exp (t • M)) t :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) (t • M)).comp_of_eq (analyticAt_id.smul analyticAt_const) rfl
  exact ((pair η b).analyticAt _).comp (analyticAt_const.mul e)

lemma orbit_eq (t : ℝ) : orbit M η b t = pair η b (1 * exp (t • M)) := by
  rw [one_mul]; rfl

lemma orbitAnalytic : AnalyticOnNhd ℝ (orbit M η b) univ := by
  rw [show orbit M η b = _ from funext (orbit_eq M η b)]
  exact analytic M η b 1

/-- The complex-valued smooth function `ηᵀNe^{tM}b`. -/
def lift (N : Matrix (Fin n) (Fin n) ℝ) : smooth :=
  ⟨fun t => ((pair η b (N * exp (t • M)) : ℝ) : ℂ),
    show ContDiff ℝ ∞ _ from Complex.ofRealCLM.contDiff.comp
      (contDiff_iff_contDiffAt.mpr fun t => (analytic M η b N t (mem_univ t)).contDiffAt)⟩

/-- The value at `t`, as a linear map. -/
def value (t : ℝ) : smooth →ₗ[ℂ] ℂ where
  toFun u := u.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma D_lift (N : Matrix (Fin n) (Fin n) ℝ) : D (lift M η b N) = lift M η b (N * M) := by
  apply Subtype.ext
  funext t
  change deriv (fun t : ℝ => ((pair η b (N * exp (t • M)) : ℝ) : ℂ)) t =
    ((pair η b (N * M * exp (t • M)) : ℝ) : ℂ)
  rw [mul_assoc]
  exact (((pair η b).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_exp_smul_const' M t).const_mul N)).ofReal_comp).deriv

lemma pow_lift (k : ℕ) : (D ^ k) (lift M η b 1) = lift M η b (M ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, D_lift, pow_succ]

/-- By the theorem of Cayley and Hamilton the function satisfies a linear differential equation of
the order `n`. -/
lemma equation : aeval D (M.map Complex.ofReal).charpoly (lift M η b 1) = 0 := by
  rw [show M.map Complex.ofReal = M.map (algebraMap ℝ ℂ) from rfl, Matrix.charpoly_map,
    aeval_eq_sum_range, natDegree_map]
  apply Subtype.ext
  funext t
  have ch := congrArg (fun N => ((pair η b (N * exp (t • M)) : ℝ) : ℂ)) M.aeval_self_charpoly
  simp only [aeval_eq_sum_range, Finset.sum_mul, map_sum, Complex.ofReal_sum, zero_mul, map_zero,
    Complex.ofReal_zero, Matrix.smul_mul, map_smul, smul_eq_mul, Complex.ofReal_mul] at ch
  refine Eq.trans ?_ ch
  change value t _ = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, pow_lift, coeff_map, map_sum, map_smul]
  rfl

/-- If all eigenvalues are real, the function is `Σⱼ pⱼ(t)e^{μⱼt}`, and the sum of the numbers
`deg pⱼ + 1` is at most `n`. -/
lemma shape (real : ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → z.im = 0) :
    ∃ (r : ℕ) (μ : Fin r → ℝ) (p : Fin r → ℝ[X]), orbit M η b = form μ p ∧
      ∑ j, weight' (p j) ≤ n := by
  classical
  set P := (M.map Complex.ofReal).charpoly with hP
  have mon : P.Monic := charpoly_monic _
  let R := P.roots.toFinset
  let e := R.equivFin.symm
  let z : Fin R.card → ℂ := fun i => e i
  let k : Fin R.card → ℕ := fun i => P.roots.count (z i)
  have inj : Function.Injective z := Subtype.val_injective.comp e.injective
  have sp := IsAlgClosed.splits P
  have fac : P = poly z k := by
    conv_lhs => rw [sp.eq_prod_roots_of_monic mon, Finset.prod_multiset_map_count]
    rw [poly, ← Finset.prod_coe_sort R]
    exact (e.prod_comp fun x : R => (X - C (x : ℂ)) ^ P.roots.count (x : ℂ)).symm
  have sum : ∑ i, k i = n := by
    have h1 : ∑ i, k i = P.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_coe_sort P.roots.toFinset]
      exact e.sum_comp fun x : R => P.roots.count (x : ℂ)
    rw [h1, ← sp.natDegree_eq_card_roots, hP, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have ker := equation M η b
  rw [← hP, fac, ← LinearMap.mem_ker, ← (functions z inj k).2,
    Submodule.mem_span_range_iff_exists_fun] at ker
  obtain ⟨c, hc⟩ := ker
  refine ⟨R.card, fun i => (z i).re, fun i => ∑ j : Fin (k i), C (c ⟨i, j⟩).re * X ^ (j : ℕ), ?_, ?_⟩
  · funext t
    have h := congrArg (fun u : smooth => (value t u).re) hc
    have re (i) : z i = ((z i).re : ℂ) := by
      refine Complex.ext rfl ((real (z i) ?_).trans (Complex.ofReal_im _).symm)
      exact (mem_roots'.mp (Multiset.mem_toFinset.mp (e i).2)).2
    rw [orbit_eq]
    refine Eq.trans (b := ((lift M η b 1).val t).re) rfl (h.symm.trans ?_)
    simp only [map_sum, map_smul, Complex.re_sum, form, eval_finsetSum, Finset.sum_mul]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (c ⟨i, j⟩ * (Complex.exp (z i * t) * (t : ℂ) ^ (j : ℕ))).re = _
    rw [re i, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.re_mul_ofReal]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Complex.ofReal_re]
    ring
  · refine (Finset.sum_le_sum fun i _ => ?_).trans_eq sum
    by_cases h : (∑ j : Fin (k i), C (c ⟨i, j⟩).re * X ^ (j : ℕ)) = 0
    · simp [weight', h]
    · rw [weight', ite_eq_right h]
      exact Nat.succ_le_of_lt ((natDegree_lt_iff_degree_lt h).mpr
        (degree_sum_fin_lt fun j => (c ⟨i, j⟩).re))

/-- Step 4. At most `n-1` real zeros. -/
theorem zeros (real : ∀ z : ℂ, (M.map Complex.ofReal).charpoly.IsRoot z → z.im = 0)
    (ne : ∃ t, orbit M η b t ≠ 0) (Z : Finset ℝ) (hZ : ∀ t ∈ Z, orbit M η b t = 0) :
    Z.card + 1 ≤ n := by
  obtain ⟨r, μ, p, e, le⟩ := shape M η b real
  rw [e] at ne hZ
  exact count μ n p le ne Z hZ

end Arche.Lessons.Control.ExpPoly
