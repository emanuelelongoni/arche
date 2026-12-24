import Arche.Lessons.CombExpanders.Shared

/-! The small graph `H_{q,k}` (comb.expanders.base) and its smallest odd case
(comb.expanders.eg-nine). -/

open Finset Polynomial
namespace Arche.Lessons.CombExpanders.Base
set_option linter.unusedSectionVars false

/-- The vector `(1, x, …, x ^ k)`. -/
def powers {q : ℕ} (k : ℕ) (x : ZMod q) : Fin (k + 1) → ZMod q := fun j => x ^ (j : ℕ)

/-- Step 1: `ρ(a, (x, y)) = (a + y (1, x, …, x ^ k), (x, -y))` is a labelled graph. -/
def base (q k : ℕ) : LGraph (Fin (k + 1) → ZMod q) (ZMod q × ZMod q) where
  rho p := (p.1 + p.2.2 • powers k p.2.1, (p.2.1, -p.2.2))
  inv p := by simp

variable {q k : ℕ} [Fact q.Prime]

/-- The character `χ_c(a) = ζ ^ (c_0 a_0 + ⋯ + c_k a_k)`. -/
noncomputable def χ (c a : Fin (k + 1) → ZMod q) : ℂ := ζ (∑ j, a j * c j)

lemma ζ_prod (g : Fin (k + 1) → ZMod q) : ζ (∑ j, g j) = ∏ j, ζ (g j) := by
  classical
  induction (univ : Finset (Fin (k + 1))) using Finset.induction_on with
  | empty => simp [ζ]
  | insert a s h ih => rw [sum_insert h, prod_insert h, ζ_add, ih]

lemma χ_mul (c d a : Fin (k + 1) → ZMod q) :
    χ c a * star (χ d a) = ∏ j, ζ (a j * (c j - d j)) := by
  rw [χ, χ, ζ_star, ← ζ_add, ← ζ_prod]
  congr 1
  rw [← sub_eq_add_neg, ← sum_sub_distrib]
  simp only [mul_sub]

lemma χ_sum (c d : Fin (k + 1) → ZMod q) :
    ∑ a, χ c a * star (χ d a) = ∏ j, ∑ t, ζ (t * (c j - d j)) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun a _ => χ_mul c d a

/-- Step 2, first half: the characters are an orthogonal basis. -/
lemma χ_basis : LinearIndependent ℂ (χ (q := q) (k := k)) ∧
    ∀ f : (Fin (k + 1) → ZMod q) → ℂ, (∀ c, ∑ v, f v * star (χ c v) = 0) → f = 0 := by
  refine complete χ rfl (fun c => ?_) fun c d ne => ?_
  · rw [χ_sum, prod_ne_zero_iff]
    intro j _
    rw [sub_self, ζ_sum, ite_eq_left rfl]
    exact_mod_cast (Fact.out : q.Prime).ne_zero
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    rw [χ_sum]
    exact prod_eq_zero (mem_univ j) (by rw [ζ_sum, ite_eq_right (sub_ne_zero.2 hj)])

/-- `p_c(x) = c_0 + c_1 x + ⋯ + c_k x ^ k`. -/
noncomputable def p (c : Fin (k + 1) → ZMod q) : (ZMod q)[X] := ∑ j, C (c j) * X ^ (j : ℕ)

lemma p_eval (c : Fin (k + 1) → ZMod q) (x : ZMod q) : (p c).eval x = ∑ j, c j * x ^ (j : ℕ) := by
  simp [p, eval_finsetSum]

/-- The number of the zeros of `p_c`. -/
def zeros (c : Fin (k + 1) → ZMod q) : ℕ := #{x : ZMod q | ∑ j, c j * x ^ (j : ℕ) = 0}

/-- Steps 2 and 3: `χ_c` is an eigenvector, and its eigenvalue is `1/q` times the number of the
zeros of `p_c`. -/
lemma eigen (c : Fin (k + 1) → ZMod q) :
    (base q k).MC (χ c) = (((zeros c : ℝ) / q : ℝ) : ℂ) • χ c := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  ext a
  have shift (x y : ZMod q) :
      χ c (a + y • powers k x) = χ c a * ζ (y * ∑ j, c j * x ^ (j : ℕ)) := by
    rw [χ, χ, ← ζ_add, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [powers, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [LGraph.MC, base, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, shift,
    ← mul_sum, ζ_sum, Pi.smul_apply, smul_eq_mul, Fintype.card_prod, ZMod.card]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  push_cast [zeros]
  field_simp

/-- A polynomial `p_c ≠ 0` has at most `k` zeros. -/
lemma zeros_le {c : Fin (k + 1) → ZMod q} (hc : c ≠ 0) : zeros c ≤ k := by
  have coef (j : Fin (k + 1)) : (p c).coeff j = c j := by
    simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single j (fun i _ h => by simp [Fin.val_ne_of_ne h.symm]) (by simp)]
    simp
  have h0 : p c ≠ 0 := fun h => hc (by ext j; rw [← coef j, h]; simp)
  have deg : (p c).natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine (card_le_card (t := (p c).roots.toFinset) fun x hx => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans deg))
  rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, p_eval]
  simpa using hx

/-- comb.expanders.base.proof -/
theorem base_gap :
    (∀ (a : Fin (k + 1) → ZMod q) (x y : ZMod q), (base q k).rho (a, (x, y)) =
      (a + y • (fun j : Fin (k + 1) => x ^ (j : ℕ)), (x, -y))) ∧
    (∀ p, (base q k).rho ((base q k).rho p) = p) ∧
    Fintype.card (ZMod q × ZMod q) = q ^ 2 ∧
    Fintype.card (Fin (k + 1) → ZMod q) = q ^ (k + 1) ∧
    (base q k).lam ≤ k / q := by
  refine ⟨fun _ _ _ => rfl, (base q k).inv, by simp [ZMod.card, sq], by simp [ZMod.card], ?_⟩
  -- The eigenvalues of `M` on the functions with the sum `0` are the `μ_c` with `c ≠ 0`.
  obtain ⟨⟨μ, f, h0, hf, e, h⟩, -⟩ := lam_eigen (base q k)
  obtain ⟨c, rfl, hc⟩ := eigen_of_complete (base q k) χ_basis.2 eigen hf e
  have c0 : c ≠ 0 := by
    rintro rfl
    refine hc ?_
    have : ∀ v : Fin (k + 1) → ZMod q, χ 0 v = 1 := fun v => by simp [χ, ζ]
    simp only [this, star_one, mul_one]
    exact_mod_cast h0
  rw [← h, abs_of_nonneg (by positivity)]
  gcongr
  exact zeros_le c0

/-! ### Nine points -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- comb.expanders.eg-nine -/
theorem nine : let G := base 3 1
    Fintype.card (Fin 2 → ZMod 3) = 9 ∧
    (∀ a x y, (G.rho (a, (x, y))).1 = a + y • ![1, x]) ∧
    -- for `y = 0` the edges lead from `a` to itself, and only then
    (∀ a x y, (G.rho (a, (x, y))).1 = a ↔ y = 0) ∧
    -- the edges with `y ≠ 0` lead to six different points, not to `a ± (0, 1)`
    (∀ a, #{b | b ≠ a ∧ ∃ i, (G.rho (a, i)).1 = b} = 6) ∧
    (∀ a i, (G.rho (a, i)).1 ≠ a + ![0, 1] ∧ (G.rho (a, i)).1 ≠ a + ![0, 2]) ∧
    -- a basis of eigenvectors, with the eigenvalues `1` once, `1/3` six times, `0` twice
    (∃ (b : Module.Basis (Fin 2 → ZMod 3) ℂ ((Fin 2 → ZMod 3) → ℂ)) (μ : (Fin 2 → ZMod 3) → ℝ),
      (∀ c, G.MC (b c) = (μ c : ℂ) • b c) ∧ #{c | μ c = 1} = 1 ∧ #{c | μ c = 1 / 3} = 6 ∧
      #{c | μ c = 0} = 2 ∧ ∑ c, μ c = 3) ∧
    LinearMap.trace ℝ _ G.M = 3 ∧ (∀ a, #{i | (G.rho (a, i)).1 = a} = 3) ∧
    G.lam = 1 / 3 := by
  intro G
  have z : ∀ c : Fin 2 → ZMod 3, zeros c = if c = 0 then 3 else if c 1 = 0 then 0 else 1 := by
    decide
  have loops : ∀ a, #{i | (G.rho (a, i)).1 = a} = 3 := by decide
  refine ⟨by simp [ZMod.card], fun a x y => ?_, by decide, by decide, by decide, ?_, ?_, loops, ?_⟩
  · simp only [G, base]; congr 2; ext j; fin_cases j <;> simp [powers]
  · have li := (χ_basis (q := 3) (k := 1)).1
    refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ li (by simp), fun c => (zeros c : ℝ) / 3,
      fun c => ?_, ?_, ?_, ?_, ?_⟩
    · simpa using eigen (q := 3) (k := 1) c
    · have : ∀ c : Fin 2 → ZMod 3, (zeros c : ℝ) / 3 = 1 ↔ zeros c = 3 := fun c => by
        rw [div_eq_one_iff_eq (by norm_num)]; norm_cast
      simp only [this]; decide
    · have : ∀ c : Fin 2 → ZMod 3, (zeros c : ℝ) / 3 = 1 / 3 ↔ zeros c = 1 := fun c => by
        rw [div_left_inj₀ (by norm_num)]; norm_cast
      simp only [this]; decide
    · have : ∀ c : Fin 2 → ZMod 3, (zeros c : ℝ) / 3 = 0 ↔ zeros c = 0 := fun c => by simp
      simp only [this]; decide
    · have : ∑ c : Fin 2 → ZMod 3, zeros c = 9 := by decide
      rw [← sum_div, ← Nat.cast_sum, this]; norm_num
  · have d (a) : G.M (Pi.single a 1) a = 1 / 3 := by
      have : ∑ i, (Pi.single a 1 : _ → ℝ) (G.rho (a, i)).1 = 3 := by
        simp only [Pi.single_apply, sum_boole, loops]; norm_num
      simp only [LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, this]
      simp [ZMod.card]; norm_num
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ _), Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, d]
    simp [ZMod.card]; norm_num
  · refine le_antisymm (by simpa using (base_gap (q := 3) (k := 1)).2.2.2.2) ?_
    -- a function of the second coordinate is an eigenvector for `1/3`
    let g : ZMod 3 → ℤ := ![1, -1, 0]
    let f : (Fin 2 → ZMod 3) → ℝ := fun a => g (a 1)
    have key : ∀ a : Fin 2 → ZMod 3, ∑ i, g ((G.rho (a, i)).1 1) = 3 * g (a 1) := by decide
    have := (lam_eigen G).2 (1 / 3) f ?_ ?_ ?_
    · rwa [abs_of_pos (by norm_num)] at this
    · have : ∑ a : Fin 2 → ZMod 3, g (a 1) = 0 := by decide
      simp only [f]; exact_mod_cast this
    · intro h
      have := congrFun h 0
      simp [f, g] at this
    · ext a
      have : ∑ i, f (G.rho (a, i)).1 = 3 * f a := by
        simp only [f]; exact_mod_cast key a
      simp only [LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, this]
      simp [ZMod.card]; ring

end Arche.Lessons.CombExpanders.Base
