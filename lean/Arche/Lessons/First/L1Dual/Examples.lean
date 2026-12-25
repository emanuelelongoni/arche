import Arche.Lessons.First.L1Dual.Functionals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Functionals: a false claim, samples of polynomials, dual vectors, and lamps
-/

namespace Arche.Lessons.First.L1Dual.Examples

open Module Submodule Functionals

universe u v

/-! ### Functionals without a common zero -/

section FalseClosed

variable (K : Type u) [Field K]

/-- `lin.dual.false-closed.witness`. `V` is the space `ℕ →₀ K` of the sequences with finitely many
nonzero entries, and `F` is the span of the functionals `a ↦ a i`. Only `0` is a common zero of
`F`, but the sum of all entries is not in `F`. If a space `F` of functionals has finite dimension
and `0` is its only common zero, then `F` contains every functional. -/
theorem false_closed :
    (∃ (p : ℕ → Dual K (ℕ →₀ K)) (F : Submodule K (Dual K (ℕ →₀ K))),
      (∀ i a, p i a = a i) ∧ F = span K (Set.range p) ∧
      (∀ a : ℕ →₀ K, (∀ f ∈ F, f a = 0) → a = 0) ∧
      (∃ s : Dual K (ℕ →₀ K), (∀ a, s a = ∑ i ∈ a.support, a i) ∧ s ∉ F) ∧
      F ≠ ⊤) ∧
    (∀ (V : Type v) [AddCommGroup V] [Module K V] (F : Submodule K (Dual K V)),
      FiniteDimensional K F → (∀ v : V, (∀ f ∈ F, f v = 0) → v = 0) → F = ⊤) := by
  constructor
  · let p : ℕ → Dual K (ℕ →₀ K) := fun i => FunLike.evalLinearMap K (ℕ →₀ K) i
    let s : Dual K (ℕ →₀ K) := Finsupp.lsum K fun _ => LinearMap.id
    have hs : s ∉ span K (Set.range p) := by
      intro hmem
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hmem
      -- All indices that occur are at most `n`.
      let n := c.support.sup id
      let e : ℕ →₀ K := Finsupp.single (n + 1) 1
      have h1 : s e = 1 := by
        change (Finsupp.single (n + 1) (1 : K)).sum (fun _ x => x) = 1
        exact Finsupp.sum_single_index rfl
      have h0 : ∀ i ≤ n, p i e = 0 := by
        intro i hi
        exact Finsupp.single_eq_of_ne (by omega)
      have h2 : s e = 0 := by
        rw [← hc, Finsupp.sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [LinearMap.smul_apply, h0 i (Finset.le_sup (f := id) hi), smul_zero]
      exact one_ne_zero (h1.symm.trans h2)
    refine ⟨p, span K (Set.range p), fun _ _ => rfl, rfl, ?_, ⟨s, fun _ => rfl, hs⟩, fun h => hs (h ▸ mem_top)⟩
    intro a ha
    ext i
    exact ha (p i) (subset_span ⟨i, rfl⟩)
  · intro V _ _ F _ h0
    -- Finitely many functionals that span `F`.
    obtain ⟨k, φ, hφ⟩ := (fg_iff_exists_fin_generating_family).1 ((Module.Finite.iff_fg).1 ‹_›)
    rw [eq_top_iff]
    intro f _
    have hzero : ∀ v : V, (∀ i, φ i v = 0) → f v = 0 := by
      intro v hv
      have hall : ∀ g ∈ F, g v = 0 := by
        intro g hg
        rw [← hφ] at hg
        obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hg
        simp [LinearMap.sum_apply, hv]
      rw [h0 v hall, map_zero]
    obtain ⟨c, rfl⟩ := (combination φ f).1 hzero
    exact F.sum_mem fun i _ => F.smul_mem _ (hφ ▸ subset_span ⟨i, rfl⟩)

end FalseClosed

/-! ### Samples of polynomials -/

section Samples

open Polynomial

variable {K : Type u} [Field K]

/-- The functional `p ↦ p(a)` on the polynomials of degree less than `n`. -/
noncomputable abbrev sample (n : ℕ) (a : K) : Dual K (degreeLT K n) := leval a ∘ₗ (degreeLT K n).subtype

/-- The first part of the example, for any field and any `n` different elements. -/
theorem samples {n : ℕ} (a : Fin n → K) (ha : Function.Injective a) :
    (∃ p : Fin n → degreeLT K n, ∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0) ∧
    LinearIndependent K (fun i => sample n (a i)) ∧
    finrank K (Dual K (degreeLT K n)) = n ∧
    span K (Set.range fun i => sample n (a i)) = ⊤ ∧
    ∀ f : Dual K (degreeLT K n), ∃ w : Fin n → K,
      (∀ p, f p = ∑ i, w i * (p : K[X]).eval (a i)) ∧
      (∀ w' : Fin n → K, (∀ p, f p = ∑ i, w' i * (p : K[X]).eval (a i)) → w' = w) ∧
      ∀ p : Fin n → degreeLT K n,
        (∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0) → ∀ j, w j = f (p j) := by
  -- The cited fact: values at different points can be prescribed.
  have hex : ∃ p : Fin n → degreeLT K n,
      ∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0 := by
    refine ⟨fun j => ⟨Lagrange.basis Finset.univ a j, ?_⟩, fun i j => ?_⟩
    · rw [mem_degreeLT, Lagrange.degree_basis ha.injOn (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
      have := j.pos
      exact_mod_cast Nat.sub_lt this one_pos
    · change (Lagrange.basis Finset.univ a j).eval (a i) = _
      split_ifs with h
      · rw [h]; exact Lagrange.eval_basis_self ha.injOn (Finset.mem_univ j)
      · exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ i)
  -- The value of a combination of samples at `p_j` is its coefficient.
  have hval : ∀ (c : Fin n → K) (p : Fin n → degreeLT K n),
      (∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0) →
      ∀ j, ∑ i, c i * (p j : K[X]).eval (a i) = c j := by
    intro c p hp j
    simp [hp]
  have happ : ∀ (c : Fin n → K) (p : degreeLT K n),
      (∑ i, c i • sample n (a i)) p = ∑ i, c i * (p : K[X]).eval (a i) := by
    intro c p
    simp [LinearMap.sum_apply]
  obtain ⟨p, hp⟩ := hex
  have hli : LinearIndependent K fun i => sample n (a i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [← hval c p hp j, ← happ, hc, LinearMap.zero_apply]
  have hdim : finrank K (Dual K (degreeLT K n)) = n := by
    rw [Subspace.dual_finrank_eq, (degreeLTEquiv K n).finrank_eq, finrank_fin_fun]
  have hfin : FiniteDimensional K (degreeLT K n) :=
    Module.Finite.equiv (degreeLTEquiv K n).symm
  have hspan : span K (Set.range fun i => sample n (a i)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [hdim, Fintype.card_fin])
  refine ⟨⟨p, hp⟩, hli, hdim, hspan, fun f => ?_⟩
  obtain ⟨w, hw⟩ := (mem_span_range_iff_exists_fun K).1 (hspan ▸ mem_top : f ∈ _)
  have hf : ∀ q, f q = ∑ i, w i * (q : K[X]).eval (a i) := fun q => by rw [← hw, happ]
  refine ⟨w, hf, fun w' hw' => funext fun j => ?_, fun q hq j => ?_⟩
  · rw [← hval w' p hp j, ← hw', hf, hval w p hp j]
  · rw [hf, hval w q hq j]

/-- The integral from `0` to `1` as a functional on the polynomials of degree less than `3`. -/
noncomputable def integral : Dual ℝ (degreeLT ℝ 3) where
  toFun p := ∫ x in (0 : ℝ)..1, (p : ℝ[X]).eval x
  map_add' p q := by
    simp only [Submodule.coe_add, eval_add]
    exact intervalIntegral.integral_add ((p : ℝ[X]).continuous.intervalIntegrable _ _)
      ((q : ℝ[X]).continuous.intervalIntegrable _ _)
  map_smul' r p := by
    simp only [Submodule.coe_smul, eval_smul, smul_eq_mul, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul _ _

/-- Testing with `1`, `x` and `x²` gives the three equations, and they have one solution. -/
theorem weights (w : Fin 3 → ℝ)
    (hw : ∀ p : degreeLT ℝ 3, integral p = ∑ i, w i * (p : ℝ[X]).eval (![0, 1 / 2, 1] i)) :
    (w 0 + w 1 + w 2 = 1 ∧ 1 / 2 * w 1 + w 2 = 1 / 2 ∧ 1 / 4 * w 1 + w 2 = 1 / 3) ∧
    w 0 = 1 / 6 ∧ w 1 = 2 / 3 ∧ w 2 = 1 / 6 := by
  have test : ∀ k : ℕ, k < 3 → (1 : ℝ) / (k + 1) = ∑ i, w i * (![0, 1 / 2, 1] i : ℝ) ^ k := by
    intro k hk
    have hm : (X ^ k : ℝ[X]) ∈ degreeLT ℝ 3 :=
      mem_degreeLT.2 ((degree_X_pow_le k).trans_lt (by exact_mod_cast hk))
    have h := hw ⟨X ^ k, hm⟩
    have hi : integral ⟨X ^ k, hm⟩ = 1 / (k + 1) := by
      change ∫ x in (0 : ℝ)..1, (X ^ k : ℝ[X]).eval x = _
      simp [integral_pow]
    rw [hi] at h
    simpa using h
  have h0 := test 0 (by norm_num)
  have h1 := test 1 (by norm_num)
  have h2 := test 2 (by norm_num)
  norm_num [Fin.sum_univ_three] at h0 h1 h2
  have e2 : w 1 = 2 / 3 := by linarith
  have e3 : w 2 = 1 / 6 := by linarith
  exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith, e2, e3⟩

/-- Simpson's rule for degree less than `3`, from the weights. -/
theorem simpson_two (p : degreeLT ℝ 3) :
    ∫ x in (0 : ℝ)..1, (p : ℝ[X]).eval x =
      ((p : ℝ[X]).eval 0 + 4 * (p : ℝ[X]).eval (1 / 2) + (p : ℝ[X]).eval 1) / 6 := by
  have ha : Function.Injective (![0, 1 / 2, 1] : Fin 3 → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num at h)
  obtain ⟨w, hw, -⟩ := (samples _ ha).2.2.2.2 integral
  obtain ⟨-, e0, e1, e2⟩ := weights w hw
  have h := hw p
  rw [Fin.sum_univ_three, e0, e1, e2] at h
  change ∫ x in (0 : ℝ)..1, (p : ℝ[X]).eval x = _ at h
  rw [h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Simpson's rule for degree at most `3`: both sides are `1/4` for `x³`. -/
theorem simpson (p : ℝ[X]) (hp : p.degree ≤ 3) :
    ∫ x in (0 : ℝ)..1, p.eval x = (p.eval 0 + 4 * p.eval (1 / 2) + p.eval 1) / 6 := by
  let c := p.coeff 3
  have hq : p - C c * X ^ 3 ∈ degreeLT ℝ 3 := by
    rw [mem_degreeLT, degree_lt_iff_coeff_zero]
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hm
    · simp [c]
    · have h1 : p.coeff m = 0 :=
        coeff_eq_zero_of_degree_lt (hp.trans_lt (by exact_mod_cast hm))
      rw [coeff_sub, h1, coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero, sub_zero]
  have h := simpson_two ⟨_, hq⟩
  have cube : ∫ x in (0 : ℝ)..1, c * x ^ 3 = c * (1 / 4) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have hint : ∫ x in (0 : ℝ)..1, (p - C c * X ^ 3).eval x =
      (∫ x in (0 : ℝ)..1, p.eval x) - c * (1 / 4) := by
    rw [← cube, ← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => c * x ^ 3).intervalIntegrable _ _)]
    simp
  change ∫ x in (0 : ℝ)..1, (p - C c * X ^ 3).eval x = _ at h
  rw [hint] at h
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X] at h
  linarith

/-- `lin.dual.eg-samples`. The samples at `n` different points are a basis of the functionals on
the polynomials of degree less than `n`, the weights of `f` are `f(p_j)`, and Simpson's rule is
the case of the integral with samples at `0`, `1/2`, `1`; it holds up to degree `3`. -/
theorem eg_samples :
    (∀ (K : Type u) [Field K] (n : ℕ) (a : Fin n → K), Function.Injective a →
      (∃ p : Fin n → degreeLT K n, ∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0) ∧
      LinearIndependent K (fun i => sample n (a i)) ∧
      finrank K (Dual K (degreeLT K n)) = n ∧
      span K (Set.range fun i => sample n (a i)) = ⊤ ∧
      ∀ f : Dual K (degreeLT K n), ∃ w : Fin n → K,
        (∀ p, f p = ∑ i, w i * (p : K[X]).eval (a i)) ∧
        (∀ w' : Fin n → K, (∀ p, f p = ∑ i, w' i * (p : K[X]).eval (a i)) → w' = w) ∧
        ∀ p : Fin n → degreeLT K n,
          (∀ i j, (p j : K[X]).eval (a i) = if i = j then 1 else 0) → ∀ j, w j = f (p j)) ∧
    (∀ w : Fin 3 → ℝ,
      (∀ p : ℝ[X], p.degree < 3 → ∫ x in (0 : ℝ)..1, p.eval x =
        w 0 * p.eval 0 + w 1 * p.eval (1 / 2) + w 2 * p.eval 1) →
      (w 0 + w 1 + w 2 = 1 ∧ 1 / 2 * w 1 + w 2 = 1 / 2 ∧ 1 / 4 * w 1 + w 2 = 1 / 3) ∧
      w 0 = 1 / 6 ∧ w 1 = 2 / 3 ∧ w 2 = 1 / 6) ∧
    (∫ x in (0 : ℝ)..1, x ^ 3 = 1 / 4) ∧
    ((0 : ℝ) ^ 3 + 4 * (1 / 2) ^ 3 + 1 ^ 3) / 6 = 1 / 4 ∧
    (∀ p : ℝ[X], p.degree ≤ 3 →
      ∫ x in (0 : ℝ)..1, p.eval x = (p.eval 0 + 4 * p.eval (1 / 2) + p.eval 1) / 6) := by
  refine ⟨fun K _ n a ha => samples a ha, fun w hw => weights w fun p => ?_, ?_, by norm_num,
    simpson⟩
  · rw [Fin.sum_univ_three]
    exact hw p (mem_degreeLT.1 p.2)
  · rw [integral_pow]; norm_num

end Samples

/-! ### The dual vectors of `(1, 0)` and `(t, 1)` -/

section TwoReadings

variable (K : Type u) [Field K]

/-- `x.lin.dual.two-readings.solution`. (a) `(1,0)` and `(t,1)` form a basis with dual vectors
`x - t y` and `y`. (b) The first dual vector changes with `t`, the second does not; their kernels
are the lines spanned by `(t,1)` and by `(1,0)`. (c) No functional is the dual vector of `(1,0)` in
every basis that contains it, so no rule gives each nonzero vector its dual vector. -/
theorem two_readings :
    (∀ (t : K) (p : K × K),
      p = (p.1 - t * p.2) • ((1, 0) : K × K) + p.2 • ((t, 1) : K × K) ∧
      ∀ a₁ a₂ : K, p = a₁ • ((1, 0) : K × K) + a₂ • ((t, 1) : K × K) →
        a₁ = p.1 - t * p.2 ∧ a₂ = p.2) ∧
    (∃ B : K → Basis (Fin 2) K (K × K), ∀ t,
      B t 0 = (1, 0) ∧ B t 1 = (t, 1) ∧
      (∀ p, (B t).coord 0 p = p.1 - t * p.2) ∧ (∀ p, (B t).coord 1 p = p.2) ∧
      LinearMap.ker ((B t).coord 0) = span K {(t, 1)} ∧
      LinearMap.ker ((B t).coord 1) = span K {(1, 0)} ∧
      (∀ t', (B t).coord 0 = (B t').coord 0 → t = t') ∧
      (∀ t', (B t).coord 1 = (B t').coord 1)) ∧
    (¬ ∃ φ : Dual K (K × K), ∀ (B : Basis (Fin 2) K (K × K)) (i : Fin 2),
      B i = (1, 0) → B.coord i = φ) ∧
    (¬ ∃ rule : {v : K × K // v ≠ 0} → Dual K (K × K),
      ∀ (B : Basis (Fin 2) K (K × K)) (i : Fin 2), rule ⟨B i, B.ne_zero i⟩ = B.coord i) := by
  -- Step 1.
  have one : ∀ (t : K) (p : K × K),
      p = (p.1 - t * p.2) • ((1, 0) : K × K) + p.2 • ((t, 1) : K × K) ∧
      ∀ a₁ a₂ : K, p = a₁ • ((1, 0) : K × K) + a₂ • ((t, 1) : K × K) →
        a₁ = p.1 - t * p.2 ∧ a₂ = p.2 := by
    intro t p
    constructor
    · ext <;> simp [mul_comm]
    · rintro a₁ a₂ rfl
      constructor <;> simp [mul_comm]
  let E : K → ((K × K) ≃ₗ[K] (Fin 2 → K)) := fun t =>
    { toFun := fun p => ![p.1 - t * p.2, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp; ring
      invFun := fun c => c 0 • ((1, 0) : K × K) + c 1 • ((t, 1) : K × K)
      left_inv := fun p => ((one t p).1).symm
      right_inv := fun c => by
        obtain ⟨h1, h2⟩ := (one t _).2 (c 0) (c 1) rfl
        ext i
        fin_cases i
        · exact h1.symm
        · exact h2.symm }
  let B : K → Basis (Fin 2) K (K × K) := fun t => Basis.ofEquivFun (E t)
  have hB : ∀ (t : K) (i : Fin 2),
      B t i = (Pi.single i (1 : K) : Fin 2 → K) 0 • ((1, 0) : K × K) +
        (Pi.single i (1 : K) : Fin 2 → K) 1 • ((t, 1) : K × K) := by
    intro t i
    rw [Basis.coe_ofEquivFun]; rfl
  have b0 : ∀ t, B t 0 = (1, 0) := fun t => by rw [hB]; simp
  have b1 : ∀ t, B t 1 = (t, 1) := fun t => by rw [hB]; simp
  have c0 : ∀ t p, (B t).coord 0 p = p.1 - t * p.2 := fun _ _ => rfl
  have c1 : ∀ t p, (B t).coord 1 p = p.2 := fun _ _ => rfl
  have differ : ∀ t t', (B t).coord 0 = (B t').coord 0 → t = t' := by
    intro t t' h
    have := LinearMap.congr_fun h ((0, 1) : K × K)
    rw [c0, c0] at this
    simpa using this
  -- Step 3.
  have three : ¬ ∃ φ : Dual K (K × K), ∀ (B : Basis (Fin 2) K (K × K)) (i : Fin 2),
      B i = (1, 0) → B.coord i = φ := by
    rintro ⟨φ, h⟩
    exact zero_ne_one (differ 0 1 ((h (B 0) 0 (b0 0)).trans (h (B 1) 0 (b0 1)).symm))
  refine ⟨one, ⟨B, fun t => ⟨b0 t, b1 t, c0 t, c1 t, ?_, ?_, differ t, fun _ => rfl⟩⟩, three, ?_⟩
  · -- Step 2, the kernels.
    ext p
    rw [LinearMap.mem_ker, c0, mem_span_singleton]
    constructor
    · intro h
      refine ⟨p.2, ?_⟩
      have := (one t p).1
      rw [h, zero_smul, zero_add] at this
      exact this.symm
    · rintro ⟨r, rfl⟩
      simp [mul_comm]
  · ext p
    rw [LinearMap.mem_ker, c1, mem_span_singleton]
    constructor
    · intro h
      refine ⟨p.1, ?_⟩
      ext <;> simp [h]
    · rintro ⟨r, rfl⟩
      simp
  · rintro ⟨rule, h⟩
    refine three ⟨rule ⟨(1, 0), by simp⟩, fun B i hi => ?_⟩
    rw [← h B i]
    congr 1
    exact Subtype.ext hi

end TwoReadings

/-! ### Lamps and buttons -/

section Lights

open Matrix

/-- The cited fact `lin.systems.obstruction`, in the direction that is used. -/
theorem solvable {K : Type u} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (h : ∀ y : Fin m → K, y ᵥ* A = 0 → y ⬝ᵥ b = 0) : ∃ x, A *ᵥ x = b := by
  by_contra hno
  obtain ⟨f, hf, h1⟩ := separate_one (LinearMap.range A.mulVecLin) b hno
  let y : Fin m → K := (dotProductEquiv K (Fin m)).symm f
  have hy : ∀ w, y ⬝ᵥ w = f w := fun w =>
    LinearMap.congr_fun ((dotProductEquiv K (Fin m)).apply_symm_apply f) w
  have hA : y ᵥ* A = 0 := by
    refine dotProduct_eq_zero _ fun x => ?_
    rw [← dotProduct_mulVec, hy]
    exact hf _ ⟨x, rfl⟩
  exact one_ne_zero (h1.symm.trans ((hy b).symm.trans (h y hA)))

variable {n : ℕ} (N : SimpleGraph (Fin n)) [DecidableRel N.Adj]

/-- Pressing button `j` switches lamp `j` and its neighbours. -/
def press (j : Fin n) (σ : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j ∨ N.Adj j i then !σ i else σ i

/-- The lamps after pressing the buttons of a list in this order; at the beginning all are off. -/
def after (l : List (Fin n)) : Fin n → Bool := l.foldl (fun σ j => press N j σ) fun _ => false

/-- The entry at `(i, j)` is `1` if button `j` switches lamp `i`, and `0` otherwise. -/
def switches : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i = j ∨ N.Adj j i then 1 else 0

/-- Lamp `i` is on in the end exactly if it was switched an odd number of times. -/
theorem state (l : List (Fin n)) (i : Fin n) :
    ((after N l i).toNat : ZMod 2) =
      ∑ j, switches N i j * (l.count j : ZMod 2) := by
  have gen : ∀ (l : List (Fin n)) (σ : Fin n → Bool),
      ((l.foldl (fun σ j => press N j σ) σ i).toNat : ZMod 2) =
        ((σ i).toNat : ZMod 2) + ∑ j, switches N i j * (l.count j : ZMod 2) := by
    intro l
    induction l with
    | nil =>
      intro σ
      simp only [List.foldl_nil, List.count_nil, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
        add_zero]
    | cons k l ih =>
      intro σ
      rw [List.foldl_cons, ih]
      have hsum : ∑ j, switches N i j * ((k :: l).count j : ZMod 2) =
          ∑ j, switches N i j * (l.count j : ZMod 2) + switches N i k := by
        simp [List.count_cons, mul_add, Finset.sum_add_distrib]
      have hone : ((press N k σ i).toNat : ZMod 2) =
          ((σ i).toNat : ZMod 2) + switches N i k := by
        unfold press switches
        rw [Matrix.of_apply]
        by_cases h : i = k ∨ N.Adj k i
        · simp only [h, ite_true]
          cases σ i <;> decide
        · simp only [h, ite_false, add_zero]
      rw [hsum, hone]
      ring
  simpa [after] using gen l fun _ => false

/-- Step 2. A combination of the equations that gives zero has an even number of members. -/
theorem even_members (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hs : ∀ i j, A i j = A j i)
    (hd : ∀ i, A i i = 1) (y : Fin n → ZMod 2) (hy : y ᵥ* A = 0) : ∑ i, y i = 0 := by
  -- The double sum is zero, column by column.
  have h0 : ∑ q : Fin n × Fin n, y q.1 * A q.1 q.2 * y q.2 = 0 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_eq_zero fun j _ => ?_
    change ∑ i, y i * A i j * y j = 0
    rw [← Finset.sum_mul]
    have : ∑ i, y i * A i j = 0 := congrFun hy j
    rw [this, zero_mul]
  -- The terms at `(i, j)` and `(j, i)` cancel for `i ≠ j`.
  have hoff : ∑ q : Fin n × Fin n with q.1 ≠ q.2, y q.1 * A q.1 q.2 * y q.2 = 0 := by
    refine Finset.sum_involution (fun q _ => q.swap) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ _
      change y i * A i j * y j + y j * A j i * y i = 0
      rw [hs j i, show y j * A i j * y i = y i * A i j * y j by ring]
      exact CharTwo.add_self_eq_zero _
    · rintro ⟨i, j⟩ h _ he
      exact (Finset.mem_filter.1 h).2 (congrArg Prod.snd he)
    · rintro ⟨i, j⟩ h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2.symm⟩
    · rintro ⟨i, j⟩ _
      rfl
  -- What remains is the diagonal.
  have hdiag : ∑ q : Fin n × Fin n with ¬ q.1 ≠ q.2, y q.1 * A q.1 q.2 * y q.2 =
      ∑ i, y i * A i i * y i := by
    refine Finset.sum_bij' (fun q _ => q.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intros; simp
    · rintro ⟨i, j⟩ h
      have : i = j := by simpa using h
      subst this; rfl
    · intros; rfl
    · rintro ⟨i, j⟩ h
      have : i = j := by simpa using h
      subst this; rfl
  have hsq : ∀ c : ZMod 2, c * 1 * c = c := by decide
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin n × Fin n => q.1 ≠ q.2),
    hoff, zero_add, hdiag] at h0
  simpa only [hd, hsq] using h0

/-- `x.lin.dual.lights.solution`. The neighbours form a graph on `n` lamps. (a) The matrix is
symmetric with ones on the diagonal; after any list of presses all lamps are on exactly if the
numbers of presses modulo `2` solve `A x = u`, in particular if each button with `x_j = 1` is
pressed once, in any order. (b) The system has a solution, and all lamps can be switched on. -/
theorem lights :
    (∀ i j, switches N i j = switches N j i) ∧ (∀ i, switches N i i = 1) ∧
    (∀ l : List (Fin n), (∀ i, after N l i = true) ↔
      switches N *ᵥ (fun j => (l.count j : ZMod 2)) = fun _ => 1) ∧
    (∀ (x : Fin n → ZMod 2) (l : List (Fin n)), l.Nodup → (∀ j, j ∈ l ↔ x j = 1) →
      ((∀ i, after N l i = true) ↔ switches N *ᵥ x = fun _ => 1)) ∧
    (∃ x, switches N *ᵥ x = fun _ => 1) ∧
    ∃ l : List (Fin n), ∀ i, after N l i = true := by
  have hs : ∀ i j, switches N i j = switches N j i := by
    intro i j
    simp only [switches, Matrix.of_apply, N.adj_comm j i, eq_comm (a := i) (b := j)]
  have hd : ∀ i, switches N i i = 1 := fun i => by simp [switches]
  -- Step 1.
  have one : ∀ l : List (Fin n), (∀ i, after N l i = true) ↔
      switches N *ᵥ (fun j => (l.count j : ZMod 2)) = fun _ => 1 := by
    intro l
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    change _ ↔ ∑ j, switches N i j * (l.count j : ZMod 2) = 1
    rw [← state]
    cases after N l i <;> simp
  have once : ∀ (x : Fin n → ZMod 2) (l : List (Fin n)), l.Nodup → (∀ j, j ∈ l ↔ x j = 1) →
      ((∀ i, after N l i = true) ↔ switches N *ᵥ x = fun _ => 1) := by
    intro x l hl hx
    have : (fun j => (l.count j : ZMod 2)) = x := by
      funext j
      have two : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
      by_cases h : j ∈ l
      · rw [List.count_eq_one_of_mem hl h, (hx j).1 h, Nat.cast_one]
      · rw [List.count_eq_zero_of_not_mem h, two _ (fun e => h ((hx j).2 e)), Nat.cast_zero]
    rw [one, this]
  -- Step 3.
  obtain ⟨x, hx⟩ : ∃ x, switches N *ᵥ x = fun _ => 1 := by
    refine solvable _ _ fun y hy => ?_
    have := even_members _ hs hd y hy
    simpa [dotProduct] using this
  refine ⟨hs, hd, one, once, ⟨x, hx⟩, (Finset.univ.filter fun j => x j = 1).toList, ?_⟩
  exact (once x _ (Finset.nodup_toList _) (by simp)).2 hx

end Lights

end Arche.Lessons.First.L1Dual.Examples
