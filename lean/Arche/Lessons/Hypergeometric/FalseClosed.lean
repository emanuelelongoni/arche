import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Defs
import Arche.Lessons.Hypergeometric.Finite

namespace Arche.Lessons.Hypergeometric.FalseClosed
open Finset Filter Topology Polynomial Defs Apery

/-- The sum over a product of powers of the two binomial coefficients. -/
def S (e f n : ℕ) : ℕ := ∑ k ∈ range (n + 1), n.choose k ^ e * (n + k).choose k ^ f

/-- Homogeneous linear equations with rational coefficients that have a complex solution other
than 0 have a rational one. A rational linear map from `ℂ` to `ℚ` is applied to the solution. -/
lemma rational_solution {ι m : Type*} [Fintype m] (M : ι → m → ℚ) (v : m → ℂ) (hv : v ≠ 0)
    (sol : ∀ i, ∑ j, (M i j : ℂ) * v j = 0) :
    ∃ w : m → ℚ, w ≠ 0 ∧ ∀ i, ∑ j, M i j * w j = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨g, hg⟩ : ∃ g : ℂ →ₗ[ℚ] ℚ, g (v j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ (v j)).mp h)
  refine ⟨fun j => g (v j), fun h => hg (congrFun h j), fun i => ?_⟩
  have := congrArg g (sol i)
  rw [map_sum, map_zero] at this
  rw [← this]
  refine sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1

/-- The rational function over `ℂ` is replaced by one with rational coefficients. -/
lemma descend {a : ℕ → ℚ} {p q : ℂ[X]} (hq : q ≠ 0)
    (eq : ∀ᶠ n : ℕ in atTop, p.eval (n : ℂ) - (a n : ℂ) * q.eval (n : ℂ) = 0) :
    ∃ p₁ q₁ : ℚ[X], q₁ ≠ 0 ∧ ∀ᶠ n : ℕ in atTop, a n = p₁.eval (n : ℚ) / q₁.eval (n : ℚ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eq
  set d := max p.natDegree q.natDegree
  let M : {n // N ≤ n} → (Fin (d + 1) ⊕ Fin (d + 1)) → ℚ := fun n =>
    Sum.elim (fun i => (n.1 : ℚ) ^ (i : ℕ)) (fun i => -(a n.1) * (n.1 : ℚ) ^ (i : ℕ))
  let v : (Fin (d + 1) ⊕ Fin (d + 1)) → ℂ :=
    Sum.elim (fun i => p.coeff i) (fun i => q.coeff i)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h (Sum.inr ⟨q.natDegree, by omega⟩)
    exact hq (leadingCoeff_eq_zero.mp this)
  have ev : ∀ (s : ℂ[X]), s.natDegree < d + 1 → ∀ x : ℂ,
      s.eval x = ∑ i : Fin (d + 1), s.coeff i * x ^ (i : ℕ) := fun s hs x => by
    rw [eval_eq_sum_range' hs, Finset.sum_range]
  obtain ⟨w, hw, sol⟩ := rational_solution M v hv (by
    rintro ⟨n, hn⟩
    have := hN n hn
    rw [ev p (by omega), ev q (by omega), mul_sum] at this
    rw [Fintype.sum_sum_type]
    simp only [M, v, Sum.elim_inl, Sum.elim_inr]
    rw [← this, sub_eq_add_neg, ← sum_neg_distrib]
    push_cast
    congr 1 <;> exact sum_congr rfl fun i _ => by ring)
  let pol : (Fin (d + 1) → ℚ) → ℚ[X] := fun u => ∑ i : Fin (d + 1), C (u i) * X ^ (i : ℕ)
  have evp : ∀ u (x : ℚ), (pol u).eval x = ∑ i : Fin (d + 1), u i * x ^ (i : ℕ) := fun u x => by
    simp [pol, eval_finsetSum]
  have zero : ∀ u, pol u = 0 → u = 0 := by
    intro u hu
    funext i
    have := congrArg (fun s : ℚ[X] => s.coeff (i : ℕ)) hu
    simpa [pol, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  set p₁ := pol fun i => w (Sum.inl i)
  set q₁ := pol fun i => w (Sum.inr i)
  have solved : ∀ n, N ≤ n → p₁.eval (n : ℚ) = a n * q₁.eval (n : ℚ) := by
    intro n hn
    have := sol ⟨n, hn⟩
    rw [Fintype.sum_sum_type] at this
    simp only [M, Sum.elim_inl, Sum.elim_inr] at this
    rw [evp, evp, mul_sum, ← sub_eq_zero, ← this, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  -- if `q₁ = 0`, then `p₁` has the value 0 at all large `n`
  have hq₁ : q₁ ≠ 0 := by
    intro h
    have hp : p₁ = 0 := by
      by_contra hp
      obtain ⟨n, h1, h2⟩ := ((ev_ne hp).and (eventually_ge_atTop N)).exists
      exact h1 (by rw [solved n h2, h]; simp)
    refine hw (funext fun j => ?_)
    rcases j with i | i
    · exact congrFun (zero _ hp) i
    · exact congrFun (zero _ h) i
  refine ⟨p₁, q₁, hq₁, ?_⟩
  filter_upwards [ev_ne hq₁, eventually_ge_atTop N] with n h1 h2
  rw [solved n h2, mul_div_cancel_right₀ _ h1]

/-- A finite limit of a rational function with rational coefficients is a rational number. -/
lemma limit_rational {p q : ℚ[X]} (hq : q ≠ 0) {L : ℝ}
    (lim : Tendsto (fun n : ℕ => ((p.eval (n : ℚ) / q.eval (n : ℚ) : ℚ) : ℝ)) atTop (𝓝 L)) :
    ∃ x : ℚ, L = x := by
  let i := algebraMap ℚ ℝ
  have inj : Function.Injective i := i.injective
  have form : ∀ n : ℕ, ((p.eval (n : ℚ) / q.eval (n : ℚ) : ℚ) : ℝ) =
      (p.map i).eval (n : ℝ) / (q.map i).eval (n : ℝ) := by
    intro n
    have : ∀ s : ℚ[X], ((s.eval (n : ℚ) : ℚ) : ℝ) = (s.map i).eval (n : ℝ) := fun s => by
      have := eval_natCast_map i s n
      rw [this]; rfl
    push_cast
    rw [this, this]
  simp only [form] at lim
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hQ : q.map i ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hq
  rcases lt_trichotomy (p.map i).degree (q.map i).degree with h | h | h
  · exact ⟨0, by
      simpa using tendsto_nhds_unique lim ((isLittleO_atTop_of_degree_lt _ _ h).tendsto_div_nhds_zero.comp cast)⟩
  · refine ⟨p.leadingCoeff / q.leadingCoeff, ?_⟩
    have := tendsto_nhds_unique lim ((div_tendsto_atTop_leadingCoeff_div_of_degree_eq h).comp cast)
    rw [this, leadingCoeff_map, leadingCoeff_map]; push_cast; rfl
  · exact absurd lim.abs
      (not_tendsto_nhds_of_tendsto_atTop
        ((abs_div_tendsto_atTop_atTop_of_degree_gt h hQ).comp cast) _)

lemma lam_irrational (x : ℚ) : Finite.lam ≠ x := by
  intro h
  refine irrational_sqrt_two ⟨(x - 17) / 12, ?_⟩
  push_cast; rw [← h, Finite.lam]; ring

/-- Apéry's numbers are not a hypergeometric term over `ℂ`. -/
theorem apery_not_term : ¬ IsTerm fun n => (S 2 2 n : ℂ) := by
  rintro ⟨-, r, hr⟩
  have same : ∀ n, (S 2 2 n : ℤ) = A n := fun n => by simp [S, A]
  have cast : ∀ n, (S 2 2 n : ℝ) = A n := fun n => by exact_mod_cast same n
  have pos : ∀ n, 0 < S 2 2 n := fun n => by
    have := Finite.A_pos n
    rw [← cast] at this
    exact_mod_cast this
  obtain ⟨p₁, q₁, hq₁, h⟩ := descend (a := fun n => (S 2 2 (n + 1) : ℚ) / S 2 2 n)
    (p := r.num) r.denom_ne_zero (by
      filter_upwards [hr, ev_ne r.denom_ne_zero] with n h1 h2
      have h3 : (S 2 2 n : ℂ) ≠ 0 := by exact_mod_cast (pos n).ne'
      rw [Defs.val] at h1
      push_cast
      rw [h1]; field_simp; ring)
  have lim : Tendsto (fun n : ℕ => ((p₁.eval (n : ℚ) / q₁.eval (n : ℚ) : ℚ) : ℝ)) atTop
      (𝓝 Finite.lam) := by
    refine Finite.quotient_limit.congr' ?_
    filter_upwards [h] with n hn
    rw [← hn, Finite.rho, ← cast, ← cast]; push_cast; rfl
  obtain ⟨x, hx⟩ := limit_rational hq₁ lim
  exact lam_irrational x hx

/-- comb.hypergeometric.false-closed.witness: the claim for all exponents `e ≥ 1` of `C(n,k)` and
`f ≥ 0` of `C(n+k,k)` is false; it fails for `e = f = 2`. -/
theorem certificate :
    (¬ IsTerm fun n => (S 2 2 n : ℂ)) ∧
    ¬ ∀ e f : ℕ, 1 ≤ e → IsTerm fun n => (S e f n : ℂ) :=
  ⟨apery_not_term, fun h => apery_not_term (h 2 2 (by norm_num))⟩

end Arche.Lessons.Hypergeometric.FalseClosed
