import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial

set_option autoImplicit false

namespace Arche.Developments.ParabolaAndLines.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.nearest.steps.parabola-and-lines`, stated in the problem
"Where are the roots?".
-/

open Polynomial Set

/-- The product of two polynomials: the integral of `p q` from `-1` to `1`. -/
noncomputable def prod (p q : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, p.eval x * q.eval x

/-- `p` is perpendicular to all polynomials of smaller degree than `n`. -/
def PerpBelow (n : ℕ) (p : ℝ[X]) : Prop := ∀ q : ℝ[X], q.degree < n → prod p q = 0

/-- The values between `-1` and `1` do not have both signs. -/
def OneSign (p : ℝ[X]) : Prop :=
  (∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ p.eval x) ∨ ∀ x ∈ Ioo (-1 : ℝ) 1, p.eval x ≤ 0

/-- A polynomial without a root between `-1` and `1` has one sign there. -/
theorem oneSign_of_no_root {p : ℝ[X]} (h : ∀ x ∈ Ioo (-1 : ℝ) 1, p.eval x ≠ 0) : OneSign p := by
  by_contra hs
  simp only [OneSign, not_or, not_forall, not_le] at hs
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := hs
  obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hx hy p.continuous.continuousOn
    ⟨hx0.le, hy0.le⟩
  exact h z hz hz0

/-- For each nonzero polynomial `p` there are finitely many of its roots between `-1` and `1`, the
places where it changes its sign, so that the product of `p` with all `x - c` has one sign. -/
theorem exists_places (n : ℕ) : ∀ p : ℝ[X], p ≠ 0 → p.natDegree = n →
    ∃ S : Finset ℝ, (∀ c ∈ S, c ∈ Ioo (-1 : ℝ) 1 ∧ p.eval c = 0) ∧
      OneSign (p * ∏ c ∈ S, (X - C c)) := by
  induction n with
  | zero =>
    intro p hp hn
    refine ⟨∅, by simp, ?_⟩
    rw [Finset.prod_empty, mul_one]
    refine oneSign_of_no_root fun x _ h => hp ?_
    rw [eq_C_of_natDegree_eq_zero hn, eval_C] at h
    rw [eq_C_of_natDegree_eq_zero hn, h, C_0]
  | succ n ih =>
    intro p hp hn
    by_cases hr : ∃ c ∈ Ioo (-1 : ℝ) 1, p.eval c = 0
    · obtain ⟨c, hc, hc0⟩ := hr
      obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hc0
      have hg : g ≠ 0 := right_ne_zero_of_mul hp
      have hd : g.natDegree = n := by
        rw [natDegree_mul (X_sub_C_ne_zero c) hg, natDegree_X_sub_C] at hn
        omega
      obtain ⟨S, hS, hs⟩ := ih g hg hd
      by_cases hcS : c ∈ S
      · refine ⟨S.erase c, fun d hd => ?_, ?_⟩
        · have := hS d (Finset.mem_of_mem_erase hd)
          exact ⟨this.1, by simp [this.2]⟩
        · rwa [mul_comm (X - C c) g, mul_assoc, Finset.mul_prod_erase S (fun c => X - C c) hcS]
      · refine ⟨insert c S, fun d hd => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hd with rfl | hd
          · exact ⟨hc, by simp⟩
          · exact ⟨(hS d hd).1, by simp [(hS d hd).2]⟩
        · rw [Finset.prod_insert hcS]
          have he : ∀ x, ((X - C c) * g * ((X - C c) * ∏ c ∈ S, (X - C c))).eval x =
              (x - c) ^ 2 * (g * ∏ c ∈ S, (X - C c)).eval x := fun x => by
            simp only [eval_mul, eval_sub, eval_X, eval_C]
            ring
          simp only [OneSign, he]
          exact hs.imp (fun h x hx => mul_nonneg (sq_nonneg _) (h x hx))
            fun h x hx => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h x hx)
    · push Not at hr
      exact ⟨∅, by simp, by simpa using oneSign_of_no_root hr⟩

/-- A polynomial that is not negative between `-1` and `1` and has the integral `0` is `0`. -/
theorem eq_zero_of_integral {p : ℝ[X]} (h : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ p.eval x)
    (hi : ∫ x in (-1 : ℝ)..1, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hc : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ p.eval x := by
    have hcl : IsClosed {x : ℝ | 0 ≤ p.eval x} := isClosed_le continuous_const p.continuous
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact fun x hx => closure_minimal (s := Ioo (-1 : ℝ) 1) (fun y hy => h y hy) hcl hx
  have hz : ∃ x ∈ Icc (-1 : ℝ) 1, 0 < p.eval x := by
    by_contra hn
    push Not at hn
    refine (Icc_infinite (by norm_num : (-1 : ℝ) < 1)) ((p.roots.toFinset.finite_toSet).subset ?_)
    intro x hx
    simpa [hp] using le_antisymm (hn x hx) (hc x hx)
  refine (intervalIntegral.integral_pos (by norm_num) p.continuous.continuousOn
    (fun x hx => hc x (Ioc_subset_Icc_self hx)) hz).ne' hi

/-- The roots of a polynomial that is perpendicular to all polynomials of smaller degree. -/
theorem roots {n : ℕ} {p : ℝ[X]} (hn : 1 ≤ n) (hd : p.natDegree = n) (h : PerpBelow n p) :
    {x : ℝ | p.eval x = 0}.ncard = n ∧ ∀ x : ℝ, p.eval x = 0 → -1 < x ∧ x < 1 := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  obtain ⟨S, hS, hs⟩ := exists_places n p hp hd
  have hq : (∏ c ∈ S, (X - C c)).Monic := monic_prod_of_monic _ _ fun c _ => monic_X_sub_C c
  have hcard : n ≤ S.card := by
    by_contra hlt
    have h0 := h (∏ c ∈ S, (X - C c)) (by
      rw [degree_eq_natDegree hq.ne_zero, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C c]
      simpa using hlt)
    have hne := mul_ne_zero hp hq.ne_zero
    simp only [prod, ← eval_mul] at h0
    rcases hs with hs | hs
    · exact hne (eq_zero_of_integral hs h0)
    · refine hne (neg_eq_zero.1 (eq_zero_of_integral (fun x hx => ?_) ?_))
      · rw [eval_neg]
        exact neg_nonneg.2 (hs x hx)
      · simp only [eval_neg, intervalIntegral.integral_neg, h0, neg_zero]
  have hsub : S ⊆ p.roots.toFinset := fun c hc => by simp [hp, (hS c hc).2]
  have hle : p.roots.toFinset.card ≤ n :=
    (Multiset.toFinset_card_le _).trans (hd ▸ card_roots' p)
  have he : S = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (hle.trans hcard)
  have hset : {x : ℝ | p.eval x = 0} = S := by
    ext x
    simp [he, hp]
  constructor
  · rw [hset, ncard_coe_finset]
    exact le_antisymm (he ▸ hle) hcard
  · intro x hx
    have hx' : x ∈ S := by
      have : x ∈ {x : ℝ | p.eval x = 0} := hx
      rwa [hset] at this
    exact (hS x hx').1

/-- The product of a cubic polynomial with highest coefficient `1` and a quadratic one. -/
theorem integral_cubic (a b c u v w : ℝ) :
    ∫ x in (-1 : ℝ)..1, (x ^ 3 + a * x ^ 2 + b * x + c) * (w * x ^ 2 + v * x + u) =
      2 * (c * u) + 2 / 3 * (a * u + b * v + c * w) + 2 / 5 * (v + a * w) := by
  have h : ∀ x : ℝ, (x ^ 3 + a * x ^ 2 + b * x + c) * (w * x ^ 2 + v * x + u) =
      ∑ i ∈ Finset.range 6, ![c * u, b * u + c * v, a * u + b * v + c * w, u + a * v + b * w,
        v + a * w, w] (Fin.ofNat 6 i) * x ^ i := by
    intro x
    simp [Finset.sum_range_succ, Fin.ofNat]
    ring
  simp only [h]
  rw [intervalIntegral.integral_finsetSum
    fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num [Finset.sum_range_succ, Fin.ofNat]
  ring

/-- The claim `m4`. -/
theorem certificate :
    -- there are `n` different real roots, and every real root lies strictly between `-1` and `1`
    (∀ (n : ℕ) (p : ℝ[X]), 1 ≤ n → p.natDegree = n → PerpBelow n p →
      {x : ℝ | p.eval x = 0}.ncard = n ∧ ∀ x : ℝ, p.eval x = 0 → -1 < x ∧ x < 1) ∧
    -- for degree 3 and highest coefficient 1 there is exactly one such polynomial
    (∀ p : ℝ[X], (p.natDegree = 3 ∧ p.leadingCoeff = 1 ∧ PerpBelow 3 p) ↔
      p = X ^ 3 - C (3 / 5) * X) := by
  refine ⟨fun n p hn hd h => roots hn hd h, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨hd, hl, h⟩
    have h3 : p.coeff 3 = 1 := by rw [← hd]; exact hl
    have he : ∀ x, p.eval x = x ^ 3 + p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := fun x => by
      rw [eval_eq_sum_range, hd]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, h3]
      ring
    have hq : ∀ u v w : ℝ, 2 * (p.coeff 0 * u) +
        2 / 3 * (p.coeff 2 * u + p.coeff 1 * v + p.coeff 0 * w) + 2 / 5 * (v + p.coeff 2 * w) = 0 := by
      intro u v w
      rw [← integral_cubic, ← h (C w * X ^ 2 + C v * X + C u) (degree_quadratic_lt)]
      simp [prod, he]
    have h1 := hq 1 0 0
    have h2 := hq 0 1 0
    have h4 := hq 0 0 1
    have c0 : p.coeff 0 = 0 := by linarith
    have c1 : p.coeff 1 = -(3 / 5) := by linarith
    have c2 : p.coeff 2 = 0 := by linarith
    refine Polynomial.funext fun x => ?_
    rw [he, c0, c1, c2]
    simp
    ring
  · rintro rfl
    have hd : (X ^ 3 - C (3 / 5) * X : ℝ[X]).natDegree = 3 := by compute_degree!
    refine ⟨hd, ?_, fun q hq => ?_⟩
    · rw [leadingCoeff, hd]
      simp
    · have hq' : q.natDegree < 3 := by
        by_cases h0 : q = 0
        · simp [h0]
        · exact (natDegree_lt_iff_degree_lt h0).2 hq
      have he : ∀ x, q.eval x = q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0 := fun x => by
        rw [eval_eq_sum_range' hq']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        ring
      have h := integral_cubic 0 (-(3 / 5)) 0 (q.coeff 0) (q.coeff 1) (q.coeff 2)
      have h2 : prod (X ^ 3 - C (3 / 5) * X) q = ∫ x in (-1 : ℝ)..1,
          (x ^ 3 + 0 * x ^ 2 + -(3 / 5) * x + 0) *
            (q.coeff 2 * x ^ 2 + q.coeff 1 * x + q.coeff 0) := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        simp only [he, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
        ring
      rw [h2, h]
      ring

end Arche.Developments.ParabolaAndLines.Claim4
