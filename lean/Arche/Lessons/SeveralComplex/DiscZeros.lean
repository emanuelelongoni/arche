import Mathlib
import Arche.Lessons.ComplexAnalysis.Argument

/-! The zeros of a function of one variable in a disc, with their orders, and the polynomial
P = ∏ᵢ (w - wᵢ). Used in Preparation.lean for each value of the other variables. -/

namespace Arche.Lessons.SeveralComplex.DiscZeros
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Real
open Arche.Lessons.ComplexAnalysis

variable {h : ℂ → ℂ} {ρ : ℝ}

/-- h is holomorphic near the disc |w| ≤ ρ and has no zeros with |w| = ρ. -/
structure Good (h : ℂ → ℂ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  an : AnalyticOnNhd ℂ h (closedBall 0 ρ)
  ne : ∀ w ∈ sphere (0 : ℂ) ρ, h w ≠ 0

open Classical in
def zeroSet (h : ℂ → ℂ) (ρ : ℝ) : Finset ℂ :=
  if f : (Argument.zeros h (closedBall 0 ρ)).Finite then f.toFinset else ∅

/-- The zeros w₁,...,wₘ in the disc, counted with their orders. -/
def list (h : ℂ → ℂ) (ρ : ℝ) : Multiset ℂ := ∑ a ∈ zeroSet h ρ, analyticOrderNatAt h a • {a}

/-- P = ∏ᵢ (w - wᵢ). -/
def P (h : ℂ → ℂ) (ρ : ℝ) : ℂ[X] := ((list h ρ).map fun a => X - C a).prod

lemma Good.mem (g : Good h ρ) {a : ℂ} : a ∈ zeroSet h ρ ↔ a ∈ closedBall 0 ρ ∧ h a = 0 := by
  rw [zeroSet, dite_eq_left (Argument.finiteZeros g.pos.le g.an g.ne), Set.Finite.mem_toFinset]
  rfl

lemma Good.inside (g : Good h ρ) {a : ℂ} (ha : a ∈ zeroSet h ρ) : a ∈ ball 0 ρ :=
  lt_of_le_of_ne (mem_closedBall.mp (g.mem.mp ha).1) fun e => g.ne a (mem_sphere.mpr e)
    (g.mem.mp ha).2

lemma Good.finite_order (g : Good h ρ) {a : ℂ} (ha : a ∈ closedBall 0 ρ) :
    analyticOrderAt h a ≠ ⊤ := by
  intro top
  have eq := g.an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_closedBall 0 ρ).isPreconnected ha (analyticOrderAt_eq_top.mp top)
  have hw := circleMap_mem_sphere (0 : ℂ) g.pos.le 0
  exact g.ne _ hw (eq (sphere_subset_closedBall hw))

/-- The number of the zeros is the integral of h'/h, by ana.complex.argument. -/
lemma Good.card (g : Good h ρ) : ((Multiset.card (list h ρ) : ℕ) : ℂ) =
    1 / (2 * π * Complex.I) * ∮ w in C(0, ρ), deriv h w / h w := by
  obtain ⟨f, e⟩ := Argument.argument g.pos.le g.an g.ne
  rw [← e, Argument.count, dite_eq_left f, list, zeroSet, dite_eq_left f]
  simp [Multiset.card_sum]

lemma Good.count (g : Good h ρ) [DecidableEq ℂ] {a : ℂ} (ha : a ∈ closedBall 0 ρ) :
    (list h ρ).count a = analyticOrderNatAt h a := by
  rw [list, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split_ifs with m
  · rfl
  · have : h a ≠ 0 := fun e => m (g.mem.mpr ⟨ha, e⟩)
    rw [analyticOrderNatAt, (g.an a ha).analyticOrderAt_eq_zero.mpr this]; rfl

/-- The power sums of the zeros as integrals, by ana.complex.residue. -/
theorem Good.powers (g : Good h ρ) (k : ℕ) : ((list h ρ).map (· ^ k)).sum =
    1 / (2 * π * Complex.I) * ∮ w in C(0, ρ), w ^ k * (deriv h w / h w) := by
  have loc : ∀ a ∈ zeroSet h ρ, ∃ H : ℂ → ℂ, DifferentiableAt ℂ H a ∧
      ∀ᶠ z in 𝓝[≠] a, deriv h z / h z =
        (analyticOrderNatAt h a : ℂ) * (z-a)⁻¹ + H z := fun a ha =>
    Argument.localQuotient (g.an a (g.mem.mp ha).1) (g.finite_order (g.mem.mp ha).1)
  choose! H hH using loc
  have res := Residue.residue (f := fun w => w ^ k * (deriv h w / h w)) (s := zeroSet h ρ)
    g.pos.le (fun a => g.inside) (by
      intro z hz n
      exact (differentiableAt_pow k).mul ((g.an z hz).deriv.differentiableAt.div
        (g.an z hz).differentiableAt fun e => n (g.mem.mpr ⟨hz, e⟩))) (fun _ => 0)
    (fun a _ => (analyticOrderNatAt h a : ℂ) * a ^ k)
    (fun a z => analyticOrderNatAt h a * ∑ i ∈ Finset.range k, z ^ i * a ^ (k - 1 - i) +
      z ^ k * H a z) (by
      intro a ha
      refine ⟨by have := (hH a ha).1; fun_prop, ?_⟩
      filter_upwards [(hH a ha).2, self_mem_nhdsWithin] with z e hz
      have ne : z - a ≠ 0 := sub_ne_zero.mpr hz
      have geo := geom_sum₂_mul z a k
      simp only [Residue.part, zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero,
        neg_zero, zero_sub, zpow_neg_one]
      rw [e]
      generalize ∑ i ∈ Finset.range k, z ^ i * a ^ (k - 1 - i) = S at geo ⊢
      have : z ^ k = S * (z - a) + a ^ k := by rw [geo]; ring
      rw [mul_add, this]
      field_simp
      ring)
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [res, ← mul_assoc, one_div, inv_mul_cancel₀ hpi, one_mul]
  let φ : Multiset ℂ →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))
  change φ (list h ρ) = _
  rw [list, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  simp [φ]

/-- The elementary symmetric expressions are polynomials in the power sums. -/
lemma newton (s : Multiset ℂ) (k : ℕ) : (k : ℂ) * s.esymm k = (-1) ^ (k + 1) *
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k, (-1) ^ a.1 * s.esymm a.1 *
      (s.map (· ^ a.2)).sum := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (Multiset.card s) → ℂ, Finset.univ.val.map w = s := by
    obtain ⟨l, rfl⟩ := Quot.exists_rep s
    exact ⟨l.get, (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))⟩
  have e (j) : MvPolynomial.aeval w (MvPolynomial.esymm _ ℂ j) = s.esymm j := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hw]
  have p (j) : MvPolynomial.aeval w (MvPolynomial.psum _ ℂ j) = (s.map (· ^ j)).sum := by
    have h : (s.map (· ^ j)).sum = ((Finset.univ.val.map w).map (· ^ j)).sum := by rw [hw]
    rw [h, Multiset.map_map]
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
    rfl
  have := congrArg (MvPolynomial.aeval w)
    (MvPolynomial.mul_esymm_eq_sum (Fin (Multiset.card s)) ℂ k)
  rw [map_mul, map_natCast, e, map_mul, map_pow, map_neg, map_one, map_sum] at this
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, e, p]

/-! ### The polynomial -/

lemma P_monic : (P h ρ).Monic := monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a

lemma P_degree : (P h ρ).natDegree = Multiset.card (list h ρ) := natDegree_multiset_prod_X_sub_C_eq_card _

lemma P_roots : (P h ρ).roots = list h ρ := roots_multiset_prod_X_sub_C _

lemma P_coeff {k : ℕ} (hk : k ≤ Multiset.card (list h ρ)) :
    (P h ρ).coeff k = (-1) ^ (Multiset.card (list h ρ) - k) *
      (list h ρ).esymm (Multiset.card (list h ρ) - k) :=
  Multiset.prod_X_sub_C_coeff _ hk

lemma root {a : ℂ} (ha : (P h ρ).eval a = 0) : a ∈ zeroSet h ρ := by
  have m : a ∈ list h ρ := by
    rw [← P_roots]; exact (mem_roots P_monic.ne_zero).mpr ha
  obtain ⟨b, hb, hab⟩ := Multiset.mem_sum.mp m
  have := Multiset.mem_of_mem_nsmul hab
  rwa [Multiset.mem_singleton.mp this]

/-- A polynomial near a point. -/
lemma local_poly {Q : ℂ[X]} (hQ : Q ≠ 0) (a : ℂ) : ∃ q : ℂ[X], q.eval a ≠ 0 ∧
    ∀ w, Q.eval w = (w - a) ^ Q.rootMultiplicity a * q.eval w := by
  obtain ⟨q, e, d⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ a
  refine ⟨q, fun h => d (dvd_iff_isRoot.mpr h), fun w => ?_⟩
  conv_lhs => rw [e]
  simp

lemma poly_ne {Q : ℂ[X]} (hQ : Q ≠ 0) (a : ℂ) : ∀ᶠ w in 𝓝[≠] a, Q.eval w ≠ 0 := by
  obtain ⟨q, q0, e⟩ := local_poly hQ a
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (q.continuous.continuousAt.eventually_ne q0)] with w hw hq
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hw)) hq

/-- The order of the zero of a polynomial times a function without zeros. -/
lemma order_mul {Q : ℂ[X]} (hQ : Q ≠ 0) {a : ℂ} {v : ℂ → ℂ} (hv : AnalyticAt ℂ v a)
    (v0 : v a ≠ 0) (e : ∀ᶠ w in 𝓝 a, h w = Q.eval w * v w) :
    analyticOrderNatAt h a = Q.rootMultiplicity a := by
  obtain ⟨q, q0, eq⟩ := local_poly hQ a
  have hh : AnalyticAt ℂ h a := ((AnalyticAt.aeval_polynomial analyticAt_id Q).mul hv).congr
    (e.mono fun w hw => by simp [hw])
  have o : analyticOrderAt h a = (Q.rootMultiplicity a : ℕ) :=
    hh.analyticOrderAt_eq_natCast.mpr ⟨fun w => q.eval w * v w,
      ((AnalyticAt.aeval_polynomial analyticAt_id q).mul hv).congr (.of_forall fun w => by simp),
      mul_ne_zero q0 v0, e.mono fun w hw => by rw [hw, eq, smul_eq_mul, mul_assoc]⟩
  rw [analyticOrderNatAt, o]; rfl

/-- The quotient h/P has removable singularities only, and after removing them no zeros. -/
theorem Good.quotient (g : Good h ρ) : ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (closedBall 0 ρ) ∧
    ∀ w ∈ closedBall 0 ρ, G w ≠ 0 ∧ h w = (P h ρ).eval w * G w := by
  classical
  have ne := (P_monic (h := h) (ρ := ρ)).ne_zero
  have loc (a) (ha : a ∈ closedBall 0 ρ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ G a ≠ 0 ∧
      ∀ᶠ w in 𝓝 a, h w = (P h ρ).eval w * G w := by
    have mult : analyticOrderNatAt h a = (P h ρ).rootMultiplicity a := by
      rw [← g.count ha, ← count_roots, P_roots]
    obtain ⟨u, hu, u0, e⟩ := ((g.an a ha).analyticOrderNatAt_eq_iff (g.finite_order ha)).mp mult
    obtain ⟨q, q0, eq⟩ := local_poly ne a
    have aq : AnalyticAt ℂ (fun w => q.eval w) a :=
      (AnalyticAt.aeval_polynomial analyticAt_id q).congr (.of_forall fun w => by simp)
    refine ⟨fun w => u w / q.eval w, hu.div aq q0, div_ne_zero u0 q0, ?_⟩
    filter_upwards [e, q.continuous.continuousAt.eventually_ne q0] with w hw hq
    rw [hw, eq, smul_eq_mul]
    field_simp
  choose! G aG nG eG using loc
  let F := fun w => if (P h ρ).eval w = 0 then G w w else h w / (P h ρ).eval w
  have at_pt (a) (ha : a ∈ closedBall 0 ρ) : F a = G a a := by
    by_cases z : (P h ρ).eval a = 0
    · simp [F, z]
    · simp only [F, z, ite_false]
      rw [(eG a ha).self_of_nhds, mul_div_cancel_left₀ _ z]
  refine ⟨F, fun a ha => (aG a ha).congr ?_, fun a ha => ?_⟩
  · rw [EventuallyEq, ← nhdsNE_sup_pure, eventually_sup]
    refine ⟨?_, by simpa using (at_pt a ha).symm⟩
    filter_upwards [poly_ne ne a, nhdsWithin_le_nhds (eG a ha)] with w hw e
    simp only [F, hw, ite_false]
    rw [e, mul_div_cancel_left₀ _ hw]
  · rw [at_pt a ha]
    exact ⟨nG a ha, (eG a ha).self_of_nhds⟩

/-- A polynomial with the same degree whose zeros are those of h near 0 is P. -/
theorem Good.identify (g : Good h ρ) {Q : ℂ[X]} (mQ : Q.Monic)
    (dQ : Q.natDegree = Multiset.card (list h ρ))
    (hr : ∀ a, Q.eval a = 0 → a ∈ closedBall 0 ρ ∧ ∃ v : ℂ → ℂ, AnalyticAt ℂ v a ∧ v a ≠ 0 ∧
      ∀ᶠ w in 𝓝 a, h w = Q.eval w * v w) : Q = P h ρ := by
  classical
  have card : Multiset.card Q.roots = Q.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits Q)
  have le : Q.roots ≤ list h ρ := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : Q.eval a = 0
    · obtain ⟨ha', v, hv, v0, e⟩ := hr a ha
      rw [g.count ha', order_mul mQ.ne_zero hv v0 e, count_roots]
    · rw [Multiset.count_eq_zero_of_notMem fun m => ha ((mem_roots mQ.ne_zero).mp m)]
      exact Nat.zero_le _
  have eq := Multiset.eq_of_le_of_card_le le (by rw [card, dQ])
  rw [P, ← eq]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq mQ card).symm

end
end Arche.Lessons.SeveralComplex.DiscZeros
