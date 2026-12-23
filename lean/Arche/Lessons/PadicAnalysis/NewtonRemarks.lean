import Arche.Lessons.PadicAnalysis.NewtonPolygon

/-! The remarks of nt.padic-analysis.newton-polygon.proof. Here `v x = -log |x|` with the natural
logarithm, so `v p = log p`, which the prose takes as the unit. -/

open Finset Polynomial
namespace Arche.Lessons.PadicAnalysis.NewtonRemarks
open NewtonShape NewtonPolygon

/-- If the points above lie on or above the line from `(0,c)` to `(n,0)` and the ends lie on it, the
polygon is this line. -/
lemma line {K : Type*} [NormedField K] {f : K[X]} {n : ℕ} (n0 : n ≠ 0) (hn : f.natDegree = n)
    {c : ℝ} (h0 : value (f.coeff 0) = c) (h1 : value (f.coeff n) = (0:ℝ))
    (h : ∀ i ≤ n, ((c * (1 - i/n) : ℝ) : WithTop ℝ) ≤ value (f.coeff i)) :
    IsPolygon f fun t => c * (1 - t/n) := by
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0
  have corners (j : ℕ) : corner c (fun _ => -(c/n)) j = c * (1 - j/n) := by
    simp only [corner, sum_const, card_range, nsmul_eq_mul]
    ring
  have L := largest (n := n) (c := c) (m := fun _ => -(c/n)) monotone_const
    (fun i => value (f.coeff i)) (fun j hj => corners j ▸ h j hj) (by simp [corners, h0])
    (by rw [corners, h1, div_self nz, sub_self, mul_zero]) fun j _ lt => (lt_irrefl _ lt).elim
  have e : psi n c (fun _ => -(c/n)) = fun t => c * (1 - t/n) := by
    funext t
    simp only [psi, sub_self, zero_mul, sum_const_zero]
    ring
  rw [IsPolygon, hn, ← e]
  exact L

/-- If the polygon has only the slope `-μ`, all roots have the value `μ`. -/
lemma one_slope {K : Type*} [NormedField K] [IsUltrametricDist K] {f : K[X]} (hs : f.Splits)
    (h0 : f.coeff 0 ≠ 0) {φ : ℝ → ℝ} (hφ : IsPolygon f φ) {μ : ℝ}
    (slope : Slope φ (-μ) 0 f.natDegree) : ∀ α ∈ f.roots, value α = μ := by
  classical
  intro α hα
  have az : α ≠ 0 := by
    rintro rfl
    exact h0 (by rw [coeff_zero_eq_eval_zero]; exact (mem_roots'.mp hα).2)
  obtain ⟨u, w, uw, wn, card, iff⟩ := ((newton f hs h0).2 φ hφ).2 (-Real.log ‖α‖)
  have pos : 0 < w - u := by
    rw [card, Multiset.card_pos_iff_exists_mem]
    exact ⟨α, Multiset.mem_filter.mpr ⟨hα, value_of_ne az⟩⟩
  have lt : (u:ℝ) < w := by exact_mod_cast (by omega : u < w)
  have un : (w:ℝ) ≤ f.natDegree := by exact_mod_cast wn
  have s := (iff u w (Nat.cast_nonneg u) lt un).mpr ⟨le_rfl, le_rfl⟩ w ⟨lt.le, le_rfl⟩
  rw [slope w ⟨Nat.cast_nonneg w, un⟩, slope u ⟨Nat.cast_nonneg u, lt.le.trans un⟩] at s
  have : -μ = -(-Real.log ‖α‖) := mul_right_cancel₀ (sub_pos.mpr lt).ne' (by linarith)
  rw [value_of_ne az, neg_injective this]

variable {p : ℕ} [hp : Fact p.Prime]

lemma log_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)

/-- The example `X^n - p`: the polygon goes from `(0,1)` to `(n,0)`, and all roots have the value
`1/n`, in the unit `v p = log p`. -/
theorem example_root (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] {n : ℕ} (n0 : n ≠ 0)
    (hs : (X^n - C (p:K)).Splits) :
    IsPolygon (X^n - C (p:K)) (fun t => Real.log p * (1 - t/n)) ∧
    ∀ α ∈ (X^n - C (p:K)).roots, value α = ((1/n * Real.log p : ℝ) : WithTop ℝ) := by
  have : IsUltrametricDist K := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have np : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
  have pz : (p:K) ≠ 0 := by
    rw [← norm_ne_zero_iff, np]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have deg : (X^n - C (p:K)).natDegree = n := natDegree_X_pow_sub_C _
  have c0 : (X^n - C (p:K)).coeff 0 = -(p:K) := by
    rw [coeff_sub, coeff_X_pow, coeff_C_zero, ite_eq_right n0.symm, zero_sub]
  have cn : (X^n - C (p:K)).coeff n = 1 := by
    rw [coeff_sub, coeff_X_pow_self, coeff_C, ite_eq_right n0, sub_zero]
  have v0 : value ((X^n - C (p:K)).coeff 0) = Real.log p := by
    rw [c0, value_of_ne (neg_ne_zero.mpr pz), norm_neg, np, Real.log_inv, neg_neg]
  have poly := line n0 deg v0 (by rw [cn, value_of_ne one_ne_zero]; simp) fun i hi => by
    have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0
    rcases Nat.eq_zero_or_pos i with rfl | ip
    · rw [v0, Nat.cast_zero, zero_div, sub_zero, mul_one]
    rcases hi.eq_or_lt with rfl | lt
    · rw [cn, value_of_ne one_ne_zero]
      simp [div_self nz]
    · have : (X^n - C (p:K)).coeff i = 0 := by
        rw [coeff_sub, coeff_X_pow, coeff_C, ite_eq_right lt.ne, ite_eq_right ip.ne', sub_zero]
      rw [this, value, ite_eq_left rfl]
      exact le_top
  refine ⟨poly, one_slope hs (by rw [c0]; exact neg_ne_zero.mpr pz) poly fun r _ => ?_⟩
  ring

/-- The value of a `p`-adic number is an integer in the unit `log p`. -/
lemma norm_exp {x : ℚ_[p]} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = Real.exp (k * Real.log p) := by
  refine ⟨-x.valuation, ?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation hx, mul_comm, ← Real.rpow_def_of_pos
    (by exact_mod_cast hp.out.pos), Real.rpow_intCast]

/-- If the polygon of a polynomial over `ℚ_p` has only the slope `-a/n`, where `n` is the degree and
`a` has no common factor with `n`, then the polynomial is irreducible. The roots are taken in the
algebraic closure of `ℚ_p` with the extended absolute value. -/
theorem irreducible {f : ℚ_[p][X]} (h0 : f.coeff 0 ≠ 0) (n0 : f.natDegree ≠ 0) {a : ℤ}
    (hc : IsCoprime a f.natDegree) {φ : ℝ → ℝ} (hφ : IsPolygon f φ)
    (slope : Slope φ (-(a / f.natDegree * Real.log p)) 0 f.natDegree) : Irreducible f := by
  let ι := algebraMap ℚ_[p] (PadicAlgCl p)
  have f0 : f ≠ 0 := fun h => h0 (by simp [h])
  have nz : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0
  have deg : (f.map ι).natDegree = f.natDegree := natDegree_map ι
  have poly : IsPolygon (f.map ι) φ := by
    have e : (fun i => value ((f.map ι).coeff i)) = fun i => value (f.coeff i) := by
      funext i
      have z : ι (f.coeff i) = 0 ↔ f.coeff i = 0 := map_eq_zero ι
      have n : ‖ι (f.coeff i)‖ = ‖f.coeff i‖ := norm_algebraMap' _ _
      rw [coeff_map]
      by_cases h : f.coeff i = 0
      · rw [h, map_zero, value, value, ite_eq_left rfl, ite_eq_left rfl]
      · rw [value_of_ne h, value_of_ne (mt z.mp h), n]
    rw [IsPolygon, deg, e]
    exact hφ
  have roots := one_slope (IsAlgClosed.splits _)
    (by rw [coeff_map]; exact (map_ne_zero ι).mpr h0) poly (by rwa [deg])
  have size (α) (hα : α ∈ (f.map ι).roots) :
      ‖α‖ = Real.exp (-(a / f.natDegree * Real.log p)) := by
    have v := roots α hα
    have az : α ≠ 0 := fun z => by
      rw [z, value, ite_eq_left rfl] at v
      exact WithTop.top_ne_coe v
    rw [value_of_ne az, WithTop.coe_inj] at v
    rw [← v, neg_neg, Real.exp_log (norm_pos_iff.mpr az)]
  refine ⟨fun u => n0 (natDegree_eq_zero_of_isUnit u), fun g h e => ?_⟩
  have g0 : g ≠ 0 := by rintro rfl; simp [e] at f0
  have h0' : h ≠ 0 := by rintro rfl; simp [e] at f0
  have degs : f.natDegree = g.natDegree + h.natDegree := by rw [e, natDegree_mul g0 h0']
  have unit {q : ℚ_[p][X]} (q0 : q ≠ 0) (d : q.natDegree = 0) : IsUnit q := by
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree q0, d, Nat.cast_zero]
  -- the constant term of `g` is a product of `deg g` roots
  have gs : (g.map ι).Splits := IsAlgClosed.splits _
  have term := congrArg norm gs.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have prod : ‖(g.map ι).roots.prod‖ =
      Real.exp (g.natDegree * (-(a / f.natDegree * Real.log p))) := by
    have sub : (g.map ι).roots ⊆ (f.map ι).roots := by
      refine Multiset.subset_of_le (Polynomial.roots.le_of_dvd ?_ ?_)
      · exact (Polynomial.map_ne_zero_iff ι.injective).mpr f0
      · exact Polynomial.map_dvd ι ⟨h, e⟩
    have card : (g.map ι).roots.card = g.natDegree := by
      rw [← gs.natDegree_eq_card_roots, natDegree_map]
    rw [← card]
    generalize (g.map ι).roots = s at sub
    induction s using Multiset.induction_on with
    | empty => simp
    | cons α s ih =>
      rw [Multiset.prod_cons, norm_mul, size α (sub (Multiset.mem_cons_self α s)),
        ih fun x hx => sub (Multiset.mem_cons_of_mem hx), ← Real.exp_add, Multiset.card_cons]
      congr 1
      push_cast
      ring
  have gc : g.coeff 0 ≠ 0 := fun z => h0 (by rw [e, mul_coeff_zero, z, zero_mul])
  obtain ⟨k, hk⟩ := norm_exp gc
  obtain ⟨l, hl⟩ := norm_exp (leadingCoeff_ne_zero.mpr g0)
  have key : (a:ℤ) * g.natDegree = f.natDegree * (l - k) := by
    have n1 (x : ℚ_[p]) : ‖ι x‖ = ‖x‖ := norm_algebraMap' _ _
    rw [norm_mul, norm_mul, prod, coeff_map, n1, leadingCoeff_map, n1, hk, hl, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, ← Real.exp_add, Real.exp_eq_exp] at term
    have : (k:ℝ) = l - g.natDegree * (a / f.natDegree) :=
      mul_right_cancel₀ (log_pos (p := p)).ne' (by linear_combination term)
    have : (a:ℝ) * g.natDegree = f.natDegree * (l - k) := by
      rw [this]
      field_simp
      ring
    exact_mod_cast this
  have dvd : f.natDegree ∣ g.natDegree := by
    have := hc.symm.dvd_of_dvd_mul_left ⟨_, key⟩
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos g.natDegree with z | pos
  · exact .inl (unit g0 z)
  · have := Nat.le_of_dvd pos dvd
    exact .inr (unit h0' (by omega))

/-- The criterion of Eisenstein is the case `a = 1`. -/
theorem eisenstein {f : ℚ_[p][X]} (n0 : f.natDegree ≠ 0) (lead : ‖f.leadingCoeff‖ = 1)
    (mid : ∀ i < f.natDegree, ‖f.coeff i‖ ≤ (p:ℝ)⁻¹) (h0 : ‖f.coeff 0‖ = (p:ℝ)⁻¹) :
    Irreducible f := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have nz : (f.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0
  have ex : (p:ℝ)⁻¹ = Real.exp (-Real.log p) := by rw [Real.exp_neg, Real.exp_log pp]
  have ne : f.coeff 0 ≠ 0 := norm_pos_iff.mp (h0 ▸ inv_pos.mpr pp)
  have poly := line n0 rfl (eq_value (h0.trans ex))
    (eq_value (by rw [neg_zero, Real.exp_zero]; exact lead)) fun i hi => by
    apply le_value
    rcases hi.eq_or_lt with rfl | lt
    · rw [div_self nz, sub_self, mul_zero, neg_zero, Real.exp_zero]
      exact lead.le
    · refine (mid i lt).trans ?_
      rw [ex, Real.exp_le_exp, neg_le_neg_iff]
      exact mul_le_of_le_one_right (log_pos (p := p)).le (sub_le_self _ (by positivity))
  refine irreducible ne n0 (a := 1) isCoprime_one_left poly fun r _ => ?_
  push_cast
  ring

/-- nt.padic-analysis.newton-polygon.proof: the theorem on the roots (see `NewtonPolygon.newton`)
and the remarks. -/
theorem newtonPolygon :
    (∀ (K : Type*) [NormedField K] [IsUltrametricDist K] (f : K[X]), f.Splits → f.coeff 0 ≠ 0 →
      (∃ φ, IsPolygon f φ) ∧ ∀ φ, IsPolygon f φ →
        (∀ i : ℕ, i < f.natDegree → ∃ μ, Slope φ μ i (i+1)) ∧
        ∀ μ : ℝ, ∃ u w : ℕ, u ≤ w ∧ w ≤ f.natDegree ∧
          w - u = (f.roots.filter fun α => value α = μ).card ∧
          ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ f.natDegree →
            (Slope φ (-μ) s t ↔ (u:ℝ) ≤ s ∧ t ≤ w)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K] (n : ℕ),
      n ≠ 0 → (X^n - C (p:K)).Splits →
      IsPolygon (X^n - C (p:K)) (fun t => Real.log p * (1 - t/n)) ∧
      ∀ α ∈ (X^n - C (p:K)).roots, value α = ((1/n * Real.log p : ℝ) : WithTop ℝ)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : ℚ_[p][X]), f.coeff 0 ≠ 0 → f.natDegree ≠ 0 →
      ∀ (a : ℤ) (φ : ℝ → ℝ), IsCoprime a f.natDegree → IsPolygon f φ →
      Slope φ (-(a / f.natDegree * Real.log p)) 0 f.natDegree → Irreducible f) ∧
    (∀ (p : ℕ) [Fact p.Prime] (f : ℚ_[p][X]), f.natDegree ≠ 0 → ‖f.leadingCoeff‖ = 1 →
      (∀ i < f.natDegree, ‖f.coeff i‖ ≤ (p:ℝ)⁻¹) → ‖f.coeff 0‖ = (p:ℝ)⁻¹ → Irreducible f) :=
  ⟨fun _ _ _ f => newton f, fun _ _ K _ _ _ n0 => example_root K n0,
    fun _ _ _ h0 n0 _ _ hc hφ => irreducible h0 n0 hc hφ, fun _ _ _ => eisenstein⟩

end Arche.Lessons.PadicAnalysis.NewtonRemarks
