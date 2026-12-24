import Arche.Lessons.MissingAlgebra.Parameters.AlgebraicFunctions
import Arche.Lessons.MissingAlgebra.Parameters.ThinSets
import Arche.Lessons.Approximation.Interpolation

/-! # An algebraic function rarely takes integer values

Step 3 of `fld.parameter.hilbert.proof`. -/

namespace Arche.Lessons.MissingAlgebra.Parameters.IntegerValues

open Polynomial Set AlgebraicFunctions ThinSets ComplexConjugate

/-! ### The Vandermonde number -/

/-- The pairs `i < j` of elements of `S`. -/
def pairs (S : Finset ℕ) : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2

/-- `V = ∏_{i<j} (j - i)`. -/
def vand (S : Finset ℕ) : ℤ := ∏ p ∈ pairs S, ((p.2 : ℤ) - p.1)

theorem card_pairs (S : Finset ℕ) (k : ℕ) (hS : S.card = k + 1) :
    2 * (pairs S).card = k * (k + 1) := by
  have h1 : S.offDiag = pairs S ∪ (pairs S).image Prod.swap := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, pairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj, hij⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ⟨⟨hi, hj⟩, h⟩
      · exact Or.inr ⟨j, i, ⟨⟨hj, hi⟩, h⟩, rfl, rfl⟩
    · rintro (⟨⟨hi, hj⟩, h⟩ | ⟨a, b, ⟨⟨ha, hb⟩, h⟩, rfl, rfl⟩)
      · exact ⟨hi, hj, h.ne⟩
      · exact ⟨hb, ha, h.ne'⟩
  have h2 : Disjoint (pairs S) ((pairs S).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h h'
    simp only [pairs, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h h'
    obtain ⟨a, b, ⟨-, h3⟩, rfl, rfl⟩ := h'
    exact absurd h.2 (not_lt.2 h3.le)
  have h3 := congrArg Finset.card h1
  rw [Finset.offDiag_card, Finset.card_union_of_disjoint h2,
    Finset.card_image_of_injective _ Prod.swap_injective, hS] at h3
  have : (k + 1) * (k + 1) - (k + 1) = k * (k + 1) := by
    rw [Nat.sub_eq_iff_eq_add (Nat.le_mul_self _)]; ring
  omega

/-- Each denominator of the divided difference divides `V`. -/
theorem dvd_vand {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    (∏ j ∈ S.erase i, ((i : ℤ) - j)) ∣ vand S := by
  rw [← abs_dvd, Finset.abs_prod]
  have h1 : ∏ j ∈ S.erase i, |(i : ℤ) - j| =
      ∏ p ∈ (S.erase i).image (fun j => (min i j, max i j)), ((p.2 : ℤ) - p.1) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rcases le_total i j with h | h
      · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg]
        have : (i : ℤ) ≤ j := by exact_mod_cast h
        linarith
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg]
        have : (j : ℤ) ≤ i := by exact_mod_cast h
        linarith
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      omega
  rw [h1]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hne, hj⟩ := Finset.mem_erase.1 hj
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, by simp only; omega⟩
  · rcases le_total i j with h | h
    · simpa [h] using hi
    · simpa [h] using hj
  · rcases le_total i j with h | h
    · simpa [h] using hj
    · simpa [h] using hi

theorem vand_bounds {S : Finset ℕ} {a b : ℕ} (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ b) :
    0 < vand S ∧ (vand S : ℝ) ≤ ((b : ℝ) - a) ^ (pairs S).card := by
  have h {p : ℕ × ℕ} (hp : p ∈ pairs S) : p.1 < p.2 ∧ a ≤ p.1 ∧ p.2 ≤ b := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    exact ⟨h2, (hS _ h3).1, (hS _ h4).2⟩
  constructor
  · refine Finset.prod_pos fun p hp => ?_
    have : (p.1 : ℤ) < p.2 := by exact_mod_cast (h hp).1
    linarith
  · rw [vand, Int.cast_prod]
    have h1 : ∀ p ∈ pairs S, (0 : ℝ) ≤ ((p.2 : ℤ) - p.1 : ℤ) ∧
        (((p.2 : ℤ) - p.1 : ℤ) : ℝ) ≤ (b : ℝ) - a := fun p hp => by
      obtain ⟨h1, h2, h3⟩ := h hp
      have h1 : (p.1 : ℝ) < p.2 := by exact_mod_cast h1
      have h2 : (a : ℝ) ≤ p.1 := by exact_mod_cast h2
      have h3 : (p.2 : ℝ) ≤ b := by exact_mod_cast h3
      constructor <;> push_cast <;> linarith
    exact (Finset.prod_le_prod₀ (fun p hp => (h1 p hp).1) fun p hp => (h1 p hp).2).trans
      (by rw [Finset.prod_const])

/-! ### The divided difference is a derivative -/

/-- If `g₀, g₁, …` are successive derivatives, the divided difference of `g₀` at the `k + 1` points
of `S` is `g_k(ξ) / k!` for some `ξ` between the points: use the theorem of Rolle `k` times. -/
theorem divided_difference {a b : ℝ} (g : ℕ → ℝ → ℝ) (k : ℕ)
    (hd : ∀ j < k, ∀ t ∈ Icc a b, HasDerivAt (g j) (g (j + 1) t) t)
    (S : Finset ℕ) (hS : S.card = k + 1) (hab : ∀ x ∈ S, (x : ℝ) ∈ Icc a b) :
    ∃ ξ ∈ Icc a b, g k ξ =
      k.factorial * ∑ i ∈ S, g 0 i / ∏ j ∈ S.erase i, ((i : ℝ) - j) := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) S := fun x _ y _ h => Nat.cast_injective h
  let q := Lagrange.interpolate S (fun i : ℕ => (i : ℝ)) fun i => g 0 i
  let e := S.orderEmbOfFin hS
  obtain ⟨ξ, hξ, h⟩ := Approximation.Interpolation.roll
    (fun j t => g j t - (derivative^[j] q).eval t) k 0 (fun j hj t ht => by
      simp only [Nat.zero_add, Function.iterate_succ_apply']
      exact ((hd j hj t ht).sub ((derivative^[j] q).hasDerivAt t)).hasDerivWithinAt)
    (fun i => (e i : ℝ)) (fun i j hij => Nat.cast_lt.2 (e.strictMono hij))
    fun i => ⟨hab _ (S.orderEmbOfFin_mem hS i), by
      have := Lagrange.eval_interpolate_at_node (fun i : ℕ => g 0 i) hinj
        (S.orderEmbOfFin_mem hS i)
      simp only [Function.iterate_zero, id, q, e]
      rw [this, sub_self]⟩
  refine ⟨ξ, hξ, ?_⟩
  simp only [Nat.zero_add] at h
  rw [sub_eq_zero.1 h, Lagrange.iterate_derivative_interpolate _ hinj (by omega), hS, Nat.sub_self]
  simp [eval_finsetSum]

/-! ### Step 3. Integer values are far apart -/

section
variable {T : ℝ} {φ : ℂ → ℂ}

/-- The function `s ↦ conj (φ (conj s))` is algebraic too. -/
theorem alg_conj (h : Alg (Dom T) φ) : Alg (Dom T) fun s => conj (φ (conj s)) := by
  have hmem {s : ℂ} (hs : s ∈ Dom T) : conj s ∈ Dom T :=
    ⟨by rw [RCLike.norm_conj]; exact hs.1, by rw [Complex.conj_re]; exact hs.2⟩
  obtain ⟨hd, F, hF, h0⟩ := h
  refine ⟨fun s hs => ?_, F.map (mapRingHom (starRingEnd ℂ)), ?_, fun s hs => ?_⟩
  · have := (hd.differentiableAt ((dom_open T).mem_nhds (hmem hs))).conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  · exact (Polynomial.map_ne_zero_iff
      (Polynomial.map_injective _ (starRingEnd ℂ).injective)).2 hF
  · have h1 := congrArg conj (h0 _ (hmem hs))
    rw [map_zero, val, eval_map, hom_eval₂] at h1
    rw [val, eval_map, eval₂_map, ← h1]
    congr 1
    ext p
    · simp
    · simp

/-- A polynomial with integer values at infinitely many integers has rational coefficients. -/
theorem rational_of_infinite {p : ℂ[X]} {A : Set ℕ} (hA : A.Infinite)
    (h : ∀ a ∈ A, ∃ z : ℤ, p.eval (a : ℂ) = z) : ∃ q : ℚ[X], q.map (algebraMap ℚ ℂ) = p := by
  obtain ⟨S, hS, hcard⟩ := hA.exists_subset_card_eq (p.natDegree + 1)
  choose! z hz using h
  let q := Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) fun i => (z i : ℚ)
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) S := fun x _ y _ h => Nat.cast_injective h
  have hinj' : Set.InjOn (fun i : ℕ => (i : ℂ)) S := fun x _ y _ h => Nat.cast_injective h
  refine ⟨q, Polynomial.eq_of_degrees_lt_of_eval_index_eq S hinj' ?_ ?_ fun i hi => ?_⟩
  · rw [degree_map]; exact Lagrange.degree_interpolate_lt _ hinj
  · rw [hcard]; exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · have h1 : q.eval (i : ℚ) = z i := Lagrange.eval_interpolate_at_node _ hinj hi
    rw [show (i : ℂ) = algebraMap ℚ ℂ i by simp, eval_map_algebraMap, aeval_algebraMap_apply,
      coe_aeval_eq_eval, h1]
    simpa using (hz i (hS hi)).symm

/-- `fld.parameter.hilbert.proof`, Step 3. If `φ` is holomorphic on `U_T`, algebraic, bounded by a
constant times a power of `|s|`, and not a polynomial with rational coefficients, then the set of
the integers `a > T` with `φ(a) ∈ ℤ` is thinly spread. -/
theorem thin_values (hT : 0 < T) (hc : IsPreconnected (Dom T)) (h : Alg (Dom T) φ)
    {c : ℝ} {m : ℕ} (hm : 1 ≤ m) (hb : ∀ s ∈ Dom T, ‖φ s‖ ≤ c * ‖s‖ ^ m)
    (hφ : ¬ ∃ q : ℚ[X], ∀ s ∈ Dom T, φ s = (q.map (algebraMap ℚ ℂ)).eval s) :
    Thin {a : ℕ | T < a ∧ ∃ z : ℤ, φ a = z} := by
  set A : Set ℕ := {a : ℕ | T < a ∧ ∃ z : ℤ, φ a = z}
  have hne : (Dom T).Nonempty := ⟨((T + 1 : ℝ) : ℂ), real_mem (by linarith) (by linarith)⟩
  have hdom {a : ℕ} (ha : T < a) : (a : ℂ) ∈ Dom T := by
    have := real_mem ha (hT.trans ha); rwa [Complex.ofReal_natCast] at this
  -- the case of a polynomial
  by_cases hp : ∃ p : ℂ[X], ∀ s ∈ Dom T, φ s = p.eval s
  · obtain ⟨p, hp⟩ := hp
    refine thin_finite (not_infinite.1 fun hinf => hφ ?_)
    obtain ⟨q, rfl⟩ := rational_of_infinite hinf fun a ha => by
      rw [← hp _ (hdom ha.1)]; exact ha.2
    exact ⟨q, hp⟩
  -- the case in which `φ` is not real
  by_cases hreal : ∃ s ∈ Dom T, φ s - conj (φ (conj s)) ≠ 0
  · have hfin := finite_zeros (dom_open T) hc hne (h.sub (dom_open T) hc hne (alg_conj h)) hreal
    refine thin_finite ((hfin.preimage (Nat.cast_injective.injOn (s := _))).subset ?_)
    rintro a ⟨ha, z, hz⟩
    refine ⟨hdom ha, ?_⟩
    change φ a - conj (φ (conj (a : ℂ))) = 0
    rw [Complex.conj_natCast, hz, map_intCast, sub_self]
  push Not at hreal
  -- the real function and its derivatives
  have hder (j : ℕ) {x : ℝ} (hx : T < x) :
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x := by
    rw [iteratedDeriv_succ]
    exact ((h.iteratedDeriv (dom_open T) hc hne j).1.differentiableAt
      ((dom_open T).mem_nhds (real_mem hx (hT.trans hx)))).hasDerivAt
  let g : ℕ → ℝ → ℝ := fun j x => (iteratedDeriv j φ x).re
  have hg (j : ℕ) {x : ℝ} (hx : T < x) : HasDerivAt (g j) (g (j + 1) x) x :=
    (hder j hx).real_of_complex
  have him (j : ℕ) : ∀ x : ℝ, T < x → (iteratedDeriv j φ x).im = 0 := by
    induction j with
    | zero =>
      intro x hx
      have := hreal x (real_mem hx (hT.trans hx))
      rw [Complex.conj_ofReal, sub_eq_zero] at this
      rw [iteratedDeriv_zero]; exact Complex.conj_eq_iff_im.1 this.symm
    | succ j ih =>
      intro x hx
      have h1 := ((hder j hx).const_mul Complex.I).real_of_complex
      have h2 : (fun x : ℝ => (Complex.I * iteratedDeriv j φ x).re) =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hx] with y hy
        simp [ih y hy]
      have := h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)
      simpa using this
  have hnorm (j : ℕ) {x : ℝ} (hx : T < x) : ‖iteratedDeriv j φ x‖ = |g j x| := by
    conv_lhs => rw [← Complex.re_add_im (iteratedDeriv j φ x), him j x hx]
    simp [g]
  -- the constants
  obtain ⟨c', T', hT', hc', hsmall⟩ := small_derivatives hT hc h hb hp
  let k := m + 1
  let e := k * (k + 1) / 2
  have he : 2 * e = k * (k + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have he3 : 3 ≤ e := by
    have : 2 * 3 ≤ k * (k + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have heR : (3 : ℝ) ≤ e := by exact_mod_cast he3
  have he0 : (0 : ℝ) < e := by linarith
  refine thin_of_gaps (k := k) (T := ⌈T'⌉₊) (c := (1 / c') ^ ((e : ℝ)⁻¹)) (δ := (e : ℝ)⁻¹)
    (by positivity) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) fun S hS hcard => ?_
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  set a := S.min' hSne
  set b := S.max' hSne
  have hS' : ∀ x ∈ S, a ≤ x ∧ x ≤ b := fun x hx => ⟨S.min'_le x hx, S.le_max' x hx⟩
  refine ⟨a, S.min'_mem _, b, S.max'_mem _, fun x hx => (hS' x hx).1, ?_⟩
  have ha : T' ≤ a := Nat.ceil_le.1 (hS a (S.min'_mem _)).2
  have haT : T < a := by linarith
  have ha0 : (0 : ℝ) < a := hT.trans haT
  have hab : (a : ℝ) ≤ b := by exact_mod_cast (hS' a (S.min'_mem _)).2
  -- the divided difference `u`
  obtain ⟨ξ, hξ, hu⟩ := divided_difference (a := (a : ℝ)) (b := (b : ℝ)) g k (fun j _ t ht => hg j (haT.trans_le ht.1)) S hcard
    fun x hx => ⟨by exact_mod_cast (hS' x hx).1, by exact_mod_cast (hS' x hx).2⟩
  set u := ∑ i ∈ S, g 0 i / ∏ j ∈ S.erase i, ((i : ℝ) - j)
  obtain ⟨hpos, hle⟩ := hsmall ξ (ha.trans hξ.1)
  rw [hnorm (m + 1) (haT.trans_le hξ.1)] at hpos hle
  change 0 < |g k ξ| at hpos
  change |g k ξ| ≤ _ at hle
  have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hu0 : u ≠ 0 := by rintro h0; rw [hu, h0, mul_zero, abs_zero] at hpos; exact lt_irrefl _ hpos
  have hule : |u| ≤ c' / a := by
    have h1 : |u| ≤ |g k ξ| := by
      rw [hu, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k.factorial)]
      exact le_mul_of_one_le_left (abs_nonneg _) hfac
    exact h1.trans (hle.trans (div_le_div_of_nonneg_left hc'.le ha0 hξ.1))
  -- `u V` is an integer different from `0`
  obtain ⟨hV0, hV⟩ := vand_bounds hS'
  have hint : ∃ z : ℤ, u * vand S = z := by
    have h1 : ∀ i ∈ S, ∃ z : ℤ, g 0 i / (∏ j ∈ S.erase i, ((i : ℝ) - j)) * vand S = z := by
      intro i hi
      obtain ⟨w, hw⟩ := dvd_vand hi
      obtain ⟨-, r, hr⟩ := (hS i hi).1
      have hd : (∏ j ∈ S.erase i, ((i : ℝ) - j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj => by
        rw [sub_ne_zero]; exact_mod_cast (Finset.ne_of_mem_erase hj).symm
      refine ⟨r * w, ?_⟩
      have h2 : g 0 i = r := by
        simp only [g, iteratedDeriv_zero, Complex.ofReal_natCast]; rw [hr]; simp
      rw [h2, hw]; push_cast; field_simp
    choose! z hz using h1
    exact ⟨∑ i ∈ S, z i, by rw [Finset.sum_mul, Int.cast_sum]; exact Finset.sum_congr rfl hz⟩
  obtain ⟨z, hz⟩ := hint
  have hV0' : (0 : ℝ) < vand S := by exact_mod_cast hV0
  have h1 : 1 ≤ |u| * vand S := by
    have : z ≠ 0 := by
      rintro rfl; rw [Int.cast_zero] at hz; exact mul_ne_zero hu0 hV0'.ne' hz
    have h2 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs this
    rwa [← hz, abs_mul, abs_of_pos hV0'] at h2
  have hcp : (pairs S).card = e := by have := card_pairs S k hcard; omega
  rw [hcp] at hV
  have h2 : 1 / c' * a ≤ ((b : ℝ) - a) ^ e := by
    have h3 : 1 ≤ c' / a * ((b : ℝ) - a) ^ e := h1.trans
      (mul_le_mul hule hV hV0'.le (by positivity))
    calc 1 / c' * a ≤ 1 / c' * a * (c' / a * ((b : ℝ) - a) ^ e) :=
          le_mul_of_one_le_right (by positivity) h3
      _ = _ := by field_simp
  -- so `a_k - a₀ ≥ c a₀^δ`
  have h3 := Real.rpow_le_rpow (by positivity) h2 (by positivity : (0 : ℝ) ≤ (e : ℝ)⁻¹)
  rwa [Real.mul_rpow (by positivity) ha0.le, Real.pow_rpow_inv_natCast (by linarith) (by omega)]
    at h3

end

end Arche.Lessons.MissingAlgebra.Parameters.IntegerValues
