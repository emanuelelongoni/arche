import Arche.Lessons.GeoBlowUps.Similar
import Arche.Lessons.GeoBlowUps.Preparation
import Arche.Lessons.GeoBlowUps.Multiple

/-! Resolution of a plane curve singularity. -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Resolution
open Shared Points Orders Similar Preparation Multiple
noncomputable section
variable {F : ℂ × ℂ → ℂ} {m : ℕ}

/-! ### Step 1: a normal form -/

/-- `y ^ m + a (m-2) y ^ (m-2) + ⋯ + a 0`, with coefficients that are holomorphic at `x = 0`. The
coefficient of `y ^ j` is called `a j`, so it is `a_{m-j}` in the text. -/
structure Normal (a : ℕ → ℂ → ℂ) (m : ℕ) : Prop where
  an : ∀ j ≤ m, AnalyticAt ℂ (a j) 0
  top : a m = fun _ => 1
  second : ∀ᶠ x in 𝓝 0, a (m - 1) x = 0

/-- A linear change of coordinates after which the lowest form does not vanish at `(0 : 1)`. -/
lemma turn (o : HasOrder F 0 m) (m1 : 1 ≤ m) : ∃ φ ψ, Change φ ψ ∧ form (F ∘ φ) 0 m (0, 1) ≠ 0 := by
  obtain ⟨⟨p, q⟩, h⟩ := o.top
  have key (φ : ℂ × ℂ → ℂ × ℂ) (l : ∀ lam : ℂ, φ (0, lam) = lam • (p, q)) :
      form (F ∘ φ) 0 m (0, 1) ≠ 0 := by
    have : form (F ∘ φ) 0 m (0, 1) = form F 0 m (p, q) := by
      unfold form; congr 2; funext lam
      simp only [zero_add, Function.comp_apply]
      rw [← l lam]; simp
    rwa [this]
  have lin (a b c d : ℂ) : AnalyticAt ℂ (fun z : ℂ × ℂ => (a * z.1 + b * z.2, c * z.1 + d * z.2)) 0 := by
    refine AnalyticAt.prod ?_ ?_ <;>
    exact (analyticAt_const.fun_mul analyticAt_fst).fun_add (analyticAt_const.fun_mul analyticAt_snd)
  by_cases q0 : q = 0
  · have p0 : p ≠ 0 := by 
      rintro rfl; subst q0
      apply h
      have e : (fun lam : ℂ => F (0 + lam • ((0 : ℂ), (0 : ℂ)))) = fun _ => F 0 := by
        funext lam; simp only [Prod.smul_mk, smul_zero]; exact congrArg F (add_zero _)
      rw [form, e, iteratedDeriv_const]
      simp [show m ≠ 0 by omega]
    refine ⟨fun z => (0 * z.1 + p * z.2, 1 * z.1 + 0 * z.2), fun z => (0 * z.1 + 1 * z.2, p⁻¹ * z.1 + 0 * z.2),
      ⟨lin _ _ _ _, lin _ _ _ _, by simp, ?_, ?_⟩, key _ fun lam => by simp [q0, mul_comm]⟩
    · refine Eventually.of_forall fun z => ?_
      ext <;> simp [p0]
    · refine Eventually.of_forall fun z => ?_
      ext <;> simp [p0]
  · refine ⟨fun z => (1 * z.1 + p * z.2, 0 * z.1 + q * z.2),
      fun z => (1 * z.1 + -(p / q) * z.2, 0 * z.1 + q⁻¹ * z.2),
      ⟨lin _ _ _ _, lin _ _ _ _, by simp, ?_, ?_⟩, key _ fun lam => by simp [mul_comm]⟩
    · refine Eventually.of_forall fun z => ?_
      ext
      · simp; field_simp; ring
      · simp [q0]
    · refine Eventually.of_forall fun z => ?_
      ext
      · simp; field_simp; ring
      · simp [q0]

lemma order_line (o : HasOrder F 0 m) (h : form F 0 m (0, 1) ≠ 0) :
    analyticOrderAt (fun y => F (0, y)) 0 = m := by
  have an := line_analytic o.an (0, 1)
  have e : (fun lam : ℂ => F (0 + lam • ((0 : ℂ), (1 : ℂ)))) = fun y => F (0, y) := by
    funext y; simp
  have f (k : ℕ) : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [e] at an
  refine le_antisymm ?_ ?_
  · by_contra! lt
    have : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun y => F (0, y)) 0 := by
      have := Order.add_one_le_of_lt lt; exact_mod_cast this
    apply h
    rw [form, e, (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mp this m (Nat.lt_succ_self m), zero_div]
  · refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero an).mpr fun k hk => ?_
    have := o.low k hk (0, 1)
    rw [form, e, div_eq_zero_iff] at this
    exact this.resolve_right (f k)

/-- Step 1. -/
lemma normal_form (o : HasOrder F 0 m) (m1 : 1 ≤ m) : ∃ a, Normal a m ∧ Sim F (poly a m) := by
  obtain ⟨φ, ψ, c, h⟩ := turn o m1
  have oH : HasOrder (F ∘ φ) 0 m := order_comp c o
  have s1 : Sim F (F ∘ φ) := .change c.symm (by
    filter_upwards [c.right] with z hz; simp only [Function.comp_apply]; rw [hz])
  obtain ⟨d, U, hd, aU, U0, e⟩ := preparation oH.an (order_line oH h)
  let b (j : ℕ) : ℂ → ℂ := if h : j < m then d ⟨j, h⟩ else fun _ => 1
  have ab (j : ℕ) : AnalyticAt ℂ (b j) 0 := by
    by_cases h : j < m
    · simp only [b, h, dite_true]; exact (hd _).1
    · simp only [b, h, dite_false]; exact analyticAt_const
  have bm : b m = fun _ => 1 := by simp [b]
  have b0 (j : ℕ) (h : j < m) : b j 0 = 0 := by simp only [b, h, dite_true]; exact (hd _).2
  have s2 : Sim (F ∘ φ) (poly b m) := .unit aU U0 (by
    filter_upwards [e] with z hz
    rw [hz]; congr 1
    rw [poly, Finset.sum_range_succ, bm, ← Fin.sum_univ_eq_sum_range (fun j => b j z.1 * z.2 ^ j), one_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [b])
  -- the coordinate `y + a₁ / m`
  let s : ℂ → ℂ := fun x => b (m - 1) x / m
  have as' : AnalyticAt ℂ s 0 := (ab _).fun_div analyticAt_const (by exact_mod_cast (by omega : m ≠ 0))
  have s0 : s 0 = 0 := by simp [s, b0 (m - 1) (by omega)]
  let a (j : ℕ) (x : ℂ) : ℂ := ∑ k ∈ Finset.range (m + 1), b k x * ((-s x) ^ (k - j) * (k.choose j : ℂ))
  have shift (x y : ℂ) : poly a m (x, y) = poly b m (x, y - s x) := by
    have (k : ℕ) (hk : k ∈ Finset.range (m + 1)) : (y - s x) ^ k =
        ∑ j ∈ Finset.range (m + 1), y ^ j * ((-s x) ^ (k - j) * (k.choose j : ℂ)) := by
      rw [sub_eq_add_neg, add_pow]
      have sub : Finset.range (k + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_subset_range.mpr (by simpa using hk)
      rw [← Finset.sum_subset sub fun j _ hj => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]; simp]
      exact Finset.sum_congr rfl fun j _ => by ring
    have right : poly b m (x, y - s x) = ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        b k x * (y ^ j * ((-s x) ^ (k - j) * (k.choose j : ℂ))) :=
      Finset.sum_congr rfl fun k hk => by simp only [this k hk, Finset.mul_sum]
    rw [right, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have s3 : Sim (poly b m) (poly a m) := by
    refine .change (φ := fun z => (z.1, z.2 + s z.1)) (ψ := fun z => (z.1, z.2 - s z.1)) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_
    · exact analyticAt_fst.prod (analyticAt_snd.fun_add (as'.comp_of_eq analyticAt_fst rfl))
    · exact analyticAt_fst.prod (analyticAt_snd.fun_sub (as'.comp_of_eq analyticAt_fst rfl))
    · simp [s0]
    · simp
    · simp
    · refine Eventually.of_forall fun z => ?_
      rw [shift]; simp
  refine ⟨a, ⟨fun j _ => ?_, ?_, ?_⟩, (s1.trans s2).trans s3⟩
  · exact Finset.analyticAt_fun_sum _ fun k _ => (ab k).fun_mul ((as'.fun_neg.fun_pow _).fun_mul analyticAt_const)
  · funext x
    simp only [a]
    rw [Finset.sum_eq_single m (fun k hk n => by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)]; simp) (by simp)]
    simp [bm]
  · refine Eventually.of_forall fun x => ?_
    simp only [a]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' m1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hk; omega)]; simp]
    simp only [Nat.add_sub_cancel, bm, s]
    have : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    simp; field_simp; ring

/-! ### Step 3: one blow-up -/

/-- The coefficients are divisible by powers of `x`, and the strict transform is the polynomial with the
divided coefficients. -/
lemma divide_coefficients {a : ℕ → ℂ → ℂ} (n : Normal a m) (o : HasOrder (poly a m) 0 m) :
    ∃ b, Normal b m ∧ (∀ j ≤ m, ∀ᶠ x in 𝓝 0, a j x = x ^ (m - j) * b j x) ∧
      ∀ c, ∀ᶠ w in 𝓝 ((0 : ℂ), c), strict (poly a m) m w = poly b m w := by
  classical
  let t (i : Fin (m + 1)) : ℂ := (i : ℕ)
  let V := Matrix.vandermonde t
  have V0 : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, Ne, Matrix.det_vandermonde_eq_zero_iff]
    rintro ⟨i, j, h, ne⟩
    exact ne (Fin.ext (Nat.cast_injective (R := ℂ) h))
  let G := strict (poly a m) m
  let b (j : ℕ) (x : ℂ) : ℂ := if h : j < m then ∑ i, V⁻¹ ⟨j, by omega⟩ i * G (x, t i) else 1
  have eq (x y : ℂ) : ∑ k : Fin (m + 1), a k x * x ^ (k : ℕ) * y ^ (k : ℕ) = x ^ m * G (x, y) := by
    rw [← strict_eq o.low, poly, ← Fin.sum_univ_eq_sum_range (fun j => a j x * (x * y) ^ j)]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_assoc]
  have rel (j : ℕ) (hj : j ≤ m) (x : ℂ) : x ^ m * b j x = a j x * x ^ j := by
    rcases hj.lt_or_eq with h | rfl
    · simp only [b, h, dite_true]
      rw [Finset.mul_sum]
      have (i : Fin (m + 1)) : x ^ m * (V⁻¹ ⟨j, by omega⟩ i * G (x, t i)) =
          ∑ k : Fin (m + 1), V⁻¹ ⟨j, by omega⟩ i * V i k * (a k x * x ^ (k : ℕ)) := by
        rw [mul_left_comm, ← eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp only [V, Matrix.vandermonde_apply]; ring
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_comm]
      simp only [← Finset.sum_mul]
      have inv (k : Fin (m + 1)) : ∑ i, V⁻¹ ⟨j, by omega⟩ i * V i k = if (⟨j, by omega⟩ : Fin (m + 1)) = k then 1 else 0 := by
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ V0, Matrix.one_apply]
      simp only [inv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp [b, n.top]
  have aG (c : ℂ) : AnalyticAt ℂ G (0, c) := strict_analytic o.an o.low c
  have ab (j : ℕ) : AnalyticAt ℂ (b j) 0 := by
    by_cases h : j < m
    · simp only [b, h, dite_true]
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.fun_mul
        ((aG (t i)).comp_of_eq (f := fun x : ℂ => (x, t i)) (analyticAt_id.prod analyticAt_const) rfl)
    · simp only [b, h, dite_false]; exact analyticAt_const
  have dv (j : ℕ) (hj : j ≤ m) : ∀ᶠ x in 𝓝 0, a j x = x ^ (m - j) * b j x := by
    refine ((n.an j hj).frequently_eq_iff_eventually_eq ((analyticAt_id.fun_pow (m - j)).fun_mul (ab j))).mp ?_
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with x x0
    apply mul_right_cancel₀ (pow_ne_zero j x0)
    rw [← rel j hj x]
    calc x ^ m * b j x = x ^ (m - j + j) * b j x := by rw [Nat.sub_add_cancel hj]
      _ = id x ^ (m - j) * b j x * x ^ j := by rw [pow_add]; simp only [id]; ring
  refine ⟨b, ⟨fun j _ => ab j, by funext x; simp [b], ?_⟩, dv, fun c => ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | m0
    · have := n.second.self_of_nhds; rw [n.top] at this; exact absurd this one_ne_zero
    refine ((ab (m - 1)).frequently_zero_iff_eventually_zero).mp (Eventually.frequently ?_)
    filter_upwards [(n.second.and (dv (m - 1) (by omega))).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with x hx x0
    rw [hx.1] at hx
    exact (mul_eq_zero.mp hx.2.symm).resolve_left (pow_ne_zero _ x0)
  · refine eq_off (aG c) (poly_analytic (fun j _ => ab j) c) (Eventually.of_forall fun w w0 => ?_)
    apply mul_left_cancel₀ (pow_ne_zero m w0)
    rw [show w = (w.1, w.2) from rfl, ← eq, poly, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun j => w.1 ^ m * (b j w.1 * w.2 ^ j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, rel k (by omega)]

lemma coeff_at (a : ℕ → ℂ → ℂ) (x : ℂ) {j : ℕ} (hj : j ≤ m) : (at' a m x).coeff j = a j x := by
  simp [at', coeff_X_pow, hj]

lemma at_zero {a : ℕ → ℂ → ℂ} (n : Normal a m) (o : HasOrder (poly a m) 0 m) :
    ∀ j < m, a j 0 = 0 := fun j hj => by
  obtain ⟨b, -, dv, -⟩ := divide_coefficients n o
  rw [(dv j hj.le).self_of_nhds, zero_pow (by omega), zero_mul]

/-- The direction `(0 : 1)` is not on the strict transform. -/
lemma not_vertical {a : ℕ → ℂ → ℂ} (n : Normal a m) (o : HasOrder (poly a m) 0 m) :
    chart (poly a m) m none (base none) ≠ 0 := by
  rw [chart_base]
  have : form (poly a m) 0 m (dir none) = (X ^ m : ℂ[X]).coeff m := by
    refine form_poly _ (fun lam => ?_) m
    simp only [dir, poly, zero_add, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [at_zero n o j (Finset.mem_range.mp hj), zero_mul], n.top]
    simp
  rw [this, coeff_X_pow_self]; exact one_ne_zero

/-- Step 3: if the order stays the same at a point, this is the point `x = t = 0`. -/
lemma only_origin {a : ℕ → ℂ → ℂ} (n : Normal a m) (m2 : 2 ≤ m) (o : HasOrder (poly a m) 0 m) {e : Pt}
    (h : HasOrder (chart (poly a m) m e) (base e) m) : e = some 0 := by
  obtain ⟨b, nb, -, eq⟩ := divide_coefficients n o
  obtain ⟨-, -, -, B⟩ := partsAB o (by omega)
  obtain ⟨⟨α, β, -, f, z⟩, -⟩ := B e h
  have p : at' b m 0 = ∑ k ∈ Finset.range (m + 1), C (β ^ k * α ^ (m - k) * (m.choose k : ℂ)) * X ^ k := by
    refine Polynomial.funext fun t => ?_
    have := (eq t).self_of_nhds
    rw [strict_zero, f, mul_one] at this
    rw [at_eval, ← this, add_comm, add_pow, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; ring
  have co (j : ℕ) (hj : j ≤ m) : b j 0 = β ^ j * α ^ (m - j) * (m.choose j : ℂ) := by
    rw [← coeff_at b 0 hj, p]
    simp [coeff_X_pow, hj, -map_mul, -map_pow]
  have h1 := co m le_rfl
  rw [nb.top] at h1
  have β0 : β ≠ 0 := by rintro rfl; simp [show m ≠ 0 by omega] at h1
  have h2 := co (m - 1) (by omega)
  rw [nb.second.self_of_nhds, show m - (m - 1) = 1 by omega, pow_one] at h2
  have ch : (m.choose (m - 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : m - 1 ≤ m)).ne'
  have α0 : α = 0 := by
    have := (mul_eq_zero.mp h2.symm).resolve_right ch
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ β0)
  rw [α0, zero_mul, zero_add] at z
  have := (mul_eq_zero.mp z).resolve_left β0
  cases e with
  | none => simp [dir] at this
  | some c => simpa [dir] using this

/-! ### Step 4: multiple parts do not appear -/

/-- A monic polynomial of degree `d` has a zero `z` with `|z| ^ d ≤ |p 0|`. -/
lemma small_root {p : ℂ[X]} (h : p.Monic) (d1 : 1 ≤ p.natDegree) :
    ∃ z, p.eval z = 0 ∧ ‖z‖ ^ p.natDegree ≤ ‖p.eval 0‖ := by
  have sp := IsAlgClosed.splits p
  have card : p.roots.card = p.natDegree := (splits_iff_card_roots.mp sp)
  have pr : p.eval 0 = (p.roots.map fun r => 0 - r).prod := by
    conv_lhs => rw [sp.eq_prod_roots_of_monic h]
    rw [eval_multiset_prod, Multiset.map_map]; simp
  by_contra! n
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.roots.card)
  -- the zero of least absolute value
  obtain ⟨w, hw, least⟩ := p.roots.toFinset.exists_min_image (fun z => ‖z‖) ⟨z, by simpa using hz⟩
  have hw' : w ∈ p.roots := by simpa using hw
  have k2 : ‖w‖ ^ p.natDegree ≤ ‖p.eval 0‖ := by
    rw [pr, ← card]
    have (s : Multiset ℂ) (r : ℝ) (r0 : 0 ≤ r) (hs : ∀ z ∈ s, r ≤ ‖z‖) :
        r ^ s.card ≤ ‖(s.map fun r => 0 - r).prod‖ := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons z s ih =>
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, zero_sub, norm_neg, pow_succ, mul_comm]
        exact mul_le_mul (hs z (Multiset.mem_cons_self _ _))
          (ih fun w hw => hs w (Multiset.mem_cons_of_mem hw)) (by positivity) (norm_nonneg _)
    exact this _ _ (norm_nonneg _) fun z hz => least z (by simpa using hz)
  exact absurd k2 (not_le.mpr (n w (isRoot_of_mem_roots hw')))

/-- A holomorphic function that vanishes at `0`, but not on `x = 0`, has zeros over all small `x`. -/
lemma zeros {A : ℂ × ℂ → ℂ} (a : AnalyticAt ℂ A 0) (A0 : A 0 = 0)
    (n : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), A (0, y) = 0) {Q : ℂ × ℂ → Prop} (hQ : ∀ᶠ z in 𝓝 0, Q z) :
    ∀ᶠ x in 𝓝 (0 : ℂ), ∃ y, Q (x, y) ∧ A (x, y) = 0 := by
  have t : analyticOrderAt (fun y => A (0, y)) 0 ≠ ⊤ := fun t => n (analyticOrderAt_eq_top.mp t)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp t
  have an : AnalyticAt ℂ (fun y => A (0, y)) 0 :=
    a.comp_of_eq (f := fun y : ℂ => ((0 : ℂ), y)) (analyticAt_const.prod analyticAt_id) rfl
  have d1 : 1 ≤ d := by
    by_contra h
    obtain rfl : d = 0 := by omega
    exact (an.analyticOrderAt_eq_zero.mp hd.symm) A0
  obtain ⟨c, U, hc, -, -, e⟩ := preparation a hd.symm
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp (hQ.and e)
  let i0 : Fin d := ⟨0, by omega⟩
  have small : ∀ᶠ x in 𝓝 (0 : ℂ), ‖c i0 x‖ < ε ^ d := by
    have := (hc i0).1.continuousAt.norm
    refine this.eventually_lt_const ?_
    simp only [(hc i0).2, norm_zero]; positivity
  filter_upwards [small, Metric.ball_mem_nhds 0 ε0] with x hx hx'
  let q : ℂ[X] := ∑ j : Fin d, C (c j x) * X ^ (j : ℕ)
  have dq : q.degree < d := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun j _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr j.isLt)
  have mo : (X ^ d + q).Monic := monic_X_pow_add dq
  have deg : (X ^ d + q).natDegree = d := natDegree_eq_of_degree_eq_some (by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  obtain ⟨y, hy, by'⟩ := small_root mo (by rw [deg]; exact d1)
  have q0 : (X ^ d + q).eval 0 = c i0 x := by
    simp only [q, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [zero_pow (by omega), zero_add, Finset.sum_eq_single i0 (fun j _ hj => ?_) (by simp)]
    · simp [i0]
    · have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp [this]
  rw [deg, q0] at by'
  have ly : ‖y‖ < ε := lt_of_pow_lt_pow_left₀ d ε0.le (by'.trans_lt hx)
  have := hε (y := (x, y)) (by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa using hx', ly⟩)
  refine ⟨y, this.1, ?_⟩
  rw [this.2]
  have hy' : y ^ d + ∑ j : Fin d, c j x * y ^ (j : ℕ) = 0 := by simpa [q, eval_finsetSum] using hy
  simp only [hy', mul_zero]

/-- Step 4. -/
lemma next_reduced {a : ℕ → ℂ → ℂ} (n : Normal a m) (o : HasOrder (poly a m) 0 m) (r : Reduced (poly a m)) {e : Pt}
    (h : chart (poly a m) m e (base e) = 0) : Reduced (next (poly a m) m e) := by
  cases e with
  | none => exact absurd h (not_vertical n o)
  | some c =>
  rintro ⟨A, B, aA, aB, A0, e⟩
  obtain ⟨b, nb, -, eq⟩ := divide_coefficients n o
  have nz : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), A (0, y) = 0 := by
    intro hA
    have t : Tendsto (fun y : ℂ => ((0 : ℂ), y)) (𝓝 0) (𝓝 0) := by
      have : Continuous fun y : ℂ => ((0 : ℂ), y) := by fun_prop
      exact this.tendsto 0
    have z : ∀ᶠ y in 𝓝 (0 : ℂ), (at' b m 0).eval (c + y) = 0 := by
      filter_upwards [hA, t.eventually e] with y h1 h2
      rw [at_eval, ← (eq (c + y)).self_of_nhds]
      rw [h1] at h2
      simpa [next, chart, base] using h2
    have p0 : at' b m 0 ≠ 0 := fun h0 => by
      have := coeff_at (m := m) b 0 le_rfl
      rw [h0, nb.top] at this; simp at this
    have fin : {y : ℂ | (at' b m 0).eval (c + y) = 0}.Finite := by
      refine Set.Finite.preimage (f := fun y => c + y) (fun _ _ _ _ h => add_left_cancel h) ((at' b m 0).roots.toFinset.finite_toSet) |>.subset ?_
      intro y hy
      simpa [p0] using hy
    have : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∉ {y : ℂ | (at' b m 0).eval (c + y) = 0} := by
      have h := (fin.subset Set.sdiff_subset : ({y : ℂ | (at' b m 0).eval (c + y) = 0} \ {0}).Finite).isClosed.isOpen_compl.mem_nhds
        (x := (0 : ℂ)) (by simp)
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y h1 h2 h3
      exact h1 ⟨h3, h2⟩
    obtain ⟨y, h1, h2⟩ := (this.and (z.filter_mono nhdsWithin_le_nhds)).exists
    exact h1 h2
  have good : ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), (∀ᶠ w in 𝓝 z, next (poly a m) m (some c) w = A w ^ 2 * B w) ∧
      AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z :=
    (eventually_eventually_nhds.mpr e).and (aA.eventually_analyticAt.and aB.eventually_analyticAt)
  refine multiple n.an n.top (at_zero n o) ?_ r
  filter_upwards [(zeros aA A0 nz good).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx x0
  obtain ⟨y, ⟨ev, dA, dB⟩, Ay⟩ := hx
  have x0 : x ≠ 0 := x0
  let l : ℂ → ℂ × ℂ := fun s => (x, s)
  have dl : DifferentiableAt ℂ l y := by fun_prop
  have hA : DifferentiableAt ℂ (fun s => A (l s)) y := dA.differentiableAt.comp y dl
  have hB : DifferentiableAt ℂ (fun s => B (l s)) y := dB.differentiableAt.comp y dl
  have line (s : ℂ) : (at' a m x).eval (x * (c + s)) = x ^ m * next (poly a m) m (some c) (l s) := by
    rw [at_eval, strict_eq o.low]
    simp [next, chart, base, l]
  have d1 : HasDerivAt (fun s => (at' a m x).eval (x * (c + s))) ((derivative (at' a m x)).eval (x * (c + y)) * x) y := by
    have i : HasDerivAt (fun s => x * (c + s)) x y := by
      simpa using ((hasDerivAt_id y).const_add c).const_mul x
    exact ((at' a m x).hasDerivAt _).comp y i
  have d2 := ((hA.hasDerivAt.pow 2).mul hB.hasDerivAt).const_mul (x ^ m)
  have d3 := d2.congr_of_eventuallyEq (f₁ := fun s => (at' a m x).eval (x * (c + s))) (by
    filter_upwards [dl.continuousAt.tendsto.eventually ev] with s hs
    rw [line, hs]; rfl)
  have d4 := d1.unique d3
  refine ⟨x * (c + y), ?_, ?_⟩
  · rw [line, ev.self_of_nhds, Ay]; simp
  · have : (derivative (at' a m x)).eval (x * (c + y)) * x = 0 := by rw [d4]; simp [l, Ay]
    exact (mul_eq_zero.mp this).resolve_right x0

/-! ### Step 5: the end -/

/-- Step 2: not all coefficients are `0`. -/
lemma some_coefficient {a : ℕ → ℂ → ℂ} (n : Normal a m) (m2 : 2 ≤ m) (r : Reduced (poly a m)) :
    ∃ j < m, ¬ ∀ᶠ x in 𝓝 0, a j x = 0 := by
  by_contra! h
  refine r ⟨fun z => z.2, fun z => z.2 ^ (m - 2), analyticAt_snd, analyticAt_snd.fun_pow _, rfl, ?_⟩
  have all := (Filter.eventually_all_finset (Finset.range m)).mpr fun j hj => h j (Finset.mem_range.mp hj)
  have t : Tendsto (fun z : ℂ × ℂ => z.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  filter_upwards [t.eventually all] with z hz
  rw [poly, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul], n.top,
    ← pow_add, show 2 + (m - 2) = m by omega]
  simp

/-- As long as the order is `m`, the order of each coefficient drops by `m - j`, that is, the slope drops
by `1`; so after finitely many steps all orders are smaller. -/
lemma normal_ends (m2 : 2 ≤ m) (ih : ∀ k < m, ∀ F, HasOrder F 0 k → Reduced F → ∃ n, Ends n F)
    {j : ℕ} (hj : j < m) (N : ℕ) : ∀ a, Normal a m → HasOrder (poly a m) 0 m → Reduced (poly a m) →
      analyticOrderAt (a j) 0 = N → ∃ n, Ends n (poly a m) := by
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro a n o r hN
    refine all_ends o (by omega) fun e he => ?_
    obtain ⟨-, a2, a3, -⟩ := partsAB o (by omega)
    obtain ⟨k, ok, -⟩ := a2 e
    have km : k ≤ m := by simpa using a3 {e} (fun _ => k) (by simpa using ok)
    have re := next_reduced n o r he
    rcases km.lt_or_eq with lt | rfl
    · exact ih k lt _ ((next_order o e k).mpr ok) re
    · obtain rfl := only_origin n m2 o ok
      obtain ⟨b, nb, dv, eq⟩ := divide_coefficients n o
      have s : Sim (next (poly a k) k (some 0)) (poly b k) := .of_eq (by
        filter_upwards [eq 0] with w hw
        rw [← hw]
        simp only [next, chart, base]
        rw [show ((0 : ℂ), (0 : ℂ)) + w = w from zero_add w])
      have aP : AnalyticAt ℂ (poly b k) 0 := poly_analytic nb.an 0
      have ob := (s.order aP k).mp ((next_order o _ k).mpr ok)
      have ord : analyticOrderAt (a j) 0 = (k - j : ℕ) + analyticOrderAt (b j) 0 := by
        have h1 : a j =ᶠ[𝓝 0] (fun x => x ^ (k - j)) * b j := dv j hj.le
        have ap : AnalyticAt ℂ (fun x : ℂ => x ^ (k - j)) 0 := analyticAt_id.fun_pow _
        rw [analyticOrderAt_congr h1, analyticOrderAt_mul ap (nb.an j hj.le)]
        congr 1
        exact ap.analyticOrderAt_eq_natCast.mpr ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩
      have fin : analyticOrderAt (b j) 0 ≠ ⊤ := fun t => by
        rw [t, hN] at ord; simp at ord
      obtain ⟨N', hN'⟩ := ENat.ne_top_iff_exists.mp fin
      rw [hN, ← hN'] at ord
      have ord' : N = k - j + N' := by exact_mod_cast ord
      obtain ⟨l, hl⟩ := ihN N' (by omega) b nb ob (s.reduced re) hN'.symm
      exact ⟨l, ends_sim s aP hl⟩

/-- The induction on the order. -/
lemma all (m : ℕ) : ∀ F, HasOrder F 0 m → Reduced F → ∃ n, Ends n F := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F o r
    by_cases m2 : 2 ≤ m
    · obtain ⟨a, n, s⟩ := normal_form o (by omega)
      have aP : AnalyticAt ℂ (poly a m) 0 := poly_analytic n.an 0
      have rP := s.reduced r
      obtain ⟨j, hj, nj⟩ := some_coefficient n m2 rP
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp fun t => nj (analyticOrderAt_eq_top.mp t)
      obtain ⟨l, hl⟩ := normal_ends m2 ih hj N a n ((s.order aP m).mp o) rP hN.symm
      exact ⟨l, ends_sim s aP hl⟩
    · exact ⟨0, fun k ok => by rw [ok.unique o]; omega⟩

/-- geo.blow-ups.resolution.proof. Let `F` be reduced with the order `m ≥ 1` at `0`. Blow up `0`, and in
each further step all points over `0` at which the strict transform has an order `≥ 2`. There is an `n`
such that after `n` further steps there are no such points. In each step only finitely many points of
the new exceptional curve are on the strict transform, and where its order is `1`, it is `w = 0` for a
coordinate `w`. -/
theorem resolution (o : HasOrder F 0 m) (m1 : 1 ≤ m) (r : Reduced F) :
    (∃ n, ∀ e, Ends n (next F m e)) ∧
    (∀ G k, HasOrder G 0 k → 1 ≤ k → {e | chart G k e (base e) = 0}.Finite) ∧
    ∀ G, HasOrder G 0 1 → ∃ φ ψ, Change φ ψ ∧ ∀ᶠ z in 𝓝 0, G (φ z) = z.2 := by
  refine ⟨?_, fun G k => points_finite, fun G => smooth⟩
  rcases m1.eq_or_lt with rfl | m2
  · refine ⟨0, fun e k ok => ?_⟩
    obtain ⟨-, a2, a3, -⟩ := partsAB o le_rfl
    simpa using a3 {e} (fun _ => k) (by simpa using (next_order o e k).mp ok)
  · obtain ⟨n, hn⟩ := all m F o r
    exact ⟨n, fun e => hn.succ m o m2 e⟩
end
end Arche.Lessons.GeoBlowUps.Resolution
