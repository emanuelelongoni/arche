import Arche.Lessons.Next.N1Circle.HalfAngles
import Arche.Lessons.Next.N1Circle.Entire
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Claims of the reading "Which domains have elements that never finish factoring?"

`T` is the ring `Trig` of real trigonometric polynomials, `T_k` the ring of the functions
`t ↦ f(t/2ᵏ)` with `f` in `T` (the map `inn k`), and `E` the ring of entire functions.
-/

namespace Arche.Lessons.Claims.PidB8

open Arche.Lessons.Next.N1Circle
open Arche.Lessons.Next.N1Circle.HalfAngles
open Arche.Lessons.Next.N1Circle.Entire

/-- m1. -/
theorem half_angle_divisor (t : ℝ) :
    let p := Real.cos (t / 2);
    let q := Real.sin (t / 2);
    let d := Real.sin t * (p - q);
    let f := Real.sin t * Real.cos t;
    let g := Real.sin t * (Real.cos t + Real.sin t - 1);
    f = d * (p + q) ∧ g = 2 * q * d ∧ d = p * f + (q - p) / 2 * g := by
  intro p q d f g
  have h1 : p ^ 2 + q ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have ht : t = 2 * (t / 2) := by ring
  have hs : Real.sin t = 2 * q * p := by
    conv_lhs => rw [ht]
    exact Real.sin_two_mul _
  have hc : Real.cos t = p ^ 2 - q ^ 2 := by
    conv_lhs => rw [ht]
    rw [Real.cos_two_mul']
  have hf : f = d * (p + q) := by
    simp only [f, d]; rw [hc]; ring
  have hg : g = 2 * q * d := by
    have : Real.cos t + Real.sin t - 1 = 2 * q * (p - q) := by
      rw [hc, hs]; linear_combination h1
    simp only [g, d]; rw [this]; ring
  refine ⟨hf, hg, ?_⟩
  rw [hf, hg]
  linear_combination (-d) * h1

/-- m2. -/
theorem sines_ideal_not_fg : ¬ (Ideal.span (Set.range sinHalf)).FG := by
  rintro ⟨s, hs⟩
  obtain ⟨d, hd⟩ := finite_principal s
  exact not_principal ⟨d, hs.symm.trans hd⟩

/-- m3. -/
theorem infinite_chain {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0)
    (hu : ¬ IsUnit a) (hn : ¬ ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = a) :
    ∃ c : ℕ → R, c 0 = a ∧ ∀ i, c (i + 1) ∣ c i ∧ ¬ c i ∣ c (i + 1) := by
  let Bad : R → Prop := fun x => x ≠ 0 ∧ ¬ IsUnit x ∧
    ¬ ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = x
  have step : ∀ x : {x // Bad x}, ∃ y : {x // Bad x}, y.1 ∣ x.1 ∧ ¬ x.1 ∣ y.1 := by
    rintro ⟨x, x0, xu, xn⟩
    have hi : ¬ Irreducible x := fun h => xn ⟨{x}, by simpa using h, by simp⟩
    obtain ⟨b, c, e, hb, hc⟩ : ∃ b c, x = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
      by_contra no
      push Not at no
      exact hi ⟨xu, fun b c e => or_iff_not_imp_left.mpr (no b c e)⟩
    have pick : ∀ b c : R, x = b * c → ¬ IsUnit b → ¬ IsUnit c →
        (¬ ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = b) →
        ∃ y : {x // Bad x}, y.1 ∣ x ∧ ¬ x ∣ y.1 := by
      intro b c e hb hc hbn
      have b0 : b ≠ 0 := by rintro rfl; exact x0 (by rw [e, zero_mul])
      refine ⟨⟨b, b0, hb, hbn⟩, ⟨c, e⟩, fun ⟨e', h'⟩ => hc ?_⟩
      have : b * (c * e') = b * 1 := by rw [← mul_assoc, ← e, mul_one, ← h']
      exact IsUnit.of_mul_eq_one e' (mul_left_cancel₀ b0 this)
    by_cases h1 : ∃ s : Multiset R, (∀ q ∈ s, Irreducible q) ∧ s.prod = b
    · refine pick c b (by rw [e, mul_comm]) hc hb fun h2 => xn ?_
      obtain ⟨s, hs, es⟩ := h1
      obtain ⟨r, hr, er⟩ := h2
      refine ⟨s + r, fun q hq => ?_, by rw [Multiset.prod_add, es, er, e]⟩
      exact (Multiset.mem_add.mp hq).elim (hs q) (hr q)
    · exact pick b c e hb hc h1
  choose next hnext using step
  refine ⟨fun i => ((next^[i]) ⟨a, ha, hu, hn⟩).1, rfl, fun i => ?_⟩
  simp only [Function.iterate_succ_apply']
  exact hnext _

/-- m4. The points of the circle are the complex numbers of absolute value `1`. -/
theorem halved_list_even (D : Multiset ℂ) (hD : ∀ a ∈ D, ‖a‖ = 1) (k : ℕ) (hk : 1 ≤ k) :
    (∃ E : Multiset ℂ, ∀ b, E.count b = D.count (b ^ 2 ^ k)) ∧
    ∀ E : Multiset ℂ, (∀ b, E.count b = D.count (b ^ 2 ^ k)) →
      (∀ b ∈ E, ‖b‖ = 1) ∧ Even E.card := by
  have hn : 0 < 2 ^ k := by positivity
  have hz := Complex.isPrimitiveRoot_exp (2 ^ k) hn.ne'
  let F : Multiset ℂ := D.bind fun a => Polynomial.nthRoots (2 ^ k) a
  have a0 : ∀ a ∈ D, a ≠ 0 := fun a ha h => by
    have := hD a ha
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have one : ∀ a ∈ D, ∀ b : ℂ,
      (Polynomial.nthRoots (2 ^ k) a).count b = if b ^ 2 ^ k = a then 1 else 0 := by
    intro a ha b
    have nd := hz.nthRoots_nodup (a0 a ha)
    split_ifs with h
    · exact Multiset.count_eq_one_of_mem nd ((Polynomial.mem_nthRoots hn).mpr h)
    · exact Multiset.count_eq_zero_of_notMem fun hb => h ((Polynomial.mem_nthRoots hn).mp hb)
  have card : ∀ a ∈ D, (Polynomial.nthRoots (2 ^ k) a).card = 2 ^ k := by
    intro a _
    rw [hz.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq a hn)]
  have key : ∀ D' : Multiset ℂ, (∀ a ∈ D', a ∈ D) → ∀ b,
      (D'.bind fun a => Polynomial.nthRoots (2 ^ k) a).count b = D'.count (b ^ 2 ^ k) ∧
      (D'.bind fun a => Polynomial.nthRoots (2 ^ k) a).card = 2 ^ k * D'.card := by
    intro D'
    induction D' using Multiset.induction_on with
    | empty => simp
    | cons a D' ih =>
      intro h b
      have ha := h a (Multiset.mem_cons_self _ _)
      obtain ⟨i1, i2⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)) b
      rw [Multiset.cons_bind, Multiset.count_add, Multiset.card_add, i1, i2, one a ha,
        card a ha, Multiset.count_cons, Multiset.card_cons]
      exact ⟨add_comm _ _, by ring⟩
  have hF : ∀ b, F.count b = D.count (b ^ 2 ^ k) := fun b => (key D (fun _ h => h) b).1
  refine ⟨⟨F, hF⟩, fun E hE => ?_⟩
  have e : E = F := by
    ext b
    rw [hE, hF]
  refine ⟨fun b hb => ?_, ?_⟩
  · have h1 : b ^ 2 ^ k ∈ D := by
      rw [← Multiset.count_pos, ← hE, Multiset.count_pos]
      exact hb
    have h2 := hD _ h1
    rw [norm_pow] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp h2
  · rw [e, (key D (fun _ h => h) 0).2]
    exact ((Nat.even_pow.mpr ⟨even_two, by omega⟩ : Even (2 ^ k))).mul_right _

theorem dbl_sin (k : ℤ) : dbl (sin k) = sin (2 * k) := trig_ext fun t => by
  rw [val_dbl, val_sin, val_sin]
  push_cast
  ring_nf

theorem dbl_cos (k : ℤ) : dbl (cos k) = cos (2 * k) := trig_ext fun t => by
  rw [val_dbl, val_cos, val_cos]
  push_cast
  ring_nf

/-- m5. `T_1` is the copy of `T` in the variable `s = t/2`; `dbl f` is the function `f` of `T`
written as a function of `s` (first line). -/
theorem gcd_after_halving :
    (∀ f : Trig, fn 1 (dbl f) = fn 0 f) ∧
    (∀ f g : Trig, f ≠ 0 → g ≠ 0 → ∃ d : Trig, d ∣ dbl f ∧ d ∣ dbl g ∧
      (∀ e, e ∣ dbl f → e ∣ dbl g → e ∣ d) ∧ ∃ x y : Trig, d = x * dbl f + y * dbl g) ∧
    ((∀ t : ℝ, val (t / 2 ^ 1) (sin 1) = (Real.sin (t / 2) : ℝ)) ∧
      sin 1 ∣ dbl (1 - cos 1) ∧ sin 1 ∣ dbl (sin 1) ∧
      (∀ e, e ∣ dbl (1 - cos 1) → e ∣ dbl (sin 1) → e ∣ sin 1) ∧
      ∃ x y : Trig, sin 1 = x * dbl (1 - cos 1) + y * dbl (sin 1)) ∧
    ¬ ∃ d x y : Trig, d ∣ 1 - cos 1 ∧ d ∣ sin 1 ∧ d = x * (1 - cos 1) + y * sin 1 := by
  have gcd_of : ∀ d a b x y : Trig, d = x * a + y * b → ∀ e, e ∣ a → e ∣ b → e ∣ d := by
    intro d a b x y h e ha hb
    rw [h]
    exact dvd_add (ha.mul_left _) (hb.mul_left _)
  have h1 : dbl (1 - cos 1) = 2 * sin 1 * sin 1 := by
    rw [map_sub, map_one, dbl_cos]
    refine trig_ext fun t => ?_
    simp only [two_mul, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul,
      Subalgebra.coe_one, map_sub, map_add, map_mul, map_one, val_cos, val_sin]
    have e : (((1 + 1 : ℤ)) : ℝ) * t = 2 * t := by push_cast; ring
    rw [e, Int.cast_one, one_mul]
    have : 1 - Real.cos (2 * t) = (Real.sin t + Real.sin t) * Real.sin t := by
      rw [Real.cos_two_mul']
      linear_combination -(Real.cos_sq_add_sin_sq t)
    exact_mod_cast this
  have h2 : dbl (sin 1) = 2 * sin 1 * cos 1 := by
    rw [dbl_sin]
    exact Degree.sin_two
  have bez : (sin 1 : Trig) = (algebraMap ℝ Trig (1/2) * sin 1) * dbl (1 - cos 1) +
      (algebraMap ℝ Trig (1/2) * cos 1) * dbl (sin 1) := by
    have half : algebraMap ℝ Trig (1/2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ Trig) 2, ← map_mul]
      norm_num
    rw [h1, h2]
    linear_combination (-(sin 1 : Trig)) * Degree.circle -
      (sin 1 : Trig) * (sin 1 ^ 2 + cos 1 ^ 2) * half
  refine ⟨fun f => fn_dbl 0 f, fun f g _ _ => ?_, ⟨fun t => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · classical
    obtain ⟨d, hd⟩ := dbl_principal {f, g}
    rw [Finset.coe_pair, Set.image_pair] at hd
    have m1 : dbl f ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    have m2 : dbl g ∈ Ideal.span {d} := hd ▸ Ideal.subset_span (by simp)
    have m3 : d ∈ Ideal.span {dbl f, dbl g} := hd ▸ Ideal.mem_span_singleton_self d
    obtain ⟨x, y, h⟩ := Ideal.mem_span_pair.mp m3
    exact ⟨d, Ideal.mem_span_singleton.mp m1, Ideal.mem_span_singleton.mp m2,
      gcd_of d _ _ x y h.symm, x, y, h.symm⟩
  · rw [val_sin]
    simp
  · exact ⟨2 * sin 1, by rw [h1]; ring⟩
  · exact ⟨2 * cos 1, by rw [h2]; ring⟩
  · exact gcd_of _ _ _ _ _ bez
  · exact ⟨_, _, bez⟩
  · rintro ⟨d, x, y, ⟨a, ha⟩, ⟨b, hb⟩, hd⟩
    have hsin : Irreducible (sin 1 : Trig) := Degree.sine.2.1
    have ev0 := congrArg (fun k : Trig => val 0 k) hd
    rcases hsin.isUnit_or_isUnit hb with du | bu
    swap
    · obtain ⟨u, hu⟩ := bu
      have hsd : (sin 1 : Trig) ∣ 1 - cos 1 := by
        refine dvd_trans ?_ ⟨a, ha⟩
        exact ⟨((u⁻¹ : Trigˣ) : Trig), by rw [hb, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩
      obtain ⟨c, hc⟩ := hsd
      have := congrArg (fun k : Trig => val Real.pi k) hc
      simp [val_sin, val_cos, Subalgebra.coe_mul] at this
    · obtain ⟨r, hr, rfl⟩ := (Degree.unit_iff d).mp du
      simp [val_sin, val_cos, Subalgebra.coe_add, Subalgebra.coe_mul] at ev0
      exact hr ev0

/-- The function `sin πz / (z - N)`, continued at `N`. -/
noncomputable def quot (N : ℤ) : E :=
  ⟨dslope sinPi.1 N, by
    have h : DifferentiableOn ℂ (dslope sinPi.1 N) Set.univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr sinPi.2.differentiableOn
    exact differentiableOn_univ.mp h⟩

/-- m6. -/
theorem vanishing_ideal_not_fg : ∃ J : Ideal E,
    (∀ f : E, f ∈ J ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → f.1 n = 0) ∧ ¬ J.FG := by
  let J : Ideal E :=
    { carrier := {f | ∃ N : ℤ, ∀ n : ℤ, N ≤ n → f.1 n = 0}
      zero_mem' := ⟨0, fun _ _ => rfl⟩
      add_mem' := by
        rintro f g ⟨N, hf⟩ ⟨M, hg⟩
        refine ⟨max N M, fun n hn => ?_⟩
        change f.1 n + g.1 n = 0
        rw [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn), add_zero]
      smul_mem' := by
        rintro a f ⟨N, hf⟩
        refine ⟨N, fun n hn => ?_⟩
        change a.1 n * f.1 n = 0
        rw [hf n hn, mul_zero] }
  refine ⟨J, fun f => Iff.rfl, ?_⟩
  rintro ⟨s, hs⟩
  have common : ∀ t : Finset E, (∀ f ∈ t, f ∈ J) →
      ∃ N : ℤ, ∀ f ∈ t, ∀ n : ℤ, N ≤ n → f.1 n = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨0, by simp⟩
    | insert f t _ ih =>
      intro h
      obtain ⟨N, hN⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
      obtain ⟨M, hM⟩ := h f (Finset.mem_insert_self _ _)
      refine ⟨max N M, fun g hg n hn => ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hM n (le_trans (le_max_right _ _) hn)
      · exact hN g hg n (le_trans (le_max_left _ _) hn)
  obtain ⟨N, hN⟩ := common s fun f hf => hs ▸ Ideal.subset_span hf
  have all : ∀ f ∈ J, f.1 (N : ℂ) = 0 := by
    intro f hf
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hN x hx N le_rfl
    | zero => rfl
    | add x y _ _ hx hy =>
      change x.1 (N : ℂ) + y.1 (N : ℂ) = 0
      rw [hx, hy, add_zero]
    | smul a x _ hx =>
      change a.1 (N : ℂ) * x.1 (N : ℂ) = 0
      rw [hx, mul_zero]
  have mem : quot N ∈ J := by
    refine ⟨N + 1, fun n hn => ?_⟩
    have ne : (n : ℂ) ≠ (N : ℂ) := by
      have : n ≠ N := by omega
      exact_mod_cast this
    change dslope sinPi.1 (N : ℂ) (n : ℂ) = 0
    rw [dslope_of_ne _ ne, slope_def_field, sinPi_int, sinPi_int, sub_zero, zero_div]
  have h0 := all _ mem
  change dslope sinPi.1 (N : ℂ) (N : ℂ) = 0 at h0
  rw [dslope_same] at h0
  have hd : HasDerivAt sinPi.1 (Complex.cos (Real.pi * N) * (Real.pi * 1)) (N : ℂ) :=
    ((hasDerivAt_id (N : ℂ)).const_mul (Real.pi : ℂ)).csin
  rw [hd.deriv, mul_one] at h0
  have hc : Complex.cos (Real.pi * N) ≠ 0 := by
    intro hc
    have h1 := Complex.sin_sq_add_cos_sq (Real.pi * N)
    have h2 : Complex.sin (Real.pi * N) = 0 := sinPi_int N
    rw [h2, hc] at h1
    norm_num at h1
  exact mul_ne_zero hc (by exact_mod_cast Real.pi_ne_zero) h0

/-- m7. Proved for all `k ≥ 0`. -/
theorem roots_of_two :
    let r : ℕ → ℝ := fun k => (2 : ℝ) ^ ((1 : ℝ) / 2 ^ k);
    let R : Subring ℝ := Subring.closure (Set.range fun k => r (k + 1));
    ∃ a : ℕ → R, (∀ k, (a k : ℝ) = r k) ∧ ¬ IsUnit (2 : R) ∧
      ∀ k, a (k + 1) ∣ a k ∧ ¬ a k ∣ a (k + 1) := by
  intro r R
  have r0 : r 0 = 2 := by simp [r]
  have pow : ∀ k, r k ^ 2 ^ k = 2 := by
    intro k
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : (1 : ℝ) / 2 ^ k * ((2 ^ k : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have sq : ∀ k, r (k + 1) ^ 2 = r k := by
    intro k
    simp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  have mem : ∀ k, r k ∈ R := by
    intro k
    cases k with
    | zero =>
      rw [r0]
      exact ofNat_mem R 2
    | succ k => exact Subring.subset_closure ⟨k, rfl⟩
  have nu : ¬ IsUnit (2 : R) := by
    intro h
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have hy' : (2 : ℝ) * (y : ℝ) = 1 := by
      have := congrArg (fun z : R => (z : ℝ)) hy
      push_cast at this
      exact this
    have int : IsIntegral ℤ (y : ℝ) := by
      have hle : R ≤ (integralClosure ℤ ℝ).toSubring := by
        refine Subring.closure_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change IsIntegral ℤ (r (k + 1))
        refine IsIntegral.of_pow (n := 2 ^ (k + 1)) (by positivity) ?_
        rw [pow]
        exact isIntegral_algebraMap (R := ℤ) (x := 2)
      exact hle y.2
    have e : (y : ℝ) = algebraMap ℚ ℝ (1 / 2) := by
      rw [eq_ratCast]
      push_cast
      linarith
    rw [e] at int
    replace int : IsIntegral ℤ (1 / 2 : ℚ) := int.tower_bot (algebraMap ℚ ℝ).injective
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
    have h2 : (2 : ℚ) * (n : ℚ) = 1 := by
      have : (n : ℚ) = 1 / 2 := by simpa using hn
      rw [this]
      norm_num
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  let a : ℕ → R := fun k => ⟨r k, mem k⟩
  have asq : ∀ k, a (k + 1) ^ 2 = a k := fun k => Subtype.ext (sq k)
  have apow : ∀ k, a k ^ 2 ^ k = 2 := fun k => Subtype.ext (by
    change r k ^ 2 ^ k = ((2 : R) : ℝ)
    rw [pow]
    norm_cast)
  refine ⟨a, fun _ => rfl, nu, fun k => ⟨⟨a (k + 1), by rw [← pow_two, asq]⟩, ?_⟩⟩
  rintro ⟨e, he⟩
  have a0 : a (k + 1) ≠ 0 := by
    intro h
    have : r (k + 1) = 0 := congrArg Subtype.val h
    have h2 := pow (k + 1)
    rw [this, zero_pow (by positivity)] at h2
    norm_num at h2
  have h1 : a (k + 1) * (a (k + 1) * e) = a (k + 1) * 1 := by
    rw [← mul_assoc, ← pow_two, asq, ← he, mul_one]
  have u : IsUnit (a (k + 1)) := IsUnit.of_mul_eq_one e (mul_left_cancel₀ a0 h1)
  exact nu (apow (k + 1) ▸ u.pow _)
/-! ## Drills -/

theorem prod_irreducible_deg (s : Multiset Trig) (hs : ∀ p ∈ s, Irreducible p) :
    s.prod ≠ 0 ∧ deg (s.prod : Trig) = s.card := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Multiset.prod_zero, ← map_one (algebraMap ℝ Trig), Degree.deg_const]
    rfl
  | cons p s ih =>
    obtain ⟨h0, hd⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
    have hp := hs p (Multiset.mem_cons_self _ _)
    have h := Degree.mul_deg hp.ne_zero h0
    rw [Multiset.prod_cons, Multiset.card_cons]
    refine ⟨h.1, ?_⟩
    rw [h.2, hd, (Primes.primes.1 p).mp hp, add_comm]

/-- dev.ring.circle.halves.nothing-is-last/degrees-in-the-tower. `T_k` is written in the variable `s = t/2ᵏ`, so `sin t` in `T_3` is
`sin 8`, and `cos (t/2)` in `T_2` is `cos 2`. -/
theorem degrees_in_the_tower :
    ((∀ t : ℝ, (fn 3 (sin 8)) t = (Real.sin t : ℝ)) ∧ deg (sin 8 : Trig) = 8) ∧
    ((∀ t : ℝ, (fn 2 (cos 2)) t = (Real.cos (t / 2) : ℝ)) ∧ deg (cos 2 : Trig) = 2) ∧
    ((∃ s : Multiset Trig, (∀ p ∈ s, Irreducible p) ∧ s.prod = sin 8 ∧ s.card = 8) ∧
      ∀ s : Multiset Trig, (∀ p ∈ s, Irreducible p) → Associated s.prod (sin 8) → s.card = 8) ∧
    ((∀ p : Trig, Irreducible p → deg p = 1) ∧
      ∀ f g : Trig, f ≠ 0 → g ≠ 0 → deg (f * g : Trig) = deg f + deg g) := by
  have s1 : (sin 1 : Trig) ≠ 0 := Degree.sine.2.1.ne_zero
  have c1' : deg (cos 1 : Trig) = 1 := by
    rw [Degree.cos_eq_line]
    exact Degree.deg_line (Or.inl one_ne_zero)
  have c1 : (cos 1 : Trig) ≠ 0 := by
    intro h
    rw [h] at c1'
    simp [deg] at c1'
  have e8 : (sin 8 : Trig) = dbl (dbl (dbl (sin 1))) := by
    rw [dbl_sin, dbl_sin, dbl_sin]
    norm_num
  have d8 : deg (sin 8 : Trig) = 8 := by
    rw [e8, deg_dbl (dbl_ne (dbl_ne s1)), deg_dbl (dbl_ne s1), deg_dbl s1, Degree.sine.1]
  have n8 : (sin 8 : Trig) ≠ 0 := by
    rw [e8]
    exact dbl_ne (dbl_ne (dbl_ne s1))
  have u8 : ¬ IsUnit (sin 8 : Trig) := by
    rw [Degree.unit_iff_deg n8, d8]
    omega
  refine ⟨⟨fun t => ?_, d8⟩, ⟨fun t => ?_, ?_⟩, ⟨?_, fun s hs h => ?_⟩,
    fun p hp => (Primes.primes.1 p).mp hp, fun f g hf hg => (Degree.mul_deg hf hg).2⟩
  · rw [fn_apply, val_sin]
    congr 2
    push_cast
    ring
  · rw [fn_apply, val_cos]
    congr 2
    push_cast
    ring
  · rw [show (2 : ℤ) = 2 * 1 by norm_num, ← dbl_cos, deg_dbl c1, c1']
  · obtain ⟨s, hs, e⟩ := Degree.factor _ _ n8 u8 rfl
    refine ⟨s, hs, e, ?_⟩
    rw [← (prod_irreducible_deg s hs).2, e, d8]
  · obtain ⟨u, hu⟩ := h
    obtain ⟨h0, hd⟩ := prod_irreducible_deg s hs
    have := (Degree.mul_deg h0 u.ne_zero).2
    rw [hu, d8, (Degree.unit_iff_deg u.ne_zero).mp u.isUnit] at this
    omega

theorem val_cos_half : val (Real.pi / 2) (cos 1) = 0 := by simp

/-- dev.ring.circle.halves.nothing-is-last/divisor-after-halving. In the variable `s = t/2` the options are `sin 1`, `cos 1`, `cos 1 ^ 2`
and `1`; the ideal is generated by the second and by none of the others. -/
theorem divisor_after_halving :
    let J : Ideal Trig := Ideal.span {dbl (sin 1), dbl (1 + cos 1)};
    J = Ideal.span {cos 1} ∧ J ≠ Ideal.span {sin 1} ∧ J ≠ Ideal.span {cos 1 ^ 2} ∧
      J ≠ Ideal.span {1} ∧
      dbl (sin 1) = 2 * sin 1 * cos 1 ∧ dbl (1 + cos 1) = 2 * cos 1 * cos 1 ∧
      (sin 1 : Trig) ^ 2 + cos 1 ^ 2 = 1 := by
  intro J
  have h1 : dbl (sin 1) = 2 * sin 1 * cos 1 := by
    rw [dbl_sin]
    exact Degree.sin_two
  have h2 : dbl (1 + cos 1) = 2 * cos 1 * cos 1 := by
    rw [map_add, map_one, dbl_cos]
    refine trig_ext fun t => ?_
    simp only [two_mul, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one, map_add,
      map_mul, map_one, val_cos]
    have e : (((1 + 1 : ℤ)) : ℝ) * t = 2 * t := by push_cast; ring
    rw [e, Int.cast_one, one_mul]
    have : 1 + Real.cos (2 * t) = (Real.cos t + Real.cos t) * Real.cos t := by
      rw [Real.cos_two_mul]
      ring
    exact_mod_cast this
  have eJ : J = Ideal.span {cos 1} := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.mpr ⟨2 * sin 1, by rw [h1]; ring⟩
      · exact Ideal.mem_span_singleton.mpr ⟨2 * cos 1, by rw [h2]; ring⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      refine Ideal.mem_span_pair.mpr
        ⟨algebraMap ℝ Trig (1/2) * sin 1, algebraMap ℝ Trig (1/2) * cos 1, ?_⟩
      have half : algebraMap ℝ Trig (1/2) * 2 = 1 := by
        rw [← map_ofNat (algebraMap ℝ Trig) 2, ← map_mul]
        norm_num
      rw [h1, h2]
      linear_combination (cos 1 : Trig) * Degree.circle +
        (cos 1 : Trig) * (sin 1 ^ 2 + cos 1 ^ 2) * half
  -- every member of `J` vanishes at `s = π/2`
  have at_half : ∀ g : Trig, g ∈ J → val (Real.pi / 2) g = 0 := by
    intro g hg
    rw [eJ, Ideal.mem_span_singleton] at hg
    obtain ⟨c, rfl⟩ := hg
    rw [Subalgebra.coe_mul, map_mul, val_cos_half, zero_mul]
  refine ⟨eJ, ?_, ?_, ?_, h1, h2, (add_comm _ _).trans Degree.circle⟩
  · intro h
    have : (sin 1 : Trig) ∈ J := h ▸ Ideal.mem_span_singleton_self _
    have := at_half _ this
    rw [val_sin] at this
    norm_num at this
  · intro h
    have : (cos 1 : Trig) ∈ Ideal.span {cos 1 ^ 2} := by
      rw [← h, eJ]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp this
    have c0 : (cos 1 : Trig) ≠ 0 := by
      intro h0
      have := congrArg (fun k : Trig => val 0 k) h0
      simp [val_cos] at this
    have : (cos 1 : Trig) * 1 = cos 1 * (cos 1 * c) := by
      rw [mul_one, ← mul_assoc, ← pow_two]
      exact hc
    have h1 := mul_left_cancel₀ c0 this
    have := congrArg (fun k : Trig => val (Real.pi / 2) k) h1
    simp only [Subalgebra.coe_one, map_one, Subalgebra.coe_mul, map_mul, val_cos_half,
      zero_mul] at this
    exact one_ne_zero this
  · intro h
    have : (1 : Trig) ∈ J := h ▸ Ideal.mem_span_singleton_self _
    have := at_half _ this
    simp at this

theorem sin_t (t : ℝ) : (sinHalf 0).1 t = (Real.sin t : ℝ) := by
  rw [sinHalf_apply]
  simp

theorem sin_t_ne : sinHalf 0 ≠ 0 := by
  intro h
  have := congrFun (congrArg Subtype.val h) (Real.pi / 2)
  rw [sin_t, Real.sin_pi_div_two] at this
  simp at this

theorem sin_t_not_unit : ¬ IsUnit (sinHalf 0) := by
  intro h
  obtain ⟨r, hr, h'⟩ := (isUnit_iff_const _).mp h
  have := h' 0
  rw [sin_t, Real.sin_zero] at this
  exact hr (by exact_mod_cast this.symm)

/-- dev.ring.circle.halves.nothing-is-last/true-in-the-tower. -/
theorem true_in_the_tower :
    -- option 1 is false
    (¬ ∃ s : Multiset Tinf, (∀ q ∈ s, Irreducible q) ∧ s.prod = sinHalf 0) ∧
    -- option 2 is true
    (∀ x y : Tinf, ∃ d, d ∣ x ∧ d ∣ y ∧ ∀ e, e ∣ x → e ∣ y → e ∣ d) ∧
    -- option 3 is false
    (¬ ∀ I : Ideal Tinf, ∃ d, I = Ideal.span {d}) ∧
    -- option 4 is true
    (∀ a b c : Tinf, ∃ d, Ideal.span {a, b, c} = Ideal.span {d}) ∧
    -- option 5 is true
    sinHalf 3 ∣ sinHalf 0 ∧
    -- the explanation
    (∀ t : ℝ, (sinHalf 0).1 t = (Real.sin t : ℝ)) ∧
    (∀ t : ℝ, (sinHalf 3).1 t = (Real.sin (t / 8) : ℝ)) ∧
    (∀ q : Tinf, ¬ Irreducible q) ∧ sinHalf 0 ≠ 0 ∧ ¬ IsUnit (sinHalf 0) ∧
    (∀ s : Finset Tinf, ∃ d, Ideal.span (s : Set Tinf) = Ideal.span {d}) ∧
    ¬ ∃ d, Ideal.span (Set.range sinHalf) = Ideal.span {d} := by
  classical
  refine ⟨?_, exists_gcd, fun h => not_principal (h _), fun a b c => ?_,
    sinHalf_dvd (by norm_num), sin_t, fun t => ?_, not_irreducible, sin_t_ne, sin_t_not_unit,
    finite_principal, not_principal⟩
  · rintro ⟨s, hs, e⟩
    rcases s.empty_or_exists_mem with rfl | ⟨q, hq⟩
    · exact sin_t_not_unit (by rw [← e]; simp)
    · exact not_irreducible q (hs q hq)
  · obtain ⟨d, hd⟩ := finite_principal {a, b, c}
    exact ⟨d, by simpa using hd⟩
  · rw [sinHalf_apply]
    norm_num

/-- dev.ring.circle.halves.nothing-is-last/an-irreducible-divisor. The fourth line (index 3) is the first that does not follow. -/
theorem an_irreducible_divisor.{u} :
    -- lines 1, 2 and 3 follow in every integral domain
    (∀ (R : Type u) [CommRing R] [IsDomain R] (a : R), a ≠ 0 → ¬ IsUnit a →
      (Irreducible a → ∃ d, Irreducible d ∧ d ∣ a ∧ d = a) ∧
      (¬ Irreducible a → ∃ b c, a = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c) ∧
      (∀ b c, a = b * c → ¬ IsUnit b → ¬ IsUnit c → b ∣ a ∧ ¬ a ∣ b)) ∧
    -- line 4 does not: in `T_∞` the chain goes on for ever
    ((∀ t : ℝ, ∀ k, (sinHalf k).1 t = (Real.sin (t / 2 ^ k) : ℝ)) ∧
      sinHalf 0 ≠ 0 ∧ ¬ IsUnit (sinHalf 0) ∧
      (∀ k, sinHalf (k + 1) ∣ sinHalf k ∧ ¬ sinHalf k ∣ sinHalf (k + 1)) ∧
      ∀ q : Tinf, ¬ Irreducible q) := by
  refine ⟨fun R _ _ a ha hu => ⟨fun h => ⟨a, h, dvd_rfl, rfl⟩, fun hi => ?_,
    fun b c e _ hc => ⟨⟨c, e⟩, fun ⟨e', h'⟩ => hc ?_⟩⟩,
    fun t k => sinHalf_apply k t, sin_t_ne, sin_t_not_unit,
    fun k => ⟨sinHalf_succ k, fun ⟨g, hg⟩ => ?_⟩, not_irreducible⟩
  · by_contra no
    push Not at no
    exact hi ⟨hu, fun b c e => or_iff_not_imp_left.mpr (no b c e)⟩
  · have b0 : b ≠ 0 := by rintro rfl; exact ha (by rw [e, zero_mul])
    have : b * (c * e') = b * 1 := by rw [← mul_assoc, ← e, mul_one, ← h']
    exact IsUnit.of_mul_eq_one e' (mul_left_cancel₀ b0 this)
  · have h2 := congrFun (congrArg Subtype.val hg) (2 ^ k * Real.pi)
    change (sinHalf (k + 1)).1 _ = (sinHalf k).1 _ * g.1 _ at h2
    rw [sinHalf_apply, sinHalf_apply, mul_div_cancel_left₀ _ (by positivity), Real.sin_pi,
      show 2 ^ k * Real.pi / 2 ^ (k + 1) = Real.pi / 2 by field_simp; ring,
      Real.sin_pi_div_two] at h2
    simp at h2

noncomputable def expE : E := ⟨Complex.exp, Complex.differentiable_exp⟩
noncomputable def cosE : E := ⟨Complex.cos, Complex.differentiable_cos⟩

theorem expE_unit : IsUnit expE := (Entire.isUnit_iff _).mpr Complex.exp_ne_zero

theorem not_finite_of_int (f : E) (g : ℤ → ℂ) (hg : Function.Injective g)
    (h : ∀ n, f.1 (g n) = 0) : ¬ {z | f.1 z = 0}.Finite := fun fin =>
  Set.infinite_range_of_injective hg (fin.subset (by rintro _ ⟨n, rfl⟩; exact h n))

theorem no_factorisation (f : E) (hf : f ≠ 0) (hu : ¬ IsUnit f)
    (inf : ¬ {z | f.1 z = 0}.Finite) :
    ¬ ∃ s : Multiset E, (∀ p ∈ s, Irreducible p) ∧ s.prod = f :=
  fun h => inf ((((entire.2.2.1 f hf hu).1).mp h))

theorem lin_irr (a : ℂ) : Irreducible (lin a) := (lin_prime a).irreducible

theorem factorisation_of (s : Multiset E) (hs : ∀ p ∈ s, Irreducible p) (f : E)
    (hu : ¬ IsUnit f) (h : Associated s.prod f) :
    ∃ t : Multiset E, (∀ p ∈ t, Irreducible p) ∧ t.prod = f := absorb hu hs h

/-- dev.ring.circle.halves.nothing-is-last/finite-products. -/
theorem finite_products :
    let P : E → Prop := fun f => ∃ s : Multiset E, (∀ p ∈ s, Irreducible p) ∧ s.prod = f;
    ∃ f0 f1 f2 f3 f4 : E,
      (∀ z, f0.1 z = z ^ 3 * Complex.exp z) ∧ (∀ z, f1.1 z = Complex.sin (Real.pi * z)) ∧
      (∀ z, f2.1 z = Complex.exp z - 1) ∧ (∀ z, f3.1 z = z ^ 2 + 1) ∧
      (∀ z, f4.1 z = Complex.cos z) ∧
      P f0 ∧ ¬ P f1 ∧ ¬ P f2 ∧ P f3 ∧ ¬ P f4 ∧
      f0 = lin 0 ^ 3 * expE ∧ f3 = lin Complex.I * lin (-Complex.I) ∧
      (∀ n : ℤ, f1.1 n = 0) ∧ (∀ n : ℤ, f2.1 (n * (2 * Real.pi * Complex.I)) = 0) ∧
      (∀ n : ℤ, f4.1 ((2 * n + 1) * Real.pi / 2) = 0) ∧
      ¬ {z | f1.1 z = 0}.Finite ∧ ¬ {z | f2.1 z = 0}.Finite ∧ ¬ {z | f4.1 z = 0}.Finite ∧
      (∀ z, f0.1 z = 0 ↔ z = 0) ∧ (∀ z, f3.1 z = 0 ↔ z = Complex.I ∨ z = -Complex.I) ∧
      (∀ z, f1.1 z = 0 ↔ ∃ n : ℤ, z = n) ∧
      (∀ z, f2.1 z = 0 ↔ ∃ n : ℤ, z = n * (2 * Real.pi * Complex.I)) ∧
      (∀ z, f4.1 z = 0 ↔ ∃ n : ℤ, z = (2 * n + 1) * Real.pi / 2) := by
  intro P
  let f0 : E := lin 0 ^ 3 * expE
  let f2 : E := expE - 1
  let f3 : E := lin Complex.I * lin (-Complex.I)
  have v2 : ∀ z, f2.1 z = Complex.exp z - 1 := fun z => rfl
  have z2 : ∀ n : ℤ, f2.1 (n * (2 * Real.pi * Complex.I)) = 0 := fun n => by
    rw [v2, Complex.exp_int_mul_two_pi_mul_I, sub_self]
  have z4 : ∀ n : ℤ, cosE.1 ((2 * n + 1) * Real.pi / 2) = 0 := fun n =>
    Complex.cos_eq_zero_iff.mpr ⟨n, rfl⟩
  have P0 : P f0 := by
    refine factorisation_of (Multiset.replicate 3 (lin 0))
      (fun p hp => Multiset.eq_of_mem_replicate hp ▸ lin_irr 0) f0 ?_ ?_
    · intro h
      exact (Entire.isUnit_iff _).mp h 0 (by
        change ((0 : ℂ) - 0) ^ 3 * Complex.exp 0 = 0
        simp)
    · rw [Multiset.prod_replicate]
      exact associated_mul_unit_right _ _ expE_unit
  have P3 : P f3 := ⟨{lin Complex.I, lin (-Complex.I)}, by
    intro p hp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact lin_irr _, Multiset.prod_pair _ _⟩
  have I1 : ¬ {z | sinPi.1 z = 0}.Finite :=
    not_finite_of_int sinPi (fun n => (n : ℂ)) Int.cast_injective sinPi_int
  have I2 : ¬ {z | f2.1 z = 0}.Finite :=
    not_finite_of_int f2 (fun n => n * (2 * Real.pi * Complex.I))
      (fun a b h => Int.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero h)) z2
  have I4 : ¬ {z | cosE.1 z = 0}.Finite := by
    refine not_finite_of_int cosE (fun n => (2 * n + 1) * Real.pi / 2) (fun a b h => ?_) z4
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h1 : (2 * (a : ℂ) + 1) * Real.pi = (2 * (b : ℂ) + 1) * Real.pi := by
      simpa using congrArg (· * (2 : ℂ)) h
    have h2 := mul_right_cancel₀ hpi h1
    have h3 : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast h2
    omega
  have N1 : ¬ P sinPi := entire.2.2.2.2
  have N2 : ¬ P f2 := by
    refine no_factorisation f2 (fun h => ?_) (fun h => ?_) I2
    · have := congrArg (fun k : E => k.1 (Real.pi * Complex.I)) h
      change Complex.exp (Real.pi * Complex.I) - 1 = 0 at this
      rw [Complex.exp_pi_mul_I] at this
      norm_num at this
    · exact (Entire.isUnit_iff _).mp h 0 (by rw [v2, Complex.exp_zero, sub_self])
  have N4 : ¬ P cosE := by
    refine no_factorisation cosE (fun h => ?_) (fun h => ?_) I4
    · have := congrArg (fun k : E => k.1 0) h
      change Complex.cos 0 = 0 at this
      simp at this
    · exact (Entire.isUnit_iff _).mp h _ (z4 0)
  refine ⟨f0, sinPi, f2, f3, cosE, fun z => ?_, fun _ => rfl, v2, fun z => ?_, fun _ => rfl,
    P0, N1, N2, P3, N4, rfl, rfl, sinPi_int, z2, z4, I1, I2, I4,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  rotate_left 2
  · change (z - 0) ^ 3 * Complex.exp z = 0 ↔ _
    simp [Complex.exp_ne_zero]
  · change (z - Complex.I) * (z - -Complex.I) = 0 ↔ _
    rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · change Complex.sin (Real.pi * z) = 0 ↔ _
    rw [Complex.sin_eq_zero_iff]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    refine exists_congr fun n => ?_
    rw [mul_comm (n : ℂ)]
    exact mul_right_inj' hpi
  · rw [v2, sub_eq_zero]
    exact Complex.exp_eq_one_iff
  · exact Complex.cos_eq_zero_iff
  · change (z - 0) ^ 3 * Complex.exp z = _
    rw [sub_zero]
  · change (z - Complex.I) * (z - -Complex.I) = _
    linear_combination (-1 : ℂ) * Complex.I_sq

theorem count_of (f : E) (s : Multiset E) (hs : ∀ p ∈ s, Irreducible p)
    (h : Associated s.prod f) (hu : ¬ IsUnit f) :
    (∃ t : Multiset E, (∀ p ∈ t, Irreducible p) ∧ t.prod = f ∧ t.card = s.card) ∧
    ∀ t : Multiset E, (∀ p ∈ t, Irreducible p) → Associated t.prod f → t.card = s.card := by
  have uniq : ∀ t : Multiset E, (∀ p ∈ t, Irreducible p) → Associated t.prod f →
      t.card = s.card := fun t ht h' =>
    Multiset.card_eq_card_of_rel (prime_factors_unique
      (fun p hp => prime_of_irreducible p (ht p hp))
      (fun p hp => prime_of_irreducible p (hs p hp)) (h'.trans h.symm))
  obtain ⟨t, ht, e⟩ := absorb hu hs h
  exact ⟨⟨t, ht, e, uniq t ht (e ▸ Associated.refl _)⟩, uniq⟩

theorem not_unit_at (f : E) (a : ℂ) (h : f.1 a = 0) : ¬ IsUnit f :=
  fun u => (Entire.isUnit_iff _).mp u a h

/-- dev.ring.circle.halves.nothing-is-last/count-the-factors. -/
theorem count_the_factors :
    let N : E → ℕ → Prop := fun f n =>
      (∃ t : Multiset E, (∀ p ∈ t, Irreducible p) ∧ t.prod = f ∧ t.card = n) ∧
      ∀ t : Multiset E, (∀ p ∈ t, Irreducible p) → Associated t.prod f → t.card = n;
    ∃ f g h : E,
      f = lin 0 * lin 0 * lin 1 * expE ∧ g = lin 0 * lin 0 * lin 0 * lin 1 * lin (-1) ∧
      h = lin Complex.I * lin Complex.I * lin (-Complex.I) * lin (-Complex.I) ∧
      (∀ a z : ℂ, (lin a).1 z = z - a) ∧
      (∀ z, f.1 z = z ^ 2 * (z - 1) * Complex.exp z) ∧ (∀ z, g.1 z = z ^ 5 - z ^ 3) ∧
      (∀ z, h.1 z = (z ^ 2 + 1) ^ 2) ∧ N f 3 ∧ N g 5 ∧ N h 4 ∧ IsUnit expE := by
  intro N
  have irr : ∀ l : List ℂ, ∀ p ∈ ((l.map lin : List E) : Multiset E), Irreducible p := by
    intro l p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
    exact lin_irr a
  let f : E := lin 0 * lin 0 * lin 1 * expE
  let g : E := lin 0 * lin 0 * lin 0 * lin 1 * lin (-1)
  let h : E := lin Complex.I * lin Complex.I * lin (-Complex.I) * lin (-Complex.I)
  refine ⟨f, g, h, rfl, rfl, rfl, fun _ _ => rfl, fun z => ?_, fun z => ?_, fun z => ?_, ?_, ?_, ?_,
    expE_unit⟩
  · change (z - 0) * (z - 0) * (z - 1) * Complex.exp z = _
    ring
  · change (z - 0) * (z - 0) * (z - 0) * (z - 1) * (z - -1) = _
    ring
  · change (z - Complex.I) * (z - Complex.I) * (z - -Complex.I) * (z - -Complex.I) = _
    linear_combination (Complex.I ^ 2 - 2 * z ^ 2 - 1) * Complex.I_sq
  · refine count_of f (([0, 0, 1].map lin : List E) : Multiset E) (irr _) ?_
      (not_unit_at f 1 (by change (1 - 0) * (1 - 0) * (1 - 1) * Complex.exp 1 = 0; simp))
    have : (([0, 0, 1].map lin : List E) : Multiset E).prod = lin 0 * lin 0 * lin 1 := by
      simp [mul_assoc]
    rw [this]
    exact associated_mul_unit_right _ _ expE_unit
  · refine count_of g (([0, 0, 0, 1, -1].map lin : List E) : Multiset E) (irr _) ?_
      (not_unit_at g 1 (by
        change (1 - 0) * (1 - 0) * (1 - 0) * (1 - 1) * (1 - -1) = (0 : ℂ); simp))
    have : (([0, 0, 0, 1, -1].map lin : List E) : Multiset E).prod = g := by
      simp [g, mul_assoc]
    rw [this]
  · refine count_of h
      (([Complex.I, Complex.I, -Complex.I, -Complex.I].map lin : List E) : Multiset E) (irr _) ?_
      (not_unit_at h Complex.I (by
        change (Complex.I - Complex.I) * (Complex.I - Complex.I) * (Complex.I - -Complex.I) *
          (Complex.I - -Complex.I) = 0
        simp))
    have : (([Complex.I, Complex.I, -Complex.I, -Complex.I].map lin : List E) : Multiset E).prod
        = h := by
      simp [h, mul_assoc]
    rw [this]

end Arche.Lessons.Claims.PidB8
