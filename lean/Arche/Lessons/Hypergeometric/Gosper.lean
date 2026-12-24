import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.Defs

/-! The library file on Gosper's equation in TauCeti is not used. -/

namespace Arche.Lessons.Hypergeometric.Gosper
open Finset Polynomial Filter Defs
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-! ### Step 1: terms and rational functions -/

lemma val_one : ∀ᶠ k : ℕ in atTop, Defs.val (1 : RatFunc K) k = 1 := by
  simpa [em] using val_em (1 : K[X])

/-- `R` is not 0, and `R t` is a hypergeometric term whose difference is `t`. -/
theorem term_of_solution {t : ℕ → K} {r R : RatFunc K} (ht : ∀ᶠ k in atTop, t k ≠ 0)
    (hr : ∀ᶠ k : ℕ in atTop, t (k + 1) = Defs.val r k * t k) (hR : r * shift R - R = 1) :
    IsTerm (fun k => Defs.val R k * t k) ∧
      ∀ᶠ k : ℕ in atTop, Defs.val R ((k + 1 : ℕ) : K) * t (k + 1) - Defs.val R k * t k = t k := by
  have R0 : R ≠ 0 := by rintro rfl; simp at hR
  refine ⟨⟨?_, r * shift R / R, ?_⟩, ?_⟩
  · filter_upwards [ht, val_ne R0] with k h1 h2 using mul_ne_zero h2 h1
  · have e : r * shift R / R * R = r * shift R := div_mul_cancel₀ _ R0
    filter_upwards [hr, val_shift R, val_mul r (shift R), val_mul (r * shift R / R) R]
      with k h1 h2 h3 h4
    rw [e, h3, h2] at h4
    rw [h1]; linear_combination t k * h4
  · filter_upwards [hr, val_shift R, val_mul r (shift R), val_sub (r * shift R) R, val_one (K := K)]
      with k h1 h2 h3 h4 h5
    rw [hR, h5, h3, h2] at h4
    rw [h1]; linear_combination (-t k) * h4

/-- Each hypergeometric term with the difference `t` is `R t` with a solution `R`. -/
theorem solution_of_term {t s : ℕ → K} {r : RatFunc K} (ht : ∀ᶠ k in atTop, t k ≠ 0)
    (hr : ∀ᶠ k : ℕ in atTop, t (k + 1) = Defs.val r k * t k) (hs : IsTerm s)
    (hd : ∀ᶠ k in atTop, s (k + 1) - s k = t k) :
    ∃ R : RatFunc K, r * shift R - R = 1 ∧ ∀ᶠ k : ℕ in atTop, s k = Defs.val R k * t k := by
  obtain ⟨_, ϱ, hϱ⟩ := hs
  -- `(ϱ - 1) s = t`
  have quot : ∀ᶠ k : ℕ in atTop, Defs.val (ϱ - 1) (k : K) * s k = t k := by
    filter_upwards [hϱ, hd, val_sub ϱ 1, val_one (K := K)] with k h1 h2 h3 h4
    rw [h3, h4, ← h2, h1]; ring
  have ϱ1 : ϱ - 1 ≠ 0 := by
    intro h
    obtain ⟨k, h1, h2⟩ := (quot.and ht).exists
    rw [h] at h1
    exact h2 (by rw [← h1]; simp [Defs.val])
  have form : ∀ᶠ k : ℕ in atTop, s k = Defs.val (ϱ - 1)⁻¹ (k : K) * t k := by
    filter_upwards [quot, val_mul (ϱ - 1)⁻¹ (ϱ - 1), val_one (K := K)] with k h1 h2 h3
    rw [inv_mul_cancel₀ ϱ1, h3] at h2
    rw [← h1, ← mul_assoc, ← h2, one_mul]
  refine ⟨(ϱ - 1)⁻¹, eq_of_val (Eventually.frequently ?_), form⟩
  set R := (ϱ - 1)⁻¹
  filter_upwards [hr, ht, hd, form, (tendsto_add_atTop_nat 1).eventually form, val_shift R,
    val_mul r (shift R), val_sub (r * shift R) R, val_one (K := K)]
    with k h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h8, h9, h7, h6]
  rw [h5, h4, h1] at h3
  refine mul_right_cancel₀ h2 ?_
  linear_combination h3

/-! ### Step 2: the three polynomials -/

/-- `r = a/b · c(x+1)/c(x)`, and `a(x)`, `b(x+h)` have no common factor for `h ≥ 0`. -/
structure Form (r : RatFunc K) (a b c : K[X]) : Prop where
  a0 : a ≠ 0
  b0 : b ≠ 0
  c0 : c ≠ 0
  eq : r = em a / em b * (em (taylor 1 c) / em c)
  coprime : ∀ h : ℕ, IsCoprime a (taylor (h : K) b)

omit [CharZero K] in
lemma dvd_taylor (s : K) {p q : K[X]} (h : p ∣ q) : taylor s p ∣ taylor s q := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨taylor s u, taylor_mul ..⟩

omit [CharZero K] in
lemma natDegree_pos {d : K[X]} (h0 : d ≠ 0) (h : ¬IsUnit d) : 0 < d.natDegree := by
  rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree h0] at h
  exact Nat.pos_of_ne_zero fun e => h (by rw [e]; rfl)

/-- `d(x-1) d(x-2) ⋯ d(x-h)`. -/
def D (d : K[X]) (h : ℕ) : K[X] := ∏ i ∈ range h, taylor (-((i : K) + 1)) d

omit [CharZero K] in
lemma D_ne {d : K[X]} (hd : d ≠ 0) (h : ℕ) : D d h ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => by simpa using hd

/-- The quotient `D(x+1)/D(x)` is `d(x)/d(x-h)`. -/
lemma D_shift (d : K[X]) (h : ℕ) : taylor 1 (D d h) * taylor (-(h : K)) d = D d h * d := by
  induction h with
  | zero => simp [D]
  | succ h ih =>
    have e : D d (h + 1) = D d h * taylor (-((h : K) + 1)) d := prod_range_succ ..
    have s : taylor (1 : K) (taylor (-((h : K) + 1)) d) = taylor (-(h : K)) d := by
      rw [taylor_taylor]; congr 2; ring
    rw [e, taylor_mul, s, ih]; push_cast; ring

/-- The induction on the degree of `a`. -/
lemma normal_form_aux (r : RatFunc K) (n : ℕ) : ∀ a b c : K[X], a.natDegree = n → a ≠ 0 → b ≠ 0 →
    c ≠ 0 → r = em a / em b * (em (taylor 1 c) / em c) → ∃ a b c, Form r a b c := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn ha hb hc hr
    by_cases cop : ∀ h : ℕ, IsCoprime a (taylor (h : K) b)
    · exact ⟨a, b, c, ha, hb, hc, hr, cop⟩
    push Not at cop
    obtain ⟨h, hh⟩ := cop
    set d := EuclideanDomain.gcd a (taylor (h : K) b) with hd
    have du : ¬IsUnit d := fun u => hh (EuclideanDomain.gcd_isUnit_iff.mp u)
    obtain ⟨a', ha'⟩ : d ∣ a := EuclideanDomain.gcd_dvd_left ..
    obtain ⟨β, hβ⟩ : d ∣ taylor (h : K) b := EuclideanDomain.gcd_dvd_right ..
    have d0 : d ≠ 0 := by intro e; rw [e, zero_mul] at ha'; exact ha ha'
    have a'0 : a' ≠ 0 := by rintro rfl; exact ha (by rw [ha', mul_zero])
    set δ := taylor (-(h : K)) d with hδ
    set b' := taylor (-(h : K)) β
    have hb' : b = δ * b' := by
      rw [← taylor_mul, ← hβ, taylor_taylor, neg_add_cancel, taylor_zero]
    have b'0 : b' ≠ 0 := by intro e; rw [e, mul_zero] at hb'; exact hb hb'
    have δ0 : δ ≠ 0 := by simpa [δ] using d0
    have deg : a'.natDegree < n := by
      have := natDegree_pos d0 du
      rw [← hn, ha', natDegree_mul d0 a'0]; omega
    refine ih _ deg a' b' (c * D d h) rfl a'0 b'0 (mul_ne_zero hc (D_ne d0 h)) ?_
    have tele := congrArg em (D_shift d h)
    rw [← hδ] at tele
    have e1 := em_ne hc
    have e2 := em_ne b'0
    have e3 := em_ne δ0
    have e4 := em_ne (D_ne d0 h)
    rw [hr, ha', hb', taylor_mul]
    simp only [map_mul] at *
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(algebraMap K[X] (RatFunc K) a' * algebraMap K[X] (RatFunc K) (taylor 1 c) *
      algebraMap K[X] (RatFunc K) b' * algebraMap K[X] (RatFunc K) c)) * tele

/-- Part (b). -/
theorem normal_form {r : RatFunc K} (hr : r ≠ 0) : ∃ a b c, Form r a b c := by
  refine normal_form_aux r _ r.num r.denom 1 rfl (RatFunc.num_ne_zero hr) r.denom_ne_zero
    one_ne_zero ?_
  have : em (taylor 1 (1 : K[X])) / em (1 : K[X]) = 1 := by simp
  rw [this, mul_one]; exact (RatFunc.num_div_denom r).symm

/-! ### Step 3: the equation for `f` -/

omit [CharZero K] in
theorem equation_iff {r : RatFunc K} {a b c : K[X]} (F : Form r a b c) (f : RatFunc K) :
    r * shift (em (taylor (-1) b) * f / em c) - em (taylor (-1) b) * f / em c = 1 ↔
      em a * shift f - em (taylor (-1) b) * f = em c := by
  have hb := em_ne F.b0
  have hc := em_ne F.c0
  have hc1 : em (taylor 1 c) ≠ 0 := em_ne (by simpa using F.c0)
  have back : taylor (1 : K) (taylor (-1) b) = b := by
    rw [taylor_taylor, add_neg_cancel, taylor_zero]
  have product : r * shift (em (taylor (-1) b) * f / em c) = em a * shift f / em c := by
    rw [F.eq, map_div₀, map_mul, shift_em, shift_em, back]
    field_simp
  rw [product, ← sub_div, div_eq_one_iff_eq hc]

/-! ### Step 4: the unknown function is a polynomial -/

/-- Only finitely many shifts of `v` have a common factor with `v`: the shift is a difference of
two zeros in an extension field. -/
lemma finite_shifts {v : K[X]} (hv : v ≠ 0) :
    {N : ℕ | ¬IsCoprime v (taylor (N : K) v)}.Finite := by
  classical
  let E := AlgebraicClosure K
  let Z : Finset E := (v.aroots E).toFinset
  refine (((Z ×ˢ Z).image fun z => z.1 - z.2).finite_toSet.preimage
    (f := fun N : ℕ => (N : E)) Nat.cast_injective.injOn).subset fun N hN => ?_
  have : ∃ z, Irreducible z ∧ z ∣ v ∧ z ∣ taylor (N : K) v := by
    by_contra h
    push Not at h
    exact hN (isCoprime_of_irreducible_dvd (fun e => hv e.1) h)
  obtain ⟨z, hz, z1, z2⟩ := this
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero E z (degree_pos_of_irreducible hz).ne'
  have r1 : aeval x v = 0 := by
    obtain ⟨u, rfl⟩ := z1; rw [map_mul, hx, zero_mul]
  have r2 : aeval (x + N) v = 0 := by
    have : aeval x (taylor (N : K) v) = 0 := by
      obtain ⟨u, hu⟩ := z2; rw [hu, map_mul, hx, zero_mul]
    simpa [taylor_apply, aeval_comp] using this
  simp only [Set.mem_preimage, coe_image, Set.mem_image, SetLike.mem_coe, mem_product]
  exact ⟨(x + N, x), ⟨by simp [Z, hv, r2], by simp [Z, hv, r1]⟩, by simp⟩

omit [CharZero K] in
lemma irreducible_taylor (s : K) {d : K[X]} (hd : Irreducible d) : Irreducible (taylor s d) :=
  (MulEquiv.irreducible_iff (taylorEquiv s).toMulEquiv).mpr hd

/-- A denominator that is not constant contradicts the coprimality of `a(x)` and `b(x+N)`. -/
theorem no_denominator {a b c u v : K[X]} (cop : ∀ h : ℕ, IsCoprime a (taylor (h : K) b))
    (hv : v ≠ 0) (huv : IsCoprime u v)
    (eq : a * taylor 1 u * v - taylor (-1) b * u * taylor 1 v = c * v * taylor 1 v) :
    IsUnit v := by
  by_contra nu
  have fin := finite_shifts hv
  -- the largest distance `N`
  obtain ⟨N, hN, max⟩ : ∃ N : ℕ, ¬IsCoprime v (taylor (N : K) v) ∧
      IsCoprime v (taylor ((N + 1 : ℕ) : K) v) := by
    have ne : fin.toFinset.Nonempty :=
      ⟨0, by simpa [isCoprime_self] using nu⟩
    refine ⟨fin.toFinset.max' ne, by simpa using fin.toFinset.max'_mem ne, ?_⟩
    by_contra h
    have := fin.toFinset.le_max' (fin.toFinset.max' ne + 1) (by simpa using h)
    omega
  obtain ⟨d, hd, d1, d2⟩ : ∃ d, Irreducible d ∧ d ∣ v ∧ d ∣ taylor (N : K) v := by
    by_contra h
    push Not at h
    exact hN (isCoprime_of_irreducible_dvd (fun e => hv e.1) h)
  have only : ∀ z, Irreducible z → z ∣ v → ¬z ∣ taylor ((N + 1 : ℕ) : K) v :=
    fun z hz h1 h2 => hz.not_isUnit (max.isUnit_of_dvd' h1 h2)
  -- `d(x-N)` divides `v(x)`
  set e := taylor (-(N : K)) d with he
  have e_irr : Irreducible e := irreducible_taylor _ hd
  have e1 : e ∣ v := by
    have := dvd_taylor (-(N : K)) d2
    rwa [taylor_taylor, neg_add_cancel, taylor_zero] at this
  set s := taylor (1 : K) d with hs
  have s_irr : Irreducible s := irreducible_taylor _ hd
  have back : taylor ((N + 1 : ℕ) : K) e = s := by
    rw [he, taylor_taylor, hs]; congr 1; push_cast; ring_nf
  -- first bullet: `d(x+1)` divides `b(x+N)`
  have sb : s ∣ taylor (N : K) b := by
    have h1 : e ∣ taylor (-1) b * u * taylor 1 v := by
      have : taylor (-1) b * u * taylor 1 v = v * (a * taylor 1 u - c * taylor 1 v) := by
        linear_combination (-1) * eq
      rw [this]; exact e1.mul_right _
    have h2 : ¬e ∣ u := fun h => e_irr.not_isUnit (huv.isUnit_of_dvd' h e1)
    have h3 : ¬e ∣ taylor 1 v := by
      intro h
      have := dvd_taylor (N : K) h
      rw [he, taylor_taylor, taylor_taylor, add_neg_cancel, taylor_zero] at this
      exact only d hd d1 (by push_cast; exact this)
    have h4 : e ∣ taylor (-1) b :=
      ((e_irr.prime.dvd_or_dvd h1).resolve_right h3 |> e_irr.prime.dvd_or_dvd).resolve_right h2
    have := dvd_taylor ((N + 1 : ℕ) : K) h4
    rw [back, taylor_taylor] at this
    convert this using 2
    push_cast; ring_nf
  -- second bullet: `d(x+1)` divides `a(x)`
  have sa : s ∣ a := by
    have g : s ∣ taylor 1 v := dvd_taylor 1 d1
    have h1 : s ∣ a * taylor 1 u * v := by
      have : a * taylor 1 u * v = taylor 1 v * (taylor (-1) b * u + c * v) := by
        linear_combination eq
      rw [this]; exact g.mul_right _
    have cop1 : IsCoprime (taylor 1 u) (taylor 1 v) := by
      simpa using huv.map (taylorAlgHom (1 : K)).toRingHom
    have h2 : ¬s ∣ taylor 1 u := fun h => s_irr.not_isUnit (cop1.isUnit_of_dvd' h g)
    have h3 : ¬s ∣ v := by
      intro h
      have := dvd_taylor ((N + 1 : ℕ) : K) e1
      rw [back] at this
      exact only s s_irr h this
    exact ((s_irr.prime.dvd_or_dvd h1).resolve_right h3 |> s_irr.prime.dvd_or_dvd).resolve_right h2
  exact s_irr.not_isUnit ((cop N).isUnit_of_dvd' sa sb)

/-- Part (c). -/
theorem solutions {r : RatFunc K} {a b c : K[X]} (F : Form r a b c) (R : RatFunc K) :
    r * shift R - R = 1 ↔ ∃ f : K[X], a * taylor 1 f - taylor (-1) b * f = c ∧
      R = em (taylor (-1) b) * em f / em c := by
  have hB : em (taylor (-1) b) ≠ 0 := em_ne (by simpa using F.b0)
  have hc := em_ne F.c0
  constructor
  · intro hR
    set f := em c * R / em (taylor (-1) b) with hf
    have Rf : R = em (taylor (-1) b) * f / em c := by rw [hf]; field_simp
    have ef : em a * shift f - em (taylor (-1) b) * f = em c := by
      rw [← equation_iff F, ← Rf]; exact hR
    -- the denominator of `f` is constant
    set u := f.num
    set v := f.denom
    have hv : v ≠ 0 := f.denom_ne_zero
    have fuv : f = em u / em v := (RatFunc.num_div_denom f).symm
    have hv' := em_ne hv
    have hv1 : em (taylor 1 v) ≠ 0 := em_ne (by simpa using hv)
    have poly : a * taylor 1 u * v - taylor (-1) b * u * taylor 1 v = c * v * taylor 1 v := by
      apply em_inj
      rw [fuv, map_div₀, shift_em, shift_em] at ef
      simp only [map_sub, map_mul] at *
      field_simp at ef
      linear_combination ef
    have unit := no_denominator F.coprime hv f.isCoprime_num_denom poly
    obtain ⟨w, hw⟩ := unit.exists_right_inv
    have fp : f = em (u * w) := by
      have hw' := congrArg em hw
      simp only [map_mul, map_one] at *
      rw [fuv, div_eq_iff hv']; linear_combination (-(algebraMap K[X] (RatFunc K) u)) * hw'
    refine ⟨u * w, em_inj ?_, by rw [← fp]; exact Rf⟩
    rw [fp, shift_em] at ef
    simpa [em] using ef
  · rintro ⟨f, hf, rfl⟩
    rw [equation_iff F, shift_em]
    rw [← hf]; simp

/-! ### Step 5: degrees -/

omit [CharZero K] in
lemma nextCoeff_mul' (p q : K[X]) : (p * q).nextCoeff =
    p.leadingCoeff * q.nextCoeff + p.nextCoeff * q.leadingCoeff := by
  simp only [← coeff_one_reverse, ← coeff_zero_reverse, reverse_mul_of_domain, mul_coeff_one]

omit [CharZero K] in
/-- `f(x+1) = φ x^d + (d φ + φ') x^(d-1) + ⋯`. -/
lemma nextCoeff_shift (f : K[X]) :
    (taylor 1 f).nextCoeff = f.natDegree * f.leadingCoeff + f.nextCoeff := by
  rcases Nat.eq_zero_or_pos f.natDegree with h | h
  · simp [nextCoeff, h]
  · obtain ⟨m, hm⟩ : ∃ m, f.natDegree = m + 1 := ⟨f.natDegree - 1, by omega⟩
    rw [nextCoeff_of_natDegree_pos (by simpa using h), nextCoeff_of_natDegree_pos h,
      natDegree_taylor, leadingCoeff, hm, Nat.add_sub_cancel, taylor_coeff, hasseDeriv_apply,
      sum_over_range _ (by simp), hm, eval_finsetSum, sum_range_succ, sum_range_succ,
      sum_eq_zero fun i hi => by simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]]
    simp [Nat.choose_succ_self_right]; ring

omit [CharZero K] in
/-- Part (d). `nextCoeff` is the coefficient below the leading one, and 0 for constants. -/
theorem degrees {A B c f : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hc : c ≠ 0)
    (eq : A * taylor 1 f - B * f = c) :
    ((A.natDegree ≠ B.natDegree ∨ A.leadingCoeff ≠ B.leadingCoeff) →
      (f.natDegree : ℤ) = c.natDegree - max A.natDegree B.natDegree) ∧
    (A.natDegree = B.natDegree → A.leadingCoeff = B.leadingCoeff →
      (f.natDegree : ℤ) = c.natDegree - A.natDegree + 1 ∨
      (f.natDegree : K) = (B.nextCoeff - A.nextCoeff) / A.leadingCoeff) := by
  have hf : f ≠ 0 := by rintro rfl; exact hc (by rw [← eq]; simp)
  have hs : taylor 1 f ≠ 0 := by simpa using hf
  have d1 : (A * taylor 1 f).natDegree = A.natDegree + f.natDegree := by
    rw [natDegree_mul hA hs, natDegree_taylor]
  have d2 : (B * f).natDegree = B.natDegree + f.natDegree := natDegree_mul hB hf
  have l1 : (A * taylor 1 f).leadingCoeff = A.leadingCoeff * f.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_taylor]
  have l2 : (B * f).leadingCoeff = B.leadingCoeff * f.leadingCoeff := leadingCoeff_mul ..
  have φ0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have c1 := coeff_natDegree (p := A * taylor 1 f)
  have c2 := coeff_natDegree (p := B * f)
  constructor
  · intro h
    rcases lt_trichotomy A.natDegree B.natDegree with lt | e | gt
    · have := natDegree_sub_eq_right_of_natDegree_lt (p := A * taylor 1 f) (q := B * f) (by omega)
      rw [eq] at this; omega
    · have hl := h.resolve_left (not_not.mpr e)
      have top : c.coeff (A.natDegree + f.natDegree) ≠ 0 := by
        rw [← eq, coeff_sub]
        nth_rw 1 [← d1]
        rw [e, ← d2, c1, c2, l1, l2, ← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hl) φ0
      have low := le_natDegree_of_ne_zero top
      have up := natDegree_sub_le (A * taylor 1 f) (B * f)
      rw [eq] at up; omega
    · have := natDegree_sub_eq_left_of_natDegree_lt (p := A * taylor 1 f) (q := B * f) (by omega)
      rw [eq] at this; omega
  · intro e hl
    -- the coefficients of `x^(m+d)` cancel
    have top : c.coeff (A.natDegree + f.natDegree) = 0 := by
      rw [← eq, coeff_sub]
      nth_rw 1 [← d1]
      rw [e, ← d2, c1, c2, l1, l2, hl, sub_self]
    have up := natDegree_sub_le (A * taylor 1 f) (B * f)
    rw [eq] at up
    have pos : 0 < A.natDegree + f.natDegree := by
      by_contra h
      have z : A.natDegree + f.natDegree = 0 := by omega
      rw [z] at top
      have : c.natDegree = 0 := by omega
      rw [← this, coeff_natDegree, leadingCoeff_eq_zero] at top
      exact hc top
    -- the coefficient of `x^(m+d-1)`
    have next : c.coeff (A.natDegree + f.natDegree - 1) = f.leadingCoeff *
        (A.leadingCoeff * f.natDegree + A.nextCoeff - B.nextCoeff) := by
      have n1 := nextCoeff_of_natDegree_pos (p := A * taylor 1 f) (by omega)
      have n2 := nextCoeff_of_natDegree_pos (p := B * f) (by omega)
      rw [d1, nextCoeff_mul', nextCoeff_shift, leadingCoeff_taylor] at n1
      rw [d2, nextCoeff_mul', ← e, ← hl] at n2
      rw [← eq, coeff_sub, ← n1, ← n2]; ring
    have lc0 : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA
    by_cases z : A.leadingCoeff * f.natDegree + A.nextCoeff - B.nextCoeff = 0
    · right
      rw [eq_div_iff lc0]; linear_combination z
    · left
      have low := le_natDegree_of_ne_zero (by rw [next]; exact mul_ne_zero φ0 z)
      have : c.natDegree ≤ A.natDegree + f.natDegree - 1 := natDegree_le_pred (by omega) top
      omega

/-- comb.hypergeometric.gosper.proof: parts (a) to (d) and the conclusion about partial sums. In
(d) `A = a(x)` and `B = b(x-1)`. -/
theorem certificate {t : ℕ → K} {r : RatFunc K} (ht : ∀ᶠ k in atTop, t k ≠ 0)
    (hr : ∀ᶠ k : ℕ in atTop, t (k + 1) = Defs.val r k * t k) :
    -- (a)
    ((∃ s, IsTerm s ∧ ∀ᶠ k in atTop, s (k + 1) - s k = t k) ↔
      ∃ R : RatFunc K, r * shift R - R = 1) ∧
    (∀ R : RatFunc K, r * shift R - R = 1 → IsTerm (fun k => Defs.val R k * t k) ∧
      ∀ᶠ k : ℕ in atTop, Defs.val R ((k + 1 : ℕ) : K) * t (k + 1) - Defs.val R k * t k = t k) ∧
    -- (b)
    (∃ a b c : K[X], Form r a b c) ∧
    ∀ a b c : K[X], Form r a b c →
      -- (c)
      (∀ R : RatFunc K, r * shift R - R = 1 ↔
        ∃ f : K[X], a * taylor 1 f - taylor (-1) b * f = c ∧
          R = em (taylor (-1) b) * em f / em c) ∧
      -- (d)
      (∀ f : K[X], a * taylor 1 f - taylor (-1) b * f = c →
        ((a.natDegree ≠ (taylor (-1) b).natDegree ∨
            a.leadingCoeff ≠ (taylor (-1) b).leadingCoeff) →
          (f.natDegree : ℤ) = c.natDegree - max a.natDegree (taylor (-1) b).natDegree) ∧
        (a.natDegree = (taylor (-1) b).natDegree →
            a.leadingCoeff = (taylor (-1) b).leadingCoeff →
          (f.natDegree : ℤ) = c.natDegree - a.natDegree + 1 ∨
          (f.natDegree : K) = ((taylor (-1) b).nextCoeff - a.nextCoeff) / a.leadingCoeff)) ∧
      -- no solution `f`: the partial sums, with any constant added, are not a term
      ((¬∃ f : K[X], a * taylor 1 f - taylor (-1) b * f = c) →
        ∀ s : ℕ → K, (∀ᶠ k in atTop, s (k + 1) - s k = t k) →
          ∀ C : K, ¬IsTerm fun k => s k + C) := by
  have r0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨k, h1, h2⟩ := (hr.and ((tendsto_add_atTop_nat 1).eventually ht)).exists
    exact h2 (by rw [h1]; simp [Defs.val])
  refine ⟨⟨fun ⟨s, hs, hd⟩ => ?_, fun ⟨R, hR⟩ => ⟨_, term_of_solution ht hr hR⟩⟩,
    fun R hR => term_of_solution ht hr hR, normal_form r0, fun a b c F =>
    ⟨solutions F, fun f hf => degrees F.a0 (by simpa using F.b0) F.c0 hf, fun no s hd C hs => ?_⟩⟩
  · obtain ⟨R, hR, _⟩ := solution_of_term ht hr hs hd
    exact ⟨R, hR⟩
  · obtain ⟨R, hR, _⟩ := solution_of_term ht hr hs (by
      filter_upwards [hd] with k hk; rw [← hk]; ring)
    obtain ⟨f, hf, _⟩ := (solutions F R).mp hR
    exact no ⟨f, hf⟩

end
end Arche.Lessons.Hypergeometric.Gosper
