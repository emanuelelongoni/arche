import Arche.Lessons.Control.RouthPath
open Polynomial
noncomputable section
namespace Arche.Lessons.Control.RouthHurwitz
open RouthPath

/-! ### Step 1 -/

private lemma positiveMul {p q : ℝ[X]} (hp : ∀ i ≤ p.natDegree, 0 < p.coeff i)
    (hq : ∀ i ≤ q.natDegree, 0 < q.coeff i) : ∀ i ≤ (p*q).natDegree, 0 < (p*q).coeff i := by
  intro k hk
  have np (i) : 0 ≤ p.coeff i := by
    by_cases h : i ≤ p.natDegree
    · exact (hp i h).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have nq (i) : 0 ≤ q.coeff i := by
    by_cases h : i ≤ q.natDegree
    · exact (hq i h).le
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  have hk' := hk.trans natDegree_mul_le
  rw [coeff_mul]
  refine Finset.sum_pos' (fun x _ => mul_nonneg (np _) (nq _))
    ⟨(min k p.natDegree, k - min k p.natDegree), ?_, ?_⟩
  · rw [Finset.mem_antidiagonal]; omega
  · exact mul_pos (hp _ (by omega)) (hq _ (by omega))

/-- Step 1. Split off the factors `X + r` and `X² + 2rX + r² + s²`. -/
lemma positive : ∀ (d : ℕ) (p : ℝ[X]), p.natDegree = d → 0 < p.leadingCoeff → Stable p →
    ∀ i ≤ p.natDegree, 0 < p.coeff i := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro p hd lead st
  by_cases h0 : p.natDegree = 0
  · intro i hi
    obtain rfl : i = p.natDegree := by omega
    exact lead
  have split (f r : ℝ[X]) (e : p = f * r) (mon : f.Monic) (deg : 0 < f.natDegree)
      (pf : ∀ i ≤ f.natDegree, 0 < f.coeff i) : ∀ i ≤ p.natDegree, 0 < p.coeff i := by
    have r0 : r ≠ 0 := by rintro rfl; exact st.1 (by rw [e, mul_zero])
    have dd : p.natDegree = f.natDegree + r.natDegree := by rw [e, mon.natDegree_mul' r0]
    rw [e]
    refine positiveMul pf (ih r.natDegree (by omega) r rfl ?_ ⟨r0, fun z hz => ?_⟩)
    · rwa [e, leadingCoeff_mul, mon.leadingCoeff, one_mul] at lead
    · exact st.2 z (by rw [e, map_mul, hz, mul_zero])
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p
    (by rw [degree_eq_natDegree st.1]; exact_mod_cast h0)
  have neg := st.2 z hz
  by_cases im : z.im = 0
  · have zr : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simpa using im)
    rw [zr, aeval_algebraMap_apply] at hz
    have root : p.IsRoot z.re := by
      have := (algebraMap ℝ ℂ).injective (hz.trans (map_zero _).symm)
      rwa [coe_aeval_eq_eval] at this
    obtain ⟨r, e⟩ := dvd_iff_isRoot.mpr root
    refine split _ r e (monic_X_sub_C _) (by simp) ?_
    rw [natDegree_X_sub_C]
    intro i hi
    interval_cases i <;> simp [coeff_X, coeff_C]
    exact neg
  · obtain ⟨r, e⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz im
    have e' : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) =
        C (1:ℝ) * X^2 + C (-(2 * z.re)) * X + C (‖z‖^2) := by simp [sub_eq_add_neg]
    rw [e'] at e
    have nd := natDegree_quadratic (R := ℝ) (b := -(2*z.re)) (c := ‖z‖^2) one_ne_zero
    refine split _ r e ?_ (by omega) ?_
    · rw [Monic, leadingCoeff_quadratic one_ne_zero]
    · rw [nd]
      have : 0 < ‖z‖ := norm_pos_iff.mpr (by rintro rfl; simp at neg)
      intro i hi
      interval_cases i <;> simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_X_pow] <;>
        norm_num
      · positivity
      · linarith

/-! ### The theorem -/

lemma polyCoeff {n : ℕ} (a : ℕ → ℝ) {i : ℕ} (hi : i ≤ n) : (poly n a).coeff (n-i) = a i := by
  rw [poly, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j hj ne
    have := Finset.mem_range.mp hj
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma polyDegree {n : ℕ} (a : ℕ → ℝ) (h : a 0 ≠ 0) : (poly n a).natDegree = n := by
  refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)) (le_natDegree_of_ne_zero ?_)
  have := polyCoeff (n := n) a (Nat.zero_le n)
  rw [Nat.sub_zero] at this
  rwa [this]

lemma partA {n : ℕ} (a : ℕ → ℝ) (h0 : 0 < a 0) (st : Stable (poly n a)) :
    ∀ i ≤ n, 0 < a i := by
  intro i hi
  have d := polyDegree (n := n) a h0.ne'
  rw [← polyCoeff a hi]
  refine positive _ _ rfl ?_ st _ (by omega)
  rw [leadingCoeff, d]
  have := polyCoeff (n := n) a (Nat.zero_le n)
  rw [Nat.sub_zero] at this
  rwa [this]

lemma partB {n : ℕ} (hn : 2 ≤ n) (a : ℕ → ℝ) (h0 : 0 < a 0) (h1 : 0 < a 1) :
    (routh n a).natDegree = n-1 ∧ (routh n a).leadingCoeff = a 1 ∧
    (Stable (poly n a) ↔ Stable (routh n a)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have e : routh (m+2) a = path (m+2) a (a 0 / a 1) := by
    rw [routh, path, shift (by omega)]
  have e0 : poly (m+2) a = path (m+2) a 0 := by simp [path]
  have ed := pathEnd m a (s := a 0 / a 1) (by rw [div_mul_cancel₀ _ h1.ne', sub_self]) h1.ne'
  rw [e, e0]
  exact ⟨ed.1, ed.2, theEnd h0 h1⟩

/-! ### Step 5 -/

lemma scale {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) : Stable (C c * p) ↔ Stable p := by
  simp [Stable, hc]

lemma linear {a b : ℝ} (ha : 0 < a) : Stable (C a * X + C b) ↔ 0 < b := by
  constructor
  · intro h
    have := h.2 ((-b/a : ℝ) : ℂ) (by
      simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, mul_div_cancel₀ _ ha.ne']; simp)
    rw [Complex.ofReal_re, div_neg_iff] at this
    rcases this with h | h <;> linarith
  · intro hb
    refine ⟨fun e => ?_, fun z hz => ?_⟩
    · have := congrArg (fun f : ℝ[X] => f.coeff 1) e
      simp [coeff_C] at this; exact ha.ne' this
    · have := congrArg Complex.re hz
      simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap, Complex.add_re,
        Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at this
      by_contra! re
      nlinarith [mul_nonneg ha.le re]

private def seq (l : List ℝ) (i : ℕ) : ℝ := l.getD i 0

lemma quadratic (a b : ℝ) : Stable (X^2 + C a * X + C b) ↔ 0 < a ∧ 0 < b := by
  have e : X^2 + C a * X + C b = poly 2 (seq [1,a,b]) := by
    simp [poly, seq, Finset.sum_range_succ]
  have nec : Stable (X^2 + C a * X + C b) → 0 < a := fun h => by
    simpa [seq] using partA (seq [1,a,b]) (by simp [seq]) (e ▸ h) 1 (by omega)
  have step (ha : 0 < a) : Stable (X^2 + C a * X + C b) ↔ 0 < b := by
    rw [e, (partB le_rfl (seq [1,a,b]) (by simp [seq]) (by simpa [seq] using ha)).2.2,
      ← linear ha]
    have : routh 2 (seq [1,a,b]) = C a * X + C b := by
      simp only [routh, ← e]
      simp only [seq, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceDiv,
        Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero]
      rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ ha.ne', C_1]
      ring
    rw [this]
  exact ⟨fun h => ⟨nec h, (step (nec h)).mp h⟩, fun h => (step h.1).mpr h.2⟩

lemma cubic (a b c : ℝ) : Stable (X^3 + C a * X^2 + C b * X + C c) ↔
    (0 < a ∧ 0 < c) ∧ c < a*b := by
  have e : X^3 + C a * X^2 + C b * X + C c = poly 3 (seq [1,a,b,c]) := by
    simp [poly, seq, Finset.sum_range_succ]
  have nec : Stable (X^3 + C a * X^2 + C b * X + C c) → 0 < a := fun h => by
    simpa [seq] using partA (seq [1,a,b,c]) (by simp [seq]) (e ▸ h) 1 (by omega)
  have step (ha : 0 < a) : Stable (X^3 + C a * X^2 + C b * X + C c) ↔ 0 < b - c/a ∧ 0 < c := by
    rw [e, (partB (by omega) (seq [1,a,b,c]) (by simp [seq]) (by simpa [seq] using ha)).2.2]
    have : routh 3 (seq [1,a,b,c]) = C a * (X^2 + C ((b-c/a)/a) * X + C (c/a)) := by
      simp only [routh, ← e]
      simp only [seq, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceDiv,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, Nat.sub_zero, zero_add,
        mul_one, Nat.reduceSub, pow_one]
      have c1 : C a * C (a⁻¹) = (1:ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ ha.ne', C_1]
      simp only [div_eq_mul_inv, C_mul, C_sub, one_mul]
      linear_combination (-X^3 - (C b - C c * C a⁻¹) * X - C c) * c1
    rw [this, scale ha.ne', quadratic, div_pos_iff_of_pos_right ha, div_pos_iff_of_pos_right ha]
  have eq (ha : 0 < a) : 0 < b - c/a ↔ c < a*b := by
    rw [sub_pos, div_lt_iff₀ ha, mul_comm]
  constructor
  · intro h
    have ha := nec h
    have := (step ha).mp h
    exact ⟨⟨ha, this.2⟩, (eq ha).mp this.1⟩
  · rintro ⟨⟨ha, hc⟩, h⟩
    exact (step ha).mpr ⟨(eq ha).mpr h, hc⟩

lemma quartic (a b c d : ℝ) : Stable (X^4 + C a * X^3 + C b * X^2 + C c * X + C d) ↔
    (0 < a ∧ 0 < c ∧ 0 < d) ∧ c^2 + a^2*d < a*b*c := by
  have e : X^4 + C a * X^3 + C b * X^2 + C c * X + C d = poly 4 (seq [1,a,b,c,d]) := by
    simp [poly, seq, Finset.sum_range_succ]
  have nec : Stable (X^4 + C a * X^3 + C b * X^2 + C c * X + C d) → 0 < a := fun h => by
    simpa [seq] using partA (seq [1,a,b,c,d]) (by simp [seq]) (e ▸ h) 1 (by omega)
  have step (ha : 0 < a) : Stable (X^4 + C a * X^3 + C b * X^2 + C c * X + C d) ↔
      (0 < b - c/a ∧ 0 < d) ∧ a*d < (b-c/a)*c := by
    rw [e, (partB (by omega) (seq [1,a,b,c,d]) (by simp [seq]) (by simpa [seq] using ha)).2.2]
    have : routh 4 (seq [1,a,b,c,d]) =
        C a * (X^3 + C ((b-c/a)/a) * X^2 + C (c/a) * X + C (d/a)) := by
      simp only [routh, ← e]
      simp only [seq, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceDiv,
        Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_zero, Nat.sub_zero, zero_add,
        mul_one, Nat.reduceSub]
      have c1 : C a * C (a⁻¹) = (1:ℝ[X]) := by rw [← C_mul, mul_inv_cancel₀ ha.ne', C_1]
      simp only [div_eq_mul_inv, C_mul, C_sub, one_mul]
      linear_combination (-X^4 - (C b - C c * C a⁻¹) * X^2 - C c * X - C d) * c1
    rw [this, scale ha.ne', cubic, div_pos_iff_of_pos_right ha, div_pos_iff_of_pos_right ha,
      div_mul_div_comm, div_lt_div_iff₀ ha (by positivity),
      show d * (a*a) = (a*d)*a by ring, mul_lt_mul_iff_left₀ ha]
  have eq (ha : 0 < a) : a*d < (b-c/a)*c ↔ c^2 + a^2*d < a*b*c := by
    rw [← mul_lt_mul_iff_right₀ ha, show a*((b-c/a)*c) = a*b*c - c^2 by field_simp]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have ha := nec h
    obtain ⟨⟨he, hd⟩, hh⟩ := (step ha).mp h
    exact ⟨⟨ha, (pos_iff_pos_of_mul_pos ((mul_pos ha hd).trans hh)).mp he, hd⟩, (eq ha).mp hh⟩
  · rintro ⟨⟨ha, hc, hd⟩, h⟩
    have hh := (eq ha).mpr h
    exact (step ha).mpr
      ⟨⟨(pos_iff_pos_of_mul_pos ((mul_pos ha hd).trans hh)).mpr hc, hd⟩, hh⟩

/-- ana.control.routh-hurwitz.proof. Positive coefficients, one step of Routh along the path
`p - sXh`, and the criteria for the degrees 2, 3 and 4. -/
theorem routhHurwitz :
    (∀ (n : ℕ) (a : ℕ → ℝ), 2 ≤ n → 0 < a 0 →
      (Stable (poly n a) → ∀ i ≤ n, 0 < a i) ∧
      (0 < a 1 → (routh n a).natDegree = n-1 ∧ (routh n a).leadingCoeff = a 1 ∧
        (Stable (poly n a) ↔ Stable (routh n a)))) ∧
    (∀ a b : ℝ, Stable (X^2 + C a * X + C b) ↔ 0 < a ∧ 0 < b) ∧
    (∀ a b c : ℝ, Stable (X^3 + C a * X^2 + C b * X + C c) ↔ (0 < a ∧ 0 < c) ∧ c < a*b) ∧
    (∀ a b c d : ℝ, Stable (X^4 + C a * X^3 + C b * X^2 + C c * X + C d) ↔
      (0 < a ∧ 0 < c ∧ 0 < d) ∧ c^2 + a^2*d < a*b*c) :=
  ⟨fun _ a hn h0 => ⟨partA a h0, partB hn a h0⟩, quadratic, cubic, quartic⟩

end Arche.Lessons.Control.RouthHurwitz
