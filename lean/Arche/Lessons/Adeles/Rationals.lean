import Mathlib.Tactic
import Arche.Lessons.Adeles.RationalAdeles

/-! Adeles and ideles of the rational numbers (`nt.adeles.rationals.proof`). -/

open Filter Topology
namespace Arche.Lessons.Adeles.Rationals
open RationalAdeles

noncomputable section

/-- The standard adeles `[0,1) × ∏ ℤ_p`. -/
def box : Set Adele := {w | w.1 ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ p : Nat.Primes, w.2 p ∈ PadicInt.subring p}

/-- The standard ideles `(0,∞) × ∏ ℤ_pˣ`. -/
def unitBox : Set Adeleˣ := {w | 0 < w.1.1 ∧ ∀ p : Nat.Primes, ‖w.1.2 p‖ = 1}

/-- Step 1, existence: collect the principal parts, and then take the integral part of the
infinite component. -/
lemma adele_exists (x : Adele) : ∃ q : ℚ, x - diag q ∈ box := by
  obtain ⟨T, r, _, _, h⟩ := collect x.2
  let s : ℚ := ∑ l ∈ T, r l
  let k : ℤ := ⌊x.1 - s⌋
  refine ⟨s + k, ?_, fun p => ?_⟩
  · change x.1 - ((s + k : ℚ) : ℝ) ∈ _
    push_cast
    rw [← sub_sub]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · change x.2 p - ((s + k : ℚ) : ℚ_[p]) ∈ _
    have e : x.2 p - ((s + k : ℚ) : ℚ_[p]) = (x.2 p - (s : ℚ_[p])) - (k : ℚ_[p]) := by
      push_cast; ring
    rw [e]
    exact sub_mem (h p) (Padic.norm_int_le_one k)

/-- Step 1, uniqueness: the difference is an integer in `(-1,1)`. -/
lemma adele_unique {q q' : ℚ} {w w' : Adele} (h : diag q + w = diag q' + w') (hw : w ∈ box)
    (hw' : w' ∈ box) : q = q' := by
  have e : diag (q - q') = w' - w := by rw [map_sub]; linear_combination h
  obtain ⟨m, hm⟩ := integer (q := q - q') fun p => by
    have : ((q - q' : ℚ) : ℚ_[p]) = w'.2 p - w.2 p := congrArg (fun x : Adele => x.2 p) e
    rw [this]
    exact sub_mem (hw'.2 p) (hw.2 p)
  have r : ((q - q' : ℚ) : ℝ) = w'.1 - w.1 := congrArg Prod.fst e
  rw [hm, Rat.cast_intCast] at r
  have l1 : ((-1 : ℤ) : ℝ) < m := by rw [r]; push_cast; linarith [hw'.1.1, hw.1.2]
  have l2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by rw [r]; push_cast; linarith [hw'.1.2, hw.1.1]
  have : m = 0 := by have := Int.cast_lt.mp l1; have := Int.cast_lt.mp l2; omega
  rw [this] at hm
  exact sub_eq_zero.mp (by simpa using hm)

/-- A rational number as an idele with all components equal. -/
def principal : ℚˣ →* Adeleˣ := Units.map diag.toMonoidHom

lemma norm_principal (q : ℚˣ) (p : Nat.Primes) : ‖(principal q).1.2 p‖ = ‖((q : ℚ) : ℚ_[p])‖ := rfl

lemma ne_zero (a : Adeleˣ) (p : Nat.Primes) : a.1.2 p ≠ 0 := by
  have : a.1.2 p * a⁻¹.1.2 p = 1 := congrArg (fun x : Adele => x.2 p) a.mul_inv
  exact left_ne_zero_of_mul_eq_one this

lemma ne_zero_inf (a : Adeleˣ) : a.1.1 ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrArg Prod.fst a.mul_inv : a.1.1 * a⁻¹.1.1 = 1)

lemma almost_units (a : Adeleˣ) : {p : Nat.Primes | ¬ ‖a.1.2 p‖ = 1}.Finite := by
  have : ∀ᶠ p : Nat.Primes in cofinite, ‖a.1.2 p‖ = 1 := by
    filter_upwards [a.1.2.2, a⁻¹.1.2.2] with p h1 h2
    have e : a.1.2 p * a⁻¹.1.2 p = 1 := congrArg (fun x : Adele => x.2 p) a.mul_inv
    have e := congrArg norm e
    rw [norm_mul, norm_one] at e
    have h1 : ‖a.1.2 p‖ ≤ 1 := h1
    have h2 : ‖a⁻¹.1.2 p‖ ≤ 1 := h2
    nlinarith [norm_nonneg (a.1.2 p), norm_nonneg (a⁻¹.1.2 p)]
  exact this

/-- The number `∏ p^{k_p}` has the absolute value `p^{-k_p}` at `p`. -/
lemma norm_product (T : Finset Nat.Primes) (k : Nat.Primes → ℤ) (p : Nat.Primes)
    (hk : p ∉ T → k p = 0) :
    ‖((∏ l ∈ T, ((l : ℕ) : ℚ) ^ k l : ℚ) : ℚ_[p])‖ = ((p : ℕ) : ℝ) ^ (-k p) := by
  push_cast
  rw [norm_prod, Finset.prod_eq_single p]
  · exact Padic.norm_p_zpow _
  · intro l _ ne
    have : ‖((l : ℕ) : ℚ_[p])‖ = 1 := by
      rw [Padic.norm_natCast_eq_one_iff, Nat.coprime_primes p.2 l.2]
      exact fun h => ne (Subtype.ext h.symm)
    rw [norm_zpow, this, one_zpow]
  · intro h
    rw [hk h, zpow_zero, norm_one]

/-- Step 2, existence: the product of the prime powers, with the sign of the infinite component. -/
lemma idele_exists (a : Adeleˣ) : ∃ q : ℚˣ, (principal q)⁻¹ * a ∈ unitBox := by
  let k : Nat.Primes → ℤ := fun p => (a.1.2 p).valuation
  have hk (p : Nat.Primes) : ‖a.1.2 p‖ = ((p : ℕ) : ℝ) ^ (-k p) :=
    Padic.norm_eq_zpow_neg_valuation (ne_zero a p)
  let T := (almost_units a).toFinset
  have hT (p : Nat.Primes) (h : p ∉ T) : k p = 0 := by
    have one : ‖a.1.2 p‖ = 1 := by simpa [T] using h
    rw [hk] at one
    have := (zpow_eq_one_iff_right₀ (by positivity)
      (by exact_mod_cast p.2.one_lt.ne' : ((p : ℕ) : ℝ) ≠ 1)).mp one
    omega
  let P : ℚ := ∏ l ∈ T, ((l : ℕ) : ℚ) ^ k l
  have pos : 0 < P := Finset.prod_pos fun l _ => zpow_pos (by exact_mod_cast l.2.pos) _
  obtain ⟨s, hs, ss⟩ : ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ 0 < (s : ℝ) * a.1.1 := by
    rcases (ne_zero_inf a).lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
    · exact ⟨1, Or.inl rfl, by push_cast; linarith⟩
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ns (p : Nat.Primes) : ‖(s : ℚ_[p])‖ = 1 := by rcases hs with rfl | rfl <;> simp
  let q : ℚˣ := Units.mk0 (s * P) (mul_ne_zero s0 pos.ne')
  have split (p : Nat.Primes) : a.1.2 p = (principal q).1.2 p * ((principal q)⁻¹ * a).1.2 p :=
    congrArg (fun x : Adeleˣ => x.1.2 p) (mul_inv_cancel_left (principal q) a).symm
  have split' : a.1.1 = (s * P : ℚ) * ((principal q)⁻¹ * a).1.1 :=
    congrArg (fun x : Adeleˣ => x.1.1) (mul_inv_cancel_left (principal q) a).symm
  refine ⟨q, ?_, fun p => ?_⟩
  · have P' : (0 : ℝ) < P := by exact_mod_cast pos
    have sq : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [split', Rat.cast_mul] at ss
    generalize ((principal q)⁻¹ * a).1.1 = t at ss ⊢
    have : 0 < (P : ℝ) * t := by linear_combination ss + P * t * sq
    exact pos_of_mul_pos_right this P'.le
  · have n : ‖(principal q).1.2 p‖ = ‖a.1.2 p‖ := by
      rw [norm_principal, hk]
      change ‖((s * P : ℚ) : ℚ_[p])‖ = _
      rw [Rat.cast_mul, norm_mul, ns, one_mul]
      exact norm_product T k p (hT p)
    have := congrArg norm (split p)
    rw [norm_mul, n] at this
    exact (mul_eq_left₀ (norm_ne_zero_iff.mpr (ne_zero a p))).mp this.symm

/-- Step 2, uniqueness: a positive rational number with the absolute value `1` at all primes
is `1`. -/
lemma rat_one {q : ℚ} (pos : 0 < q) (h : ∀ p : Nat.Primes, ‖(q : ℚ_[p])‖ = 1) : q = 1 := by
  obtain ⟨m, hm⟩ := integer fun p => (h p).le
  obtain ⟨n, hn⟩ := integer (q := q⁻¹) fun p => by rw [Rat.cast_inv, norm_inv, h, inv_one]
  have mn : m * n = 1 := by
    have : q * q⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    rw [hn] at this
    rw [hm] at this
    exact_mod_cast this
  have mp : 0 < m := by rw [hm] at pos; exact_mod_cast pos
  rw [hm, Int.eq_one_of_mul_eq_one_right mp.le mn, Int.cast_one]

lemma idele_unique {q q' : ℚˣ} {w w' : Adeleˣ} (h : principal q * w = principal q' * w')
    (hw : w ∈ unitBox) (hw' : w' ∈ unitBox) : q = q' := by
  have e : principal (q / q') * w = w' := by
    rw [map_div, div_mul_eq_mul_div, h, mul_div_cancel_left]
  have inf : (((q / q' : ℚˣ) : ℚ) : ℝ) * w.1.1 = w'.1.1 := congrArg (fun x : Adeleˣ => x.1.1) e
  have one := rat_one (q := ((q / q' : ℚˣ) : ℚ)) (by
    have := pos_of_mul_pos_left (inf ▸ hw'.1) hw.1.le
    exact_mod_cast this) (fun p => by
    have : (((q / q' : ℚˣ) : ℚ) : ℚ_[p]) * w.1.2 p = w'.1.2 p :=
      congrArg (fun x : Adeleˣ => x.1.2 p) e
    have := congrArg norm this
    rwa [norm_mul, hw.2, hw'.2, mul_one] at this)
  exact div_eq_one.mp (Units.ext one)

/-- nt.adeles.rationals.proof -/
theorem rationals :
    (∀ x : Adele, ∃! qw : ℚ × Adele, x = diag qw.1 + qw.2 ∧ qw.2 ∈ box) ∧
    ∀ a : Adeleˣ, ∃! qw : ℚˣ × Adeleˣ, a = principal qw.1 * qw.2 ∧ qw.2 ∈ unitBox := by
  refine ⟨fun x => ?_, fun a => ?_⟩
  · obtain ⟨q, hq⟩ := adele_exists x
    refine ⟨(q, x - diag q), ⟨(add_sub_cancel _ _).symm, hq⟩, ?_⟩
    rintro ⟨q', w'⟩ ⟨e, b⟩
    obtain rfl := adele_unique ((add_sub_cancel (diag q) x).trans e) hq b
    exact Prod.ext rfl (eq_sub_of_add_eq' e.symm)
  · obtain ⟨q, hq⟩ := idele_exists a
    refine ⟨(q, (principal q)⁻¹ * a), ⟨(mul_inv_cancel_left _ _).symm, hq⟩, ?_⟩
    rintro ⟨q', w'⟩ ⟨e, b⟩
    obtain rfl := idele_unique ((mul_inv_cancel_left (principal q) a).trans e) hq b
    exact Prod.ext rfl (eq_inv_mul_of_mul_eq e.symm)

end
end Arche.Lessons.Adeles.Rationals
