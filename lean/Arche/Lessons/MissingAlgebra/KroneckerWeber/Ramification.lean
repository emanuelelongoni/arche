import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.Tactic

/-! # Ramification groups (`nt.kronecker-weber.ramification.proof`)

The ring `R` of the prose is the set of the `x : K` with `v x ≤ 1` for the `Q`-adic valuation `v`,
and `π^n R` is the set of the `x` with `v x ≤ exp (-n)`; `Lev w n x` says that `x ∈ π^n R`. -/

namespace Arche.Lessons.MissingAlgebra.KroneckerWeber.Ramification

open NumberField Ideal IsDedekindDomain WithZero Pointwise

variable {K : Type*} [Field K] [NumberField K]

/-- The ramification group `V_i` of `Q`: the `σ` with `σ(Q) = Q` and `σ x - x ∈ Q^(i+1)` for all
integers `x`. -/
def V (Q : Ideal (𝓞 K)) (i : ℕ) : Subgroup Gal(K/ℚ) :=
  MulAction.stabilizer Gal(K/ℚ) Q ⊓ (Q ^ (i + 1)).inertia Gal(K/ℚ)

theorem mem_V {Q : Ideal (𝓞 K)} {i : ℕ} {σ : Gal(K/ℚ)} :
    σ ∈ V Q i ↔ σ • Q = Q ∧ ∀ x : 𝓞 K, σ • x - x ∈ Q ^ (i + 1) := Iff.rfl

theorem V_anti (Q : Ideal (𝓞 K)) {i j : ℕ} (h : i ≤ j) : V Q j ≤ V Q i :=
  fun _ hσ => ⟨hσ.1, fun x => Ideal.pow_le_pow_right (by omega) (hσ.2 x)⟩

/-- `V_0` is the inertia group. -/
theorem V_zero (Q : Ideal (𝓞 K)) : V Q 0 = Q.inertia Gal(K/ℚ) := by
  rw [V, zero_add, pow_one]
  exact inf_eq_right.2 (inertia_le_stabilizer Q)

theorem smul_pow_eq {Q : Ideal (𝓞 K)} {σ : Gal(K/ℚ)} (h : σ • Q = Q) (n : ℕ) :
    σ • Q ^ n = Q ^ n := by
  rw [Ideal.pointwise_smul_def, Ideal.map_pow, ← Ideal.pointwise_smul_def, h]

/-- The `V_i` are normal in `D`, since each element of `D` maps `Q^(i+1)` to itself. -/
theorem V_normal (Q : Ideal (𝓞 K)) (i : ℕ) :
    ((V Q i).subgroupOf (MulAction.stabilizer Gal(K/ℚ) Q)).Normal := by
  refine ⟨fun ⟨σ, hσD⟩ hσ ⟨τ, hτ⟩ => ?_⟩
  refine ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hτ hσD) (Subgroup.inv_mem _ hτ), fun x => ?_⟩
  have h : σ • (τ⁻¹ • x) - τ⁻¹ • x ∈ Q ^ (i + 1) := hσ.2 (τ⁻¹ • x)
  have h2 := Ideal.smul_mem_pointwise_smul τ _ _ h
  rw [smul_pow_eq hτ, smul_sub, smul_inv_smul] at h2
  simpa [mul_smul] using h2

section Local

variable (w : HeightOneSpectrum (𝓞 K))

/-- `x ∈ π^n R`. -/
def Lev (n : ℕ) (x : K) : Prop := w.valuation K x ≤ exp (-(n : ℤ))

variable {w}

theorem lev_int {n : ℕ} {x : 𝓞 K} : Lev w n (x : K) ↔ x ∈ w.asIdeal ^ n := by
  rw [Lev, HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_le_pow_iff_mem]

theorem lev_int0 (x : 𝓞 K) : Lev w 0 (x : K) := lev_int.2 (by simp)

theorem lev_int1 {x : 𝓞 K} : Lev w 1 (x : K) ↔ x ∈ w.asIdeal := by rw [lev_int, pow_one]

theorem Lev.mono {m n : ℕ} {x : K} (h : Lev w n x) (hmn : m ≤ n) : Lev w m x :=
  h.trans (exp_le_exp.2 (by omega))

theorem Lev.add {n : ℕ} {x y : K} (hx : Lev w n x) (hy : Lev w n y) : Lev w n (x + y) :=
  (w.valuation K).map_add_le hx hy

theorem Lev.sub {n : ℕ} {x y : K} (hx : Lev w n x) (hy : Lev w n y) : Lev w n (x - y) :=
  (w.valuation K).map_sub_le hx hy

theorem Lev.neg {n : ℕ} {x : K} (hx : Lev w n x) : Lev w n (-x) := by
  rwa [Lev, Valuation.map_neg]

theorem lev_zero {n : ℕ} : Lev w n (0 : K) := by simp [Lev]

theorem Lev.mul {m n : ℕ} {x y : K} (hx : Lev w m x) (hy : Lev w n y) : Lev w (m + n) (x * y) := by
  rw [Lev, map_mul]
  refine (mul_le_mul' hx hy).trans_eq ?_
  rw [← exp_add]; congr 1; push_cast; ring

theorem Lev.mul0 {n : ℕ} {x y : K} (hx : Lev w 0 x) (hy : Lev w n y) : Lev w n (x * y) := by
  simpa using hx.mul hy

theorem Lev.pow {n : ℕ} {x : K} (hx : Lev w n x) (j : ℕ) : Lev w (j * n) (x ^ j) := by
  induction j with
  | zero => simp [Lev]
  | succ j ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hx

theorem lev_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → K) (h : ∀ i ∈ s, Lev w n (f i)) :
    Lev w n (∑ i ∈ s, f i) := (w.valuation K).map_sum_le h

theorem lev_finset_prod {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Lev w 0 (f i)) :
    Lev w 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Lev]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (by simp)).mul0 (ih fun i hi => h i (by simp [hi]))

theorem lev_one_iff {x : K} : Lev w 1 x ↔ w.valuation K x < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Lev]
  · have h : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Lev, ← exp_log h, exp_le_exp, ← exp_zero, exp_lt_exp]
    push_cast; omega

/-- Dividing by an element of order `n`. -/
theorem lev_div {m n : ℕ} {x y : K} (hy : w.valuation K y = exp (-(n : ℤ)))
    (hx : Lev w (m + n) x) : Lev w m (x / y) := by
  rw [Lev, map_div₀, hy, div_le_iff₀ (exp_pos), ← exp_add]
  refine hx.trans_eq ?_
  congr 1; push_cast; ring

theorem lev_of_div {m n : ℕ} {x y : K} (hy : w.valuation K y = exp (-(n : ℤ)))
    (hx : Lev w m (x / y)) : Lev w (m + n) x := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact exp_ne_zero hy.symm
  rw [← div_mul_cancel₀ x hy0]
  exact hx.mul hy.le

variable (w) in
/-- `σ(Q) = Q`. -/
abbrev InD (σ : Gal(K/ℚ)) : Prop := σ • w.asIdeal = w.asIdeal

theorem smul_mem_iff {σ : Gal(K/ℚ)} (h : InD w σ) (n : ℕ) (x : 𝓞 K) :
    σ • x ∈ w.asIdeal ^ n ↔ x ∈ w.asIdeal ^ n := by
  conv_lhs => rw [← smul_pow_eq h n]
  exact Ideal.smul_mem_pointwise_smul_iff

/-- The elements of `D` do not change the valuation, so they map `R` and each `π^n R` to itself. -/
theorem val_smul {σ : Gal(K/ℚ)} (h : InD w σ) (x : K) :
    w.valuation K (σ x) = w.valuation K x := by
  have key (y : 𝓞 K) : w.valuation K (σ (y : K)) = w.valuation K (y : K) := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    have hy' : σ • y ≠ 0 := fun h0 => hy ((smul_eq_zero_iff_eq σ).1 h0)
    have e : σ (y : K) = ((σ • y : 𝓞 K) : K) := rfl
    rw [e, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    apply le_antisymm
    · rw [w.intValuation_eq_exp_neg_multiplicity hy, w.intValuation_le_pow_iff_mem,
        smul_mem_iff h, ← w.intValuation_le_pow_iff_mem, ← w.intValuation_eq_exp_neg_multiplicity hy]
    · rw [w.intValuation_eq_exp_neg_multiplicity hy', w.intValuation_le_pow_iff_mem,
        ← smul_mem_iff h, ← w.intValuation_le_pow_iff_mem,
        ← w.intValuation_eq_exp_neg_multiplicity hy']
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  rw [map_div₀, map_div₀, map_div₀, key a, key b]

theorem lev_smul {σ : Gal(K/ℚ)} (h : InD w σ) {n : ℕ} {x : K} : Lev w n (σ x) ↔ Lev w n x := by
  rw [Lev, Lev, val_smul h]

/-! ### The residue class of an element of `R` -/

theorem exists_class {x : K} (hx : Lev w 0 x) : ∃ b : 𝓞 K, Lev w 1 (x - b) := by
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer (K := K) (x := x) (by simpa [Lev] using hx) 1
  refine ⟨a, lev_one_iff.2 ?_⟩
  rw [Valuation.map_sub_swap]
  exact_mod_cast ha

open Classical in
/-- The class of `x ∈ R` in the residue field `k = 𝓞 / Q` (and `0` for `x ∉ R`). -/
noncomputable def cl (w : HeightOneSpectrum (𝓞 K)) (x : K) : 𝓞 K ⧸ w.asIdeal :=
  if h : Lev w 0 x then Ideal.Quotient.mk _ (exists_class h).choose else 0

theorem cl_eq_iff {x : K} (hx : Lev w 0 x) (b : 𝓞 K) :
    cl w x = Ideal.Quotient.mk _ b ↔ Lev w 1 (x - b) := by
  rw [cl, dite_eq_left hx, Ideal.Quotient.eq, ← lev_int1]
  have h := (exists_class hx).choose_spec
  set c := (exists_class hx).choose
  push_cast
  constructor
  · intro h2; convert h.add h2 using 1; ring
  · intro h2; convert h2.sub h using 1; ring

theorem cl_eq_of {x y : K} (hx : Lev w 0 x) (hy : Lev w 0 y) (h : Lev w 1 (x - y)) :
    cl w x = cl w y := by
  obtain ⟨b, hb⟩ := exists_class hy
  rw [(cl_eq_iff hy b).2 hb, cl_eq_iff hx]
  convert h.add hb using 1; ring

theorem cl_mul {x y : K} (hx : Lev w 0 x) (hy : Lev w 0 y) : cl w (x * y) = cl w x * cl w y := by
  obtain ⟨a, ha⟩ := exists_class hx
  obtain ⟨b, hb⟩ := exists_class hy
  rw [(cl_eq_iff hx a).2 ha, (cl_eq_iff hy b).2 hb, ← map_mul, cl_eq_iff (hx.mul0 hy)]
  convert (hx.mul0 hb).add ((lev_int0 b).mul0 ha) using 1; push_cast; ring

theorem cl_add {x y : K} (hx : Lev w 0 x) (hy : Lev w 0 y) : cl w (x + y) = cl w x + cl w y := by
  obtain ⟨a, ha⟩ := exists_class hx
  obtain ⟨b, hb⟩ := exists_class hy
  rw [(cl_eq_iff hx a).2 ha, (cl_eq_iff hy b).2 hb, ← map_add, cl_eq_iff (hx.add hy)]
  convert ha.add hb using 1; push_cast; ring

theorem cl_eq_zero {x : K} (hx : Lev w 0 x) : cl w x = 0 ↔ Lev w 1 x := by
  simpa using cl_eq_iff hx 0

theorem cl_eq_one {x : K} (hx : Lev w 0 x) : cl w x = 1 ↔ Lev w 1 (x - 1) := by
  simpa using cl_eq_iff hx 1

/-- An element of `V_i` moves every element of `R` (not only of `𝓞`) by an element of
`π^(i+1) R`: the rule for the difference of two fractions. -/
theorem move {i : ℕ} {σ : Gal(K/ℚ)} (h : σ ∈ V w.asIdeal i) {x : K} (hx : Lev w 0 x) :
    Lev w (i + 1) (σ x - x) := by
  obtain ⟨a, ⟨b, hb⟩, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x (by simpa [Lev] using hx)
  have hb1 : w.valuation K (b : K) = 1 := w.valuation_eq_one_iff_notMem.2 hb
  have ha : Lev w (i + 1) (σ (a : K) - a) := lev_int.2 (h.2 a)
  have hb' : Lev w (i + 1) (σ (b : K) - b) := lev_int.2 (h.2 b)
  have hab' : x * (b : K) = a := hab
  have : σ (b : K) * (σ x - x) = (σ (a : K) - a) - x * (σ (b : K) - b) := by
    rw [← hab', map_mul]; ring
  have h2 : Lev w (i + 1) (σ (b : K) * (σ x - x)) := this ▸ ha.sub (hx.mul0 hb')
  rwa [Lev, map_mul, val_smul h.1, hb1, one_mul] at h2

end Local

/-! ### Step 1: representatives that hardly move -/

section Step1

variable (Q : Ideal (𝓞 K)) [Q.IsPrime]

omit [Q.IsPrime] in
theorem finite_quot (hQ : Q ≠ ⊥) : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ

theorem card_mem (Q : Ideal (𝓞 K)) : ((Nat.card (𝓞 K ⧸ Q) : ℕ) : 𝓞 K) ∈ Q := by
  have := Infinite.of_injective ((↑) : ℕ → 𝓞 K) Nat.cast_injective
  have := Ideal.absNorm_mem Q
  rwa [absNorm_apply, Submodule.cardQuot_apply] at this

omit [Q.IsPrime] in
/-- If `x - y ∈ Q^j` with `j ≥ 1`, then `x^q - y^q ∈ Q^(j+1)`. -/
theorem pow_q_sub {x y : 𝓞 K} {j : ℕ} (hj : 1 ≤ j) (h : x - y ∈ Q ^ j) :
    x ^ Nat.card (𝓞 K ⧸ Q) - y ^ Nat.card (𝓞 K ⧸ Q) ∈ Q ^ (j + 1) := by
  set q := Nat.card (𝓞 K ⧸ Q)
  obtain ⟨c, hc⟩ := add_pow_expansion y (x - y) q
  rw [add_sub_cancel] at hc
  rw [hc, add_assoc, add_sub_cancel_left]
  refine add_mem ?_ ?_
  · rw [pow_succ, mul_comm _ (x - y)]
    exact Ideal.mul_mem_mul h (Ideal.mul_mem_right _ _ (card_mem Q))
  · refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega : j + 1 ≤ j * 2) ?_)
    rw [pow_mul]
    exact Ideal.pow_mem_pow h 2

/-- Step 1: every class of `k` contains an element that `V_0` moves only within `Q^(m+1)`. -/
theorem step1 (hQ : Q ≠ ⊥) (m : ℕ) (a : 𝓞 K) :
    ∃ b : 𝓞 K, Ideal.Quotient.mk Q b = Ideal.Quotient.mk Q a ∧
      ∀ σ ∈ V Q 0, σ • b - b ∈ Q ^ (m + 1) := by
  have := finite_quot Q hQ
  have : Q.IsMaximal := IsPrime.isMaximal inferInstance hQ
  let := Ideal.Quotient.field Q
  let := Fintype.ofFinite (𝓞 K ⧸ Q)
  refine ⟨a ^ Nat.card (𝓞 K ⧸ Q) ^ m, ?_, fun σ hσ => ?_⟩
  · rw [map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  · induction m with
    | zero => simpa using hσ.2 a
    | succ m ih =>
      rw [pow_succ (Nat.card _) m, pow_mul, smul_pow']
      exact pow_q_sub Q (by omega) ih

end Step1

/-! ### Step 2: part (a) -/

section Step2

variable (w : HeightOneSpectrum (𝓞 K))

/-- Expansion of `x ∈ R` in powers of `π` with the representatives of step 1. -/
theorem expand {π : K} (hπ : w.valuation K π = exp (-1)) (i : ℕ) {x : K} (hx : Lev w 0 x) (n : ℕ) :
    ∃ b : ℕ → 𝓞 K, (∀ j, ∀ σ ∈ V w.asIdeal 0, σ • b j - b j ∈ w.asIdeal ^ (i + 1)) ∧
      Lev w n (x - ∑ j ∈ Finset.range n, (b j : K) * π ^ j) := by
  classical
  have := w.isPrime
  induction n with
  | zero => exact ⟨0, by simp, by simpa using hx⟩
  | succ n ih =>
    obtain ⟨b, hb, h⟩ := ih
    have hπn : w.valuation K (π ^ n) = exp (-(n : ℤ)) := by
      rw [map_pow, hπ, ← exp_nsmul]; simp
    have hy := lev_div (m := 0) hπn (by simpa using h)
    set y := (x - ∑ j ∈ Finset.range n, (b j : K) * π ^ j) / π ^ n with hydef
    obtain ⟨a, ha⟩ := exists_class hy
    obtain ⟨c, hc, hc'⟩ := step1 w.asIdeal w.ne_bot i a
    refine ⟨Function.update b n c, fun j => ?_, ?_⟩
    · rcases eq_or_ne j n with rfl | hj
      · simpa using hc'
      · simpa [hj] using hb j
    · have hac : Lev w 1 (y - c) := by
        rw [← cl_eq_iff hy, hc]; exact (cl_eq_iff hy a).2 ha
      have h2 : Lev w (n + 1) ((y - c) * π ^ n) := by
        rw [add_comm]; exact hac.mul hπn.le
      convert h2 using 1
      have hπ0 : π ^ n ≠ 0 := by
        intro h0; rw [h0, map_zero] at hπn; exact exp_ne_zero hπn.symm
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne], Function.update_self, sub_mul,
        hydef, div_mul_cancel₀ _ hπ0]
      ring

/-- Step 2, **part (a)**: for `σ ∈ V_0` it is enough to look at one element `π` of order one. -/
theorem partA {π : 𝓞 K} (hπ : w.valuation K (π : K) = exp (-1)) (i : ℕ)
    {σ : Gal(K/ℚ)} (hσ : σ ∈ V w.asIdeal 0) :
    σ ∈ V w.asIdeal i ↔ σ • π - π ∈ w.asIdeal ^ (i + 1) := by
  refine ⟨fun h => h.2 π, fun h => ⟨hσ.1, fun x => ?_⟩⟩
  obtain ⟨b, hb, hr⟩ := expand w hπ i (lev_int0 x) (i + 1)
  set r := (x : K) - ∑ j ∈ Finset.range (i + 1), (b j : K) * (π : K) ^ j with hrdef
  change σ • x - x ∈ w.asIdeal ^ (i + 1)
  rw [← lev_int]
  have hx : (x : K) = r + ∑ j ∈ Finset.range (i + 1), (b j : K) * (π : K) ^ j := by
    rw [hrdef]; ring
  have e : ((σ • x - x : 𝓞 K) : K) = (σ r - r) + ∑ j ∈ Finset.range (i + 1),
      (((σ • b j - b j : 𝓞 K) : K) * (σ (π : K)) ^ j +
        (b j : K) * ((σ (π : K)) ^ j - (π : K) ^ j)) := by
    have e1 : ((σ • x - x : 𝓞 K) : K) = σ (x : K) - x := rfl
    have e2 (j : ℕ) : ((σ • b j - b j : 𝓞 K) : K) = σ (b j : K) - b j := rfl
    rw [e1, hx, map_add, map_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e2, map_mul, map_pow]; ring
  rw [e]
  refine (((lev_smul hσ.1).2 hr).sub hr).add (lev_sum _ _ fun j _ => ?_)
  have hσπ : Lev w 0 (σ (π : K)) := (lev_smul hσ.1).2 (lev_int0 π)
  refine Lev.add ?_ ?_
  · rw [mul_comm]; exact Lev.mul0 (by simpa using hσπ.pow j) (lev_int.2 (hb j σ hσ))
  · refine (lev_int0 _).mul0 ?_
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (σ • π) π j
    have : (σ (π : K)) ^ j - (π : K) ^ j = (((σ • π - π) * c : 𝓞 K) : K) := by
      rw [← hc]; rfl
    rw [this, lev_int]
    exact Ideal.mul_mem_right _ _ h

/-- Step 2, the last sentence of (a): `V_i = 1` for large `i`. -/
theorem V_eventually : ∃ N, ∀ i ≥ N, V w.asIdeal i = ⊥ := by
  have := w.isPrime
  -- each `σ ≠ 1` lies outside some `V_i`, as the intersection of all `Q^i` is `0`
  have h1 (σ : Gal(K/ℚ)) : ∃ n, σ ∈ V w.asIdeal n → σ = 1 := by
    by_contra! h
    refine (h 0).2 ?_
    have hx (x : 𝓞 K) : σ • x = x := by
      have hinf : σ • x - x ∈ ⨅ i : ℕ, w.asIdeal ^ i := by
        rw [Ideal.mem_iInf]
        exact fun i => Ideal.pow_le_pow_right (Nat.le_succ i) ((h i).1.2 x)
      rw [Ideal.iInf_pow_eq_bot_of_isDomain _ IsPrime.ne_top'] at hinf
      exact sub_eq_zero.1 hinf
    ext x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
    rw [map_div₀]
    have hx' (x : 𝓞 K) : σ (x : K) = x := congrArg (fun y : 𝓞 K => (y : K)) (hx x)
    exact congrArg₂ (· / ·) (hx' a) (hx' b)
  choose f hf using h1
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N, fun i hi => ?_⟩
  rw [eq_bot_iff]
  exact fun σ hσ => hf σ (V_anti _ ((hN ⟨σ, rfl⟩).trans hi) hσ)

end Step2

/-! ### Step 3: the first quotient -/

section Step3

variable (w : HeightOneSpectrum (𝓞 K)) {π : 𝓞 K}

theorem val_quot {x : K} (hx : x ≠ 0) {σ : Gal(K/ℚ)} (hσ : InD w σ) :
    w.valuation K (σ x / x) = 1 := by
  rw [map_div₀, val_smul hσ, div_self ((Valuation.ne_zero_iff _).2 hx)]

theorem lev0_of_val {x : K} (h : w.valuation K x = 1) : Lev w 0 x := by simp [Lev, h]

theorem cl_smul {σ : Gal(K/ℚ)} (hσ : σ ∈ V w.asIdeal 0) {x : K} (hx : Lev w 0 x) :
    cl w (σ x) = cl w x :=
  cl_eq_of ((lev_smul hσ.1).2 hx) hx (move hσ hx)

/-- The map `θ` that sends `σ` to the class of `σ(π)/π`. -/
noncomputable def theta (hπ : (π : K) ≠ 0) : V w.asIdeal 0 →* (𝓞 K ⧸ w.asIdeal)ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => cl w (σ.1 (π : K) / π)
      map_one' := by
        have : ((1 : V w.asIdeal 0) : Gal(K/ℚ)) (π : K) / π = 1 := div_self hπ
        rw [this, cl_eq_one (lev0_of_val w (map_one _)), sub_self]
        exact lev_zero
      map_mul' := fun σ τ => by
        have hσ := lev0_of_val w (val_quot w hπ σ.2.1)
        have hτ := lev0_of_val w (val_quot w hπ τ.2.1)
        have e : ((σ * τ : V w.asIdeal 0) : Gal(K/ℚ)) (π : K) / π =
            σ.1 (τ.1 (π : K) / π) * (σ.1 (π : K) / π) := by
          have : σ.1 (π : K) ≠ 0 := by simpa using hπ
          rw [map_div₀]
          exact (div_mul_div_cancel₀ this).symm
        rw [e, cl_mul ((lev_smul σ.2.1).2 hτ) hσ, cl_smul w σ.2 hτ, mul_comm] }

theorem theta_apply (hπ : (π : K) ≠ 0) (σ : V w.asIdeal 0) :
    (theta w hπ σ : 𝓞 K ⧸ w.asIdeal) = cl w (σ.1 (π : K) / π) := rfl

theorem ne_zero_of_val (hv : w.valuation K (π : K) = exp (-1)) : (π : K) ≠ 0 := by
  intro h; rw [h, map_zero] at hv; exact exp_ne_zero hv.symm

/-- Step 3: the kernel of `θ` is `V_1`. -/
theorem theta_ker (hv : w.valuation K (π : K) = exp (-1)) :
    (theta w (ne_zero_of_val w hv)).ker = (V w.asIdeal 1).subgroupOf (V w.asIdeal 0) := by
  have hπ := ne_zero_of_val w hv
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, partA w hv 1 σ.2, Units.ext_iff, theta_apply,
    Units.val_one, cl_eq_one (lev0_of_val w (val_quot w hπ σ.2.1)), ← lev_int]
  have e : σ.1 (π : K) / π - 1 = ((σ.1 • π - π : 𝓞 K) : K) / π := by
    rw [div_sub_one hπ]; rfl
  rw [e]
  exact ⟨fun h => lev_of_div (n := 1) (by simpa using hv) h,
    fun h => lev_div (n := 1) (by simpa using hv) h⟩

/-- Step 4: if `G` is commutative, the values of `θ` satisfy `t^p = t`. -/
theorem theta_frob [IsGalois ℚ K] (hG : ∀ a b : Gal(K/ℚ), a * b = b * a) {p : ℕ} (hp : p.Prime)
    (hpQ : (p : 𝓞 K) ∈ w.asIdeal) (hv : w.valuation K (π : K) = exp (-1))
    (σ : V w.asIdeal 0) :
    (theta w (ne_zero_of_val w hv) σ : 𝓞 K ⧸ w.asIdeal) ^ p =
      theta w (ne_zero_of_val w hv) σ := by
  have := w.isPrime
  have := finite_quot w.asIdeal w.ne_bot
  have hπ := ne_zero_of_val w hv
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  obtain ⟨φ, hφ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) w.asIdeal
  have hφD : InD w φ := hφ.mem_stabilizer
  have hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    have : w.asIdeal.LiesOver (span {(p : ℤ)}) :=
      (liesOver_span_iff IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hp)).2 (by simpa using hpQ)
    rw [← (‹w.asIdeal.LiesOver (span {(p : ℤ)})›).over]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv).trans (Nat.card_zmod p)
  -- `φ` acts on residue classes as the `p`-th power
  have hφcl {x : K} (hx : Lev w 0 x) : cl w (φ x) = cl w x ^ p := by
    obtain ⟨b, hb⟩ := exists_class hx
    rw [(cl_eq_iff hx b).2 hb, ← map_pow, cl_eq_iff ((lev_smul hφD).2 hx)]
    have h1 : Lev w 1 (φ (x - b)) := (lev_smul hφD).2 hb
    have h2 : Lev w 1 ((φ • b - b ^ p : 𝓞 K) : K) := by
      rw [lev_int1]; have := hφ b; rwa [hcard] at this
    have e : ((φ • b - b ^ p : 𝓞 K) : K) = φ (b : K) - ((b ^ p : 𝓞 K) : K) := rfl
    rw [e] at h2
    convert h1.add h2 using 1
    rw [map_sub]; ring
  set π' : K := φ⁻¹ (π : K) with hπ'
  have hφπ' : φ π' = π := φ.apply_symm_apply _
  have hφD' : InD w φ⁻¹ := by
    rw [InD, inv_smul_eq_iff]; exact hφD.symm
  have hv' : w.valuation K π' = w.valuation K (π : K) := val_smul hφD' _
  have hπ'0 : π' ≠ 0 := by intro h; rw [h, map_zero] at hφπ'; exact hπ hφπ'.symm
  -- `π' = u π`, and `σ(π')/π'` has the class `θ(σ)` too
  set u : K := π' / π with hu
  have hu1 : w.valuation K u = 1 := by
    rw [hu, map_div₀, hv', div_self ((Valuation.ne_zero_iff _).2 hπ)]
  have hu0 : u ≠ 0 := div_ne_zero hπ'0 hπ
  have hσu : cl w (σ.1 u / u) = 1 := by
    rw [cl_eq_one (lev0_of_val w (val_quot w hu0 σ.2.1)), div_sub_one hu0]
    exact lev_div (m := 1) (n := 0) (by simpa using hu1) (move σ.2 (lev0_of_val w hu1))
  have h2 : cl w (σ.1 π' / π') = cl w (σ.1 (π : K) / π) := by
    have e : σ.1 π' / π' = (σ.1 u / u) * (σ.1 (π : K) / π) := by
      have : σ.1 (π : K) ≠ 0 := by simpa using hπ
      rw [hu, map_div₀]; field_simp
    rw [e, cl_mul (lev0_of_val w (val_quot w hu0 σ.2.1))
      (lev0_of_val w (val_quot w hπ σ.2.1)), hσu, one_mul]
  -- apply `φ`
  rw [theta_apply, ← h2, ← hφcl (lev0_of_val w (val_quot w hπ'0 σ.2.1)), h2, map_div₀, hφπ']
  have : φ (σ.1 π') = σ.1 (π : K) := by
    have := DFunLike.congr_fun (hG φ σ.1) π'
    change φ (σ.1 π') = σ.1 (φ π') at this
    rw [this, hφπ']
  rw [this]

end Step3

/-! ### Step 5: the other quotients -/

section Step5

variable (w : HeightOneSpectrum (𝓞 K)) {π : 𝓞 K}

theorem val_pow (hv : w.valuation K (π : K) = exp (-1)) (n : ℕ) :
    w.valuation K ((π : K) ^ n) = exp (-(n : ℤ)) := by
  rw [map_pow, hv, ← exp_nsmul]; simp

/-- The element `a_σ` with `σ(π) = π (1 + a_σ π^i)`. -/
noncomputable def aa (π : 𝓞 K) (i : ℕ) (σ : Gal(K/ℚ)) : K := (σ (π : K) - π) / (π : K) ^ (i + 1)

theorem aa_spec (hπ : (π : K) ≠ 0) (i : ℕ) (σ : Gal(K/ℚ)) :
    σ (π : K) = π * (1 + aa π i σ * (π : K) ^ i) := by
  rw [aa]; field_simp; ring

theorem lev_aa (hv : w.valuation K (π : K) = exp (-1)) {i : ℕ} {σ : Gal(K/ℚ)}
    (hσ : σ ∈ V w.asIdeal i) : Lev w 0 (aa π i σ) :=
  lev_div (val_pow w hv (i + 1)) (by rw [zero_add]; exact lev_int.2 (hσ.2 π))

/-- `a_{στ} ≡ a_σ + a_τ` modulo `π R`. -/
theorem aa_mul (hv : w.valuation K (π : K) = exp (-1)) {i : ℕ} (hi : 1 ≤ i) {σ τ : Gal(K/ℚ)}
    (hσ : σ ∈ V w.asIdeal i) (hτ : τ ∈ V w.asIdeal i) :
    Lev w 1 (aa π i (σ * τ) - (aa π i σ + aa π i τ)) := by
  have hπ := ne_zero_of_val w hv
  have hπ1 : Lev w 1 (π : K) := by simp [Lev, hv]
  have hs := lev_aa w hv hσ
  have ht := lev_aa w hv hτ
  set s := aa π i σ with hsdef
  set t := aa π i τ with htdef
  -- `σ(π) = π c` with `c ≡ 1`
  set c := 1 + s * (π : K) ^ i with hc
  have hσπ : σ (π : K) = π * c := aa_spec hπ i σ
  have hc1 : Lev w 1 (c - 1) := by
    rw [hc, add_sub_cancel_left]
    exact hs.mul0 ((Lev.pow hπ1 i).mono (by omega))
  have hc0 : Lev w 0 c := by
    have := (hc1.mono (Nat.zero_le 1)).add (lev0_of_val w (map_one (w.valuation K)))
    simpa using this
  have e : aa π i (σ * τ) = s + σ t * c ^ (i + 1) := by
    have h1 : (σ * τ) (π : K) = σ (π : K) * (1 + σ t * σ (π : K) ^ i) := by
      change σ (τ (π : K)) = _
      rw [aa_spec hπ i τ]; simp [htdef]
    have hcs : c - 1 = s * (π : K) ^ i := by rw [hc]; ring
    rw [aa, h1, hσπ, mul_pow, div_eq_iff (pow_ne_zero _ hπ)]
    linear_combination (π : K) * hcs
  rw [e]
  have h2 : Lev w 1 (c ^ (i + 1) - 1) := by
    obtain ⟨d, hd⟩ : ∃ d, Lev w 0 d ∧ c ^ (i + 1) - 1 = (c - 1) * d := by
      refine ⟨∑ j ∈ Finset.range (i + 1), c ^ j, lev_sum _ _ fun j _ => by simpa using hc0.pow j, ?_⟩
      rw [mul_comm, geom_sum_mul]
    rw [hd.2, mul_comm]; exact hd.1.mul0 hc1
  have h3 : Lev w 1 (σ t - t) := (move hσ ht).mono (by omega)
  convert (((lev_smul hσ.1).2 ht).mul0 h2).add h3 using 1
  ring

/-- The homomorphism `V_i → k` that sends `σ` to the class of `a_σ`. -/
noncomputable def alpha (hv : w.valuation K (π : K) = exp (-1)) {i : ℕ} (hi : 1 ≤ i) :
    V w.asIdeal i →* Multiplicative (𝓞 K ⧸ w.asIdeal) :=
  MonoidHom.mk' (fun σ => Multiplicative.ofAdd (cl w (aa π i σ.1))) fun σ τ => by
    rw [← ofAdd_add, ← cl_add (lev_aa w hv σ.2) (lev_aa w hv τ.2)]
    exact congrArg _ (cl_eq_of (lev_aa w hv (σ * τ).2)
      ((lev_aa w hv σ.2).add (lev_aa w hv τ.2)) (aa_mul w hv hi σ.2 τ.2))

theorem alpha_ker (hv : w.valuation K (π : K) = exp (-1)) {i : ℕ} (hi : 1 ≤ i) :
    (alpha w hv hi).ker = (V w.asIdeal (i + 1)).subgroupOf (V w.asIdeal i) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
    partA w hv (i + 1) (V_anti _ (Nat.zero_le i) σ.2)]
  change Multiplicative.ofAdd (cl w (aa π i σ.1)) = 1 ↔ _
  rw [ofAdd_eq_one, cl_eq_zero (lev_aa w hv σ.2), ← lev_int]
  exact ⟨fun h => (lev_of_div (val_pow w hv (i + 1)) h).mono (by omega),
    fun h => lev_div (val_pow w hv (i + 1)) (h.mono (by omega))⟩

end Step5

/-- `nt.kronecker-weber.ramification.proof`. -/
theorem ramification [IsGalois ℚ K] (Q : Ideal (𝓞 K)) [Q.IsPrime] (hQ : Q ≠ ⊥) {p : ℕ}
    (hp : p.Prime) (hpQ : (p : 𝓞 K) ∈ Q) :
    -- normal subgroups of `D`, a descending chain that begins with the inertia group
    ((∀ i, V Q i ≤ MulAction.stabilizer Gal(K/ℚ) Q ∧
        ((V Q i).subgroupOf (MulAction.stabilizer Gal(K/ℚ) Q)).Normal) ∧
      Antitone (V Q) ∧ V Q 0 = Q.inertia Gal(K/ℚ)) ∧
    -- (a)
    ((∀ π ∈ Q, π ∉ Q ^ 2 → ∀ (i : ℕ), ∀ σ ∈ V Q 0, σ ∈ V Q i ↔ σ • π - π ∈ Q ^ (i + 1)) ∧
      ∃ N, ∀ i ≥ N, V Q i = ⊥) ∧
    -- (b)
    ((∃ θ : V Q 0 →* (𝓞 K ⧸ Q)ˣ, θ.ker = (V Q 1).subgroupOf (V Q 0)) ∧
      (∃ s : V Q 0, ∀ σ : V Q 0, ∃ n : ℕ, (s ^ n)⁻¹ * σ ∈ (V Q 1).subgroupOf (V Q 0)) ∧
      ¬ p ∣ ((V Q 1).subgroupOf (V Q 0)).index ∧
      ((∀ a b : Gal(K/ℚ), a * b = b * a) → ((V Q 1).subgroupOf (V Q 0)).index ∣ p - 1)) ∧
    -- (c)
    ((∀ i, 1 ≤ i → ∃ φ : V Q i →* Multiplicative (𝓞 K ⧸ Q),
        φ.ker = (V Q (i + 1)).subgroupOf (V Q i)) ∧ IsPGroup p (V Q 1)) := by
  obtain ⟨w, rfl⟩ : ∃ w : HeightOneSpectrum (𝓞 K), w.asIdeal = Q := ⟨⟨Q, inferInstance, hQ⟩, rfl⟩
  have := finite_quot w.asIdeal hQ
  have : w.asIdeal.IsMaximal := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (𝓞 K ⧸ w.asIdeal) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpQ
  obtain ⟨ϖ, hϖ⟩ := w.valuation_exists_uniformizer' K
  replace hϖ : w.valuation K (ϖ : K) = exp (-1) := hϖ
  have hker := theta_ker w hϖ
  set θ := theta w (ne_zero_of_val w hϖ) with hθ
  have hidx : ((V w.asIdeal 1).subgroupOf (V w.asIdeal 0)).index = Nat.card θ.range := by
    rw [← hker, Subgroup.index_ker]
  refine ⟨⟨fun i => ⟨inf_le_left, V_normal _ i⟩, fun i j h => V_anti _ h, V_zero _⟩,
    ⟨fun π h1 h2 i σ hσ => partA w ?_ i hσ, V_eventually w⟩, ⟨⟨θ, hker⟩, ?_, ?_, ?_⟩,
    fun i hi => ⟨alpha w hϖ hi, alpha_ker w hϖ hi⟩, ?_⟩
  · -- an element of `Q` outside `Q²` has order one
    apply le_antisymm
    · simpa [Lev] using lev_int1.2 h1
    · have h3 : ¬ Lev w 2 (π : K) := fun h => h2 (lev_int.1 h)
      have h0 : w.valuation K (π : K) ≠ 0 := by
        intro h0; exact h3 (by rw [Lev, h0]; exact zero_le)
      rw [Lev, ← exp_log h0, exp_le_exp] at h3
      rw [← exp_log h0, exp_le_exp]
      push_cast at h3; omega
  · -- `V_0 / V_1` is cyclic
    obtain ⟨⟨_, s, rfl⟩, hs⟩ := (inferInstance : IsCyclic θ.range).exists_monoid_generator
    refine ⟨s, fun σ => ?_⟩
    obtain ⟨n, hn⟩ := hs ⟨θ σ, σ, rfl⟩
    refine ⟨n, ?_⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, inv_mul_eq_one]
    exact congrArg Subtype.val hn
  · -- its order divides `|k| - 1`
    rw [hidx]
    intro h
    have h1 : p ∣ Nat.card (𝓞 K ⧸ w.asIdeal)ˣ := h.trans (Subgroup.card_subgroup_dvd_card _)
    obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 K ⧸ w.asIdeal) p
    rw [Nat.card_units, Nat.card_eq_fintype_card, hn] at h1
    have h2 : p ∣ p ^ (n : ℕ) := dvd_pow_self p n.ne_zero
    have h3 : 1 ≤ p ^ (n : ℕ) := Nat.one_le_pow _ _ hp.pos
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right h3 h2).1 h1))
  · -- commutative case: all values lie in the group of the `(p-1)`-th roots of unity
    intro hG
    rw [hidx, ← IsCyclic.exponent_eq_card, Monoid.exponent_dvd_iff_forall_pow_eq_one]
    rintro ⟨_, σ, rfl⟩
    have h := theta_frob w hG hp hpQ hϖ σ
    refine Subtype.ext (Units.ext ?_)
    rw [← Nat.sub_add_cancel hp.one_lt.le, pow_succ] at h
    exact (mul_eq_right₀ (θ σ).ne_zero).1 h
  · -- `V_1` is a `p`-group: a `p`-th power of an element of `V_i` lies in `V_{i+1}`
    obtain ⟨N, hN⟩ := V_eventually w
    have hpow (σ : Gal(K/ℚ)) (hσ : σ ∈ V w.asIdeal 1) (n : ℕ) :
        σ ^ p ^ n ∈ V w.asIdeal (n + 1) := by
      induction n with
      | zero => simpa using hσ
      | succ n ih =>
        rw [pow_succ, pow_mul]
        have h1 : (⟨_, ih⟩ : V w.asIdeal (n + 1)) ^ p ∈
            (alpha w hϖ (by omega : 1 ≤ n + 1)).ker := by
          rw [MonoidHom.mem_ker, map_pow]
          change Multiplicative.ofAdd (p • _) = 1
          rw [ofAdd_eq_one, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
        rw [alpha_ker] at h1
        exact h1
    rintro ⟨σ, hσ⟩
    refine ⟨N, Subtype.ext ?_⟩
    have := hpow σ hσ N
    rw [hN _ (by omega)] at this
    exact this

end Arche.Lessons.MissingAlgebra.KroneckerWeber.Ramification
