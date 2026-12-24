import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Expand
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Arche.Lessons.LocalFields.Basic
import Mathlib.Tactic

/-!
Power series that commute with a lift of the Frobenius map.
The algebra needs only a commutative ring with an element `π` as in `Lift`.
-/

namespace Arche.Lessons.LocalFields.LubinTateSeries

open MvPowerSeries

variable {R : Type*} [CommRing R] {σ τ : Type*}

/-- What the proof uses about a uniformiser `π` and the number `q` of residue classes. -/
structure Lift (π : R) (q : ℕ) : Prop where
  power : ∃ p s : ℕ, p.Prime ∧ q = p ^ s ∧ π ∣ (p : R)
  two_le : 2 ≤ q
  fermat : ∀ a : R, π ∣ a ^ q - a
  cancel : ∀ a : R, π * a = 0 → a = 0
  unit : ∀ m : ℕ, 1 ≤ m → IsUnit (1 - π ^ m)

/-- The set `𝓕_π`: series `f` with `f = πX + (degree ≥ 2)` and `f ≡ X^q` modulo `π`. -/
structure IsLift (π : R) (q : ℕ) (f : PowerSeries R) : Prop where
  zero : PowerSeries.coeff 0 f = 0
  one : PowerSeries.coeff 1 f = π
  frob : ∀ n, π ∣ PowerSeries.coeff n (f - PowerSeries.X ^ q)

/-- The ideal of the series that have only terms of degree at least `n`. -/
def High (n : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {φ | ∀ d : σ →₀ ℕ, d.degree < n → coeff d φ = 0}
  add_mem' ha hb d hd := by rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' d _ := by simp
  smul_mem' c x hx d hd := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have e := Finset.mem_antidiagonal.mp hy
    have : y.2.degree ≤ d.degree := by rw [← e, map_add]; omega
    rw [hx _ (by omega), mul_zero]

lemma mem_high {n : ℕ} {φ : MvPowerSeries σ R} :
    φ ∈ High n ↔ ∀ d : σ →₀ ℕ, d.degree < n → coeff d φ = 0 := Iff.rfl

lemma high_mono {m n : ℕ} (h : m ≤ n) {φ : MvPowerSeries σ R} (hφ : φ ∈ High n) :
    φ ∈ High m := fun d hd => hφ d (by omega)

lemma high_one {φ : MvPowerSeries σ R} : φ ∈ High 1 ↔ constantCoeff φ = 0 := by
  rw [mem_high, ← coeff_zero_eq_constantCoeff_apply]
  refine ⟨fun h => h 0 (by simp), fun h d hd => ?_⟩
  have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [this, h]

lemma high_mul {m n : ℕ} {φ ψ : MvPowerSeries σ R} (hφ : φ ∈ High m) (hψ : ψ ∈ High n) :
    φ * ψ ∈ High (m + n) := by
  classical
  intro d hd
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have e : y.1.degree + y.2.degree = d.degree := by
    rw [← Finset.mem_antidiagonal.mp hy, map_add]
  by_cases h : y.1.degree < m
  · rw [hφ _ h, zero_mul]
  · rw [hψ _ (by omega), mul_zero]

lemma eq_zero_of_high {φ : MvPowerSeries σ R} (h : ∀ n, φ ∈ High n) : φ = 0 := by
  ext d; simpa using h (d.degree + 1) d (by omega)

/-- A product of `a_i^{d_i}` has only terms of degree at least `deg d`. -/
lemma prod_high {a : σ → MvPowerSeries τ R} (ha : ∀ i, a i ∈ High 1) (d : σ →₀ ℕ) :
    (d.prod fun i k => a i ^ k) ∈ High (R := R) (σ := τ) d.degree := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => intro d hd; simp at hd
  | add x y hx hy =>
    rw [Finsupp.prod_add_index' (by simp) (by intro i; exact pow_add _), map_add]
    exact high_mul hx hy
  | single i k =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.degree_single]
    induction k with
    | zero => intro d hd; omega
    | succ k ih => rw [pow_succ]; exact high_mul ih (ha i)

/-- Insertion of series without constant term does not lower the degree of the first term. -/
lemma subst_high {a : σ → MvPowerSeries τ R} (hs : HasSubst a) (ha : ∀ i, a i ∈ High 1)
    {n : ℕ} {ψ : MvPowerSeries σ R} (hψ : ψ ∈ High n) : subst a ψ ∈ High (R := R) n := by
  intro e he
  rw [coeff_subst hs]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  by_cases h : d.degree < n
  · rw [hψ d h, zero_smul]
  · rw [prod_high ha d e (by omega), smul_zero]

/-- Congruent series may be inserted for each other. -/
lemma subst_congr {a b : σ → MvPowerSeries τ R} (ha : HasSubst a) (hb : HasSubst b)
    {n : ℕ} (h : ∀ i, a i - b i ∈ High n) (ψ : MvPowerSeries σ R) :
    subst a ψ - subst b ψ ∈ High (R := R) n := by
  intro e he
  rw [map_sub, coeff_subst ha, coeff_subst hb, sub_eq_zero]
  refine finsum_congr fun d => ?_
  have : (d.prod fun i k => a i ^ k) - (d.prod fun i k => b i ^ k) ∈ High (σ := τ) (R := R) n := by
    rw [← Ideal.Quotient.eq, Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, Ideal.Quotient.eq.mpr (h i)]
  rw [sub_eq_zero.mp ((map_sub _ _ _).symm.trans (this e he))]

/-- `g(X) = (g(X_1), …, g(X_r))`. -/
noncomputable def each (g : PowerSeries R) (i : σ) : MvPowerSeries σ R :=
  PowerSeries.subst (X i) g

/-- The error `E(φ) = f(φ(X)) - φ(g(X))`. -/
noncomputable def err (f g : PowerSeries R) (φ : MvPowerSeries σ R) : MvPowerSeries σ R :=
  PowerSeries.subst φ f - subst (each g) φ

section
variable {π : R} {q : ℕ} {f g : PowerSeries R}

lemma IsLift.split (hf : IsLift π q f) :
    ∃ h, f = PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ 2 * h := by
  have : PowerSeries.X ^ 2 ∣ f - PowerSeries.C π * PowerSeries.X := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simpa using hf.zero
    · rw [map_sub, hf.one, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one, sub_self]
  obtain ⟨h, e⟩ := this
  exact ⟨h, by rw [← e]; ring⟩

/-- `f(a) = π a + a² h(a)`. -/
lemma subst_split {h : PowerSeries R}
    (e : f = PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ 2 * h)
    {a : MvPowerSeries τ R} (ha : a ∈ High 1) :
    PowerSeries.subst a f = C π * a + a ^ 2 * PowerSeries.subst a h := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp ha)
  rw [e, PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_mul hs,
    PowerSeries.subst_pow hs, PowerSeries.subst_X hs, PowerSeries.subst_C]

lemma each_split (hg : IsLift π q g) (i : σ) : each g i - C π * X i ∈ High (R := R) 2 := by
  obtain ⟨h, e⟩ := hg.split
  have hX : (X i : MvPowerSeries σ R) ∈ High 1 := high_one.mpr (constantCoeff_X i)
  rw [each, subst_split e hX, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (by rw [pow_two]; exact high_mul hX hX)

lemma each_high (hg : IsLift π q g) (i : σ) : each g i ∈ High (R := R) (σ := σ) 1 := by
  have h := Ideal.add_mem _ (high_mono one_le_two (each_split hg i))
    (Ideal.mul_mem_left (High 1) (C π) (high_one.mpr (constantCoeff_X (R := R) i)))
  rwa [sub_add_cancel] at h

lemma each_subst [Finite σ] (hg : IsLift π q g) : HasSubst (each g : σ → MvPowerSeries σ R) :=
  hasSubst_of_constantCoeff_zero fun i => high_one.mp (each_high hg i)

/-- Step 1, left side: `f(φ+Δ) - f(φ) - πΔ` has only terms of degree at least `m+2`. -/
lemma left_step (hf : IsLift π q f) {m : ℕ} {φ Δ : MvPowerSeries σ R} (hφ : φ ∈ High 1)
    (hΔ : Δ ∈ High (m + 1)) :
    PowerSeries.subst (φ + Δ) f - PowerSeries.subst φ f - C π * Δ ∈ High (R := R) (m + 2) := by
  obtain ⟨h, e⟩ := hf.split
  have h1 := high_mono (Nat.le_add_left 1 m) hΔ
  have hs := Ideal.add_mem _ hφ h1
  have k : PowerSeries.subst (φ + Δ) h - PowerSeries.subst φ h ∈ High (R := R) (m + 1) :=
    subst_congr (PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp hs)).const
      (PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp hφ)).const
      (fun _ => by simpa using hΔ) h
  rw [subst_split e hs, subst_split e hφ]
  have := Ideal.add_mem (High (m + 2))
    (high_mono (by omega) (Ideal.mul_mem_left _ (φ + Δ) (high_mul hs k)))
    (Ideal.mul_mem_right (PowerSeries.subst φ h) _
      (high_mul (n := 1) hΔ (Ideal.add_mem _ (Ideal.add_mem _ hφ hφ) h1)))
  convert this using 1; ring

/-- The product of the `g(X_i)^{d_i}` is `π^{deg d} X^d` up to higher terms. -/
lemma prod_each (hg : IsLift π q g) (d : σ →₀ ℕ) :
    (d.prod fun i k => each g i ^ k) - C (π ^ d.degree) * d.prod (fun i k => X i ^ k) ∈
      High (R := R) (d.degree + 1) := by
  classical
  have add {A B α β : MvPowerSeries σ R} {m n : ℕ} (h : A - α ∈ High (m + 1))
      (k : B - β ∈ High (n + 1)) (hB : B ∈ High n) (hα : α ∈ High m) :
      A * B - α * β ∈ High (m + n + 1) := by
    have := Ideal.add_mem (High (m + n + 1)) (high_mono (by omega) (high_mul h hB))
      (high_mono (by omega) (high_mul hα k))
    convert this using 1; ring
  have hX (i : σ) : (X i : MvPowerSeries σ R) ∈ High 1 := high_one.mpr (constantCoeff_X i)
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [Finsupp.prod_add_index' (by simp) (by intro i; exact pow_add _),
      Finsupp.prod_add_index' (by simp) (by intro i; exact pow_add _), map_add]
    have := add hx hy (prod_high (each_high hg) y) (Ideal.mul_mem_left _ _ (prod_high hX x))
    convert this using 1; rw [pow_add, map_mul]; ring
  | single i k =>
    rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.degree_single]
    induction k with
    | zero => simp
    | succ k ih =>
      have p := prod_high hX (Finsupp.single i k)
      rw [Finsupp.prod_single_index (by simp), Finsupp.degree_single] at p
      have := add ih (each_split hg i) (each_high hg i) (Ideal.mul_mem_left _ _ p)
      convert this using 1; rw [pow_succ, pow_succ, pow_succ, map_mul]; ring

/-- Step 1, right side: `Δ(g(X)) - π^{m+1} Δ` has only terms of degree at least `m+2`. -/
lemma right_step [Finite σ] (hg : IsLift π q g) {m : ℕ} {Δ : MvPowerSeries σ R}
    (hΔ : Δ ∈ High (m + 1)) :
    subst (each g) Δ - C (π ^ (m + 1)) * Δ ∈ High (R := R) (m + 2) := by
  intro e he
  have self : Δ = subst X Δ := by rw [subst_self]; rfl
  have hX (i : σ) : (X i : MvPowerSeries σ R) ∈ High 1 := high_one.mpr (constantCoeff_X i)
  rw [map_sub, sub_eq_zero, coeff_C_mul]
  conv_rhs => rw [self]
  rw [coeff_subst (each_subst hg), coeff_subst HasSubst.X,
    ← smul_eq_mul, smul_finsum' _ (coeff_subst_finite HasSubst.X Δ e)]
  refine finsum_congr fun d => ?_
  rcases lt_trichotomy d.degree (m + 1) with h | h | h
  · rw [hΔ d h]; simp
  · have := prod_each hg d e (by omega)
    rw [map_sub, sub_eq_zero, coeff_C_mul, h] at this
    rw [this]; simp only [smul_eq_mul]; ring
  · rw [prod_high (each_high hg) d e (by omega), prod_high hX d e (by omega)]; simp

/-- Step 1. The equation for one degree. -/
theorem error_step [Finite σ] (hf : IsLift π q f) (hg : IsLift π q g) {m : ℕ}
    {φ Δ : MvPowerSeries σ R} (hφ : φ ∈ High 1) (hΔ : Δ ∈ High (m + 1)) :
    err f g (φ + Δ) - err f g φ - C (π - π ^ (m + 1)) * Δ ∈ High (R := R) (m + 2) := by
  have := Ideal.sub_mem _ (left_step hf hφ hΔ) (right_step hg hΔ)
  convert this using 1
  rw [err, err, subst_add (each_subst hg), map_sub]; ring

/-- Step 2. The error is divisible by `π`. -/
theorem error_dvd [Finite σ] (L : Lift π q) (hf : IsLift π q f) (hg : IsLift π q g)
    {φ : MvPowerSeries σ R} (hφ : φ ∈ High 1) (d : σ →₀ ℕ) : π ∣ coeff d (err f g φ) := by
  obtain ⟨p, s, hp, hq, hpi⟩ := L.power
  let ρ := Ideal.Quotient.mk (Ideal.span {π})
  have zero (x : R) : ρ x = 0 ↔ π ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rcases subsingleton_or_nontrivial (R ⧸ Ideal.span {π}) with _ | _
  · exact (zero _).mp (Subsingleton.elim _ _)
  have : Fact p.Prime := ⟨hp⟩
  have ch : CharP (R ⧸ Ideal.span {π}) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by simpa using (zero (p : R)).mpr hpi)
  have red {f : PowerSeries R} (hf : IsLift π q f) : f.map ρ = PowerSeries.X ^ q := by
    ext n
    have := (zero _).mpr (hf.frob n)
    rw [map_sub, map_sub, sub_eq_zero] at this
    rw [PowerSeries.coeff_map, this, ← PowerSeries.coeff_map, map_pow, PowerSeries.map_X]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp hφ)
  have hs' : PowerSeries.HasSubst (φ.map ρ) := PowerSeries.HasSubst.of_constantCoeff_zero
    (by rw [constantCoeff_map, high_one.mp hφ, map_zero])
  have one : (PowerSeries.subst φ f).map ρ = φ.map ρ ^ q := by
    rw [PowerSeries.map_subst hs, red hf, PowerSeries.subst_pow hs', PowerSeries.subst_X hs']
  have two : (subst (each g) φ).map ρ = φ.map ρ ^ q := by
    have hq0 : q ≠ 0 := by have := L.two_le; omega
    have frob : iterateFrobenius (R ⧸ Ideal.span {π}) p s = RingHom.id _ := by
      ext x
      change iterateFrobenius _ p s (ρ x) = ρ x
      rw [iterateFrobenius_def, ← hq]
      have := (zero _).mpr (L.fermat x)
      rwa [map_sub, map_pow, sub_eq_zero] at this
    have ex := map_iterateFrobenius_expand p hp.ne_zero (φ.map ρ) s
    rw [frob, map_id, RingHom.id_apply] at ex
    rw [map_subst (each_subst hg), hq, ← ex, expand, substAlgHom_apply, ← hq]
    congr 1; funext i
    rw [each, PowerSeries.map_subst (PowerSeries.HasSubst.X i), red hg, map_X,
      PowerSeries.subst_pow (PowerSeries.HasSubst.X i),
      PowerSeries.subst_X (PowerSeries.HasSubst.X i)]
  apply (zero _).mp
  rw [← coeff_map, err, map_sub, one, two, sub_self, map_zero]

/-- The error depends continuously on `φ`. -/
lemma err_congr [Finite σ] (hg : IsLift π q g) {n : ℕ} {φ ψ : MvPowerSeries σ R}
    (hφ : φ ∈ High 1) (hψ : ψ ∈ High 1) (h : φ - ψ ∈ High n) :
    err f g φ - err f g ψ ∈ High (R := R) n := by
  have a := subst_congr (PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp hφ)).const
      (PowerSeries.HasSubst.of_constantCoeff_zero (high_one.mp hψ)).const (fun _ => h) f
  have b := subst_high (each_subst hg) (each_high hg) h
  rw [subst_sub (each_subst hg)] at b
  have := Ideal.sub_mem _ a b
  convert this using 1
  rw [err, err, PowerSeries.subst, PowerSeries.subst]; ring

/-- Step 3, one degree: the correction of degree `m+1`. -/
lemma correct [Finite σ] (L : Lift π q) (hf : IsLift π q f) (hg : IsLift π q g) {m : ℕ}
    (hm : 1 ≤ m) {φ : MvPowerSeries σ R} (hφ : φ ∈ High 1) (hE : err f g φ ∈ High (m + 1)) :
    ∃ ψ, ψ - φ ∈ High (R := R) (m + 1) ∧ err f g ψ ∈ High (R := R) (m + 2) := by
  classical
  choose D hD using error_dvd L hf hg hφ
  obtain ⟨u, hu⟩ := L.unit m hm
  let Δ : MvPowerSeries σ R := fun d => if d.degree = m + 1 then -(↑u⁻¹ * D d) else 0
  have cΔ (d : σ →₀ ℕ) : coeff d Δ = if d.degree = m + 1 then -(↑u⁻¹ * D d) else 0 := rfl
  have hΔ : Δ ∈ High (m + 1) := fun d hd => by rw [cΔ, ite_eq_right (by omega)]
  refine ⟨φ + Δ, by simpa using hΔ, fun d hd => ?_⟩
  have s := error_step hf hg hφ hΔ d hd
  rw [map_sub, map_sub, coeff_C_mul, cΔ] at s
  split_ifs at s with h
  · rw [hD d] at s
    have : (π - π ^ (m + 1)) * -(↑u⁻¹ * D d) = - (π * D d) := by
      have e : π - π ^ (m + 1) = π * u := by rw [hu]; ring
      rw [e]; linear_combination (-(π * D d)) * u.mul_inv
    rw [this] at s; linear_combination s
  · rw [hE d (by omega)] at s; simpa using s

/-- Step 3, uniqueness: two solutions with the same linear part agree in each degree. -/
lemma unique [Finite σ] (L : Lift π q) (hf : IsLift π q f) (hg : IsLift π q g)
    {φ ψ : MvPowerSeries σ R} (hφ : φ ∈ High 1) (h : ψ - φ ∈ High 2)
    (eφ : err f g φ = 0) (eψ : err f g ψ = 0) : ψ = φ := by
  suffices ∀ m, ψ - φ ∈ High (R := R) (m + 2) from
    sub_eq_zero.mp (eq_zero_of_high fun n => high_mono (by omega) (this n))
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    intro d hd
    by_cases low : d.degree < m + 2
    · exact ih d low
    have s := error_step hf hg hφ ih d (by omega)
    rw [add_sub_cancel, eφ, eψ, sub_zero, zero_sub, map_neg, neg_eq_zero, coeff_C_mul] at s
    obtain ⟨u, hu⟩ := L.unit (m + 1) (by omega)
    have e : π - π ^ (m + 1 + 1) = π * u := by rw [hu]; ring
    rw [e, mul_assoc] at s
    exact (Units.mul_right_eq_zero u).mp (L.cancel _ s)

/-- Being `a_1 X_1 + ⋯ + a_r X_r` up to terms of degree at least `2`. -/
def Linear (a : σ → R) (φ : MvPowerSeries σ R) : Prop :=
  constantCoeff φ = 0 ∧ ∀ i, coeff (Finsupp.single i 1) φ = a i

lemma linear_iff [Fintype σ] {a : σ → R} {φ : MvPowerSeries σ R} :
    Linear a φ ↔ φ - ∑ i, C (a i) * X i ∈ High 2 := by
  classical
  have c0 : constantCoeff (∑ i, C (a i) * X i : MvPowerSeries σ R) = 0 := by simp
  have c1 (i : σ) : coeff (Finsupp.single i 1) (∑ i, C (a i) * X i : MvPowerSeries σ R) = a i := by
    simp [coeff_X, Finsupp.single_left_inj]
  constructor
  · intro h d hd
    rw [map_sub]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h0 | h1
    · have : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      rw [this, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h.1, c0,
        sub_zero]
    · have mem : d ∈ {d : σ →₀ ℕ | d.degree = 1} := h1
      rw [← Finsupp.range_single_one] at mem
      obtain ⟨i, rfl⟩ := mem
      rw [h.2, c1, sub_self]
  · intro h
    constructor
    · have := h 0 (by simp)
      rwa [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, c0,
        sub_zero] at this
    · intro i
      have := h (Finsupp.single i 1) (by simp)
      rwa [map_sub, c1, sub_eq_zero] at this

/-- The theorem in a commutative ring with an element `π` as in `Lift`. -/
theorem existsUnique [Fintype σ] (L : Lift π q) (hf : IsLift π q f) (hg : IsLift π q g)
    (a : σ → R) : ∃! φ : MvPowerSeries σ R, Linear a φ ∧
      PowerSeries.subst φ f = subst (fun i => PowerSeries.subst (X i) g) φ := by
  let φ₁ : MvPowerSeries σ R := ∑ i, C (a i) * X i
  have h1 : φ₁ ∈ High 1 := high_one.mpr (by simp [φ₁])
  -- the linear part of the first error is `0`
  have start : err f g φ₁ ∈ High 2 := by
    have l := left_step (m := 0) hf (Ideal.zero_mem _) h1
    have r := right_step (m := 0) hg h1
    have z : PowerSeries.subst (0 : MvPowerSeries σ R) f = 0 :=
      PowerSeries.subst_zero_of_constantCoeff_zero (by simpa using hf.zero)
    rw [zero_add, z, sub_zero] at l
    have := Ideal.sub_mem _ l r
    convert this using 1; rw [err, zero_add, pow_one]; ring
  let P (m : ℕ) (φ : MvPowerSeries σ R) := φ ∈ High 1 ∧ err f g φ ∈ High (m + 2)
  have step (m : ℕ) (φ : {φ // P m φ}) :
      ∃ ψ : {ψ // P (m + 1) ψ}, ψ.1 - φ.1 ∈ High (R := R) (m + 2) := by
    obtain ⟨ψ, d, e⟩ := correct L hf hg (Nat.le_add_left 1 m) φ.2.1 φ.2.2
    refine ⟨⟨ψ, ?_, e⟩, d⟩
    have := Ideal.add_mem _ (high_mono (by omega) d) φ.2.1
    rwa [sub_add_cancel] at this
  choose next near using step
  let S : ∀ m, {φ // P m φ} := fun m => Nat.rec ⟨φ₁, h1, start⟩ next m
  have succ (m : ℕ) : (S (m + 1)).1 - (S m).1 ∈ High (R := R) (m + 2) := near m (S m)
  have stable (m n : ℕ) (h : m ≤ n) : (S n).1 - (S m).1 ∈ High (R := R) (m + 2) := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have := Ideal.add_mem _ (high_mono (by omega) (succ n)) ih
      rwa [sub_add_sub_cancel] at this
  -- the `S m` are the truncations of one series
  let φ : MvPowerSeries σ R := fun d => coeff d (S d.degree).1
  have lim (m : ℕ) : φ - (S m).1 ∈ High (R := R) (m + 2) := by
    intro d hd
    have e : coeff d φ = coeff d (S d.degree).1 := rfl
    rw [map_sub, e]
    rcases le_total m d.degree with h | h
    · rw [← map_sub]; exact stable _ _ h d hd
    · rw [← neg_sub, ← map_sub, stable _ _ h d (by omega), neg_zero]
  have hφ : φ ∈ High 1 := by
    have := Ideal.add_mem _ (high_mono (by omega) (lim 0)) h1
    rwa [show φ₁ = (S 0).1 from rfl, sub_add_cancel] at this
  have sol : err f g φ = 0 := eq_zero_of_high fun m => by
    have := Ideal.add_mem _ (err_congr (f := f) hg hφ (S m).2.1 (lim m)) (S m).2.2
    rw [sub_add_cancel] at this
    exact high_mono (by omega) this
  refine ⟨φ, ⟨linear_iff.mpr (lim 0), sub_eq_zero.mp sol⟩, fun ψ hψ => ?_⟩
  refine unique L hf hg hφ ?_ sol (sub_eq_zero.mpr hψ.2)
  have := Ideal.sub_mem _ (linear_iff.mp hψ.1) (lim 0)
  rwa [show (S 0).1 = ∑ i, C (a i) * X i from rfl, sub_sub_sub_cancel_right] at this

/-- The first example of the statement: `πX + X^q`. -/
theorem example_binomial (hq : 2 ≤ q) :
    IsLift π q (PowerSeries.C π * PowerSeries.X + PowerSeries.X ^ q) := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega)]; simp
  · rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow,
      ite_eq_right (by omega)]; simp
  · rw [add_sub_cancel_right, PowerSeries.coeff_C_mul]; exact dvd_mul_right _ _

end

/-- The second example of the statement: `(1+X)^p - 1` for `π = p` and `q = p`. -/
theorem example_power {p : ℕ} (hp : p.Prime) :
    IsLift (p : R) p ((1 + PowerSeries.X) ^ p - 1) := by
  have c (n : ℕ) : PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries R) ^ p) = p.choose n := by
    have := Polynomial.coeff_one_add_X_pow R p n
    rw [← this, ← Polynomial.coeff_coe]; simp
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [map_sub, c]; simp
  · rw [map_sub, c, PowerSeries.coeff_one]; simp
  · rw [map_sub, map_sub, c, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · simp [hp.ne_zero.symm]
    rcases lt_trichotomy n p with h | rfl | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, sub_zero]
      exact Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) h)
    · simp [h0.ne']
    · rw [Nat.choose_eq_zero_of_lt h, ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-! ### The integers of a local field -/

open Basic

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- In the integers of a local field a uniformiser has the properties that the proof uses. -/
theorem lift_integers (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K)) :
    Lift π (resCard v) := by
  have dvd {x : 𝒪 v} : π ∣ x ↔ red v x = 0 := by
    have h := hπ.𝔭_pow_eq_span 1
    rw [pow_one, pow_one] at h
    rw [red_eq_zero, h, Ideal.mem_span_singleton]
  have := hv.finite_res
  have : Fintype (Res v) := Fintype.ofFinite _
  have card : resCard v = Fintype.card (Res v) := Nat.card_eq_fintype_card
  refine ⟨?_, hv.one_lt_resCard, fun a => ?_, fun a h => ?_, fun m hm => ?_⟩
  · have hp := hv.prime_resChar
    have : Fact (resChar v).Prime := ⟨hp⟩
    have : CharP (Res v) (resChar v) := ringChar.charP _
    obtain ⟨s, _, e⟩ := FiniteField.card (Res v) (resChar v)
    exact ⟨_, s, hp, card.trans e, dvd.mpr (by rw [map_natCast, CharP.cast_eq_zero])⟩
  · rw [dvd, map_sub, map_pow, card, FiniteField.pow_card, sub_self]
  · exact (mul_eq_zero.mp h).resolve_left fun e => hπ.ne_zero (by rw [e]; rfl)
  · have h0 : red v π = 0 := dvd.mp dvd_rfl
    rw [isUnit_iff_not_mem, ← red_eq_zero, map_sub, map_pow, h0, zero_pow (by omega)]
    simp

/-- `nt.local-fields.lubin-tate-series.proof`. For `f, g ∈ 𝓕_π` and `a_1, …, a_r ∈ 𝒪` there is
exactly one series `φ` over `𝒪` with linear part `a_1 X_1 + ⋯ + a_r X_r` and
`f(φ(X_1, …, X_r)) = φ(g(X_1), …, g(X_r))`. -/
theorem lubinTateSeries (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K))
    {f g : PowerSeries (𝒪 v)} (hf : IsLift π (resCard v) f) (hg : IsLift π (resCard v) g)
    {r : ℕ} (a : Fin r → 𝒪 v) :
    ∃! φ : MvPowerSeries (Fin r) (𝒪 v),
      (∀ d : Fin r →₀ ℕ, d.degree < 2 → coeff d (φ - ∑ i, C (a i) * X i) = 0) ∧
        PowerSeries.subst φ f = subst (fun i => PowerSeries.subst (X i) g) φ := by
  simpa only [linear_iff, mem_high] using existsUnique (lift_integers hv hπ) hf hg a

end Arche.Lessons.LocalFields.LubinTateSeries
