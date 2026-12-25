import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# The ring of real trigonometric polynomials

The function `u : t ↦ e^{it}` is the variable of the ring `A = ℂ[u, u⁻¹]` of Laurent polynomials.
`val t f` is the value of `f` at the real number `t`, and `val_injective` shows that an element of
`A` is determined by its function on the real line, so that `A` is the ring of the complex
trigonometric polynomials. `Trig` is the subring of the real ones, those with `c₋ₖ = conj cₖ`.

A file that uses this one starts with
`open scoped Polynomial LaurentPolynomial ComplexConjugate`,
`open Polynomial hiding C map_ne_zero` and `open LaurentPolynomial`.
-/

namespace Arche.Lessons.Next.N1Circle

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial

noncomputable section

/-- The ring of complex trigonometric polynomials `∑ cₖ uᵏ`. -/
abbrev A := LaurentPolynomial ℂ

/-- The function `u = e^{it}`. -/
abbrev u : A := T 1

/-! ## Conjugation -/

/-- `h* = ∑ conj(dₖ) u⁻ᵏ` for `h = ∑ dₖ uᵏ`. -/
def bar : A →+* A :=
  (invert (R := ℂ) : A →+* A).comp (AddMonoidAlgebra.mapRingHom ℤ (starRingEnd ℂ))

@[simp] theorem bar_coeff (f : A) (k : ℤ) : (bar f).coeff k = conj (f.coeff (-k)) := by
  simp [bar]

@[simp] theorem bar_C (c : ℂ) : bar (C c) = C (conj c) := by
  ext k
  rw [bar_coeff, C_apply, C_apply]
  by_cases h : k = 0 <;> simp [h]

@[simp] theorem bar_T (n : ℤ) : bar (T n) = T (-n) := by
  ext k
  rw [bar_coeff, T_apply, T_apply]
  by_cases h : k = -n
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by omega)), map_zero]

@[simp] theorem bar_bar (f : A) : bar (bar f) = f := by
  ext k
  simp

/-! ## The ring of real trigonometric polynomials -/

/-- The ring `T` of the atoms: the elements `∑ cₖ uᵏ` with `c₋ₖ = conj cₖ` for all `k`. -/
def Trig : Subalgebra ℝ A where
  carrier := {f | ∀ k, f.coeff (-k) = conj (f.coeff k)}
  mul_mem' {f g} hf hg := by
    have h : ∀ {f : A}, (∀ k, f.coeff (-k) = conj (f.coeff k)) ↔ bar f = f := fun {f} =>
      ⟨fun h => by ext k; rw [bar_coeff, h, Complex.conj_conj],
        fun h k => by conv_lhs => rw [← h, bar_coeff, neg_neg]⟩
    exact h.mpr (by rw [map_mul, h.mp hf, h.mp hg])
  add_mem' {f g} hf hg k := by simp [hf k, hg k]
  algebraMap_mem' r k := by
    have : algebraMap ℝ A r = C (r : ℂ) := rfl
    rw [this, C_apply, C_apply]
    by_cases h : k = 0 <;> simp [h]

theorem mem_trig {f : A} : f ∈ Trig ↔ ∀ k, f.coeff (-k) = conj (f.coeff k) := Iff.rfl

/-- `h` is in `T` if and only if `h* = h`. -/
theorem mem_trig_iff_bar {f : A} : f ∈ Trig ↔ bar f = f :=
  ⟨fun h => by ext k; rw [bar_coeff, h, Complex.conj_conj],
    fun h k => by conv_lhs => rw [← h, bar_coeff, neg_neg]⟩

/-- The constants of `T` are the real numbers. -/
theorem algebraMap_coe (r : ℝ) : ((algebraMap ℝ Trig r : Trig) : A) = C (r : ℂ) := rfl

theorem smul_coe (r : ℝ) (f : Trig) : ((r • f : Trig) : A) = C (r : ℂ) * (f : A) := by
  rw [Algebra.smul_def]; rfl

/-- `cos kt = (uᵏ + u⁻ᵏ)/2`. -/
def cos (k : ℤ) : Trig := ⟨C (1 / 2) * (T k + T (-k)), mem_trig_iff_bar.mpr (by
  simp [add_comm, Complex.conj_ofNat])⟩

/-- `sin kt = (uᵏ - u⁻ᵏ)/(2i)`. -/
def sin (k : ℤ) : Trig := ⟨C (1 / (2 * Complex.I)) * (T k - T (-k)), mem_trig_iff_bar.mpr (by
  have : conj (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    simp [Complex.conj_ofNat]
  rw [map_mul, bar_C, this, map_sub, bar_T, bar_T, neg_neg, map_neg]
  ring)⟩

theorem cos_coe (k : ℤ) : (cos k : A) = C (1 / 2) * (T k + T (-k)) := rfl

theorem sin_coe (k : ℤ) : (sin k : A) = C (1 / (2 * Complex.I)) * (T k - T (-k)) := rfl

/-! ## Values -/

/-- The value `f(a) = ∑ cₖ aᵏ` at a complex number `a ≠ 0`. -/
def ev (a : ℂ) (ha : a ≠ 0) : A →+* ℂ := eval₂ (RingHom.id ℂ) (Units.mk0 a ha)

@[simp] theorem ev_C (a : ℂ) (ha : a ≠ 0) (c : ℂ) : ev a ha (C c) = c := by simp [ev]

@[simp] theorem ev_T (a : ℂ) (ha : a ≠ 0) (n : ℤ) : ev a ha (T n) = a ^ n := by simp [ev]

@[simp] theorem ev_toLaurent (a : ℂ) (ha : a ≠ 0) (p : ℂ[X]) :
    ev a ha (toLaurent p) = p.eval a := by simp [ev, Polynomial.eval₂_id]

theorem ev_eq_sum (a : ℂ) (ha : a ≠ 0) (f : A) :
    ev a ha f = ∑ k ∈ f.coeff.support, f.coeff k * a ^ k := by
  change _ = f.coeff.sum fun k c => c * a ^ k
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | C_mul_T n c =>
    rw [map_mul, ev_C, ev_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]

/-- The value of `f` at the real number `t`, that is `f(e^{it})`. -/
def val (t : ℝ) : A →+* ℂ := ev (Complex.exp (t * Complex.I)) (Complex.exp_ne_zero _)

@[simp] theorem val_C (t : ℝ) (c : ℂ) : val t (C c) = c := ev_C _ _ _

theorem val_T (t : ℝ) (n : ℤ) : val t (T n) = Complex.exp (n * t * Complex.I) := by
  rw [val, ev_T, ← Complex.exp_intCast_mul]
  ring_nf

/-- The value of `h*` is the conjugate of the value of `h`. -/
theorem val_bar (t : ℝ) (f : A) : val t (bar f) = conj (val t f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n c =>
    rw [map_mul, map_mul, map_mul, bar_C, bar_T, val_C, val_C, val_T, val_T, map_mul,
      ← Complex.exp_conj]
    simp

@[simp] theorem val_cos (t : ℝ) (k : ℤ) : val t (cos k) = (Real.cos (k * t) : ℝ) := by
  rw [cos_coe, map_mul, map_add, val_C, val_T, val_T, Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

@[simp] theorem val_sin (t : ℝ) (k : ℤ) : val t (sin k) = (Real.sin (k * t) : ℝ) := by
  rw [sin_coe, map_mul, map_sub, val_C, val_T, val_T, Complex.ofReal_sin, Complex.sin]
  have := Complex.I_ne_zero
  field_simp
  rw [Complex.I_sq]
  push_cast
  ring_nf

/-- The elements of `T` have real values. -/
theorem val_real (t : ℝ) (f : Trig) : ((val t f).re : ℂ) = val t f := by
  rw [← Complex.conj_eq_iff_re, ← val_bar, mem_trig_iff_bar.mp f.2]

/-- After multiplication by a power of `u` an element of `A` is a polynomial. -/
theorem exists_poly (f : A) : ∃ (n : ℕ) (p : ℂ[X]), toLaurent p = f * T n := exists_T_pow f

/-- Infinitely many numbers `e^{it}`. -/
theorem circle_infinite : (Set.range fun t : ℝ => Complex.exp (t * Complex.I)).Infinite := by
  refine Set.infinite_of_injOn_mapsTo (s := Set.Ioc (-Real.pi) Real.pi) ?_
    (fun t _ => Set.mem_range_self t) (Set.Ioc_infinite (by linarith [Real.pi_pos]))
  intro s hs t ht h
  have h1 := Complex.arg_exp_mul_I s
  have h2 := Complex.arg_exp_mul_I t
  simp only at h
  rw [h, h2, (toIocMod_eq_self Real.two_pi_pos).mpr (by convert ht using 2; ring),
    (toIocMod_eq_self Real.two_pi_pos).mpr (by convert hs using 2; ring)] at h1
  exact h1.symm

/-- `ring.circle.degree`, (a): if `∑ cₖ uᵏ` is the zero function, then all `cₖ` are `0`. -/
theorem eq_zero_of_val {f : A} (h : ∀ t, val t f = 0) : f = 0 := by
  obtain ⟨n, p, hp⟩ := exists_poly f
  have h0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (circle_infinite.mono ?_)
    rintro _ ⟨t, rfl⟩
    have h1 : val t (toLaurent p) = 0 := by rw [hp, map_mul, h, zero_mul]
    rwa [val, ev_toLaurent] at h1
  rw [h0, map_zero] at hp
  exact ((isUnit_T (R := ℂ) n).mul_left_eq_zero).mp hp.symm

/-- An element of `A` is determined by its function on the real line. -/
theorem val_ext {f g : A} (h : ∀ t, val t f = val t g) : f = g :=
  sub_eq_zero.mp (eq_zero_of_val fun t => by rw [map_sub, h, sub_self])

theorem val_injective : Function.Injective fun (f : A) (t : ℝ) => val t f :=
  fun _ _ h => val_ext (congrFun h)

theorem trig_ext {f g : Trig} (h : ∀ t, val t f = val t g) : f = g := Subtype.ext (val_ext h)

/-! ## The degree -/

/-- The largest `|k|` with `cₖ ≠ 0`; it is `0` for `f = 0`. On `T` this is the largest `k ≥ 0` with
`cₖ ≠ 0`, see `deg_spec`. -/
def deg (f : A) : ℕ := f.coeff.support.sup Int.natAbs

theorem le_deg {f : A} {k : ℤ} (h : f.coeff k ≠ 0) : k.natAbs ≤ deg f :=
  Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.mpr h)

theorem coeff_eq_zero {f : A} {k : ℤ} (h : deg f < k.natAbs) : f.coeff k = 0 := by
  by_contra h1
  exact absurd (le_deg h1) (by omega)

theorem coeff_deg {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) : f.coeff (deg f) ≠ 0 := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => h0 (by ext k; rw [h]; rfl)
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_sup _ hne Int.natAbs
  have h1 := Finsupp.mem_support_iff.mp hk
  change deg f = _ at h
  rw [h]
  rcases Int.natAbs_eq k with h2 | h2
  · rwa [← h2]
  · rw [h2, mem_trig.mp hf] at h1
    exact fun h3 => h1 (by rw [h3, map_zero])

theorem coeff_neg_deg {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) : f.coeff (-(deg f : ℤ)) ≠ 0 := by
  rw [mem_trig.mp hf]
  exact (map_ne_zero _).mpr (coeff_deg hf h0)

/-- The degree of `f ≠ 0` in `T` is `n` if and only if `n` is the largest `k ≥ 0` with `cₖ ≠ 0`. -/
theorem deg_spec {f : A} (hf : f ∈ Trig) (h0 : f ≠ 0) (n : ℕ) :
    deg f = n ↔ IsGreatest {k : ℕ | f.coeff k ≠ 0} n := by
  have h : IsGreatest {k : ℕ | f.coeff k ≠ 0} (deg f) :=
    ⟨coeff_deg hf h0, fun k hk => by simpa using le_deg hk⟩
  exact ⟨fun e => e ▸ h, fun h' => h.unique h'⟩

/-! ## The order of a zero -/

/-- The order of `f` at `a`: the largest `m` such that `f = (u - a)ᵐ h` with `h` in `A`
(for `f ≠ 0` and `a ≠ 0`, see `pow_dvd_iff`). -/
def ord (a : ℂ) (f : A) : ℕ := multiplicity (T 1 - C a : A) f

theorem linear_eq (a : ℂ) : (T 1 - C a : A) = toLaurent (X - Polynomial.C a) := by simp

/-- `u - a` divides `f` in `A` if and only if `f(a) = 0`. -/
theorem linear_dvd_iff {a : ℂ} (ha : a ≠ 0) (f : A) : (T 1 - C a : A) ∣ f ↔ ev a ha f = 0 := by
  constructor
  · rintro ⟨h, rfl⟩
    simp
  · intro h
    obtain ⟨n, p, hp⟩ := exists_poly f
    have h1 : p.IsRoot a := by
      rw [Polynomial.IsRoot, ← ev_toLaurent a ha, hp, map_mul, h, zero_mul]
    have h2 := map_dvd toLaurent (Polynomial.dvd_iff_isRoot.mpr h1)
    rw [← linear_eq, hp] at h2
    exact (isUnit_T (R := ℂ) n).dvd_mul_right.mp h2

theorem linear_prime {a : ℂ} (ha : a ≠ 0) : Prime (T 1 - C a : A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [linear_eq]
    exact toLaurent_ne_zero.mpr (Polynomial.X_sub_C_ne_zero a)
  · intro h
    have h1 := h.map (ev a ha)
    simp at h1
  · intro f g
    rw [linear_dvd_iff ha, linear_dvd_iff ha, linear_dvd_iff ha, map_mul]
    exact mul_eq_zero.mp

/-- If `uⁿ f` is the polynomial `p`, then the powers of `u - a` that divide `f` are those of
`X - a` that divide `p`. -/
theorem pow_dvd_iff_poly {a : ℂ} (ha : a ≠ 0) {f : A} {p : ℂ[X]} {n : ℕ}
    (hp : toLaurent p = f * T n) (m : ℕ) :
    (T 1 - C a : A) ^ m ∣ f ↔ (X - Polynomial.C a) ^ m ∣ p := by
  rw [← (isUnit_T (R := ℂ) (n : ℤ)).dvd_mul_right, ← hp, linear_eq, ← map_pow]
  refine ⟨?_, map_dvd _⟩
  rintro ⟨h, hh⟩
  obtain ⟨k, q, hq⟩ := exists_poly h
  have h1 : p * X ^ k = (X - Polynomial.C a) ^ m * q := by
    apply toLaurent_injective
    rw [map_mul, map_mul, hq, hh, toLaurent_X_pow, mul_assoc]
  have h2 : IsCoprime ((X - Polynomial.C a) ^ m) (X ^ k : ℂ[X]) := by
    apply IsCoprime.pow
    have := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := a) (b := 0) (by simpa using ha)
    simpa using this
  exact h2.dvd_of_dvd_mul_right ⟨q, h1⟩

theorem ord_finite {a : ℂ} (ha : a ≠ 0) {f : A} (hf : f ≠ 0) :
    FiniteMultiplicity (T 1 - C a : A) f := by
  obtain ⟨n, p, hp⟩ := exists_poly f
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at hp
    exact hf (((isUnit_T (R := ℂ) n).mul_left_eq_zero).mp hp.symm)
  obtain ⟨m, hm⟩ := Polynomial.finiteMultiplicity_X_sub_C a hp0
  exact ⟨m, fun h => hm ((pow_dvd_iff_poly ha hp _).mp h)⟩

/-- `(u - a)ᵐ` divides `f` if and only if `m` is at most the order of `f` at `a`. -/
theorem pow_dvd_iff {a : ℂ} (ha : a ≠ 0) {f : A} (hf : f ≠ 0) (m : ℕ) :
    (T 1 - C a : A) ^ m ∣ f ↔ m ≤ ord a f :=
  (ord_finite ha hf).pow_dvd_iff_le_multiplicity

/-- The order at `a` is the multiplicity of the root `a` of the polynomial `uⁿ f`. -/
theorem ord_eq_rootMultiplicity {a : ℂ} (ha : a ≠ 0) {f : A} (hf : f ≠ 0) {p : ℂ[X]} (hp0 : p ≠ 0)
    {n : ℕ} (hp : toLaurent p = f * T n) : ord a f = p.rootMultiplicity a := by
  refine eq_of_forall_le_iff fun m => ?_
  rw [← pow_dvd_iff ha hf, pow_dvd_iff_poly ha hp, Polynomial.le_rootMultiplicity_iff hp0]

theorem ord_mul {a : ℂ} (ha : a ≠ 0) {f g : A} (hf : f ≠ 0) (hg : g ≠ 0) :
    ord a (f * g) = ord a f + ord a g :=
  multiplicity_mul (linear_prime ha) (ord_finite ha (mul_ne_zero hf hg))

/-- The order at `a` is positive exactly at the zeros. -/
theorem ord_pos_iff {a : ℂ} (ha : a ≠ 0) {f : A} (hf : f ≠ 0) : 0 < ord a f ↔ ev a ha f = 0 := by
  rw [← linear_dvd_iff ha, ← pow_one (T 1 - C a : A), pow_dvd_iff ha hf]
  rfl

/-- `Z` is the list of the zeros of `f` in `ℂ ∖ {0}`, each as often as its order says. -/
def IsZeros (f : A) (Z : Multiset ℂ) : Prop := 0 ∉ Z ∧ ∀ a, a ≠ 0 → Z.count a = ord a f

theorem IsZeros.unique {f : A} {Z W : Multiset ℂ} (hZ : IsZeros f Z) (hW : IsZeros f W) :
    Z = W := by
  ext a
  by_cases ha : a = 0
  · rw [ha, Multiset.count_eq_zero_of_notMem hZ.1, Multiset.count_eq_zero_of_notMem hW.1]
  · rw [hZ.2 a ha, hW.2 a ha]

end

end Arche.Lessons.Next.N1Circle
