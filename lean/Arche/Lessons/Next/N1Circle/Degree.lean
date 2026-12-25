import Arche.Lessons.Next.N1Circle.Shared

/-!
# The degree of a trigonometric polynomial, and the sine of the double angle
-/

namespace Arche.Lessons.Next.N1Circle.Degree

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial

noncomputable section

/-! ## The functions made of cosine and sine -/

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → Trig) :
    ((∑ k ∈ s, f k : Trig) : A) = ∑ k ∈ s, (f k : A) := map_sum Trig.val f s

/-- The element `∑_{k=-n}^{n} cₖ uᵏ` of `A`. -/
def ofCoeff (n : ℕ) (c : ℤ → ℂ) : A := ∑ k ∈ Finset.Icc (-(n : ℤ)) n, C (c k) * T k

theorem ofCoeff_coeff (n : ℕ) (c : ℤ → ℂ) (j : ℤ) :
    (ofCoeff n c).coeff j = if j ∈ Finset.Icc (-(n : ℤ)) n then c j else 0 := by
  have h (k : ℤ) : (C (c k) * T k : A).coeff j = if j = k then c k else 0 := by
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [ofCoeff, AddMonoidAlgebra.coeff_sum, sum_apply]
  simp_rw [h]
  rw [Finset.sum_ite_eq]

theorem val_ofCoeff (n : ℕ) (c : ℤ → ℂ) (t : ℝ) : val t (ofCoeff n c) =
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k := by
  rw [ofCoeff, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, val_C, val, ev_T]

theorem eq_ofCoeff (f : A) : f = ofCoeff (deg f) f.coeff := by
  ext j
  rw [ofCoeff_coeff]
  split_ifs with h
  · rfl
  · exact coeff_eq_zero (by rw [Finset.mem_Icc] at h; omega)

theorem cos_coeff (k j : ℤ) : (cos k : A).coeff j =
    1 / 2 * ((if j = k then 1 else 0) + if j = -k then 1 else 0) := by
  rw [cos_coe, mul_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_add,
    add_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm (a := j)]
  split_ifs <;> ring

theorem sin_coeff (k j : ℤ) : (sin k : A).coeff j =
    1 / (2 * Complex.I) * ((if j = k then 1 else 0) - if j = -k then 1 else 0) := by
  rw [sin_coe, mul_sub, ← single_eq_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_sub,
    sub_apply, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm (a := j)]
  split_ifs <;> ring

theorem smul_coeff (r : ℝ) (f : Trig) (j : ℤ) :
    ((r • f : Trig) : A).coeff j = r * (f : A).coeff j := by
  rw [smul_coe, ← LaurentPolynomial.smul_eq_C_mul]
  simp

theorem const_coeff (r : ℝ) (j : ℤ) :
    ((algebraMap ℝ Trig r : Trig) : A).coeff j = if j = 0 then (r : ℂ) else 0 := by
  rw [algebraMap_coe, C_apply]

/-- The element `a₀ + ∑_{k=1}^n (aₖ cos kt + bₖ sin kt)` of `T`. -/
def real (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) : Trig :=
  algebraMap ℝ Trig a₀ + ∑ k ∈ Finset.Icc 1 n, (a k • cos k + b k • sin k)

theorem val_smul (t : ℝ) (r : ℝ) (f : Trig) : val t ((r • f : Trig) : A) = r * val t f := by
  rw [smul_coe, map_mul, val_C]

theorem val_real_sum (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ) (t : ℝ) : val t (real n a₀ a b) =
    ((a₀ + ∑ k ∈ Finset.Icc 1 n, (a k * Real.cos (k * t) + b k * Real.sin (k * t)) : ℝ) : ℂ) := by
  rw [real, Subalgebra.coe_add, map_add, algebraMap_coe, val_C, coe_sum, map_sum]
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Subalgebra.coe_add, map_add, val_smul, val_smul, val_cos, val_sin]
  simp

/-- `cₖ uᵏ + conj(cₖ) u⁻ᵏ = 2 Re(cₖ) cos kt - 2 Im(cₖ) sin kt`. -/
theorem eq_real (f : Trig) : f = real (deg f) ((f : A).coeff 0).re
    (fun k => 2 * ((f : A).coeff k).re) (fun k => -2 * ((f : A).coeff k).im) := by
  set g := real (deg f) ((f : A).coeff 0).re
    (fun k => 2 * ((f : A).coeff k).re) (fun k => -2 * ((f : A).coeff k).im) with hg
  have key (j : ℕ) : (f : A).coeff j = (g : A).coeff j := by
    rw [hg, real, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, add_apply, const_coeff,
      coe_sum, AddMonoidAlgebra.coeff_sum, sum_apply]
    simp only [Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, add_apply, smul_coeff,
      cos_coeff, sin_coeff]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [Finset.sum_eq_zero]
      · have h0 := f.2 0
        rw [neg_zero] at h0
        simp [Complex.conj_eq_iff_re.mp h0.symm]
      · intro k hk
        have := (Finset.mem_Icc.mp hk).1
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
    · rw [ite_eq_right (by omega), zero_add, Finset.sum_eq_single j]
      · rw [ite_eq_left rfl, ite_eq_right (by omega)]
        have h1 := Complex.re_add_im ((f : A).coeff j)
        have h2 : (1 : ℂ) / (2 * Complex.I) = -Complex.I / 2 := by
          have := Complex.I_ne_zero
          field_simp
          rw [Complex.I_sq, neg_neg]
        rw [h2]
        conv_lhs => rw [← h1]
        push_cast
        ring
      · intro k hk hkj
        have := (Finset.mem_Icc.mp hk).1
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · intro hj'
        rw [coeff_eq_zero (f := (f : A)) (k := j) (by rw [Finset.mem_Icc] at hj'; omega)]
        simp
  refine Subtype.ext ?_
  ext j
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · exact key n
  · rw [f.2, g.2, key]

/-- The addition formulas: `cos kt` and `sin kt` are polynomials in `cos t` and `sin t`. -/
theorem multiple_angle (k : ℕ) : cos k ∈ Algebra.adjoin ℝ {cos 1, sin 1} ∧
    sin k ∈ Algebra.adjoin ℝ {cos 1, sin 1} := by
  have hc : cos 1 ∈ Algebra.adjoin ℝ {cos 1, sin 1} := Algebra.subset_adjoin (by simp)
  have hs : sin 1 ∈ Algebra.adjoin ℝ {cos 1, sin 1} := Algebra.subset_adjoin (by simp)
  induction k with
  | zero =>
    have h1 : cos (0 : ℕ) = 1 := trig_ext fun t => by simp
    have h2 : sin (0 : ℕ) = 0 := trig_ext fun t => by simp
    rw [h1, h2]
    exact ⟨one_mem _, zero_mem _⟩
  | succ k ih =>
    have h1 : cos (k + 1 : ℕ) = cos k * cos 1 - sin k * sin 1 := trig_ext fun t => by
      rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul]
      simp only [map_sub, map_mul, val_cos, val_sin]
      push_cast
      rw [← Complex.cos_add]
      ring_nf
    have h2 : sin (k + 1 : ℕ) = sin k * cos 1 + cos k * sin 1 := trig_ext fun t => by
      rw [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
      simp only [map_add, map_mul, val_cos, val_sin]
      push_cast
      rw [← Complex.sin_add]
      ring_nf
    rw [h1, h2]
    exact ⟨sub_mem (mul_mem ih.1 hc) (mul_mem ih.2 hs), add_mem (mul_mem ih.2 hc) (mul_mem ih.1 hs)⟩

theorem adjoin_eq_top : Algebra.adjoin ℝ {cos 1, sin 1} = ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  rw [eq_real f, real]
  exact add_mem (Subalgebra.algebraMap_mem _ _) (sum_mem fun k _ =>
    add_mem (Subalgebra.smul_mem _ (multiple_angle k).1 _)
      (Subalgebra.smul_mem _ (multiple_angle k).2 _))

/-! ## `ring.circle.degree.proof` -/

/-- Step 1. If `∑ cₖ uᵏ` is the zero function, then all `cₖ` are `0`. -/
theorem step1 (n : ℕ) (c : ℤ → ℂ)
    (h : ∀ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k = 0) :
    ∀ k ∈ Finset.Icc (-(n : ℤ)) n, c k = 0 := by
  intro k hk
  have h0 : ofCoeff n c = 0 := eq_zero_of_val fun t => by rw [val_ofCoeff, h]
  have h1 := ofCoeff_coeff n c k
  rw [h0, ite_eq_left hk] at h1
  exact h1.symm

/-- Step 2. The coefficient of `fg` at `uⁿ⁺ᵐ` is `cₙ dₘ`, and there is none at a higher power. -/
theorem top_coeff {f g : A} {n m : ℤ} (hf : ∀ k, n < k → f.coeff k = 0)
    (hg : ∀ k, m < k → g.coeff k = 0) :
    (f * g).coeff (n + m) = f.coeff n * g.coeff m ∧ ∀ k, n + m < k → (f * g).coeff k = 0 := by
  classical
  constructor
  · rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single n, Finsupp.sum, Finset.sum_eq_single m, ite_eq_left rfl]
    · intro b _ hb
      rw [ite_eq_right (by omega)]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, mul_zero, ite_self]
    · intro b hb hbn
      refine Finset.sum_eq_zero fun d hd => ite_eq_right fun e => ?_
      have h1 : ¬ n < b := fun h => Finsupp.mem_support_iff.mp hb (hf b h)
      have h2 : ¬ m < d := fun h => Finsupp.mem_support_iff.mp hd (hg d h)
      omega
    · intro h
      refine Finset.sum_eq_zero fun d hd => ?_
      simp only [Finsupp.notMem_support_iff.mp h, zero_mul, ite_self]
  · intro k hk
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun d hd => ite_eq_right fun e => ?_
    have h1 : ¬ n < b := fun h => Finsupp.mem_support_iff.mp hb (hf b h)
    have h2 : ¬ m < d := fun h => Finsupp.mem_support_iff.mp hd (hg d h)
    omega

theorem coe_ne_zero {f : Trig} (hf : f ≠ 0) : (f : A) ≠ 0 := fun h => hf (Subtype.ext h)

/-- Step 2. The product is not zero, and the degrees add up. -/
theorem mul_deg {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) :
    f * g ≠ 0 ∧ deg (f * g : Trig) = deg f + deg g := by
  obtain ⟨h1, h2⟩ := top_coeff (f := (f : A)) (g := (g : A)) (n := deg f) (m := deg g)
    (fun k hk => coeff_eq_zero (by omega)) (fun k hk => coeff_eq_zero (by omega))
  have h3 : ((f * g : Trig) : A).coeff (deg f + deg g) ≠ 0 := by
    rw [Subalgebra.coe_mul, h1]
    exact mul_ne_zero (coeff_deg f.2 (coe_ne_zero hf)) (coeff_deg g.2 (coe_ne_zero hg))
  have h4 : f * g ≠ 0 := by
    intro h
    rw [h] at h3
    exact h3 rfl
  refine ⟨h4, (deg_spec (f * g).2 (coe_ne_zero h4) _).mpr ⟨by exact_mod_cast h3, fun k hk => ?_⟩⟩
  by_contra h
  exact hk (h2 k (by omega))

instance : IsDomain Trig :=
  have : NoZeroDivisors Trig := ⟨fun {f g} h => by
    by_contra h'
    rw [not_or] at h'
    exact (mul_deg h'.1 h'.2).1 h⟩
  have : Nontrivial Trig := ⟨0, 1, fun h => by
    have h1 := congrArg (fun f : Trig => val 0 f) h
    simp at h1⟩
  NoZeroDivisors.to_isDomain _

theorem deg_const (r : ℝ) : deg (algebraMap ℝ Trig r : Trig) = 0 := by
  by_contra h
  have h0 : algebraMap ℝ Trig r ≠ 0 := by
    intro h1
    rw [h1] at h
    exact h (by simp [deg])
  have h1 := coeff_deg (algebraMap ℝ Trig r).2 (coe_ne_zero h0)
  rw [const_coeff, ite_eq_right (by exact_mod_cast h)] at h1
  exact h1 rfl

/-- An element of degree `0` is `c₀` with `c₀ = conj c₀`, a real number. -/
theorem eq_const {f : Trig} (h : deg f = 0) : f = algebraMap ℝ Trig ((f : A).coeff 0).re := by
  have h1 := eq_real f
  rw [h] at h1
  conv_lhs => rw [h1]
  simp [real]

/-- Step 3. The units are the constants other than `0`. -/
theorem unit_iff (f : Trig) : IsUnit f ↔ ∃ r : ℝ, r ≠ 0 ∧ f = algebraMap ℝ Trig r := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := hf.exists_right_inv
    have h1 := (mul_deg hf.ne_zero (right_ne_zero_of_mul_eq_one hg)).2
    rw [hg, ← map_one (algebraMap ℝ Trig), deg_const] at h1
    have h2 := eq_const (f := f) (by omega)
    refine ⟨_, fun h => hf.ne_zero ?_, h2⟩
    rw [h2, h, map_zero]
  · rintro ⟨r, hr, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hr).map _

theorem unit_iff_deg {f : Trig} (hf : f ≠ 0) : IsUnit f ↔ deg f = 0 := by
  rw [unit_iff]
  constructor
  · rintro ⟨r, _, rfl⟩
    exact deg_const r
  · intro h
    refine ⟨_, fun h1 => hf ?_, eq_const h⟩
    rw [eq_const h, h1, map_zero]

/-- Step 3. An element of degree `1` is irreducible. -/
theorem irreducible {f : Trig} (h : deg f = 1) : Irreducible f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp [deg] at h
  refine ⟨fun h1 => by rw [unit_iff_deg hf] at h1; omega, fun g k e => ?_⟩
  subst e
  have hg := left_ne_zero_of_mul hf
  have hk := right_ne_zero_of_mul hf
  rw [(mul_deg hg hk).2] at h
  rw [unit_iff_deg hg, unit_iff_deg hk]
  omega

/-- Step 4. By induction on the degree each nonunit is a product of irreducible elements. -/
theorem factor (n : ℕ) : ∀ f : Trig, f ≠ 0 → ¬ IsUnit f → deg f = n →
    ∃ s : Multiset Trig, (∀ p ∈ s, Irreducible p) ∧ s.prod = f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hu hn
    by_cases hi : Irreducible f
    · exact ⟨{f}, by simpa using hi, by simp⟩
    · obtain ⟨g, k, e, hg, hk⟩ : ∃ g k, f = g * k ∧ ¬ IsUnit g ∧ ¬ IsUnit k := by
        by_contra h
        push Not at h
        exact hi ⟨hu, fun a b e => or_iff_not_imp_left.mpr (h a b e)⟩
      have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [e, zero_mul])
      have hk0 : k ≠ 0 := by rintro rfl; exact hf (by rw [e, mul_zero])
      have h1 := (mul_deg hg0 hk0).2
      have h2 := (unit_iff_deg hg0).not.mp hg
      have h3 := (unit_iff_deg hk0).not.mp hk
      rw [← e] at h1
      obtain ⟨s, hs, hs'⟩ := ih (deg g) (by omega) g hg0 hg rfl
      obtain ⟨r, hr, hr'⟩ := ih (deg k) (by omega) k hk0 hk rfl
      refine ⟨s + r, fun p hp => ?_, by rw [Multiset.prod_add, hs', hr', e]⟩
      exact (Multiset.mem_add.mp hp).elim (hs p) (hr p)

/-- Certifies `ring.circle.degree.proof`. (a) The coefficients are determined by the function.
(b) Degrees add up and `T` is an integral domain. (c) The units are the constants other than `0`,
elements of degree `1` are irreducible, and each element that is neither `0` nor a unit is a product
of irreducible elements. -/
theorem degree :
    ((∀ (n : ℕ) (c : ℤ → ℂ),
        (∀ t : ℝ, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k = 0) →
          ∀ k ∈ Finset.Icc (-(n : ℤ)) n, c k = 0) ∧
      ∀ f g : A, (∀ t : ℝ, val t f = val t g) → ∀ k, f.coeff k = g.coeff k) ∧
    ((∀ f g : Trig, f ≠ 0 → g ≠ 0 → f * g ≠ 0 ∧ deg (f * g : Trig) = deg f + deg g) ∧
      IsDomain Trig) ∧
    (∀ f : Trig, IsUnit f ↔ ∃ r : ℝ, r ≠ 0 ∧ f = algebraMap ℝ Trig r) ∧
    (∀ f : Trig, deg f = 1 → Irreducible f) ∧
    (∀ f : Trig, f ≠ 0 → ¬ IsUnit f →
      ∃ s : Multiset Trig, (∀ p ∈ s, Irreducible p) ∧ s.prod = f) :=
  ⟨⟨step1, fun _ _ h k => by rw [val_ext h]⟩, ⟨fun _ _ => mul_deg, inferInstance⟩, unit_iff,
    fun _ => irreducible, fun f hf hu => factor _ f hf hu rfl⟩

/-! ## Elements of degree one -/

/-- The function `α + β cos t + γ sin t`. -/
def line (α β γ : ℝ) : Trig := algebraMap ℝ Trig α + β • cos 1 + γ • sin 1

theorem val_line (α β γ t : ℝ) :
    val t (line α β γ) = ((α + β * Real.cos t + γ * Real.sin t : ℝ) : ℂ) := by
  rw [line, Subalgebra.coe_add, Subalgebra.coe_add, map_add, map_add, val_smul, val_smul, val_cos,
    val_sin, algebraMap_coe, val_C]
  simp

theorem deg_line {α β γ : ℝ} (h : β ≠ 0 ∨ γ ≠ 0) : deg (line α β γ) = 1 := by
  have hc (j : ℤ) : (line α β γ : A).coeff j = (if j = 0 then (α : ℂ) else 0) +
      β * (1 / 2 * ((if j = 1 then 1 else 0) + if j = -1 then 1 else 0)) +
      γ * (1 / (2 * Complex.I) * ((if j = 1 then 1 else 0) - if j = -1 then 1 else 0)) := by
    rw [line, Subalgebra.coe_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_add, add_apply, add_apply, const_coeff, smul_coeff,
      smul_coeff, cos_coeff, sin_coeff]
  have h1 : (line α β γ : A).coeff (1 : ℕ) ≠ 0 := by
    rw [hc]
    intro h0
    have h2 : (β : ℂ) - γ * Complex.I = 0 := by
      have := Complex.I_ne_zero
      simp at h0
      field_simp at h0
      linear_combination h0
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp at hr hi
    exact h.elim (fun h => h hr) (fun h => h hi)
  refine (deg_spec (line α β γ).2 (fun h0 => h1 (by rw [h0]; rfl)) 1).mpr ⟨h1, fun k hk => ?_⟩
  by_contra hlt
  refine hk ?_
  rw [hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

theorem cos_eq_line : cos 1 = line 0 1 0 := by simp [line]

theorem sin_eq_line : sin 1 = line 0 0 1 := by simp [line]

theorem sin_two : sin 2 = 2 * sin 1 * cos 1 := trig_ext fun t => by
  have h2 : ((2 : Trig) : A) = 2 := rfl
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, h2, map_mul, map_mul, map_ofNat, val_sin, val_sin,
    val_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  push_cast
  rw [one_mul, Complex.sin_two_mul]

/-- Certifies `ring.circle.ring`. The elements of `A` and of `T = Trig`, read as functions of the
real number `t`, are the functions that the definition names, in each of its descriptions; the
degree, its examples, and the value at a complex number. -/
theorem ring :
    -- `A` is the ring of the functions `∑ cₖ uᵏ`
    (Function.Injective (fun (f : A) (t : ℝ) => val t f)) ∧
    (∀ φ : ℝ → ℂ, (∃ f : A, ∀ t, φ t = val t f) ↔ ∃ (n : ℕ) (c : ℤ → ℂ),
      ∀ t : ℝ, φ t = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k) ∧
    -- `T` consists of those with such an expression with `c₋ₖ = conj cₖ`
    (∀ φ : ℝ → ℂ, (∃ f : Trig, ∀ t, φ t = val t f) ↔ ∃ (n : ℕ) (c : ℤ → ℂ),
      (∀ k, c (-k) = conj (c k)) ∧
      ∀ t : ℝ, φ t = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, c k * Complex.exp (t * Complex.I) ^ k) ∧
    -- these are the functions `a₀ + ∑ (aₖ cos kt + bₖ sin kt)`
    (∀ φ : ℝ → ℂ, (∃ f : Trig, ∀ t, φ t = val t f) ↔ ∃ (n : ℕ) (a₀ : ℝ) (a b : ℕ → ℝ),
      ∀ t : ℝ, φ t = ((a₀ + ∑ k ∈ Finset.Icc 1 n,
        (a k * Real.cos (k * t) + b k * Real.sin (k * t)) : ℝ) : ℂ)) ∧
    -- `T` consists of the polynomials in `cos t` and `sin t` with real coefficients
    ((∀ t, val t (cos 1) = (Real.cos t : ℂ) ∧ val t (sin 1) = (Real.sin t : ℂ)) ∧
      Algebra.adjoin ℝ {cos 1, sin 1} = ⊤ ∧ sin 2 = 2 * sin 1 * cos 1) ∧
    -- the degree
    ((∀ f : Trig, f ≠ 0 → IsGreatest {k : ℕ | (f : A).coeff k ≠ 0} (deg f)) ∧
      deg (sin 1) = 1 ∧ deg (1 - cos 1 : Trig) = 1 ∧ deg (sin 2) = 2) ∧
    -- the value `f(a)`
    ((∀ (a : ℂ) (ha : a ≠ 0) (f : A), ev a ha f = ∑ k ∈ f.coeff.support, f.coeff k * a ^ k) ∧
      ∀ (t : ℝ) (f : A), val t f = ev (Complex.exp (t * Complex.I)) (Complex.exp_ne_zero _) f) := by
  refine ⟨val_injective, fun φ => ⟨?_, ?_⟩, fun φ => ⟨?_, ?_⟩, fun φ => ⟨?_, ?_⟩,
    ⟨fun t => by simp, adjoin_eq_top, sin_two⟩, ⟨?_, ?_, ?_, ?_⟩, ev_eq_sum, fun _ _ => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨deg f, f.coeff, fun t => by rw [hf, ← val_ofCoeff, ← eq_ofCoeff]⟩
  · rintro ⟨n, c, h⟩
    exact ⟨ofCoeff n c, fun t => by rw [h, val_ofCoeff]⟩
  · rintro ⟨f, hf⟩
    exact ⟨deg f, (f : A).coeff, f.2, fun t => by rw [hf, ← val_ofCoeff, ← eq_ofCoeff]⟩
  · rintro ⟨n, c, hc, h⟩
    refine ⟨⟨ofCoeff n c, fun k => ?_⟩, fun t => by rw [h, val_ofCoeff]⟩
    rw [ofCoeff_coeff, ofCoeff_coeff]
    by_cases hk : k ∈ Finset.Icc (-(n : ℤ)) n
    · rw [ite_eq_left hk, ite_eq_left (by rw [Finset.mem_Icc] at hk ⊢; omega), hc]
    · rw [ite_eq_right hk, ite_eq_right (by rw [Finset.mem_Icc] at hk ⊢; omega), map_zero]
  · rintro ⟨f, hf⟩
    exact ⟨_, _, _, _, fun t => by rw [hf, ← val_real_sum, ← eq_real f]⟩
  · rintro ⟨n, a₀, a, b, h⟩
    exact ⟨real n a₀ a b, fun t => by rw [h, val_real_sum]⟩
  · exact fun f hf => (deg_spec f.2 (coe_ne_zero hf) _).mp rfl
  · rw [sin_eq_line]
    exact deg_line (Or.inr one_ne_zero)
  · have : 1 - cos 1 = line 1 (-1) 0 := by simp [line, sub_eq_add_neg]
    rw [this]
    exact deg_line (Or.inl (by norm_num))
  · have h2 : (2 : Trig) = algebraMap ℝ Trig 2 := (map_ofNat _ 2).symm
    have hs : deg (sin 1) = 1 := by rw [sin_eq_line]; exact deg_line (Or.inr one_ne_zero)
    have hc : deg (cos 1) = 1 := by rw [cos_eq_line]; exact deg_line (Or.inl one_ne_zero)
    have h3 : (2 : Trig) ≠ 0 := by
      rw [h2]
      exact ((isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℝ))).map (algebraMap ℝ Trig)).ne_zero
    rw [sin_two, (mul_deg (mul_ne_zero h3 (irreducible hs).ne_zero) (irreducible hc).ne_zero).2,
      (mul_deg h3 (irreducible hs).ne_zero).2, hs, hc, h2, deg_const]

/-! ## `ring.circle.eg-double-angle` -/

theorem circle : cos 1 ^ 2 + sin 1 ^ 2 = 1 := trig_ext fun t => by
  rw [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_pow]
  simp only [map_add, map_pow, val_cos, val_sin, Subalgebra.coe_one, map_one]
  exact_mod_cast Real.cos_sq_add_sin_sq _

/-- The six factors `s`, `c`, `c+s-1`, `c+s+1`, `1+c-s`, `1-c+s`. -/
def six : Fin 6 → Trig :=
  ![sin 1, cos 1, cos 1 + sin 1 - 1, cos 1 + sin 1 + 1, 1 + cos 1 - sin 1, 1 - cos 1 + sin 1]

/-- The coefficients of the six factors. -/
def coeffs : Fin 6 → ℝ × ℝ × ℝ :=
  ![(0, 0, 1), (0, 1, 0), (-1, 1, 1), (1, 1, 1), (1, 1, -1), (1, -1, 1)]

theorem six_eq (i : Fin 6) : six i = line (coeffs i).1 (coeffs i).2.1 (coeffs i).2.2 := by
  fin_cases i <;> simp [six, coeffs, line] <;> ring

/-- The zeros of the six factors as multiples of `π/2`: `{0, π}`, `{π/2, 3π/2}`, `{0, π/2}`,
`{π, 3π/2}`, `{π/2, π}`, `{0, 3π/2}`. -/
def quarter : Fin 6 → Finset (Fin 4) := ![{0, 2}, {1, 3}, {0, 1}, {2, 3}, {1, 2}, {0, 3}]

theorem cos_three : Real.cos (3 * (Real.pi / 2)) = 0 := by
  rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero]

theorem sin_three : Real.sin (3 * (Real.pi / 2)) = -1 := by
  rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

theorem table (i : Fin 6) (q : Fin 4) :
    val ((q : ℕ) * (Real.pi / 2)) (six i) = 0 ↔ q ∈ quarter i := by
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [six_eq, val_line, Complex.ofReal_eq_zero]
  fin_cases q <;> fin_cases i <;>
    norm_num [coeffs, quarter, h2, cos_three, sin_three]

theorem products : sin 2 = 2 * six 0 * six 1 ∧ sin 2 = six 2 * six 3 ∧ sin 2 = six 4 * six 5 := by
  refine ⟨sin_two, ?_, ?_⟩ <;> rw [sin_two] <;> simp only [six, Matrix.cons_val]
  · linear_combination -circle
  · linear_combination circle

/-- The function `sin 2t` vanishes on the circle only at the four quarter points. -/
theorem four_points {t : ℝ} (ht : t ∈ Set.Ico 0 (2 * Real.pi)) (h : val t (sin 2) = 0) :
    ∃ q : Fin 4, t = (q : ℕ) * (Real.pi / 2) := by
  rw [val_sin, Complex.ofReal_eq_zero, Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  push_cast at hn
  have hp := Real.pi_pos
  have h1 : (0 : ℝ) ≤ n := by
    by_contra h
    nlinarith [ht.1, mul_neg_of_neg_of_pos (not_le.mp h) hp]
  have h2 : (n : ℝ) < 4 := by
    by_contra h
    nlinarith [ht.2, mul_le_mul_of_nonneg_right (not_lt.mp h) hp.le]
  have h3 : 0 ≤ n := by exact_mod_cast h1
  have h4 : n < 4 := by exact_mod_cast h2
  refine ⟨⟨n.toNat, by omega⟩, ?_⟩
  have h5 : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg h3
  simp only [h5]
  linarith

theorem six_dvd (i : Fin 6) : six i ∣ sin 2 := by
  obtain ⟨h1, h2, h3⟩ := products
  fin_cases i
  · exact ⟨2 * six 1, by rw [h1]; simp only [Fin.zero_eta]; ring⟩
  · exact ⟨2 * six 0, by rw [h1]; simp only [Fin.mk_one]; ring⟩
  · exact ⟨six 3, h2⟩
  · exact ⟨six 2, by rw [h2]; exact mul_comm _ _⟩
  · exact ⟨six 5, h3⟩
  · exact ⟨six 4, by rw [h3]; exact mul_comm _ _⟩

theorem val_dvd {f g : Trig} (h : f ∣ g) {t : ℝ} (h0 : val t f = 0) : val t g = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [Subalgebra.coe_mul, map_mul, h0, zero_mul]

/-- Associates are proportional. -/
theorem proportional {f g : Trig} (h : Associated f g) : ∃ r : ℝ, r ≠ 0 ∧ g = r • f := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨r, hr, hr'⟩ := (unit_iff _).mp w.isUnit
  exact ⟨r, hr, by rw [← hw, hr', Algebra.smul_def, mul_comm]⟩

/-- Certifies `ring.circle.eg-double-angle`: the three factorisations of `sin 2t`; the six factors
have degree `1` and are irreducible, no two are associates, and their zeros on the circle are the
listed ones. -/
theorem double_angle :
    (cos 1 ^ 2 + sin 1 ^ 2 = 1) ∧
    (sin 2 = 2 * sin 1 * cos 1 ∧ sin 2 = (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) ∧
      sin 2 = (1 + cos 1 - sin 1) * (1 - cos 1 + sin 1)) ∧
    (∀ i, deg (six i) = 1 ∧ Irreducible (six i)) ∧
    (∀ i, ∀ t ∈ Set.Ico 0 (2 * Real.pi),
      val t (six i) = 0 ↔ ∃ q ∈ quarter i, t = (q : ℕ) * (Real.pi / 2)) ∧
    (∀ t ∈ Set.Ico 0 (2 * Real.pi),
      val t (sin 2) = 0 ↔ ∃ q : Fin 4, t = (q : ℕ) * (Real.pi / 2)) ∧
    (∀ i j, i ≠ j → ¬ Associated (six i) (six j)) := by
  have hd (i : Fin 6) : deg (six i) = 1 := by
    rw [six_eq]
    refine deg_line ?_
    fin_cases i <;> simp [coeffs]
  refine ⟨circle, products, fun i => ⟨hd i, irreducible (hd i)⟩, fun i t ht => ⟨fun h => ?_, ?_⟩,
    fun t ht => ⟨four_points ht, ?_⟩, fun i j hij h => hij ?_⟩
  · obtain ⟨q, rfl⟩ := four_points ht (val_dvd (six_dvd i) h)
    exact ⟨q, (table i q).mp h, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (table i q).mpr hq
  · rintro ⟨q, rfl⟩
    have : ∀ q : Fin 4, q ∈ quarter 0 ∨ q ∈ quarter 1 := by decide
    exact (this q).elim (fun h => val_dvd (six_dvd 0) ((table 0 q).mpr h))
      (fun h => val_dvd (six_dvd 1) ((table 1 q).mpr h))
  · obtain ⟨r, hr, h1⟩ := proportional h
    have h2 : quarter i = quarter j := by
      ext q
      rw [← table, ← table, h1, val_smul, mul_eq_zero, Complex.ofReal_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left hr⟩
    have h3 : ∀ i j, quarter i = quarter j → i = j := by decide
    exact h3 i j h2

/-! ## `ring.factors.false-converse.witness-sine` -/

/-- Certifies `ring.factors.false-converse.witness-sine`: `sin t` is irreducible, it divides a
product and neither factor, so it is not prime. -/
theorem sine : deg (sin 1) = 1 ∧ Irreducible (sin 1) ∧
    (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) = 2 * cos 1 * sin 1 ∧
    sin 1 ∣ (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) ∧
    ¬ sin 1 ∣ cos 1 + sin 1 - 1 ∧ ¬ sin 1 ∣ cos 1 + sin 1 + 1 ∧ ¬ Prime (sin 1) := by
  have h1 : deg (sin 1) = 1 := by rw [sin_eq_line]; exact deg_line (Or.inr one_ne_zero)
  have h2 : (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) = 2 * cos 1 * sin 1 := by
    linear_combination circle
  have h3 : sin 1 ∣ (cos 1 + sin 1 - 1) * (cos 1 + sin 1 + 1) := ⟨2 * cos 1, by rw [h2, mul_comm]⟩
  have h4 : ¬ sin 1 ∣ cos 1 + sin 1 - 1 := fun h => by
    have h5 := val_dvd h (t := Real.pi) (by simp)
    have h6 : cos 1 + sin 1 - 1 = line (-1) 1 1 := six_eq 2
    rw [h6, val_line, Complex.ofReal_eq_zero] at h5
    norm_num at h5
  have h7 : ¬ sin 1 ∣ cos 1 + sin 1 + 1 := fun h => by
    have h5 := val_dvd h (t := 0) (by simp)
    have h6 : cos 1 + sin 1 + 1 = line 1 1 1 := six_eq 3
    rw [h6, val_line, Complex.ofReal_eq_zero] at h5
    norm_num at h5
  exact ⟨h1, irreducible h1, h2, h3, h4, h7, fun h => (h.dvd_or_dvd h3).elim h4 h7⟩

end

end Arche.Lessons.Next.N1Circle.Degree
