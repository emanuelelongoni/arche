import Arche.Lessons.LocalFields.LubinTateClosure
import Arche.Lessons.LocalFields.Totally
import Arche.Lessons.LocalFields.Unramified
import Arche.Lessons.LocalFields.Norm

/-!
# The extensions of Lubin and Tate

Certificate for `nt.local-fields.lubin-tate.proof`, with `f = πX + X^q`. The `𝒪`-module `𝔪` in `Ω` is
`𝔪 Ω hv hπ`, its submodule of the points with `[π^n](x) = 0` is `Λ Ω hv hπ n`, and `K_{π,n}` is
`KΛ Ω hv hπ n`. No theory of Lubin and Tate from a library is used.
-/
namespace Arche.Lessons.LocalFields.LubinTate

open Basic Extension ExtensionClosure Expansion LubinTateSeries LubinTateGroup LubinTateClosure
  Totally Unramified Module Polynomial
open scoped IntermediateField

/-! ### The polynomials `f_n` and `h_n` -/

section Polynomials

variable {R : Type*} [CommRing R] (π : R) (q : ℕ)

/-- `f = πX + X^q`. -/
noncomputable def fp : R[X] := C π * X + X ^ q

/-- The iterates `f_0 = X` and `f_{n+1} = f(f_n)`. -/
noncomputable def fn : ℕ → R[X]
  | 0 => X
  | n + 1 => (fp π q).comp (fn n)

/-- `h_{k+1} = π + f_k^{q-1}`. -/
noncomputable def hp (k : ℕ) : R[X] := C π + fn π q k ^ (q - 1)

variable {π q}

theorem fn_succ (hq : 2 ≤ q) (k : ℕ) : fn π q (k + 1) = fn π q k * hp π q k := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  simp only [fn, fp, hp, add_comp, mul_comp, C_comp, X_comp, X_pow_comp, Nat.add_sub_cancel]
  ring

theorem monic_fp [Nontrivial R] (hq : 2 ≤ q) : (fp π q).Monic ∧ (fp π q).natDegree = q := by
  have h : (C π * X).degree < (q : WithBot ℕ) :=
    (degree_C_mul_X_le π).trans_lt (by exact_mod_cast (by omega : 1 < q))
  have h1 : (fp π q).degree = q := by
    rw [fp, degree_add_eq_right_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  exact ⟨by rw [fp, add_comm]; exact monic_X_pow_add h, natDegree_eq_of_degree_eq_some h1⟩

theorem monic_fn [Nontrivial R] (hq : 2 ≤ q) (n : ℕ) :
    (fn π q n).Monic ∧ (fn π q n).natDegree = q ^ n := by
  induction n with
  | zero => exact ⟨monic_X, by simp [fn]⟩
  | succ n ih =>
    have h0 : (fn π q n).natDegree ≠ 0 := by rw [ih.2]; positivity
    refine ⟨(monic_fp hq).1.comp ih.1 h0, ?_⟩
    rw [fn, natDegree_comp_eq_of_mul_ne_zero (by
      rw [(monic_fp hq).1.leadingCoeff, ih.1.leadingCoeff]; simp), (monic_fp hq).2, ih.2, pow_succ']

theorem monic_hp [Nontrivial R] (hq : 2 ≤ q) (k : ℕ) :
    (hp π q k).Monic ∧ (hp π q k).natDegree = q ^ k * (q - 1) := by
  have h1 := (monic_fn (π := π) hq k).1.pow (q - 1)
  have h2 : (fn π q k ^ (q - 1)).natDegree = q ^ k * (q - 1) := by
    rw [(monic_fn hq k).1.natDegree_pow, (monic_fn hq k).2, mul_comm]
  have h3 : 0 < q ^ k * (q - 1) := Nat.mul_pos (by positivity) (by omega)
  have h4 : (C π : R[X]).degree < (fn π q k ^ (q - 1)).degree := by
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree h1.ne_zero, h2]; exact_mod_cast h3
  refine ⟨h1.add_of_right h4, ?_⟩
  rw [hp, natDegree_add_eq_right_of_degree_lt h4, h2]

/-- Modulo `π` the polynomials are powers of `X`. -/
theorem map_fn {S : Type*} [CommRing S] (φ : R →+* S) (h : φ π = 0) (n : ℕ) :
    (fn π q n).map φ = X ^ q ^ n := by
  induction n with
  | zero => simp [fn]
  | succ n ih => rw [fn, map_comp, ih]; simp [fp, h, ← pow_mul, pow_succ]

theorem fn_coeff_zero (hq : 2 ≤ q) (n : ℕ) : (fn π q n).eval 0 = 0 := by
  induction n with
  | zero => simp [fn]
  | succ n ih => rw [fn, eval_comp, ih]; simp [fp, show q ≠ 0 by omega]

theorem hp_coeff_zero (hq : 2 ≤ q) (k : ℕ) : (hp π q k).coeff 0 = π := by
  rw [coeff_zero_eq_eval_zero, hp, eval_add, eval_pow, fn_coeff_zero hq,
    zero_pow (by omega), eval_C, add_zero]

/-- The lower coefficients of `f_n` and `h_n` vanish modulo `π`. -/
theorem lower_fn [Nontrivial R] {S : Type*} [CommRing S] (φ : R →+* S) (h : φ π = 0) (hq : 2 ≤ q)
    (n i : ℕ) (hi : i < (fn π q n).natDegree) : φ ((fn π q n).coeff i) = 0 := by
  rw [(monic_fn hq n).2] at hi
  rw [← coeff_map, map_fn φ h, coeff_X_pow, ite_eq_right hi.ne]

theorem lower_hp [Nontrivial R] {S : Type*} [CommRing S] (φ : R →+* S) (h : φ π = 0) (hq : 2 ≤ q)
    (k i : ℕ) (hi : i < (hp π q k).natDegree) : φ ((hp π q k).coeff i) = 0 := by
  rw [(monic_hp hq k).2] at hi
  rw [← coeff_map, hp, Polynomial.map_add, Polynomial.map_pow, map_fn φ h, map_C, h, C_0, zero_add,
    ← pow_mul, coeff_X_pow, ite_eq_right hi.ne]

end Polynomials

/-! ### The points of `𝔪` -/

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
variable (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K))

/-- The `𝒪`-module `𝔪 = {x ∈ Ω : w(x) > 0}` that belongs to `f = πX + X^q`. -/
abbrev 𝔪 : Type _ :=
  Pts Ω hv (lift_integers hv hπ) (example_binomial (π := π) hv.one_lt_resCard)

/-- `Λ_n = {x ∈ 𝔪 : [π^n](x) = 0}`. -/
noncomputable def Λ (n : ℕ) : Submodule (𝒪 v) (𝔪 Ω hv hπ) := Submodule.torsionBy (𝒪 v) _ (π ^ n)

/-- `K_{π,n} = K(Λ_n)`. -/
noncomputable def KΛ (n : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (Pts.coe '' (Λ Ω hv hπ n : Set (𝔪 Ω hv hπ)))

variable {Ω hv hπ}

theorem mem_Λ {n : ℕ} {x : 𝔪 Ω hv hπ} : x ∈ Λ Ω hv hπ n ↔ π ^ n • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

/-- `[π](x) = f(x)`. -/
theorem coe_pi_smul (x : 𝔪 Ω hv hπ) : (π • x).coe = aeval x.coe (fp π (resCard v)) := by
  have hx : x.coe ∈ gen K {x.coe} := mem_gen (by simp)
  let y := lift (gen K {x.coe}) x hx
  have h1 : (π • x).coe = (((π • y).val : 𝒪 (extVal (gen K {x.coe}) hv)) : gen K {x.coe}) := by
    change _ = (incl _ (π • y)).coe
    rw [incl_smul, incl_lift]
  have h2 : ((π • y).val : 𝒪 (extVal (gen K {x.coe}) hv)) =
      algebraMap (𝒪 v) _ π * (y.val : 𝒪 (extVal (gen K {x.coe}) hv)) +
        (y.val : 𝒪 (extVal (gen K {x.coe}) hv)) ^ resCard v := by
    rw [val_smul, act_pi]
    have h3 := ev_coe (isLocalField_ext (L := gen K {x.coe}) hv) (fun _ : Unit => y.val)
      (MvPolynomial.C π * MvPolynomial.X () + MvPolynomial.X () ^ resCard v)
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X] at h3
    rw [← h3]
    congr 1
    simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow, MvPolynomial.coe_C,
      MvPolynomial.coe_X]
    rfl
  rw [h1, h2]
  simp only [fp, map_add, map_mul, map_pow, aeval_C, aeval_X]
  rfl

/-- `[π^n](x) = f_n(x)`. -/
theorem coe_pow_smul (n : ℕ) (x : 𝔪 Ω hv hπ) :
    (π ^ n • x).coe = aeval x.coe (fn π (resCard v) n) := by
  induction n with
  | zero => simp [fn]
  | succ n ih => rw [pow_succ', mul_smul, coe_pi_smul, ih, fn, aeval_comp]

theorem mem_Λ_iff {n : ℕ} {x : 𝔪 Ω hv hπ} :
    x ∈ Λ Ω hv hπ n ↔ aeval x.coe (fn π (resCard v) n) = 0 := by
  rw [mem_Λ, ← coe_pow_smul]
  exact ⟨fun h => by rw [h]; rfl, fun h => Pts.ext h⟩

theorem red_pi (hπ : IsUnif v (π : K)) : red v π = 0 := (red_eq_zero v).2 hπ.ge

theorem two_le (hv : IsLocalField v) : 2 ≤ resCard v := hv.one_lt_resCard

variable (Ω) in
theorem val_int (hv : IsLocalField v) (c : 𝒪 v) :
    closureVal Ω hv (algebraMap (𝒪 v) Ω c) = (v (c : K)).map fun m : ℤ => (m : ℚ) :=
  closureVal_algebraMap hv (c : K)

theorem val_int_pos (hv : IsLocalField v) {c : 𝒪 v} (h : c ∈ 𝔭 v) :
    1 ≤ closureVal Ω hv (algebraMap (𝒪 v) Ω c) := by
  rw [val_int]
  rw [mem_𝔭] at h
  induction h0 : v (c : K) using WithTop.recTopCoe with
  | top => exact le_top
  | coe m =>
    rw [h0, WithTop.coe_le_coe] at h
    rw [WithTop.map_coe]; exact_mod_cast h

/-- A root of a monic polynomial whose other coefficients are divisible by `π` is in `𝔪`. -/
theorem root_pos (hv : IsLocalField v) {p : (𝒪 v)[X]} (hp : p.Monic)
    (hlow : ∀ i < p.natDegree, p.coeff i ∈ 𝔭 v) {x : Ω} (hx : aeval x p = 0) :
    0 < closureVal Ω hv x := by
  have h0 : 0 ≤ closureVal Ω hv x :=
    (closureVal_nonneg_iff hv x).2 ⟨p, hp, by simpa [aeval_def] using hx⟩
  have h1 : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, algebraMap (𝒪 v) Ω (p.coeff i) * x ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_smul] at hx
    simp only [Algebra.smul_def] at hx
    linear_combination hx
  have h2 : 0 < closureVal Ω hv (x ^ p.natDegree) := by
    rw [h1, AddValuation.map_neg]
    refine AddValuation.map_lt_sum _ WithTop.zero_ne_top fun i hi => ?_
    rw [AddValuation.map_mul, AddValuation.map_pow]
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (val_int_pos hv (hlow i (Finset.mem_range.1 hi))))
      (nsmul_nonneg h0 i)
  refine lt_of_le_of_ne h0 fun h => ?_
  rw [AddValuation.map_pow, ← h, smul_zero] at h2
  exact lt_irrefl _ h2

/-! ### Step 1: the number of torsion points -/

/-- `f'(x) ≠ 0` for `x ∈ 𝔪`, because `w(q x^{q-1}) > w(π)`. -/
theorem deriv_fp_ne (x : 𝔪 Ω hv hπ) : aeval x.coe (derivative (fp π (resCard v))) ≠ 0 := by
  have hq := two_le hv
  have e : aeval x.coe (derivative (fp π (resCard v))) = algebraMap (𝒪 v) Ω π +
      algebraMap (𝒪 v) Ω (resCard v : 𝒪 v) * x.coe ^ (resCard v - 1) := by
    simp [fp, derivative_X_pow]
  have hπ1 : closureVal Ω hv (algebraMap (𝒪 v) Ω π) = 1 := by
    rw [val_int, show v (π : K) = ((1 : ℤ) : WithTop ℤ) from hπ, WithTop.map_coe]; simp
  have hq1 := val_int_pos (Ω := Ω) hv (c := (resCard v : 𝒪 v))
    ((red_eq_zero v).1 (by rw [map_natCast]; exact Hensel.resCard_cast hv))
  have hx : 0 < closureVal Ω hv (x.coe ^ (resCard v - 1)) := by
    rw [AddValuation.map_pow]; exact nsmul_pos x.pos (by omega)
  have hlt : closureVal Ω hv (algebraMap (𝒪 v) Ω π) <
      closureVal Ω hv (algebraMap (𝒪 v) Ω (resCard v : 𝒪 v) * x.coe ^ (resCard v - 1)) := by
    rw [hπ1, AddValuation.map_mul]
    calc (1 : WithTop ℚ) = 1 + 0 := (add_zero _).symm
      _ < 1 + closureVal Ω hv (x.coe ^ (resCard v - 1)) :=
          WithTop.add_lt_add_left WithTop.one_ne_top hx
      _ ≤ _ := add_le_add_left hq1 _
  intro h0
  have h1 := (closureVal Ω hv).map_add_eq_of_lt_left hlt
  rw [← e, h0, AddValuation.map_zero, hπ1] at h1
  exact WithTop.top_ne_one h1

/-- By the chain rule `f_n'(x) = ∏ f'(f_i(x)) ≠ 0` for `x ∈ 𝔪`. -/
theorem deriv_fn_ne (n : ℕ) (x : 𝔪 Ω hv hπ) :
    aeval x.coe (derivative (fn π (resCard v) n)) ≠ 0 := by
  induction n with
  | zero => simp [fn]
  | succ n ih =>
    rw [fn, derivative_comp, map_mul, aeval_comp, ← coe_pow_smul]
    exact mul_ne_zero ih (deriv_fp_ne _)

variable (Ω) in
/-- A root of `f_n` is in `𝔪`. -/
theorem pos_of_fn (hπ : IsUnif v (π : K)) (n : ℕ) {x : Ω} (hx : aeval x (fn π (resCard v) n) = 0) :
    0 < closureVal Ω hv x :=
  root_pos hv (monic_fn (two_le hv) n).1 (fun i hi => (red_eq_zero v).1
    (lower_fn (red v) (red_pi hπ) (two_le hv) n i hi)) hx

/-- `f_n` as a polynomial over `K`. -/
noncomputable def fK (π : 𝒪 v) (n : ℕ) : K[X] := (fn π (resCard v) n).map (algebraMap (𝒪 v) K)

omit [Algebra.IsAlgebraic K Ω] in
theorem aeval_map' (p : (𝒪 v)[X]) (x : Ω) : aeval x (p.map (algebraMap (𝒪 v) K)) = aeval x p := by
  rw [aeval_map_algebraMap]

variable [IsAlgClosed Ω]

variable (Ω) in
include Ω in
/-- `f_n` has only simple roots. -/
theorem separable_fK (hv : IsLocalField v) (hπ : IsUnif v (π : K)) (n : ℕ) :
    (fK π n).Separable := by
  classical
  have h0 : fK π n ≠ 0 := ((monic_fn (two_le hv) n).1.map _).ne_zero
  have h0' : (fK π n).map (algebraMap K Ω) ≠ 0 := (((monic_fn (two_le hv) n).1.map _).map _).ne_zero
  rw [← nodup_aroots_iff_of_splits h0 (IsAlgClosed.splits ((fK π n).map (algebraMap K Ω))),
    Multiset.nodup_iff_count_le_one]
  intro x
  rw [aroots, count_roots]
  by_contra! h
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot h0').1 h
  rw [IsRoot, eval_map_algebraMap, fK, aeval_map'] at h1
  rw [derivative_map, IsRoot, eval_map_algebraMap, fK, derivative_map, aeval_map'] at h2
  exact deriv_fn_ne (hπ := hπ) n (⟨x, pos_of_fn Ω hπ n h1⟩ : 𝔪 Ω hv hπ) h2

omit [IsAlgClosed Ω] in
/-- **Step 1.** `Λ_n` consists of the `q^n` roots of `f_n`. -/
theorem image_Λ (n : ℕ) : Pts.coe '' (Λ Ω hv hπ n : Set (𝔪 Ω hv hπ)) = (fK π n).rootSet Ω := by
  ext x
  rw [mem_rootSet_of_ne (show fK π n ≠ 0 from ((monic_fn (two_le hv) n).1.map _).ne_zero), fK,
    aeval_map']
  constructor
  · rintro ⟨y, hy, rfl⟩; exact mem_Λ_iff.1 hy
  · intro h; exact ⟨⟨x, pos_of_fn Ω hπ n h⟩, mem_Λ_iff.2 h, rfl⟩

theorem card_Λ (n : ℕ) : Nat.card (Λ Ω hv hπ n) = resCard v ^ n := by
  have h1 : Nat.card (Λ Ω hv hπ n) = Nat.card (Pts.coe '' (Λ Ω hv hπ n : Set (𝔪 Ω hv hπ))) :=
    (Nat.card_image_of_injective (fun _ _ h => Pts.ext h) _).symm
  rw [h1, image_Λ, Nat.card_eq_fintype_card, card_rootSet_eq_natDegree (separable_fK Ω hv hπ n)
    (IsAlgClosed.splits _), fK, (monic_fn (two_le hv) n).1.natDegree_map, (monic_fn (two_le hv) n).2]

omit [IsAlgClosed Ω] in
/-- The elements of `Λ_{k+1}` outside `Λ_k` are the roots of `h_{k+1}`. -/
theorem root_hp_iff {k : ℕ} (x : 𝔪 Ω hv hπ) :
    aeval x.coe (hp π (resCard v) k) = 0 ↔ x ∈ Λ Ω hv hπ (k + 1) ∧ x ∉ Λ Ω hv hπ k := by
  have hq := two_le hv
  rw [mem_Λ_iff, mem_Λ_iff, fn_succ hq, map_mul]
  constructor
  · intro h
    refine ⟨by rw [h, mul_zero], fun h1 => ?_⟩
    rw [hp, map_add, map_pow, h1, zero_pow (by omega), add_zero, aeval_C] at h
    have := val_int Ω hv π
    rw [h, AddValuation.map_zero, show v (π : K) = ((1 : ℤ) : WithTop ℤ) from hπ, WithTop.map_coe] at this
    exact WithTop.top_ne_coe this
  · rintro ⟨h1, h2⟩; exact (mul_eq_zero.1 h1).resolve_left h2

omit [IsAlgClosed Ω] in
variable (Ω) in
theorem pos_of_hp (hπ : IsUnif v (π : K)) (k : ℕ) {x : Ω} (hx : aeval x (hp π (resCard v) k) = 0) :
    0 < closureVal Ω hv x :=
  pos_of_fn Ω hπ (k + 1) (by rw [fn_succ (two_le hv), map_mul, hx, mul_zero])

/-- `h_{k+1}` is an Eisenstein polynomial over each extension `E` in which `π` is a uniformiser. -/
theorem isEisenstein {E : Type*} [Field E] [Algebra K E] [FiniteDimensional K E]
    (hE : IsUnramified E hv) (hπ : IsUnif v (π : K)) (k : ℕ) :
    IsEisenstein (extVal E hv) ((hp π (resCard v) k).map (algebraMap (𝒪 v) E)) ∧
      ((hp π (resCard v) k).map (algebraMap (𝒪 v) E)).natDegree =
        resCard v ^ k * (resCard v - 1) := by
  have hq := two_le hv
  have hm := monic_hp (π := π) hq k
  have hd := hm.1.natDegree_map (algebraMap (𝒪 v) E)
  have hval (c : 𝒪 v) : extVal E hv (algebraMap (𝒪 v) E c) = v (c : K) := Norm.val_coe hv hE (c : K)
  refine ⟨⟨hm.1.map _, ?_, fun i hi => ?_, ?_⟩, hd.trans hm.2⟩
  · rw [hd, hm.2]; exact Nat.mul_pos (by positivity) (by omega)
  · rw [coeff_map, hval]
    exact (red_eq_zero v).1 (lower_hp (red v) (red_pi hπ) hq k i (hd ▸ hi))
  · rw [coeff_map, hval, hp_coeff_zero hq]; exact hπ

/-! ### Step 2: the module of torsion points -/

section Point

variable {k : ℕ} {l : 𝔪 Ω hv hπ} (h1 : l ∈ Λ Ω hv hπ (k + 1)) (h2 : l ∉ Λ Ω hv hπ k)
include h1 h2

omit [IsAlgClosed Ω] in
/-- The kernel of `a ↦ [a](λ)` is `𝔭^n`: it contains `π^n` and not `π^{n-1}`. -/
theorem smul_eq_zero_iff (a : 𝒪 v) : a • l = 0 ↔ a ∈ 𝔭 v ^ (k + 1) := by
  let I : Ideal (𝒪 v) := LinearMap.ker (LinearMap.toSpanSingleton (𝒪 v) (𝔪 Ω hv hπ) l)
  have hI (b : 𝒪 v) : b ∈ I ↔ b • l = 0 := by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
  have h3 : π ^ (k + 1) ∈ I := (hI _).2 (mem_Λ.1 h1)
  have h4 : π ^ k ∉ I := fun h => h2 (mem_Λ.2 ((hI _).1 h))
  have hpow (j : ℕ) : v ((π ^ j : 𝒪 v) : K) = ((j : ℤ) : WithTop ℤ) := by
    rw [Subring.coe_pow]; exact hπ.val_pow j
  have hπ0 : π ≠ 0 := fun h => hπ.ne_zero (by rw [h]; rfl)
  obtain ⟨m, hm⟩ := ideal_eq_pow hv I fun h => by
    rw [h, Ideal.mem_bot] at h3
    exact pow_ne_zero _ (fun h => hπ0 h) h3
  rw [hm, hv.mem_𝔭_pow, hpow, WithTop.coe_le_coe] at h3 h4
  obtain rfl : m = k + 1 := by omega
  rw [← hI, hm]

/-- **Step 2.** `a ↦ [a](λ)` is an isomorphism `𝒪 / 𝔭^n ≅ Λ_n`. -/
theorem exists_equiv : ∃ e : (𝒪 v ⧸ 𝔭 v ^ (k + 1)) ≃ₗ[𝒪 v] Λ Ω hv hπ (k + 1),
    ∀ a : 𝒪 v, ((e (Ideal.Quotient.mk _ a) : Λ Ω hv hπ (k + 1)) : 𝔪 Ω hv hπ) = a • l := by
  let g : 𝒪 v →ₗ[𝒪 v] Λ Ω hv hπ (k + 1) := LinearMap.toSpanSingleton (𝒪 v) _ ⟨l, h1⟩
  have hg (a : 𝒪 v) : ((g a : Λ Ω hv hπ (k + 1)) : 𝔪 Ω hv hπ) = a • l := rfl
  have hker (a : 𝒪 v) : g a = 0 ↔ a ∈ 𝔭 v ^ (k + 1) := by
    rw [← smul_eq_zero_iff h1 h2, ← hg, ZeroMemClass.coe_eq_zero]
  let e : (𝒪 v ⧸ 𝔭 v ^ (k + 1)) →ₗ[𝒪 v] Λ Ω hv hπ (k + 1) :=
    Submodule.liftQ _ g fun a ha => (hker a).2 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun c hc => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hker a).1 hc)
  have hfin : Finite (Λ Ω hv hπ (k + 1)) := Nat.finite_of_card_ne_zero (by
    rw [card_Λ]; exact (pow_pos hv.resCard_pos _).ne')
  have hb : Function.Bijective e := he.bijective_of_nat_card_le (by
    rw [card_Λ, card_quotient hv])
  exact ⟨LinearEquiv.ofBijective e hb, fun a => rfl⟩

theorem exists_smul {x : 𝔪 Ω hv hπ} (hx : x ∈ Λ Ω hv hπ (k + 1)) : ∃ a : 𝒪 v, x = a • l := by
  obtain ⟨e, he⟩ := exists_equiv h1 h2
  obtain ⟨c, hc⟩ := e.surjective ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨a, by rw [← he, hc]⟩

/-! ### Steps 3 and 4: the field, its uniformisers and its group -/

omit [IsAlgClosed Ω] in
theorem aeval_hK : aeval l.coe ((hp π (resCard v) k).map (algebraMap (𝒪 v) K)) = 0 := by
  rw [aeval_map']; exact (root_hp_iff l).2 ⟨h1, h2⟩

/-- `K(λ)` contains all `[a](λ)`, so it is `K_{π,n}`. -/
theorem KΛ_eq : KΛ Ω hv hπ (k + 1) = K⟮l.coe⟯ := by
  have : FiniteDimensional K K⟮l.coe⟯ := finite_adjoin Ω l.coe
  apply le_antisymm
  · rw [KΛ, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := exists_smul h1 h2 hx
    exact smul_mem _ a (IntermediateField.mem_adjoin_simple_self K _)
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin K _ ⟨l, h1, rfl⟩

/-- Degree, ramification, uniformiser and norm. -/
theorem field_props : ∃ _ : FiniteDimensional K (KΛ Ω hv hπ (k + 1)),
    finrank K (KΛ Ω hv hπ (k + 1)) = resCard v ^ k * (resCard v - 1) ∧
    IsTotallyRamified (KΛ Ω hv hπ (k + 1)) hv ∧
    ∃ hl : l.coe ∈ KΛ Ω hv hπ (k + 1),
      IsUnif (extVal (KΛ Ω hv hπ (k + 1)) hv) ⟨l.coe, hl⟩ ∧
      Algebra.norm K (-(⟨l.coe, hl⟩ : KΛ Ω hv hπ (k + 1))) = π := by
  have hq := two_le hv
  rw [KΛ_eq h1 h2]
  have hm := monic_hp (π := π) hq k
  set H := (hp π (resCard v) k).map (algebraMap (𝒪 v) K)
  have hd : H.natDegree = resCard v ^ k * (resCard v - 1) := (hm.1.natDegree_map _).trans hm.2
  have hE : IsEisenstein v H := by
    refine ⟨hm.1.map _, ?_, fun i hi => ?_, ?_⟩
    · rw [hd]; exact Nat.mul_pos (by positivity) (by omega)
    · rw [coeff_map]
      exact (red_eq_zero v).1 (lower_hp (red v) (red_pi hπ) hq k i (hm.1.natDegree_map (algebraMap (𝒪 v) K) ▸ hi))
    · rw [coeff_map, hp_coeff_zero hq]; exact hπ
  obtain ⟨-, hmin, hfin, h3, h4, h5⟩ := of_eisenstein hv hE (aeval_hK h1 h2)
  refine ⟨hfin, h3.trans hd, h4, IntermediateField.mem_adjoin_simple_self K _, h5, ?_⟩
  have hint : IsIntegral K l.coe := Algebra.IsIntegral.isIntegral _
  have h6 := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly
    (IntermediateField.adjoin.powerBasis hint)
  rw [← PowerBasis.finrank, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.minpoly_gen, hmin, coeff_map, hp_coeff_zero hq] at h6
  change Algebra.norm K (-(IntermediateField.AdjoinSimple.gen K l.coe)) = _
  rw [← neg_one_mul, map_mul, h6, ← mul_assoc,
    show (-1 : K⟮l.coe⟯) = algebraMap K _ (-1) by simp, Algebra.norm_algebraMap, ← mul_pow]
  simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
  rfl

end Point

variable (Ω hv hπ) in
/-- There is an element of `Λ_{k+1}` outside `Λ_k`, a root of `h_{k+1}`. -/
theorem exists_point (k : ℕ) : ∃ l : 𝔪 Ω hv hπ, l ∈ Λ Ω hv hπ (k + 1) ∧ l ∉ Λ Ω hv hπ k := by
  have hq := two_le hv
  have hm := monic_hp (π := π) hq k
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω ((hp π (resCard v) k).map (algebraMap (𝒪 v) K)) (by
    rw [degree_eq_natDegree (hm.1.map _).ne_zero, hm.1.natDegree_map, hm.2]
    exact_mod_cast (Nat.mul_pos (by positivity) (by omega)).ne')
  rw [aeval_map'] at hx
  exact ⟨⟨x, pos_of_hp Ω hπ k hx⟩, (root_hp_iff _).1 hx⟩

/-- `K_{π,n}` is the splitting field of `f_n`, so it is Galois over `K`. -/
theorem isGalois (n : ℕ) : IsGalois K (KΛ Ω hv hπ n) := by
  have : (fK π n).IsSplittingField K (KΛ Ω hv hπ n) := by
    rw [KΛ, image_Λ]
    exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  exact IsGalois.of_separable_splitting_field (separable_fK Ω hv hπ n)

/-- The group of units of `𝒪 / 𝔭^{k+1}` has `q^k (q-1)` elements. -/
theorem card_units (hv : IsLocalField v) (k : ℕ) :
    Nat.card (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ = resCard v ^ k * (resCard v - 1) := by
  have hle : 𝔭 v ^ (k + 1) ≤ 𝔭 v := Ideal.pow_le_self (by omega)
  have := finite_quotient hv (k + 1)
  let ρ : 𝒪 v ⧸ 𝔭 v ^ (k + 1) →+* Res v := Ideal.Quotient.factor hle
  have hρ : Function.Surjective ρ := Ideal.Quotient.factor_surjective hle
  have hunit (c : 𝒪 v ⧸ 𝔭 v ^ (k + 1)) : IsUnit c ↔ ρ c ≠ 0 := by
    constructor
    · intro h; exact (h.map ρ).ne_zero
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      intro h
      exact ((isUnit_iff_not_mem v).2 fun ha => h ((red_eq_zero v).2 ha)).map _
  have h1 : resCard v ^ (k + 1) = resCard v * Nat.card ρ.toAddMonoidHom.ker := by
    rw [← card_quotient hv, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ρ.toAddMonoidHom.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ρ.toAddMonoidHom hρ).toEquiv]
    rfl
  have h2 : Nat.card ρ.toAddMonoidHom.ker = resCard v ^ k := by
    rw [pow_succ'] at h1; exact (Nat.eq_of_mul_eq_mul_left hv.resCard_pos h1).symm
  have h3 : Nat.card (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ =
      ((ρ.toAddMonoidHom.ker : Set (𝒪 v ⧸ 𝔭 v ^ (k + 1)))ᶜ).ncard := by
    refine Nat.card_congr (Equiv.ofBijective (fun u => ⟨u, (hunit _).1 u.isUnit⟩) ⟨fun a b h => ?_, ?_⟩)
    · exact Units.ext (congrArg Subtype.val h)
    · rintro ⟨c, hc⟩; exact ⟨((hunit c).2 hc).unit, rfl⟩
  have h4 := Set.ncard_add_ncard_compl (ρ.toAddMonoidHom.ker : Set (𝒪 v ⧸ 𝔭 v ^ (k + 1)))
  rw [← h3, card_quotient hv, ← Nat.card_coe_set_eq] at h4
  change Nat.card ρ.toAddMonoidHom.ker + _ = _ at h4
  rw [h2] at h4
  have h5 := pow_succ (resCard v) k
  rw [Nat.mul_sub_one]; omega

/-- **Step 3, the group.** `σ(λ) = [u](λ)` defines an isomorphism from the group of `K_{π,n} / K` to
the group of units of `𝒪 / 𝔭^n`. -/
theorem exists_galEquiv (k : ℕ) : ∃ Θ : (KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) ≃*
    (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ, ∀ (σ : KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) (u : 𝒪 v),
      Ideal.Quotient.mk _ u = (Θ σ : 𝒪 v ⧸ 𝔭 v ^ (k + 1)) → ∀ (x : 𝔪 Ω hv hπ)
        (hx : x ∈ Λ Ω hv hπ (k + 1)),
        (σ ⟨x.coe, IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩⟩ : Ω) = (u • x).coe := by
  obtain ⟨l, h1, h2⟩ := exists_point Ω hv hπ k
  obtain ⟨hfin, hdeg, -, hl, -, -⟩ := field_props h1 h2
  have := isGalois (Ω := Ω) (hv := hv) (hπ := hπ) (k + 1)
  -- the image of `λ`
  have key (σ : KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) :
      ∃ u : 𝒪 v, (σ ⟨l.coe, hl⟩ : Ω) = (u • l).coe := by
    have hr : aeval (σ ⟨l.coe, hl⟩ : Ω) (hp π (resCard v) k) = 0 := by
      have h3 : aeval (⟨l.coe, hl⟩ : KΛ Ω hv hπ (k + 1)) ((hp π (resCard v) k).map (algebraMap (𝒪 v) K)) = 0 :=
        Subtype.ext ((aeval_algHom_apply (KΛ Ω hv hπ (k + 1)).val _ _).symm.trans (aeval_hK h1 h2))
      have h4 := congrArg ((KΛ Ω hv hπ (k + 1)).val.comp σ.toAlgHom) h3
      rw [← aeval_algHom_apply, map_zero, aeval_map'] at h4
      exact h4
    obtain ⟨u, hu⟩ := exists_smul h1 h2
      ((root_hp_iff (⟨_, pos_of_hp Ω hπ k hr⟩ : 𝔪 Ω hv hπ)).1 hr).1
    exact ⟨u, congrArg Pts.coe hu⟩
  choose u hu using key
  -- the class of `u` is determined
  have uniq (a b : 𝒪 v) (h : (a • l).coe = (b • l).coe) :
      Ideal.Quotient.mk (𝔭 v ^ (k + 1)) a = Ideal.Quotient.mk _ b := by
    rw [Ideal.Quotient.eq, ← smul_eq_zero_iff h1 h2, sub_smul, sub_eq_zero]
    exact Pts.ext h
  -- `σ = [u]` on all of `Λ_n`
  have act (σ : KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) (a : 𝒪 v) :
      (σ ⟨(a • l).coe, smul_mem _ a hl⟩ : Ω) = (a • u σ • l).coe := algEquiv_smul _ σ a hl (hu σ)
  let c : (KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) →* 𝒪 v ⧸ 𝔭 v ^ (k + 1) :=
    { toFun σ := Ideal.Quotient.mk _ (u σ)
      map_one' := by
        rw [← map_one (Ideal.Quotient.mk _)]
        exact uniq _ _ (by rw [← hu, one_smul]; rfl)
      map_mul' σ τ := by
        rw [← map_mul]
        refine uniq _ _ ?_
        rw [← hu, mul_comm (u σ), mul_smul, ← act]
        exact congrArg (fun y => (σ y : Ω)) (Subtype.ext (hu τ)) }
  -- `λ` generates the field
  have inj : Function.Injective c.toHomUnits := by
    refine (injective_iff_map_eq_one _).2 fun σ h => ?_
    have h3 : Ideal.Quotient.mk (𝔭 v ^ (k + 1)) (u σ) = Ideal.Quotient.mk _ 1 := congrArg Units.val h
    rw [Ideal.Quotient.eq, ← smul_eq_zero_iff h1 h2, sub_smul, sub_eq_zero, one_smul] at h3
    exact AlgEquiv.ext (Norm.eq_self_of_fix hl (KΛ_eq h1 h2) σ (Subtype.ext (by rw [hu, h3])))
  have hcard : Nat.card (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ ≤
      Nat.card (KΛ Ω hv hπ (k + 1) ≃ₐ[K] KΛ Ω hv hπ (k + 1)) := by
    rw [card_units hv, IsGalois.card_aut_eq_finrank, hdeg]
  have := finite_quotient hv (k + 1)
  refine ⟨MulEquiv.ofBijective c.toHomUnits (inj.bijective_of_nat_card_le hcard), fun σ w hw x hx => ?_⟩
  obtain ⟨a, rfl⟩ := exists_smul h1 h2 hx
  have h3 : w • l = u σ • l := by
    have h4 : Ideal.Quotient.mk (𝔭 v ^ (k + 1)) w = Ideal.Quotient.mk _ (u σ) := hw
    rwa [Ideal.Quotient.eq, ← smul_eq_zero_iff h1 h2, sub_smul, sub_eq_zero] at h4
  rw [act, smul_comm w a l, h3]

/-! ### Step 5: the compositum with an unramified extension -/

/-- The degree of the compositum. -/
theorem finrank_sup (k : ℕ) {m : ℕ} (hm : 0 < m) :
    finrank K ↑(KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m) = m * (resCard v ^ k * (resCard v - 1)) := by
  obtain ⟨l, h1, h2⟩ := exists_point Ω hv hπ k
  have hfin := finite_unramExt (Ω := Ω) hv hm
  obtain ⟨hE, hd⟩ := isEisenstein (isUnramified_unramExt (Ω := Ω) hv hm) hπ k
  obtain ⟨-, -, -, h3, -, -⟩ := of_eisenstein (isLocalField_ext hv) hE (α := l.coe) (by
    rw [aeval_map_algebraMap]; exact (root_hp_iff l).2 ⟨h1, h2⟩)
  have h4 : KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m =
      ((unramExt Ω v m)⟮l.coe⟯).restrictScalars K := by
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_comm, KΛ_eq h1 h2]
  rw [h4]
  change finrank K (unramExt Ω v m)⟮l.coe⟯ = _
  rw [← finrank_mul_finrank K (unramExt Ω v m), h3, hd, finrank_unramExt hv hm]

/-- **Step 5.** The group of the compositum is the product of the two groups. -/
theorem compositum (k : ℕ) {m : ℕ} (hm : 0 < m) :
    IsGalois K ↑(KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m) ∧
    Nonempty ((↑(KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m) ≃ₐ[K] ↑(KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m)) ≃*
      (𝒪 v ⧸ 𝔭 v ^ (k + 1))ˣ × Multiplicative (ZMod m)) := by
  obtain ⟨l, h1, h2⟩ := exists_point Ω hv hπ k
  obtain ⟨hfin, hdeg, -⟩ := field_props h1 h2
  have := isGalois (Ω := Ω) (hv := hv) (hπ := hπ) (k + 1)
  have hfinU := finite_unramExt (Ω := Ω) hv hm
  have := isGalois_unramExt (Ω := Ω) hv hm
  have : Normal K (KΛ Ω hv hπ (k + 1)) := IsGalois.to_normal
  have : Normal K (unramExt Ω v m) := IsGalois.to_normal
  have hG : IsGalois K ↑(KΛ Ω hv hπ (k + 1) ⊔ unramExt Ω v m) := inferInstance
  refine ⟨hG, ?_⟩
  have hdU := finrank_unramExt (Ω := Ω) hv hm
  have hcU : Nat.card (unramExt Ω v m ≃ₐ[K] unramExt Ω v m) = m := by
    rw [IsGalois.card_aut_eq_finrank, hdU]
  have hb := (IntermediateField.restrictNormalHomSupProd_injective (KΛ Ω hv hπ (k + 1))
    (unramExt Ω v m)).bijective_of_nat_card_le (by
      rw [Nat.card_prod, hcU, IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank, hdeg,
        finrank_sup k hm, mul_comm])
  obtain ⟨Θ, -⟩ := exists_galEquiv (Ω := Ω) (hv := hv) (hπ := hπ) k
  obtain ⟨φ, -, -, hφ, -⟩ := exists_frobenius (Ω := Ω) hv hm
  have : IsCyclic (unramExt Ω v m ≃ₐ[K] unramExt Ω v m) := ⟨φ, hφ⟩
  have e : (unramExt Ω v m ≃ₐ[K] unramExt Ω v m) ≃* Multiplicative (ZMod m) :=
    mulEquivOfCyclicCardEq (hcU.trans (Nat.card_zmod m).symm)
  exact ⟨(MulEquiv.ofBijective _ hb).trans (Θ.prodCongr e)⟩

/-! ### The statement -/

/-- **The extensions of Lubin and Tate** (`nt.local-fields.lubin-tate.proof`), parts (a) to (d), for
`f = πX + X^q` and `n ≥ 1`. In the module `𝔪 Ω hv hπ` the product `u • x` is the value `[u](x)` of
the series, see `LubinTateClosure.conv_smul`. The last line is the closing remark that `K_2` is not
contained in any `K_{π,n}`. -/
theorem lubinTate (hv : IsLocalField v) {π : 𝒪 v} (hπ : IsUnif v (π : K)) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] [Algebra.IsAlgebraic K Ω] (n : ℕ) (hn : 1 ≤ n) :
    -- (a)
    (Nat.card (Λ Ω hv hπ n) = resCard v ^ n ∧
      Nonempty (Λ Ω hv hπ n ≃ₗ[𝒪 v] 𝒪 v ⧸ 𝔭 v ^ n)) ∧
    -- (b)
    (IsGalois K (KΛ Ω hv hπ n) ∧
      (∃ _ : FiniteDimensional K (KΛ Ω hv hπ n), IsTotallyRamified (KΛ Ω hv hπ n) hv ∧
        finrank K (KΛ Ω hv hπ n) = resCard v ^ (n - 1) * (resCard v - 1)) ∧
      ∃ Θ : (KΛ Ω hv hπ n ≃ₐ[K] KΛ Ω hv hπ n) ≃* (𝒪 v ⧸ 𝔭 v ^ n)ˣ,
        ∀ σ : KΛ Ω hv hπ n ≃ₐ[K] KΛ Ω hv hπ n,
          (∃ u : (𝒪 v)ˣ, Ideal.Quotient.mk _ (u : 𝒪 v) = (Θ σ : 𝒪 v ⧸ 𝔭 v ^ n)) ∧
          ∀ u : 𝒪 v, Ideal.Quotient.mk _ u = (Θ σ : 𝒪 v ⧸ 𝔭 v ^ n) →
            ∀ (x : 𝔪 Ω hv hπ) (hx : x ∈ Λ Ω hv hπ n),
              (σ ⟨x.coe, IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩⟩ : Ω) = (u • x).coe) ∧
    -- (c)
    ((∀ l ∈ Λ Ω hv hπ n, π ^ (n - 1) • l ≠ 0 → KΛ Ω hv hπ n = K⟮l.coe⟯ ∧
        ∃ (_ : FiniteDimensional K (KΛ Ω hv hπ n)) (hl : l.coe ∈ KΛ Ω hv hπ n),
          IsUnif (extVal (KΛ Ω hv hπ n) hv) ⟨l.coe, hl⟩ ∧
          Algebra.norm K (-(⟨l.coe, hl⟩ : KΛ Ω hv hπ n)) = π) ∧
      ∃ y : KΛ Ω hv hπ n, Algebra.norm K y = π) ∧
    -- (d)
    (∀ m : ℕ, 1 ≤ m → IsGalois K ↑(KΛ Ω hv hπ n ⊔ unramExt Ω v m) ∧
      Nonempty ((↑(KΛ Ω hv hπ n ⊔ unramExt Ω v m) ≃ₐ[K] ↑(KΛ Ω hv hπ n ⊔ unramExt Ω v m)) ≃*
        (𝒪 v ⧸ 𝔭 v ^ n)ˣ × Multiplicative (ZMod m))) ∧
    ¬ unramExt Ω v 2 ≤ KΛ Ω hv hπ n := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨l, h1, h2⟩ := exists_point Ω hv hπ k
  obtain ⟨hfin, hdeg, htot, hl, -, hN⟩ := field_props h1 h2
  obtain ⟨e, -⟩ := exists_equiv h1 h2
  obtain ⟨Θ, hΘ⟩ := exists_galEquiv (Ω := Ω) (hv := hv) (hπ := hπ) k
  refine ⟨⟨card_Λ _, ⟨e.symm⟩⟩, ⟨isGalois _, ⟨hfin, htot, hdeg⟩, Θ, fun σ => ⟨?_, hΘ σ⟩⟩,
    ⟨fun l' h1' h2' => ?_, _, hN⟩, fun m hm => compositum k hm, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (Θ σ : 𝒪 v ⧸ 𝔭 v ^ (k + 1))
    have hu : IsUnit a := (isUnit_iff_not_mem v).2 fun h => by
      have h3 := ((Θ σ).isUnit.map (Ideal.Quotient.factor (Ideal.pow_le_self (Nat.succ_ne_zero k) :
        𝔭 v ^ (k + 1) ≤ 𝔭 v))).ne_zero
      rw [← ha] at h3
      exact h3 ((red_eq_zero v).2 h)
    exact ⟨hu.unit, ha⟩
  · have h3 : l' ∉ Λ Ω hv hπ k := fun h => h2' (mem_Λ.1 h)
    obtain ⟨f, -, -, hl', h4, h5⟩ := field_props h1' h3
    exact ⟨KΛ_eq h1' h3, f, hl', h4, h5⟩
  · have h3 := (unramExt_le_iff hv two_pos _).1 h
    rw [show resDeg (KΛ Ω hv hπ (k + 1)) hv = 1 from htot] at h3
    omega

end Arche.Lessons.LocalFields.LubinTate
