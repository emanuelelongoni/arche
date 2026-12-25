import Arche.Lessons.Next.N1Circle.Ideals

/-!
# With all half angles nothing is irreducible

The proof of `ring.circle.half-angles`. The rings `T_k` and `T_∞` are rings of functions on the real
line.
-/

namespace Arche.Lessons.Next.N1Circle.HalfAngles

open scoped Polynomial LaurentPolynomial ComplexConjugate
open Polynomial hiding C map_ne_zero
open LaurentPolynomial

noncomputable section

/-! ## Doubling: `f(u)` becomes `f(v²)` -/

/-- The map `n ↦ 2n`. -/
def two : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

theorem two_injective : Function.Injective two := mul_right_injective₀ (two_ne_zero (α := ℤ))

/-- `∑ cⱼ uʲ ↦ ∑ cⱼ v²ʲ`. -/
def dblA : A →+* A := AddMonoidAlgebra.mapDomainRingHom ℂ two

theorem dblA_coeff (f : A) : (dblA f).coeff = f.coeff.mapDomain two := rfl

theorem dblA_even (f : A) (j : ℤ) : (dblA f).coeff (2 * j) = f.coeff j := by
  rw [dblA_coeff]
  exact Finsupp.mapDomain_apply_of_injective two_injective f.coeff j

theorem dblA_odd (f : A) {k : ℤ} (h : ¬ ∃ j, k = 2 * j) : (dblA f).coeff k = 0 := by
  rw [dblA_coeff]
  exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩

theorem dblA_C (c : ℂ) : dblA (C c) = C c := by
  change AddMonoidAlgebra.mapDomain two (AddMonoidAlgebra.single 0 c) = _
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]
  rfl

theorem dblA_T (n : ℤ) : dblA (T n) = T (2 * n) := by
  change AddMonoidAlgebra.mapDomain two (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem dblA_mem (f : Trig) : dblA f ∈ Trig := by
  intro k
  by_cases h : ∃ j, k = 2 * j
  · obtain ⟨j, rfl⟩ := h
    rw [← mul_neg, dblA_even, dblA_even, mem_trig.mp f.2]
  · rw [dblA_odd _ h, dblA_odd _ fun ⟨j, hj⟩ => h ⟨-j, by omega⟩, map_zero]

/-- The function `f(v²)` in `T`, for `f` in `T`. -/
def dbl : Trig →+* Trig :=
  (dblA.comp Trig.val.toRingHom).codRestrict Trig.toSubring fun f => dblA_mem f

theorem dbl_coe (f : Trig) : ((dbl f : Trig) : A) = dblA f := rfl

theorem dbl_ne {f : Trig} (hf : f ≠ 0) : dbl f ≠ 0 := by
  intro h
  refine hf (Subtype.ext (LaurentPolynomial.ext fun j => ?_))
  rw [← dblA_even, ← dbl_coe, h]
  rfl

/-- Step 1. The degree of `f(v²)` is twice as large. -/
theorem deg_dbl {f : Trig} (hf : f ≠ 0) : deg (dbl f : Trig) = 2 * deg f := by
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    have h1 := Finsupp.mem_support_iff.mp hk
    rw [dbl_coe] at h1
    by_cases h : ∃ j, k = 2 * j
    · obtain ⟨j, rfl⟩ := h
      rw [dblA_even] at h1
      have := le_deg h1
      omega
    · exact absurd (dblA_odd _ h) h1
  · have h1 := coeff_deg f.2 (coe_ne hf)
    rw [← dblA_even, ← dbl_coe] at h1
    have := le_deg h1
    omega

/-- The value of `f(v²)` at `b` is `f(b²)`. -/
theorem ev_dbl {b : ℂ} (hb : b ≠ 0) (f : A) : ev b hb (dblA f) = ev (b ^ 2) (pow_ne_zero 2 hb) f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T n c =>
    rw [map_mul, map_mul, dblA_C, dblA_T, ev_C, ev_T, map_mul, ev_C, ev_T, zpow_mul]
    norm_cast

theorem val_dbl (t : ℝ) (f : Trig) : val t (dbl f : Trig) = val (2 * t) f := by
  rw [dbl_coe, val, ev_dbl, val]
  congr 2
  rw [← Complex.exp_natCast_mul]
  push_cast
  ring_nf

/-- Step 3. If `f(u)` has the order `m` at `b²`, then `f(v²)` has the order `m` at `b`, because
`v² - b² = (v - b)(v + b)` and `b ≠ -b`. -/
theorem ord_dbl {b : ℂ} (hb : b ≠ 0) {f : Trig} (hf : f ≠ 0) :
    ord b (dbl f : Trig) = ord (b ^ 2) f := by
  have ha : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  obtain ⟨h, e⟩ := (pow_dvd_iff ha (coe_ne hf) _).mpr le_rfl
  set m := ord (b ^ 2) (f : A) with hm
  have h0 : h ≠ 0 := by
    rintro rfl
    exact coe_ne hf (by rw [e, mul_zero])
  -- `h(b²) ≠ 0`
  have hv : ev (b ^ 2) ha h ≠ 0 := by
    intro hz
    obtain ⟨g, rfl⟩ := (linear_dvd_iff ha h).mpr hz
    have : (T 1 - C (b ^ 2) : A) ^ (m + 1) ∣ f := ⟨g, by rw [e]; ring⟩
    rw [pow_dvd_iff ha (coe_ne hf), ← hm] at this
    omega
  have hs : dblA (T 1 - C (b ^ 2)) = (T 1 - C b) * (T 1 - C (-b)) := by
    have h2 : (T 1 : A) * T 1 = T (2 * 1) := by rw [← T_add]; rfl
    rw [map_sub, dblA_T, dblA_C, ← h2, map_neg, map_pow]
    ring
  have hd : ((dbl f : Trig) : A) = (T 1 - C b) ^ m * ((T 1 - C (-b)) ^ m * dblA h) := by
    rw [dbl_coe, e, map_mul, map_pow, hs, mul_pow, mul_assoc]
  have hrest : ev b hb ((T 1 - C (-b)) ^ m * dblA h) ≠ 0 := by
    rw [map_mul, map_pow, map_sub, ev_T, ev_C, ev_dbl, zpow_one, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero (pow_ne_zero m (mul_ne_zero two_ne_zero hb)) hv
  have hd0 := coe_ne (dbl_ne hf)
  refine eq_of_forall_le_iff fun n => ?_
  rw [← pow_dvd_iff hb hd0, hd]
  constructor
  · intro dvd
    by_contra hlt
    obtain ⟨g, hg⟩ := (pow_dvd_pow (T 1 - C b : A) (show m + 1 ≤ n by omega)).trans dvd
    rw [pow_succ, mul_assoc] at hg
    have := mul_left_cancel₀ (pow_ne_zero m (linear_prime hb).ne_zero) hg
    exact hrest ((linear_dvd_iff hb _).mp ⟨g, this⟩)
  · exact fun hn => (pow_dvd_pow _ hn).mul_right _

/-! ## Lists of zeros in `T_k` and in `T_{k+1}` -/

/-- `E` contains each `b` as often as `D` contains `b²`. -/
def Doubled (D E : Multiset ℂ) : Prop := ∀ b, b ≠ 0 → E.count b = D.count (b ^ 2)

/-- Step 3. The list in `T_{k+1}` has twice as many points on the circle: the two roots `b`, `-b` of
`a` lie on the circle if and only if `a` does. -/
theorem card_doubled {D : Multiset ℂ} (hD : 0 ∉ D) : ∀ {E : Multiset ℂ}, 0 ∉ E → Doubled D E →
    (circ E).card = 2 * (circ D).card := by
  -- a square root of each number
  have root (a : ℂ) : ∃ b, b ^ 2 = a := IsAlgClosed.exists_pow_nat_eq a two_pos
  choose r hr using root
  let pairs (D : Multiset ℂ) : Multiset ℂ := D.bind fun a => {r a, -r a}
  have r0 {a : ℂ} (ha : a ≠ 0) : r a ≠ 0 := fun h => ha (by rw [← hr a, h]; norm_num)
  have count_pair {a b : ℂ} (ha : a ≠ 0) :
      ({r a, -r a} : Multiset ℂ).count b = if b ^ 2 = a then 1 else 0 := by
    have ne : r a ≠ -r a := fun h => r0 ha (self_eq_neg.mp h)
    rw [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    have : b ^ 2 = a ↔ b = r a ∨ b = -r a := by
      nth_rw 1 [← hr a]
      exact sq_eq_sq_iff_eq_or_eq_neg
    simp only [this]
    by_cases h1 : b = r a
    · subst h1
      simp [ne]
    · simp [h1]
  have count_pairs (D : Multiset ℂ) (hD : 0 ∉ D) (b : ℂ) :
      (pairs D).count b = D.count (b ^ 2) := by
    induction D using Multiset.induction_on with
    | empty => simp [pairs]
    | cons a D ih =>
      simp only [Multiset.mem_cons, not_or] at hD
      have : pairs (a ::ₘ D) = {r a, -r a} + pairs D := Multiset.cons_bind _ _ _
      rw [this, Multiset.count_add, ih hD.2, count_pair (Ne.symm hD.1), Multiset.count_cons, add_comm]
  have card_pairs (D : Multiset ℂ) : (circ (pairs D)).card = 2 * (circ D).card := by
    induction D using Multiset.induction_on with
    | empty => simp [pairs, circ]
    | cons a D ih =>
      have : pairs (a ::ₘ D) = {r a, -r a} + pairs D := Multiset.cons_bind _ _ _
      have hn : ‖r a‖ = 1 ↔ ‖a‖ = 1 := by
        nth_rw 2 [← hr a]
        rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
      rw [this, circ_add, Multiset.card_add, ih]
      by_cases h : ‖a‖ = 1
      · have h1 : circ {r a, -r a} = {r a, -r a} :=
          Multiset.filter_eq_self.mpr (by simp [hn.mpr h])
        have h2 : circ (a ::ₘ D) = a ::ₘ circ D := Multiset.filter_cons_of_pos _ h
        rw [h1, h2, Multiset.card_cons, Multiset.card_pair]
        ring
      · have h1 : circ {r a, -r a} = 0 :=
          Multiset.filter_eq_nil.mpr (by simp [mt hn.mp h])
        have h2 : circ (a ::ₘ D) = circ D := Multiset.filter_cons_of_neg _ h
        rw [h1, h2, Multiset.card_zero, zero_add]
  intro E hE h
  have : E = pairs D := by
    ext b
    by_cases hb : b = 0
    · rw [hb, Multiset.count_eq_zero_of_notMem hE, count_pairs D hD, zero_pow two_ne_zero,
        Multiset.count_eq_zero_of_notMem hD]
    · rw [h b hb, count_pairs D hD]
  rw [this, card_pairs]

/-- Step 3. The list `D` of the common zeros of finitely many functions of `T_k`, and the list `E` of
their common zeros in `T_{k+1}`. -/
theorem common_zeros (s : Finset Trig) : (∀ f ∈ s, f = 0) ∨ ∃ D E, Symm D ∧ Symm E ∧ Doubled D E ∧
    Ideal.span (s : Set Trig) = Ideals.I D ∧ Ideal.span (dbl '' s) = Ideals.I E := by
  classical
  have single {f : Trig} (hf : f ≠ 0) : Doubled (zeros f) (zeros (dbl f)) := fun b hb => by
    rw [count_zeros (dbl_ne hf) hb, count_zeros hf (pow_ne_zero 2 hb), ord_dbl hb hf]
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert f s _ ih =>
    have span1 : Ideal.span ((insert f s : Finset Trig) : Set Trig) =
        Ideal.span {f} ⊔ Ideal.span (s : Set Trig) := by
      rw [Finset.coe_insert, Ideal.span_insert]
    have span2 : Ideal.span (dbl '' ((insert f s : Finset Trig) : Set Trig)) =
        Ideal.span {dbl f} ⊔ Ideal.span (dbl '' s) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
    rw [span1, span2]
    by_cases hf : f = 0
    · subst hf
      rcases ih with ih | ih
      · exact Or.inl (by simpa using ih)
      · exact Or.inr (by simpa using ih)
    refine Or.inr ?_
    rw [Ideals.span_eq_I hf, Ideals.span_eq_I (dbl_ne hf)]
    rcases ih with ih | ⟨D, E, hD, hE, h, e1, e2⟩
    · refine ⟨_, _, zeros_symm hf, zeros_symm (dbl_ne hf), single hf, ?_, ?_⟩
      · rw [sup_eq_left, Ideal.span_le]
        intro g hg
        rw [ih g hg]
        exact Ideal.zero_mem _
      · rw [sup_eq_left, Ideal.span_le]
        rintro _ ⟨g, hg, rfl⟩
        rw [ih g hg, map_zero]
        exact Ideal.zero_mem _
    · refine ⟨zeros f ∩ D, zeros (dbl f) ∩ E, (zeros_symm hf).inter hD,
        (zeros_symm (dbl_ne hf)).inter hE, fun b hb => ?_, ?_, ?_⟩
      · rw [Multiset.count_inter, Multiset.count_inter, single hf b hb, h b hb]
      · rw [e1, Ideals.I_sup (zeros_symm hf) hD]
      · rw [e2, Ideals.I_sup (zeros_symm (dbl_ne hf)) hE]

/-- Step 3. Finitely many functions of `T_k` generate an ideal of `T_{k+1}` with a single
generator. -/
theorem dbl_principal (s : Finset Trig) : ∃ d, Ideal.span (dbl '' s) = Ideal.span {d} := by
  rcases common_zeros s with h | ⟨D, E, hD, hE, h, -, e⟩
  · refine ⟨0, ?_⟩
    rw [Ideal.span_singleton_zero, Ideal.span_eq_bot]
    rintro _ ⟨g, hg, rfl⟩
    rw [h g hg, map_zero]
  · obtain ⟨-, -, -, -, -, d, -⟩ := Ideals.ideals
    rw [e]
    refine (d E hE).mpr ?_
    change Even (circ E).card
    rw [card_doubled hD.zero hE.zero h]
    exact even_two_mul _

/-! ## Step 1: the rings `T_k` and `T_∞` -/

/-- The function `t ↦ f(t/2ᵏ)` for `f` in `T`. -/
def fn (k : ℕ) : Trig →+* (ℝ → ℂ) :=
  RingHom.pi fun t => (val (t / 2 ^ k)).comp Trig.val.toRingHom

theorem fn_apply (k : ℕ) (f : Trig) (t : ℝ) : fn k f t = val (t / 2 ^ k) f := rfl

/-- The ring `T_k` of the functions `t ↦ f(t/2ᵏ)` with `f` in `T`. -/
def Tk (k : ℕ) : Subring (ℝ → ℂ) := (fn k).range

/-- An element of `T_k` lies in `T_{k+1}`. -/
theorem fn_dbl (k : ℕ) (f : Trig) : fn (k + 1) (dbl f) = fn k f := by
  ext t
  rw [fn_apply, fn_apply, val_dbl]
  congr 2
  field_simp
  ring

theorem Tk_succ (k : ℕ) : Tk k ≤ Tk (k + 1) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨dbl f, fn_dbl k f⟩

theorem Tk_mono : Monotone Tk := monotone_nat_of_le_succ Tk_succ

/-- The union `T_∞`. -/
def Tinf : Subring (ℝ → ℂ) := ⨆ k, Tk k

theorem coe_Tinf : (Tinf : Set (ℝ → ℂ)) = ⋃ k, (Tk k : Set (ℝ → ℂ)) :=
  Subring.coe_iSup_of_directed Tk_mono.directed_le

/-- The map `T → T_∞` that sends `f` to `t ↦ f(t/2ᵏ)`. -/
def inn (k : ℕ) : Trig →+* Tinf :=
  (fn k).codRestrict Tinf fun f => (le_iSup Tk k) ⟨f, rfl⟩

theorem inn_apply (k : ℕ) (f : Trig) (t : ℝ) : (inn k f).1 t = val (t / 2 ^ k) f := rfl

theorem inn_dbl (k : ℕ) (f : Trig) : inn (k + 1) (dbl f) = inn k f := Subtype.ext (fn_dbl k f)

theorem inn_injective (k : ℕ) : Function.Injective (inn k) := fun f g h => trig_ext fun t => by
  have := congrFun (congrArg Subtype.val h) (t * 2 ^ k)
  rwa [inn_apply, inn_apply, mul_div_cancel_right₀ _ (by positivity)] at this

theorem exists_inn_le {k l : ℕ} (h : k ≤ l) (f : Trig) : ∃ g, inn l g = inn k f := by
  obtain ⟨g, hg⟩ := Tk_mono h ⟨f, rfl⟩
  exact ⟨g, Subtype.ext hg⟩

theorem exists_inn (x : Tinf) : ∃ k f, inn k f = x := by
  have h : (x : ℝ → ℂ) ∈ (Tinf : Set (ℝ → ℂ)) := x.2
  rw [coe_Tinf, Set.mem_iUnion] at h
  obtain ⟨k, f, hf⟩ := h
  exact ⟨k, f, Subtype.ext hf⟩

/-- Step 1. Any two elements of `T_∞` lie in a common `T_k`. -/
theorem exists_common (x y : Tinf) : ∃ k f g, inn k f = x ∧ inn k g = y := by
  obtain ⟨k, f, rfl⟩ := exists_inn x
  obtain ⟨l, g, rfl⟩ := exists_inn y
  obtain ⟨f', hf⟩ := exists_inn_le (le_max_left k l) f
  obtain ⟨g', hg⟩ := exists_inn_le (le_max_right k l) g
  exact ⟨max k l, f', g', hf, hg⟩

/-- Finitely many elements of `T_∞` lie in a common `T_k`. -/
theorem exists_common_finset (s : Finset Tinf) :
    ∃ (k : ℕ) (s' : Finset Trig), inn k '' (s' : Set Trig) = s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, ∅, by simp⟩
  | insert x s _ ih =>
    obtain ⟨k, s', hs⟩ := ih
    obtain ⟨l, f, rfl⟩ := exists_inn x
    obtain ⟨f', hf⟩ := exists_inn_le (le_max_left l k) f
    choose φ hφ using exists_inn_le (le_max_right l k)
    refine ⟨max l k, insert f' (s'.image φ), ?_⟩
    rw [Finset.coe_insert, Finset.coe_insert, Set.image_insert_eq, hf, Finset.coe_image,
      Set.image_image, ← hs]
    simp only [hφ]

/-- Step 1. `T_∞` is an integral domain. -/
instance : IsDomain Tinf :=
  have : NoZeroDivisors Tinf := ⟨fun {x y} h => by
    obtain ⟨k, f, g, rfl, rfl⟩ := exists_common x y
    rw [← map_mul, map_eq_zero_iff _ (inn_injective k), mul_eq_zero] at h
    exact h.imp (fun h => by rw [h, map_zero]) fun h => by rw [h, map_zero]⟩
  have : Nontrivial Tinf := ⟨0, 1, fun h =>
    zero_ne_one (congrFun (congrArg Subtype.val h) (0 : ℝ))⟩
  NoZeroDivisors.to_isDomain _

/-- Step 1. A unit of `T_∞` is a unit of `T_k`. -/
theorem isUnit_inn (k : ℕ) (f : Trig) : IsUnit (inn k f) ↔ IsUnit f := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨l, f', g, hf, rfl⟩ := exists_common (inn k f) y
  rw [← hf, ← map_mul, ← map_one (inn l)] at hy
  -- `f'` is a constant, and so is `f`
  obtain ⟨r, hr, rfl⟩ := (Degree.unit_iff f').mp (IsUnit.of_mul_eq_one g (inn_injective l hy))
  refine (Degree.unit_iff f).mpr ⟨r, hr, inn_injective k ?_⟩
  rw [← hf]
  refine Subtype.ext (funext fun t => ?_)
  rw [inn_apply, inn_apply, algebraMap_coe, val_C, val_C]

/-- Step 1. The units of `T_∞` are the constants other than `0`. -/
theorem isUnit_iff_const (x : Tinf) : IsUnit x ↔ ∃ r : ℝ, r ≠ 0 ∧ ∀ t, x.1 t = r := by
  obtain ⟨k, f, rfl⟩ := exists_inn x
  rw [isUnit_inn, Degree.unit_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, fun t => by rw [inn_apply, algebraMap_coe, val_C]⟩
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, inn_injective k (Subtype.ext (funext fun t => ?_))⟩
    rw [h, inn_apply, algebraMap_coe, val_C]

/-! ## Step 2: no element is irreducible -/

theorem not_irreducible (x : Tinf) : ¬ Irreducible x := by
  intro hx
  obtain ⟨k, f, rfl⟩ := exists_inn x
  have hf : f ≠ 0 := by
    rintro rfl
    exact hx.ne_zero (map_zero _)
  have hu : ¬ IsUnit f := mt (isUnit_inn k f).mpr hx.not_isUnit
  have hn : deg f ≠ 0 := mt (Degree.unit_iff_deg hf).mpr hu
  -- in `T_{k+1}` the degree is at least `2`, so `f` splits there
  have hd : ¬ Irreducible (dbl f) := by
    rw [Primes.primes.1, deg_dbl hf]
    omega
  have hu' : ¬ IsUnit (dbl f) := by
    rw [Degree.unit_iff_deg (dbl_ne hf), deg_dbl hf]
    omega
  obtain ⟨g, h, e, hg, hh⟩ : ∃ g h, dbl f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
    by_contra no
    push Not at no
    exact hd ⟨hu', fun a b e => or_iff_not_imp_left.mpr (no a b e)⟩
  have e' : inn k f = inn (k + 1) g * inn (k + 1) h := by rw [← inn_dbl, e, map_mul]
  exact (hx.isUnit_or_isUnit e').elim (mt (isUnit_inn _ g).mp hg) (mt (isUnit_inn _ h).mp hh)

/-! ## Step 3: finitely generated ideals -/

theorem finite_principal (s : Finset Tinf) :
    ∃ d, Ideal.span (s : Set Tinf) = Ideal.span {d} := by
  obtain ⟨k, s', hs⟩ := exists_common_finset s
  obtain ⟨d, hd⟩ := dbl_principal s'
  refine ⟨inn (k + 1) d, ?_⟩
  have h := congrArg (Ideal.map (inn (k + 1))) hd
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_image] at h
  simp only [inn_dbl] at h
  rwa [hs] at h

/-- If `(x, y) = (d)`, then `d` is a greatest common divisor. -/
theorem exists_gcd (x y : Tinf) : ∃ d, d ∣ x ∧ d ∣ y ∧ ∀ e, e ∣ x → e ∣ y → e ∣ d := by
  classical
  obtain ⟨d, hd⟩ := finite_principal {x, y}
  rw [Finset.coe_pair] at hd
  refine ⟨d, ?_, ?_, fun e hx hy => ?_⟩
  · rw [← Ideal.mem_span_singleton, ← hd]
    exact Ideal.subset_span (by simp)
  · rw [← Ideal.mem_span_singleton, ← hd]
    exact Ideal.subset_span (by simp)
  · rw [← Ideal.span_singleton_le_span_singleton, ← hd, Ideal.span_le]
    rintro z (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr hx
    · exact Ideal.mem_span_singleton.mpr hy

/-! ## Step 4: an ideal without a single generator -/

/-- The function `sin (t/2ᵏ)`. -/
def sinHalf (k : ℕ) : Tinf := inn k (sin 1)

theorem sinHalf_apply (k : ℕ) (t : ℝ) : (sinHalf k).1 t = (Real.sin (t / 2 ^ k) : ℝ) := by
  rw [sinHalf, inn_apply, val_sin, Int.cast_one, one_mul]

/-- `sin 2x = 2 sin x cos x`. -/
theorem sinHalf_succ (k : ℕ) : sinHalf (k + 1) ∣ sinHalf k := by
  refine ⟨inn (k + 1) (2 * cos 1), ?_⟩
  have h : dbl (sin 1) = sin 1 * (2 * cos 1) := by
    rw [mul_left_comm, ← mul_assoc, ← Degree.sin_two]
    refine trig_ext fun t => ?_
    rw [val_dbl, val_sin, val_sin]
    push_cast
    ring_nf
  rw [sinHalf, sinHalf, ← map_mul, ← h, inn_dbl]

theorem sinHalf_dvd {k l : ℕ} (h : k ≤ l) : sinHalf l ∣ sinHalf k := by
  induction l, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ l _ ih => exact (sinHalf_succ l).trans ih

/-- An element of the ideal `J` is a combination of `sin t, …, sin (t/2ᵏ)` for some `k`, so it is a
multiple of `sin (t/2ᵏ)`. -/
theorem dvd_of_mem {d : Tinf} (hd : d ∈ Ideal.span (Set.range sinHalf)) : ∃ k, sinHalf k ∣ d := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    exact ⟨k, dvd_rfl⟩
  | zero => exact ⟨0, dvd_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    exact ⟨max k l, dvd_add ((sinHalf_dvd (le_max_left k l)).trans hk)
      ((sinHalf_dvd (le_max_right k l)).trans hl)⟩
  | smul a x _ hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, hk.mul_left a⟩

theorem not_principal : ¬ ∃ d, Ideal.span (Set.range sinHalf) = Ideal.span {d} := by
  rintro ⟨d, hd⟩
  obtain ⟨k, hk⟩ := dvd_of_mem (hd ▸ Ideal.mem_span_singleton_self d)
  have h1 : d ∣ sinHalf (k + 1) := by
    rw [← Ideal.mem_span_singleton, ← hd]
    exact Ideal.subset_span ⟨k + 1, rfl⟩
  obtain ⟨g, hg⟩ := hk.trans h1
  -- the values at `t = 2ᵏ π`
  have h2 := congrFun (congrArg Subtype.val hg) (2 ^ k * Real.pi)
  change (sinHalf (k + 1)).1 _ = (sinHalf k).1 _ * g.1 _ at h2
  rw [sinHalf_apply, sinHalf_apply, mul_div_cancel_left₀ _ (by positivity), Real.sin_pi,
    show 2 ^ k * Real.pi / 2 ^ (k + 1) = Real.pi / 2 by field_simp; ring, Real.sin_pi_div_two] at h2
  simp at h2

/-- `ring.circle.half-angles`, all parts. -/
theorem halfAngles :
    -- the rings `T_k`, their union, and its units
    ((∀ (k : ℕ) (φ : ℝ → ℂ), φ ∈ Tk k ↔ ∃ f : Trig, ∀ t, φ t = val (t / 2 ^ k) f) ∧
      (∀ k, Tk k ≤ Tk (k + 1)) ∧ (Tinf : Set (ℝ → ℂ)) = ⋃ k, (Tk k : Set (ℝ → ℂ)) ∧
      IsDomain Tinf ∧ ∀ x : Tinf, IsUnit x ↔ ∃ r : ℝ, r ≠ 0 ∧ ∀ t, x.1 t = r) ∧
    -- (a)
    ((∀ x : Tinf, ¬ Irreducible x) ∧ ∀ x : Tinf, x ≠ 0 → ¬ IsUnit x →
      ¬ ∃ s : Multiset Tinf, (∀ q ∈ s, Irreducible q) ∧ s.prod = x) ∧
    -- (b)
    ((∀ s : Finset Tinf, ∃ d, Ideal.span (s : Set Tinf) = Ideal.span {d}) ∧
      ∀ x y : Tinf, ∃ d, d ∣ x ∧ d ∣ y ∧ ∀ e, e ∣ x → e ∣ y → e ∣ d) ∧
    -- (c)
    ((∀ k t, (sinHalf k).1 t = (Real.sin (t / 2 ^ k) : ℝ)) ∧
      ¬ ∃ d, Ideal.span (Set.range sinHalf) = Ideal.span {d}) := by
  refine ⟨⟨fun k φ => ⟨?_, ?_⟩, Tk_succ, coe_Tinf, inferInstance, isUnit_iff_const⟩,
    ⟨not_irreducible, fun x _ hu => ?_⟩, ⟨finite_principal, exists_gcd⟩,
    sinHalf_apply, not_principal⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (funext hf).symm⟩
  · rintro ⟨s, hs, rfl⟩
    rcases s.empty_or_exists_mem with rfl | ⟨q, hq⟩
    · simp at hu
    · exact not_irreducible q (hs q hq)

end

end Arche.Lessons.Next.N1Circle.HalfAngles
