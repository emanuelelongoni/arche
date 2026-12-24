import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.HahnSeries.Valuation
import Arche.Lessons.LocalFields.Hensel
import Arche.Lessons.LocalFields.Extension
import Arche.Lessons.LocalFields.Shared

/-!
# All local fields

In characteristic `0` a local field is a finite extension of `ℚ_p`; in characteristic `p` it is a
field of Laurent series over a finite field.
-/

namespace Arche.Lessons.LocalFields.Classification

open Basic Hensel Expansion Shared Module

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-! ### Step 1: the field of `p`-adic numbers in `K` -/

section Zero
variable [CharZero K] (hv : IsLocalField v)
include hv

/-- `e = v(p)` is a positive integer. -/
lemma val_p : ∃ e : ℕ, 0 < e ∧ v (resChar v : K) = ((e : ℤ) : WithTop ℤ) := by
  have h0 : (resChar v : K) ≠ 0 := by exact_mod_cast hv.prime_resChar.ne_zero
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have h1 : ((resChar v : ℕ) : 𝒪 v) ∈ 𝔭 v := by
    rw [← red_eq_zero, map_natCast, CharP.cast_eq_zero]
  rw [mem_𝔭, Subring.coe_natCast, le_iff_ord v h0] at h1
  exact ⟨(ord v (resChar v : K)).toNat, by omega, by
    rw [← coe_ord v h0, Int.toNat_of_nonneg (by omega)]⟩

omit [CharZero K] hv in
/-- An integer that is not divisible by `p` has the value `0`. -/
lemma val_int {a : ℤ} (ha : ¬ (resChar v : ℤ) ∣ a) : v (a : K) = 0 := by
  have : CharP (Res v) (resChar v) := ringChar.charP _
  have h : (a : 𝒪 v) ∉ 𝔭 v := by
    rwa [← red_eq_zero, map_intCast, CharP.intCast_eq_zero_iff _ (resChar v)]
  simpa using (not_mem_𝔭 v).1 h

variable [hp : Fact (resChar v).Prime]

omit hv in
/-- `v(x) = e v_p(x)` for rational numbers `x ≠ 0`. -/
lemma ord_rat {r : ℚ} (hr : r ≠ 0) :
    ord v (r : K) = ord v (resChar v : K) * ord (vp (resChar v)) (r : ℚ_[resChar v]) := by
  have hpK : (resChar v : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpQ : (resChar v : ℚ_[resChar v]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- first for integers, `a = p^n b` with `p ∤ b`
  have int (a : ℤ) (ha : a ≠ 0) :
      ord v (a : K) = ord v (resChar v : K) * ord (vp (resChar v)) (a : ℚ_[resChar v]) := by
    obtain ⟨b, e, hb⟩ := (Int.finiteMultiplicity_iff.2 ⟨by simpa using hp.out.ne_one, ha⟩ :
      FiniteMultiplicity (resChar v : ℤ) a).exists_eq_pow_mul_and_not_dvd
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have vb : ord (vp (resChar v)) (b : ℚ_[resChar v]) = 0 := by
      apply ord_eq
      rw [vp_apply (by exact_mod_cast hb0), Padic.valuation_intCast]
      simp [padicValInt.eq_zero_of_not_dvd hb]
    rw [e]
    push_cast
    rw [ord_mul v (pow_ne_zero _ hpK) (by exact_mod_cast hb0), ord_pow v hpK,
      ord_eq v (m := 0) (val_int hb),
      ord_mul _ (pow_ne_zero _ hpQ) (by exact_mod_cast hb0), ord_pow _ hpQ, vb, vp_p.ord_eq_one]
    ring
  have hn : r.num ≠ 0 := Rat.num_ne_zero.2 hr
  have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have e : (r : K) = (r.num : K) / ((r.den : ℤ) : K) := by rw [Rat.cast_def]; norm_cast
  have e' : (r : ℚ_[resChar v]) = (r.num : ℚ_[resChar v]) / ((r.den : ℤ) : ℚ_[resChar v]) := by
    rw [Rat.cast_def]; norm_cast
  rw [e, e', ord_div v (by exact_mod_cast hn) (by exact_mod_cast hd),
    ord_div _ (by exact_mod_cast hn) (by exact_mod_cast hd), int _ hn, int _ hd]
  ring

/-- A sequence of rational numbers that tends to `0` in `ℚ_p` tends to `0` in `K`. -/
lemma toInf_rat {s : ℕ → ℚ} (h : ToInf fun n => vp (resChar v) (s n : ℚ_[resChar v])) :
    ToInf fun n => v (s n : K) := fun m => by
  obtain ⟨N, hN⟩ := h (max m 0)
  refine ⟨N, fun n hn => ?_⟩
  by_cases h0 : s n = 0
  · simp [h0]
  obtain ⟨e, he, hp⟩ := val_p hv
  have h1 := (le_iff_ord _ (by exact_mod_cast h0)).1 (hN n hn)
  have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
  rw [le_iff_ord v (by exact_mod_cast h0), ord_rat h0, ord_eq v hp]
  have := le_max_left m 0
  have := le_max_right m 0
  nlinarith

omit [CharZero K] hv in
/-- Every `p`-adic number is a limit of rational numbers. -/
lemma exists_rat (x : ℚ_[resChar v]) :
    ∃ s : ℕ → ℚ, Conv (vp (resChar v)) (fun n => (s n : ℚ_[resChar v])) x := by
  have (n : ℕ) : ∃ r : ℚ, ((n : ℤ) : WithTop ℤ) ≤ vp (resChar v) (x - r) := by
    obtain ⟨r, hr⟩ := Padic.rat_dense (resChar v) x
      (zpow_pos (by exact_mod_cast hp.out.pos : (0 : ℝ) < resChar v) (-(n : ℤ)))
    exact ⟨r, le_vp_iff.2 hr.le⟩
  choose s hs using this
  exact ⟨s, toInf_of_le hs⟩

/-- Such a sequence converges in `K`. -/
lemma exists_image (x : ℚ_[resChar v]) :
    ∃ y : K, ∀ s : ℕ → ℚ, Conv (vp (resChar v)) (fun n => (s n : ℚ_[resChar v])) x →
      Conv v (fun n => (s n : K)) y := by
  obtain ⟨s, hs⟩ := exists_rat x
  have cau : ToInf fun n => v ((s (n + 1) : K) - s n) := by
    have h := conv_iff_sub.1 ((hs.comp (strictMono_id.add_const 1)).sub hs)
    have := toInf_rat hv (s := fun n => s (n + 1) - s n) (by simpa using h)
    simpa using this
  obtain ⟨y, hy⟩ := hv.complete (fun n => (s n : K)) cau
  -- two sequences with the same limit in `ℚ_p` have the same limit in `K`
  refine ⟨y, fun t ht => ?_⟩
  have h := conv_iff_sub.1 (ht.sub hs)
  have d := toInf_rat hv (s := fun n => t n - s n) (by simpa using h)
  have d' : Conv v (fun n => (t n : K) - s n) 0 := conv_iff_sub.2 (by simpa using d)
  simpa using d'.add hy

/-- The image of a `p`-adic number. -/
noncomputable def image (x : ℚ_[resChar v]) : K := (exists_image hv x).choose

lemma image_conv {x : ℚ_[resChar v]} {s : ℕ → ℚ}
    (h : Conv (vp (resChar v)) (fun n => (s n : ℚ_[resChar v])) x) :
    Conv v (fun n => (s n : K)) (image hv x) := (exists_image hv x).choose_spec s h

lemma image_rat (r : ℚ) : image hv (r : ℚ_[resChar v]) = r :=
  (image_conv hv (s := fun _ => r) (conv_const _)).unique (conv_const _)

/-- Step 1. The homomorphism `ℚ_p → K`. -/
noncomputable def padicHom : ℚ_[resChar v] →+* K where
  toFun := image hv
  map_one' := by simpa using image_rat hv 1
  map_zero' := by simpa using image_rat hv 0
  map_add' x y := by
    obtain ⟨s, hs⟩ := exists_rat x
    obtain ⟨t, ht⟩ := exists_rat y
    have := image_conv hv (s := fun n => s n + t n) (by simpa using hs.add ht)
    exact this.unique (by simpa using (image_conv hv hs).add (image_conv hv ht))
  map_mul' x y := by
    obtain ⟨s, hs⟩ := exists_rat x
    obtain ⟨t, ht⟩ := exists_rat y
    have := image_conv hv (s := fun n => s n * t n) (by simpa using hs.mul ht)
    exact this.unique (by simpa using (image_conv hv hs).mul (image_conv hv ht))

/-- Step 1. `v(x) = e v_p(x)`. -/
lemma ord_padicHom {x : ℚ_[resChar v]} (hx : x ≠ 0) :
    ord v (padicHom hv x) = ord v (resChar v : K) * ord (vp (resChar v)) x := by
  obtain ⟨s, hs⟩ := exists_rat x
  obtain ⟨N, hN⟩ := hs.eventually_val_eq hx
  obtain ⟨N', hN'⟩ := (image_conv hv hs).eventually_val_eq
    ((map_ne_zero (padicHom hv)).2 hx : padicHom hv x ≠ 0)
  have h1 := hN (max N N') (le_max_left _ _)
  have h2 := hN' (max N N') (le_max_right _ _)
  have h0 : s (max N N') ≠ 0 := by
    intro h; rw [h, Rat.cast_zero, AddValuation.map_zero] at h1
    exact hx ((AddValuation.top_iff _).1 h1.symm)
  have := ord_rat (v := v) h0
  unfold ord at this ⊢
  rw [h1, h2] at this
  exact this

lemma val_padicHom_nonneg {x : ℚ_[resChar v]} (hx : x ∈ 𝒪 (vp (resChar v))) :
    0 ≤ v (padicHom hv x) := by
  by_cases h0 : x = 0
  · simp [h0]
  obtain ⟨e, he, hp⟩ := val_p hv
  have h1 := (le_iff_ord _ (m := 0) h0).1 hx
  refine (le_iff_ord v (m := 0) ((map_ne_zero _).2 h0)).2 ?_
  rw [ord_padicHom hv h0, ord_eq v hp]
  positivity

/-! ### Step 2: the degree is finite -/

omit [CharZero K] hv in
/-- The sums `∑ c_j ω_j` with `0 ≤ c_j < p` represent all residue classes once. -/
lemma digits_reps [Module (ZMod (resChar v)) (Res v)] {g : ℕ} {ω : Fin g → 𝒪 v}
    (b : Basis (Fin g) (ZMod (resChar v)) (Res v)) (hω : ∀ j, red v (ω j) = b j) :
    IsReps v {a | ∃ c : Fin g → ZMod (resChar v), a = ∑ j, ((c j).val : 𝒪 v) * ω j} := by
  have cls (c : Fin g → ZMod (resChar v)) :
      red v (∑ j, ((c j).val : 𝒪 v) * ω j) = ∑ j, c j • b j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← ZMod.natCast_zmod_val (c j), Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [map_mul, map_natCast, hω]
  refine ⟨⟨0, by simp⟩, fun t => ⟨∑ j, ((b.repr t j).val : 𝒪 v) * ω j, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩⟩
  · rw [cls, b.sum_repr]
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    rw [cls] at hc
    have : c = b.repr t := by
      rw [← hc]; funext j; rw [b.repr_sum_self]
    rw [this]

/-- Step 2. Every integer of `K` is a combination of the elements `ω_j π^i` with coefficients in
`ℤ_p`. -/
lemma combination {π : K} (hπ : IsUnif v π) {e : ℕ} (he : v (resChar v : K) = ((e : ℤ) : WithTop ℤ))
    (e0 : 0 < e) {g : ℕ} {ω : Fin g → 𝒪 v}
    (hR : IsReps v {a | ∃ c : Fin g → ZMod (resChar v), a = ∑ j, ((c j).val : 𝒪 v) * ω j})
    (x : 𝒪 v) : ∃ c : Fin e × Fin g → ℤ_[resChar v],
      (x : K) = ∑ i, padicHom hv (c i : ℚ_[resChar v]) * ((ω i.2 : K) * π ^ (i.1 : ℕ)) := by
  have hpK : (resChar v : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  -- `x = y₀ + p x'`
  have step (x : 𝒪 v) : ∃ (a : Fin e × Fin g → ℕ) (x' : 𝒪 v),
      (x : K) = ∑ i, (a i : K) * ((ω i.2 : K) * π ^ (i.1 : ℕ)) + resChar v * x' := by
    choose c hc using fun i => digit_mem hπ hR x i
    have hu : π ^ e * rest hπ hR x e / resChar v ∈ 𝒪 v := by
      rw [mem_𝒪]
      have h1 : v (π ^ e / resChar v) = 0 := by
        have h0 := div_ne_zero (pow_ne_zero e hπ.ne_zero) hpK
        rw [← coe_ord v h0, ord_div v (pow_ne_zero e hπ.ne_zero) hpK, ord_eq v he,
          ord_eq v (hπ.val_pow e), sub_self]; rfl
      rw [mul_div_right_comm, v.map_mul, h1, zero_add]; exact (rest hπ hR x e).2
    refine ⟨fun i => (c i.1 i.2).val, ⟨_, hu⟩, ?_⟩
    rw [mul_div_cancel₀ _ hpK]
    refine (eq_psum_add hπ hR x e).trans ?_
    congr 1
    rw [psum, Finset.sum_range, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  choose a next h using step
  -- repeat
  let y : ℕ → 𝒪 v := fun n => next^[n] x
  have hy (n : ℕ) : y (n + 1) = next (y n) := Function.iterate_succ_apply' _ _ _
  let S (n : ℕ) (i : Fin e × Fin g) : ℤ_[resChar v] :=
    ∑ s ∈ Finset.range n, (resChar v : ℤ_[resChar v]) ^ s * (a (y s) i : ℤ_[resChar v])
  have part (n : ℕ) : (x : K) = ∑ i, padicHom hv (S n i : ℚ_[resChar v]) *
      ((ω i.2 : K) * π ^ (i.1 : ℕ)) + (resChar v : K) ^ n * y n := by
    induction n with
    | zero => simp [S, y]
    | succ n ih =>
      have e1 (i : Fin e × Fin g) : padicHom hv (S (n + 1) i : ℚ_[resChar v]) =
          padicHom hv (S n i : ℚ_[resChar v]) + (resChar v : K) ^ n * (a (y n) i : K) := by
        simp only [S, Finset.sum_range_succ]
        push_cast
        rw [map_add, map_mul, map_pow, map_natCast, map_natCast]
      rw [ih.trans (congrArg _ (congrArg _ (h (y n)))), hy]
      simp only [e1, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      rw [add_assoc]
      congr 1
      rw [pow_succ]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
  have lim (i : Fin e × Fin g) : ∃ c, ∀ n, (resChar v : ℤ_[resChar v]) ^ n ∣ c - S n i := by
    refine exists_padic_limit fun m n hmn => ?_
    simp only [S]
    rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono hmn)]
    refine Finset.dvd_sum fun s hs => (pow_dvd_pow _ ?_).mul_right _
    simp only [Finset.mem_sdiff, Finset.mem_range] at hs
    omega
  choose c hc using lim
  refine ⟨c, sub_eq_zero.1 (eq_zero_of_forall v fun m => ?_)⟩
  -- the difference has at least the value `n` for every `n`
  have big (n : ℕ) {z : K} (hz : 0 ≤ v z) :
      ((n : ℤ) : WithTop ℤ) ≤ v ((resChar v : K) ^ n * z) := by
    have h1 := coe_mul_le_pow v (x := (resChar v : K)) (m := 1)
      (by rw [he]; exact WithTop.coe_le_coe.2 (by omega)) n
    simpa using coe_add_le v h1 (n := 0) hz
  refine le_trans (WithTop.coe_le_coe.2 (Int.self_le_toNat m)) ?_
  set n := m.toNat
  have e2 : (x : K) - ∑ i, padicHom hv (c i : ℚ_[resChar v]) * ((ω i.2 : K) * π ^ (i.1 : ℕ)) =
      (resChar v : K) ^ n * y n -
        ∑ i, (padicHom hv ((c i - S n i : ℤ_[resChar v]) : ℚ_[resChar v])) *
          ((ω i.2 : K) * π ^ (i.1 : ℕ)) := by
    rw [part n]
    push_cast
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e2]
  refine v.map_le_sub (big n (y n).2) (v.map_le_sum fun i _ => ?_)
  obtain ⟨d, hd⟩ := hc i n
  rw [hd]
  push_cast
  rw [RingHom.map_mul, RingHom.map_pow, map_natCast, mul_assoc]
  refine big n ?_
  have h3 := val_padicHom_nonneg hv (x := (d : ℚ_[resChar v]))
    ((le_vp_iff (m := 0)).2 (by simpa using d.2))
  have h4 := (mul_mem (ω i.2).2 (pow_mem hπ.mem_𝒪 (i.1 : ℕ)) : _ ∈ 𝒪 v)
  exact (mul_mem (show _ ∈ 𝒪 v from h3) h4 : _ ∈ 𝒪 v)

/-- Part (a). -/
theorem characteristic_zero [Algebra (ZMod (resChar v)) (Res v)] :
    ∃ φ : ℚ_[resChar v] →+* K,
      (∀ x : ℚ_[resChar v], x ≠ 0 →
        ord v (φ x) = ord v (resChar v : K) * ord (vp (resChar v)) x) ∧
      letI := φ.toAlgebra
      FiniteDimensional ℚ_[resChar v] K ∧
      (finrank ℚ_[resChar v] K : ℤ) =
        ord v (resChar v : K) * finrank (ZMod (resChar v)) (Res v) := by
  refine ⟨padicHom hv, fun x hx => ord_padicHom hv hx, ?_⟩
  let _ := (padicHom hv).toAlgebra
  have := hv.finite_res
  have : Module.Finite (ZMod (resChar v)) (Res v) := Module.Finite.of_finite
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨e, e0, he⟩ := val_p hv
  let b := Module.finBasis (ZMod (resChar v)) (Res v)
  choose ω hω using fun j => red_surjective v (b j)
  have hR := digits_reps b hω
  have hpK : (resChar v : K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  classical
  -- every element of `K` is `p^{-s} x` with `x ∈ 𝒪`
  have fin : FiniteDimensional ℚ_[resChar v] K := by
    let B : Fin e × Fin (finrank (ZMod (resChar v)) (Res v)) → K :=
      fun i => (ω i.2 : K) * π ^ (i.1 : ℕ)
    refine ⟨⟨Finset.univ.image B, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro z _
    obtain ⟨m, hm⟩ := exists_le_val (v := v) z
    have hz : (resChar v : K) ^ m.natAbs * z ∈ 𝒪 v := by
      rw [mem_𝒪]
      have h1 := coe_mul_le_pow v (x := (resChar v : K)) (m := 1)
        (by rw [he]; exact WithTop.coe_le_coe.2 (by omega)) m.natAbs
      exact le_trans (WithTop.coe_le_coe.2 (by omega : (0 : ℤ) ≤ (m.natAbs : ℤ) * 1 + m))
        (coe_add_le v h1 hm)
    obtain ⟨c, hc⟩ := combination hv hπ he e0 hR ⟨_, hz⟩
    have e1 : z = ((resChar v : ℚ_[resChar v]) ^ m.natAbs)⁻¹ •
        ∑ i, (c i : ℚ_[resChar v]) • B i := by
      simp only [Algebra.smul_def]
      change z = padicHom hv _ * ∑ i, padicHom hv _ * _
      rw [← hc, map_inv₀, map_pow, map_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ hpK)]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨fin, ?_⟩
  -- `v` is the valuation of this extension, with ramification index `e` and residue degree `g`
  have hQ := isLocalField_padic (p := resChar v)
  have hvv : v = Extension.extVal K hQ :=
    Extension.extVal_unique hQ hv.exists_one fun x hx => val_padicHom_nonneg hv hx
  have ram : ord v (resChar v : K) = Extension.ramIdx K hQ := by
    have h1 := Extension.val_unif (L := K) hQ (vp_p (p := resChar v))
    rw [← hvv, map_natCast] at h1
    exact ord_eq v h1
  have res : finrank (ZMod (resChar v)) (Res v) = Extension.resDeg K hQ := by
    have h1 := Extension.resCard_ext K hQ
    rw [← hvv, resCard_padic] at h1
    have h2 : resCard v = resChar v ^ finrank (ZMod (resChar v)) (Res v) := by
      have := Module.natCard_eq_pow_finrank (K := ZMod (resChar v)) (V := Res v)
      rwa [Nat.card_zmod] at this
    exact Nat.pow_right_injective hp.out.two_le (h2.symm.trans h1)
  rw [Extension.finrank_eq K hQ, ram, res]; push_cast; ring

end Zero

/-! ### Step 3: characteristic `p` -/

section Positive
open PowerSeries

variable {F : Type*} [Field F] {π : K}

/-- The coefficients of a power series over `F`, as digits in `𝒪`. -/
noncomputable def coeffs (ι : F →+* 𝒪 v) (φ : F⟦X⟧) (i : ℕ) : 𝒪 v := ι (coeff i φ)

/-- The value of a polynomial at `π`. -/
noncomputable def evPoly (ι : F →+* 𝒪 v) (hπ : IsUnif v π) : Polynomial F →+* 𝒪 v :=
  Polynomial.eval₂RingHom ι ⟨π, hπ.mem_𝒪⟩

lemma psum_coeffs (ι : F →+* 𝒪 v) (hπ : IsUnif v π) (φ : F⟦X⟧) (n : ℕ) :
    psum π (coeffs ι φ) n = evPoly ι hπ (trunc n φ) := by
  have e : evPoly ι hπ (trunc n φ) =
      ∑ i ∈ Finset.range n, ι (coeff i φ) * (⟨π, hπ.mem_𝒪⟩ : 𝒪 v) ^ i := by
    change Polynomial.eval₂ _ _ _ = _
    rcases n with _ | n
    · simp
    rw [Polynomial.eval₂_eq_sum_range' _ (natDegree_trunc_lt φ n)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_trunc, ite_eq_left (Finset.mem_range.1 hi)]
  rw [e, psum]; push_cast; rfl

/-- A polynomial that is divisible by `X^n` has at `π` a value of at least `n`. -/
lemma le_val_evPoly (ι : F →+* 𝒪 v) (hπ : IsUnif v π) {n : ℕ} {f : Polynomial F}
    (h : ∀ i < n, f.coeff i = 0) : ((n : ℤ) : WithTop ℤ) ≤ v (evPoly ι hπ f : K) := by
  obtain ⟨g, rfl⟩ := Polynomial.X_pow_dvd_iff.2 h
  have e : evPoly ι hπ Polynomial.X = ⟨π, hπ.mem_𝒪⟩ := Polynomial.eval₂_X _ _
  rw [map_mul, map_pow, e, mul_comm]
  exact le_val_term hπ _ n

variable (hv : IsLocalField v) (hπ : IsUnif v π) (ι : F →+* 𝒪 v)

/-- The sum `∑ a_i π^i`. -/
noncomputable def total (φ : F⟦X⟧) : 𝒪 v :=
  ⟨(exists_hasSeries hv hπ (coeffs ι φ)).choose, (exists_hasSeries hv hπ (coeffs ι φ)).choose_spec.1⟩

lemma total_spec (φ : F⟦X⟧) : HasSeries π (coeffs ι φ) (total hv hπ ι φ : K) :=
  (exists_hasSeries hv hπ (coeffs ι φ)).choose_spec.2

lemma total_conv (φ : F⟦X⟧) :
    Conv v (fun n => (evPoly ι hπ (trunc n φ) : K)) (total hv hπ ι φ) := by
  have := total_spec hv hπ ι φ
  rw [HasSeries, funext (psum_coeffs ι hπ φ)] at this
  exact this

lemma total_eq {φ : F⟦X⟧} {y : 𝒪 v}
    (h : Conv v (fun n => (evPoly ι hπ (trunc n φ) : K)) y) : total hv hπ ι φ = y :=
  Subtype.ext ((total_conv hv hπ ι φ).unique h)

/-- The map `∑ a_i t^i ↦ ∑ a_i π^i` is a homomorphism. -/
noncomputable def totalHom : F⟦X⟧ →+* 𝒪 v where
  toFun := total hv hπ ι
  map_zero' := total_eq hv hπ ι (by simpa using conv_const (0 : K))
  map_one' := total_eq hv hπ ι fun m => ⟨1, fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [trunc_one]⟩
  map_add' φ ψ := total_eq hv hπ ι (by
    have := (total_conv hv hπ ι φ).add (total_conv hv hπ ι ψ)
    simpa using this)
  map_mul' φ ψ := total_eq hv hπ ι (by
    -- modulo `t^n` the series are polynomials
    have h := (total_conv hv hπ ι φ).mul (total_conv hv hπ ι ψ)
    have d : Conv v (fun n => (evPoly ι hπ (trunc n (φ * ψ)) : K) -
        evPoly ι hπ (trunc n φ) * evPoly ι hπ (trunc n ψ)) 0 := by
      refine conv_iff_sub.2 (toInf_of_le fun n => ?_)
      have := le_val_evPoly ι hπ (n := n) (f := trunc n (φ * ψ) - trunc n φ * trunc n ψ)
        fun i hi => by
          rw [Polynomial.coeff_sub, coeff_trunc, ite_eq_left hi,
            coeff_mul_eq_coeff_trunc_mul_trunc φ ψ hi, ← Polynomial.coe_mul,
            Polynomial.coeff_coe, sub_self]
      rw [RingHom.map_sub, RingHom.map_mul] at this
      simp only [sub_zero]
      exact this
    simpa using d.add h)

lemma total_X : totalHom hv hπ ι X = ⟨π, hπ.mem_𝒪⟩ :=
  total_eq hv hπ ι fun m => ⟨2, fun n hn => by
    have e : trunc n (X : F⟦X⟧) = Polynomial.X := by
      ext i
      rw [coeff_trunc, coeff_X, Polynomial.coeff_X]
      split_ifs <;> first | rfl | omega
    have e' : evPoly ι hπ Polynomial.X = ⟨π, hπ.mem_𝒪⟩ := Polynomial.eval₂_X _ _
    change _ ≤ v (_ - (evPoly ι hπ (trunc n X) : K))
    rw [e, e']; simp⟩

/-- Digits in a field of representatives: the map is bijective. -/
lemma total_bijective (hι : Function.Bijective fun a => red v (ι a)) :
    Function.Bijective (totalHom hv hπ ι) := by
  have hR : IsReps v (Set.range ι) := by
    refine ⟨⟨0, map_zero ι⟩, fun c => ?_⟩
    obtain ⟨a, ha⟩ := hι.2 c
    refine ⟨ι a, ⟨⟨a, rfl⟩, ha⟩, ?_⟩
    rintro _ ⟨⟨b, rfl⟩, hb⟩
    exact congrArg ι (hι.1 (hb.trans ha.symm))
  constructor
  · intro φ ψ h
    have h1 := total_spec hv hπ ι φ
    have h2 := total_spec hv hπ ι ψ
    rw [show total hv hπ ι φ = total hv hπ ι ψ from h] at h1
    have := hasSeries_unique hπ hR h1 h2 (fun i => ⟨_, rfl⟩) fun i => ⟨_, rfl⟩
    ext i
    exact ι.injective (congrFun this i)
  · intro x
    choose a ha using digit_mem hπ hR x
    refine ⟨mk a, Subtype.ext ?_⟩
    have h1 := total_spec hv hπ ι (mk a)
    have e : coeffs ι (mk a) = digit hπ hR x := by
      funext i; rw [coeffs, coeff_mk, ha]
    rw [e] at h1
    exact h1.unique (hasSeries_digit hπ hR x)

/-- The isomorphism `F((t)) ≅ K`. -/
noncomputable def laurentEquiv (hι : Function.Bijective fun a => red v (ι a)) :
    LaurentSeries F ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (A := F⟦X⟧) (B := 𝒪 v)
    (RingEquiv.ofBijective (totalHom hv hπ ι) (total_bijective hv hπ ι hι))

lemma laurentEquiv_coe (hι : Function.Bijective fun a => red v (ι a)) (φ : F⟦X⟧) :
    laurentEquiv hv hπ ι hι (φ : LaurentSeries F) = totalHom hv hπ ι φ :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ φ

lemma laurentEquiv_t (hι : Function.Bijective fun a => red v (ι a)) :
    laurentEquiv hv hπ ι hι (HahnSeries.single 1 1) = π := by
  rw [← coe_X, laurentEquiv_coe, total_X]

/-- A power series has no negative value. -/
lemma addVal_coe (φ : F⟦X⟧) : 0 ≤ HahnSeries.addVal ℤ F (φ : LaurentSeries F) := by
  by_cases h : (φ : LaurentSeries F) = 0
  · rw [h, AddValuation.map_zero]; exact le_top
  rw [HahnSeries.addVal_apply_of_ne h]
  refine WithTop.coe_le_coe.2 (not_lt.1 fun neg => ?_)
  have := HahnSeries.coeff_order_eq_zero.not.2 h
  rw [coeff_coe, ite_eq_left neg] at this
  exact this rfl

/-- The isomorphism respects the valuations. -/
lemma val_laurentEquiv (hι : Function.Bijective fun a => red v (ι a)) (x : K) :
    HahnSeries.addVal ℤ F ((laurentEquiv hv hπ ι hι).symm x) = v x := by
  let E := laurentEquiv hv hπ ι hι
  let w := HahnSeries.addVal ℤ F
  have nonneg {y : K} (hy : 0 ≤ v y) : 0 ≤ w (E.symm y) := by
    obtain ⟨φ, hφ⟩ := (total_bijective hv hπ ι hι).2 ⟨y, hy⟩
    have : E.symm y = (φ : LaurentSeries F) := by
      rw [RingEquiv.symm_apply_eq]
      exact ((laurentEquiv_coe hv hπ ι hι φ).trans (congrArg Subtype.val hφ)).symm
    rw [this]; exact addVal_coe φ
  by_cases hx : x = 0
  · rw [hx, map_zero, AddValuation.map_zero, AddValuation.map_zero]
  obtain ⟨u, hu, e⟩ := hπ.exists_unit hx
  have u0 : u ≠ 0 := ne_zero_of_eq v (m := 0) hu
  -- a unit of `𝒪` goes to a unit
  have vu : w (E.symm u) = 0 := by
    have hi : v u⁻¹ = 0 := by
      rw [← coe_ord v (inv_ne_zero u0), ord_inv v u0, ord_eq v (m := 0) hu]; rfl
    have h1 := nonneg hu.ge
    have h2 := nonneg hi.ge
    have u1 : E.symm u ≠ 0 := (map_ne_zero_iff _ E.symm.injective).2 u0
    rw [map_inv₀] at h2
    have h3 := (le_iff_ord w (m := 0) u1).1 h1
    have h4 := (le_iff_ord w (m := 0) (inv_ne_zero u1)).1 h2
    rw [ord_inv w u1] at h4
    rw [← coe_ord w u1, show ord w (E.symm u) = 0 by omega]; rfl
  have t : IsUnif w (E.symm π) := by
    have : E.symm π = HahnSeries.single 1 1 := by
      rw [RingEquiv.symm_apply_eq]; exact (laurentEquiv_t hv hπ ι hι).symm
    rw [IsUnif, this, HahnSeries.addVal_apply_of_ne (by simp), HahnSeries.order_single one_ne_zero]
  change w (E.symm x) = v x
  rw [e, map_mul, map_zpow₀, w.map_mul, v.map_mul, hu, vu, t.val_zpow, hπ.val_zpow]

/-- If `K` has a characteristic different from `0`, this characteristic is `p`. -/
lemma char_eq (hv : IsLocalField v) (h : ringChar K ≠ 0) : CharP K (resChar v) := by
  have hK : CharP K (ringChar K) := ringChar.charP K
  have pr : (ringChar K).Prime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right h
  have z : ((ringChar K : ℕ) : Res v) = 0 := by
    have : ((ringChar K : ℕ) : 𝒪 v) = 0 := Subtype.ext (by simp)
    rw [← map_natCast (red v), this, map_zero]
  have d : resChar v ∣ ringChar K := ringChar.dvd z
  rw [(Nat.prime_dvd_prime_iff_eq hv.prime_resChar pr).1 d]; exact hK

/-- Part (b). For every field `F` with `q` elements, `K ≅ F((t))` with `π ↦ t`. -/
theorem characteristic_p (hv : IsLocalField v) (h : ringChar K ≠ 0) :
    ringChar K = resChar v ∧ ∀ (F : Type*) [Field F], Nat.card F = resCard v →
      ∀ π : K, IsUnif v π → ∃ E : K ≃+* LaurentSeries F,
        (∀ x, HahnSeries.addVal ℤ F (E x) = v x) ∧ E π = HahnSeries.single 1 1 := by
  have ch := char_eq hv h
  refine ⟨ringChar.eq K (resChar v), fun F _ hF π hπ => ?_⟩
  have := hv.finite_res
  have : Finite F := Nat.finite_of_card_ne_zero (hF.trans_ne hv.resCard_pos.ne')
  have := Fintype.ofFinite F
  have := Fintype.ofFinite (Res v)
  -- the field `T` of representatives
  let s : F ≃+* Res v := FiniteField.ringEquivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hF]; rfl)
  let r : teichField hv →+* 𝒪 v :=
    (teichField hv).subtype.codRestrict (𝒪 v) fun x => teich_subset hv x.2
  let ι : F →+* 𝒪 v := r.comp ((teichEquiv hv).symm.toRingHom.comp s.toRingHom)
  have hι (a : F) : red v (ι a) = s a := (teichEquiv hv).apply_symm_apply (s a)
  have bij : Function.Bijective fun a => red v (ι a) := by
    rw [funext hι]; exact s.bijective
  refine ⟨(laurentEquiv hv hπ ι bij).symm, val_laurentEquiv hv hπ ι bij, ?_⟩
  rw [RingEquiv.symm_apply_eq, laurentEquiv_t]

end Positive

/-! ### The statement -/

/-- **All local fields** (`nt.local-fields.classification.proof`), parts (a) and (b). The instance
`Fact (resChar v).Prime` is no assumption, by `IsLocalField.prime_resChar`, and the algebra structure
of the residue field over `𝔽_p` is unique. -/
theorem classification (hv : IsLocalField v) [Fact (resChar v).Prime]
    [Algebra (ZMod (resChar v)) (Res v)] :
    -- (a)
    (CharZero K → 0 < ord v (resChar v : K) ∧ ∃ φ : ℚ_[resChar v] →+* K,
      (∀ x : ℚ_[resChar v], x ≠ 0 →
        ord v (φ x) = ord v (resChar v : K) * ord (vp (resChar v)) x) ∧
      letI := φ.toAlgebra
      FiniteDimensional ℚ_[resChar v] K ∧
      (finrank ℚ_[resChar v] K : ℤ) =
        ord v (resChar v : K) * finrank (ZMod (resChar v)) (Res v)) ∧
    -- (b)
    (ringChar K ≠ 0 → ringChar K = resChar v ∧
      ∀ (F : Type*) [Field F], Nat.card F = resCard v → ∀ π : K, IsUnif v π →
        ∃ E : K ≃+* LaurentSeries F,
          (∀ x, HahnSeries.addVal ℤ F (E x) = v x) ∧ E π = HahnSeries.single 1 1) :=
  ⟨fun _ => ⟨by obtain ⟨e, h, he⟩ := val_p hv; rw [ord_eq v he]; exact_mod_cast h,
    characteristic_zero hv⟩, characteristic_p hv⟩

/-- In characteristic different from `0` a local field is determined by the number `q`. -/
theorem determined {K' : Type*} [Field K'] {v' : AddValuation K' (WithTop ℤ)} (hv : IsLocalField v)
    (hv' : IsLocalField v') (h : ringChar K ≠ 0) (h' : ringChar K' ≠ 0)
    (q : resCard v = resCard v') : ∃ E : K ≃+* K', ∀ x, v' (E x) = v x := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨π', hπ'⟩ := hv'.exists_unif
  obtain ⟨E, hE, -⟩ := (characteristic_p hv h).2 (Res v) rfl π hπ
  obtain ⟨E', hE', -⟩ := (characteristic_p hv' h').2 (Res v) q π' hπ'
  exact ⟨E.trans E'.symm, fun x => by rw [← hE' , RingEquiv.trans_apply,
    RingEquiv.apply_symm_apply, hE]⟩

end Arche.Lessons.LocalFields.Classification
