import Arche.Lessons.BanachAlgebras.Characters
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
Wiener's lemma, by Gelfand's proof: `ℓ¹(ℤ)` with the convolution product is a commutative
Banach algebra, its characters are the evaluations at the points of the circle, and so a
series without zeros is invertible in it.
-/

namespace Arche.Lessons.BanachAlgebras.Wiener

open Arche.Lessons.BanachAlgebras.Characters

/-- The space `ℓ¹(ℤ)` of the families `(a n)` with `∑ |a n| < ∞`. -/
def W : Type := lp (fun _ : ℤ => ℂ) 1

noncomputable instance : NormedAddCommGroup W :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : ℤ => ℂ) 1))
noncomputable instance : NormedSpace ℂ W :=
  inferInstanceAs (NormedSpace ℂ (lp (fun _ : ℤ => ℂ) 1))
instance : CompleteSpace W := inferInstanceAs (CompleteSpace (lp (fun _ : ℤ => ℂ) 1))

/-- The coordinates of a family. -/
def co (a : W) (n : ℤ) : ℂ := a.1 n

theorem co_ext {a b : W} (h : ∀ n, co a n = co b n) : a = b :=
  @lp.ext ℤ (fun _ => ℂ) 1 _ a b (funext h)
theorem co_add (a b : W) (n : ℤ) : co (a + b) n = co a n + co b n := rfl
theorem co_smul (l : ℂ) (a : W) (n : ℤ) : co (l • a) n = l * co a n := rfl

theorem mem_iff (a : ℤ → ℂ) : Memℓp a 1 ↔ Summable fun n => ‖a n‖ := by
  rw [memℓp_gen_iff (by simp)]
  simp

/-- A family with `∑ |a n| < ∞`, as an element of `ℓ¹(ℤ)`. -/
def family (a : ℤ → ℂ) (ha : Summable fun n => ‖a n‖) : W := ⟨a, (mem_iff a).2 ha⟩

theorem co_summable (a : W) : Summable fun n => ‖co a n‖ := (mem_iff a.1).1 a.2

theorem norm_eq (a : W) : ‖a‖ = ∑' n, ‖co a n‖ := by
  have h := lp.norm_eq_tsum_rpow (p := 1) (by simp) (show lp (fun _ : ℤ => ℂ) 1 from a)
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at h
  exact h

/-- Step 1. The double family `|a k| |b (n - k)|` is summable, with the sum `‖a‖ ‖b‖`. -/
theorem double (a b : W) :
    HasSum (fun p : ℤ × ℤ => ‖co a p.2‖ * ‖co b (p.1 - p.2)‖) (‖a‖ * ‖b‖) := by
  have h : HasSum (fun p : ℤ × ℤ => ‖co a p.1‖ * ‖co b p.2‖) (‖a‖ * ‖b‖) := by
    rw [norm_eq, norm_eq]
    exact (co_summable a).hasSum.mul (co_summable b).hasSum
      ((co_summable a).mul_of_nonneg (co_summable b) (fun _ => norm_nonneg _)
        fun _ => norm_nonneg _)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p => (p.2, p.1 - p.2), fun p => (p.1 + p.2, p.1), fun p => by simp, fun p => by simp⟩
  exact e.hasSum_iff.2 h

theorem row (a b : W) (n : ℤ) : Summable fun k => ‖co a k * co b (n - k)‖ := by
  simpa only [norm_mul] using (double a b).summable.prod_factor n

theorem rows (a b : W) :
    HasSum (fun n => ∑' k, ‖co a k * co b (n - k)‖) (‖a‖ * ‖b‖) := by
  simpa only [norm_mul] using (double a b).prod_fiberwise fun n =>
    ((double a b).summable.prod_factor n).hasSum

theorem conv_bound (a b : W) (n : ℤ) :
    ‖∑' k, co a k * co b (n - k)‖ ≤ ∑' k, ‖co a k * co b (n - k)‖ :=
  norm_tsum_le_tsum_norm (row a b n)

/-- Step 1. The product `(a b) n = ∑ k, a k b (n - k)`. -/
noncomputable def conv (a b : W) : W :=
  family (fun n => ∑' k, co a k * co b (n - k))
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (conv_bound a b) (rows a b).summable)

theorem co_conv (a b : W) (n : ℤ) : co (conv a b) n = ∑' k, co a k * co b (n - k) := rfl

theorem conv_norm (a b : W) : ‖conv a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_eq, ← (rows a b).tsum_eq]
  exact (co_summable (conv a b)).tsum_le_tsum (conv_bound a b) (rows a b).summable

/-- The product as a continuous bilinear map. -/
noncomputable def L : W →L[ℂ] W →L[ℂ] W :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ conv
    (fun a a' b => co_ext fun n => by
      simp only [co_conv, co_add, add_mul]
      exact (row a b n).of_norm.tsum_add (row a' b n).of_norm)
    (fun l a b => co_ext fun n => by
      simp only [co_conv, co_smul, mul_assoc]
      exact tsum_mul_left)
    (fun a b b' => co_ext fun n => by
      simp only [co_conv, co_add, mul_add]
      exact (row a b n).of_norm.tsum_add (row a b' n).of_norm)
    (fun l a b => co_ext fun n => by
      simp only [co_conv, co_smul, mul_left_comm _ l]
      exact tsum_mul_left)) 1 fun a b => by simpa using conv_norm a b

theorem L_apply (a b : W) : L a b = conv a b := rfl

/-- `δ k` is `1` at `k` and `0` elsewhere. -/
noncomputable def δ (k : ℤ) : W := lp.single (E := fun _ : ℤ => ℂ) 1 k (1 : ℂ)

theorem co_δ (k n : ℤ) : co (δ k) n = if n = k then 1 else 0 := by
  change (lp.single (E := fun _ : ℤ => ℂ) 1 k (1 : ℂ)) n = _
  rw [lp.coeFn_single, Pi.single_apply]

theorem norm_δ (k : ℤ) : ‖δ k‖ = 1 := by
  rw [norm_eq, tsum_eq_single k fun n hn => by rw [co_δ, ite_eq_right hn, norm_zero], co_δ, ite_eq_left rfl,
    norm_one]

/-- Finite sums of `a n δ n` converge to `a`. -/
theorem hasSum_δ (a : W) : HasSum (fun n => co a n • δ n) a := by
  have h := lp.hasSum_single (E := fun _ : ℤ => ℂ) (p := 1) (by simp)
    (show lp (fun _ : ℤ => ℂ) 1 from a)
  refine HasSum.congr_fun (show HasSum (fun n => (lp.single (E := fun _ : ℤ => ℂ) 1 n
    (co a n) : W)) a from h) fun n => ?_
  refine co_ext fun m => ?_
  rw [co_smul, co_δ]
  change _ = (lp.single (E := fun _ : ℤ => ℂ) 1 n (co a n)) m
  rw [lp.coeFn_single, Pi.single_apply]
  split_ifs <;> simp

/-- Continuous linear maps that agree on all `δ k` are equal. -/
theorem agree {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : W →L[ℂ] F}
    (h : ∀ k, f (δ k) = g (δ k)) (a : W) : f a = g a := by
  have h1 := (hasSum_δ a).mapL f
  have h2 := (hasSum_δ a).mapL g
  simp only [map_smul, h] at h1 h2
  exact h1.unique h2

theorem conv_δ (j k : ℤ) : conv (δ j) (δ k) = δ (j + k) := by
  refine co_ext fun n => ?_
  rw [co_conv, tsum_eq_single j fun i hi => by rw [co_δ, ite_eq_right hi, zero_mul], co_δ, ite_eq_left rfl,
    one_mul, co_δ, co_δ]
  exact if_congr (by omega) rfl rfl

theorem conv_comm (a b : W) : conv a b = conv b a := by
  have h1 : ∀ j, L (δ j) b = L.flip (δ j) b := fun j => agree (fun k => by
    rw [ContinuousLinearMap.flip_apply, L_apply, L_apply, conv_δ, conv_δ, add_comm]) b
  exact agree (f := L.flip b) (g := L b) (fun j => by
    rw [ContinuousLinearMap.flip_apply, h1 j, ContinuousLinearMap.flip_apply]) a

theorem conv_assoc (a b c : W) : conv (conv a b) c = conv a (conv b c) := by
  have h1 : ∀ i j, conv (conv (δ i) (δ j)) c = conv (δ i) (conv (δ j) c) := fun i j =>
    agree (f := L (conv (δ i) (δ j))) (g := (L (δ i)).comp (L (δ j))) (fun k => by
      simp only [ContinuousLinearMap.comp_apply, L_apply, conv_δ, add_assoc]) c
  have h2 : ∀ i, conv (conv (δ i) b) c = conv (δ i) (conv b c) := fun i =>
    agree (f := (L.flip c).comp (L (δ i))) (g := (L (δ i)).comp (L.flip c)) (fun j => h1 i j) b
  exact agree (f := (L.flip c).comp (L.flip b)) (g := L.flip (conv b c)) (fun i => h2 i) a

theorem one_conv (a : W) : conv (δ 0) a = a :=
  agree (f := L (δ 0)) (g := ContinuousLinearMap.id ℂ W) (fun k => by
    rw [L_apply, conv_δ, zero_add]; rfl) a

/-- Step 1. `ℓ¹(ℤ)` is a commutative normed ring with the identity `δ 0`. -/
noncomputable instance : NormedCommRing W :=
  { (inferInstance : NormedAddCommGroup W) with
    mul := conv
    one := δ 0
    left_distrib := fun a b c => map_add (L a) b c
    right_distrib := fun a b c => map_add (L.flip c) a b
    zero_mul := fun a => map_zero (L.flip a)
    mul_zero := fun a => map_zero (L a)
    mul_assoc := conv_assoc
    one_mul := one_conv
    mul_one := fun a => (conv_comm a (δ 0)).trans (one_conv a)
    mul_comm := conv_comm
    norm_mul_le := conv_norm }

theorem mul_def (a b : W) : a * b = conv a b := rfl
theorem one_def : (1 : W) = δ 0 := rfl

noncomputable instance : NormedAlgebra ℂ W :=
  { Algebra.ofModule (fun l a b => (map_smul (L.flip b) l a : _))
      (fun l a b => (map_smul (L a) l b : _)) with
    norm_smul_le := fun l a => (norm_smul l a).le }

instance : NormOneClass W := ⟨norm_δ 0⟩

theorem co_mul (a b : W) (n : ℤ) : co (a * b) n = ∑' k, co a k * co b (n - k) := rfl

theorem δ_add (j k : ℤ) : δ (j + k) = δ j * δ k := (conv_δ j k).symm

theorem norm_wave (n : ℤ) (t : ℝ) : ‖Complex.exp (n * t * Complex.I)‖ = 1 := by
  rw [show ((n : ℂ) * t * Complex.I) = ((n * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem series_summable (a : W) (t : ℝ) :
    Summable fun n : ℤ => ‖co a n * Complex.exp (n * t * Complex.I)‖ := by
  simpa only [norm_mul, norm_wave, mul_one] using co_summable a

/-- The value at `t` of the function `∑ a n e ^ (i n t)`, as a continuous linear map. -/
noncomputable def ev (t : ℝ) : W →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' n : ℤ, co a n * Complex.exp (n * t * Complex.I)
      map_add' := fun a b => by
        simp only [co_add, add_mul]
        exact (series_summable a t).of_norm.tsum_add (series_summable b t).of_norm
      map_smul' := fun l a => by
        simp only [co_smul, mul_assoc]
        exact tsum_mul_left } 1 fun a => by
    rw [one_mul, norm_eq]
    refine (norm_tsum_le_tsum_norm (series_summable a t)).trans (le_of_eq ?_)
    simp only [norm_mul, norm_wave, mul_one]

theorem ev_apply (t : ℝ) (a : W) :
    ev t a = ∑' n : ℤ, co a n * Complex.exp (n * t * Complex.I) := rfl

theorem ev_hasSum (t : ℝ) (a : W) :
    HasSum (fun n : ℤ => co a n * Complex.exp (n * t * Complex.I)) (ev t a) :=
  (series_summable a t).of_norm.hasSum

theorem ev_δ (t : ℝ) (k : ℤ) : ev t (δ k) = Complex.exp (k * t * Complex.I) := by
  rw [ev_apply, tsum_eq_single k fun n hn => by rw [co_δ, ite_eq_right hn, zero_mul], co_δ, ite_eq_left rfl,
    one_mul]

/-- Step 1. The map that sends `a` to its function is a homomorphism. -/
theorem ev_mul (t : ℝ) (a b : W) : ev t (a * b) = ev t a * ev t b := by
  have h1 : ∀ j, ev t (δ j * b) = ev t (δ j) * ev t b := fun j =>
    agree (f := (ev t).comp (L (δ j))) (g := ev t (δ j) • ev t) (fun k => by
      change ev t (conv (δ j) (δ k)) = ev t (δ j) * ev t (δ k)
      rw [conv_δ, ev_δ, ev_δ, ev_δ, ← Complex.exp_add]
      congr 1
      push_cast
      ring) b
  refine agree (f := (ev t).comp (L.flip b)) (g := ev t b • ev t) (fun j => ?_) a |>.trans
    (mul_comm _ _)
  exact (h1 j).trans (mul_comm _ _)

theorem ev_one (t : ℝ) : ev t 1 = 1 := by rw [one_def, ev_δ]; simp

/-- Step 2. `χ (δ n) = z ^ n` with `z = χ (δ 1)`, since `δ 1` has the inverse `δ (-1)`. -/
theorem char_δ (c : Char W) : c (δ 1) ≠ 0 ∧ ∀ n : ℤ, c (δ n) = c (δ 1) ^ n := by
  have h1 : c (δ 1) * c (δ (-1)) = 1 := by
    rw [← map_mul, ← δ_add, add_neg_cancel, ← one_def, map_one]
  have h0 : c (δ 1) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨h0, fun n => ?_⟩
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, ← one_def, map_one]
  | succ n ih => rw [δ_add, map_mul, ih, zpow_add_one₀ h0]
  | pred n ih =>
    rw [sub_eq_add_neg, δ_add, map_mul, ih, ← sub_eq_add_neg, zpow_sub_one₀ h0,
      eq_inv_of_mul_eq_one_right h1]

/-- Step 2. Each character of `ℓ¹(ℤ)` is the evaluation at some `t`. -/
theorem char_eq (c : Char W) : ∃ t : ℝ, ∀ a : W, c a = ev t a := by
  obtain ⟨h0, hpow⟩ := char_δ c
  have hle : ∀ k, ‖c (δ k)‖ ≤ 1 := fun k =>
    (((bounds c).1 _).1.trans ((bounds c).1 _).2).trans (norm_δ k).le
  have hnorm : ‖c (δ 1)‖ = 1 := by
    refine le_antisymm (hle 1) ?_
    have h2 := hle (-1)
    rw [hpow, zpow_neg_one, norm_inv] at h2
    exact (inv_le_one₀ (norm_pos_iff.2 h0)).1 h2
  refine ⟨(c (δ 1)).arg, fun a => ?_⟩
  have hz : c (δ 1) = Complex.exp ((c (δ 1)).arg * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (c (δ 1)), hnorm, Complex.ofReal_one, one_mul]
  let C : W →L[ℂ] ℂ := ⟨(c : W →ₐ[ℂ] ℂ).toLinearMap, (bounds c).2⟩
  refine agree (f := C) (g := ev _) (fun k => ?_) a
  change c (δ k) = _
  rw [ev_δ, hpow, mul_assoc, Complex.exp_intCast_mul, ← hz]

/-- ana.banach-algebras.wiener.proof. If `f t = ∑ a n e ^ (i n t)` with `∑ |a n| < ∞` has no
zero, then `1 / f` has such a series too. -/
theorem wiener (a : ℤ → ℂ) (ha : Summable fun n => ‖a n‖) (f : ℝ → ℂ)
    (hf : ∀ t : ℝ, HasSum (fun n : ℤ => a n * Complex.exp (n * t * Complex.I)) (f t))
    (h0 : ∀ t, f t ≠ 0) :
    ∃ b : ℤ → ℂ, (Summable fun n => ‖b n‖) ∧
      ∀ t : ℝ, HasSum (fun n : ℤ => b n * Complex.exp (n * t * Complex.I)) (1 / f t) := by
  -- Step 3.
  let x : W := family a ha
  have hx : ∀ t, ev t x = f t := fun t => (ev_hasSum t x).unique (hf t)
  have hspec : (0 : ℂ) ∉ spectrum ℂ x := by
    rw [spectrum_eq]
    rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := char_eq c
    exact h0 t (by rw [← hx, ← ht]; exact hc)
  have hunit : IsUnit x := by
    have h1 : IsUnit (algebraMap ℂ W 0 - x) := not_not.1 hspec
    rwa [map_zero, zero_sub, IsUnit.neg_iff] at h1
  obtain ⟨y, hy⟩ := hunit.exists_right_inv
  refine ⟨co y, co_summable y, fun t => ?_⟩
  have h2 : f t * ev t y = 1 := by rw [← hx, ← ev_mul, hy, ev_one]
  rw [one_div, ← eq_inv_of_mul_eq_one_right h2]
  exact ev_hasSum t y

end Arche.Lessons.BanachAlgebras.Wiener
