import Arche.Lessons.Next.N1Circle.CircleRings
import Arche.Lessons.Next.N1Circle.Ideals
import Arche.Lessons.Next.N1Circle.Nagata
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Cut the circle, and factorisation becomes unique

The proof of `ring.circle.cut`. The ring `T[1/f]` is `Localization.Away f`.
-/

namespace Arche.Lessons.Next.N1Circle.Cut

noncomputable section

/-- The ring `T[1/f]` of the fractions `g/fᵏ`. -/
abbrev Frac (f : Trig) := Localization.Away f

/-- The inclusion of `T` in `T[1/f]`. -/
abbrev inc (f : Trig) : Trig →+* Frac f := algebraMap Trig (Frac f)

instance (f : Trig) : IsRightCancelAdd (Frac f) := by
  let _ : AddCommGroup (Frac f) := inferInstance
  exact ⟨fun a b c h => by
    have := congrArg (fun x : Frac f => x + -a) h
    simpa only [add_assoc, add_neg_cancel, add_zero] using this⟩

/-- A principal ideal domain has unique factorisation. -/
theorem unique_of_principal (S : Type*) [CommRing S] [IsDomain S]
    (h : ∀ J : Ideal S, ∃ g, J = Ideal.span {g}) : UniqueFactorizationMonoid S := by
  have : IsPrincipalIdealRing S := ⟨fun J => ⟨h J⟩⟩
  infer_instance

theorem frac_domain {f : Trig} (hf : f ≠ 0) : IsDomain (Frac f) := by
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers f) _
    (le_nonZeroDivisors_of_noZeroDivisors ?_)
  rintro ⟨n, hn⟩
  exact pow_ne_zero n hf hn

/-! ## Step 1 -/

/-- The ideal of the functions that vanish at a point of the circle has no single generator. -/
theorem point_not_principal {q : ℂ} (hq : ‖q‖ = 1) :
    ¬ ∃ g, Ideals.I {q} = Ideal.span {g} := by
  obtain ⟨-, -, -, -, -, h, -⟩ := Ideals.ideals
  rw [h {q} (Symm.of_circle (by simpa using hq)), Multiset.filter_singleton, ite_eq_left hq]
  simp

/-- Step 1. If `f` has a zero on the circle, every ideal `J` of `T[1/f]` has one generator. -/
theorem principal {f : Trig} (hf : f ≠ 0) {t : ℝ} (ht : val t f = 0) (J : Ideal (Frac f)) :
    ∃ g, J = Ideal.span {g} := by
  -- `I = J ∩ T` and `J = I T[1/f]`
  let I := J.comap (inc f)
  have hJ : J = I.map (inc f) := (IsLocalization.map_under (Submonoid.powers f) _ J).symm
  have done {g : Trig} (h : I = Ideal.span {g}) : ∃ g, J = Ideal.span {g} :=
    ⟨inc f g, by rw [hJ, h, Ideal.map_span, Set.image_singleton]⟩
  by_cases hI : ∃ g, I = Ideal.span {g}
  · exact hI.elim fun _ => done
  -- `P` is the ideal of the functions that vanish at `q`
  let q := Complex.exp (t * Complex.I)
  have hq : ‖q‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  let P := Ideals.I {q}
  have hfP : f ∈ P := by
    refine (Ideals.mem_I_iff_le (by simpa using (Complex.exp_ne_zero _).symm) hf).mpr ?_
    rw [Multiset.singleton_le]
    exact (mem_circ.mp ((mem_circ_zeros hf t).mpr ht)).1
  have hP : P.map (inc f) = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hfP)
    (IsLocalization.Away.algebraMap_isUnit f)
  obtain ⟨-, -, -, -, -, -, h⟩ := Ideals.ideals
  obtain ⟨g, hg⟩ := h I P hI (point_not_principal hq)
  refine ⟨inc f g, ?_⟩
  calc J = I.map (inc f) * P.map (inc f) := by rw [hP, Ideal.mul_top, ← hJ]
    _ = Ideal.span {inc f g} := by rw [← Ideal.map_mul, hg, Ideal.map_span, Set.image_singleton]

/-! ## Step 2 -/

/-- Step 2. If `f` has no zero on the circle, it is a unit times a product of prime elements. -/
theorem prime_product {f : Trig} (hf : f ≠ 0) (h : ∀ t, val t f ≠ 0) :
    Kaplansky.IsPrimeProduct f := by
  by_cases hu : IsUnit f
  · exact ⟨f, 0, hu, by simp, by simp⟩
  obtain ⟨s, hs, rfl⟩ := Degree.factor _ f hf hu rfl
  refine ⟨1, s, isUnit_one, fun p hp => ?_, (one_mul _).symm⟩
  exact (Primes.primes.2.1 p ((Primes.primes.1 p).mp (hs p hp))).mpr fun t ht =>
    h t (Degree.val_dvd (Multiset.dvd_prod hp) ht)

/-- Step 2. If `f` has no zero on the circle, `T[1/f]` does not have unique factorisation. -/
theorem not_unique {f : Trig} (hf : f ≠ 0) (h : ∀ t, val t f ≠ 0) :
    ¬ UniqueFactorizationMonoid (Frac f) := by
  intro hS
  refine CircleRings.trig_not_unique (Nagata.nagata Trig
    (fun a ha hu => Degree.factor _ a ha hu rfl) (Submonoid.powers f) (fun m hm => ?_) (Frac f) hS)
  exact (Submonoid.powers_le (P := Kaplansky.primeProducts Trig)).mpr (prime_product hf h) hm

/-! ## Step 3 -/

/-- The function `f = 1 - sin t`. -/
def f₀ : Trig := 1 - sin 1

/-- `1/f` in `T[1/f]`. -/
def r : Frac f₀ := IsLocalization.Away.invSelf f₀

theorem f_r : (1 - inc f₀ (sin 1)) * r = 1 := by
  have h : inc f₀ f₀ = 1 - inc f₀ (sin 1) :=
    (map_sub (inc f₀) 1 (sin 1)).trans (by rw [map_one])
  rw [← h]
  exact IsLocalization.Away.mul_invSelf f₀

/-- `s = cos t / (1 - sin t)`. -/
def s : Frac f₀ := inc f₀ (cos 1) * r

theorem circle_frac : inc f₀ (cos 1) ^ 2 + inc f₀ (sin 1) ^ 2 = 1 := by
  rw [← map_pow, ← map_pow, ← map_add, Degree.circle, map_one]

/-- `s² = (1 + sin t)/(1 - sin t)`. -/
theorem s_sq : s ^ 2 = (1 + inc f₀ (sin 1)) * r := by
  rw [s]
  linear_combination r ^ 2 * circle_frac + (1 + inc f₀ (sin 1)) * r * f_r

/-- `1 + s² = 2/(1 - sin t)`. -/
theorem one_add_s_sq : 1 + s ^ 2 = 2 * r := by
  linear_combination s_sq - f_r

/-- The number `1/2`. -/
def half : Frac f₀ := algebraMap ℝ _ (1 / 2)

theorem half_two : half * 2 = 1 := by
  rw [half, ← map_ofNat (algebraMap ℝ (Frac f₀)) 2, ← map_mul]
  norm_num

/-- The element `(1 - sin t)/2`, which is `1/(1 + s²)`. -/
def v : Frac f₀ := half * (1 - inc f₀ (sin 1))

theorem s_v : (1 + s ^ 2) * v = 1 := by
  rw [v]
  linear_combination half * (1 - inc f₀ (sin 1)) * one_add_s_sq + 2 * half * f_r + half_two

/-- `cos t = 2s/(1 + s²)`. -/
theorem cos_eq : inc f₀ (cos 1) = 2 * s * v := by
  rw [s, v]
  linear_combination -inc f₀ (cos 1) * half_two - 2 * half * inc f₀ (cos 1) * f_r

/-- `1 - sin t = 2/(1 + s²)`. -/
theorem sin_eq : inc f₀ (sin 1) = 1 - 2 * v := by
  rw [v]
  linear_combination (1 - inc f₀ (sin 1)) * half_two

/-- `1/(1 - sin t) = (1 + s²)/2`. -/
theorem r_eq : r = half * (1 + s ^ 2) := by
  linear_combination -r * half_two - half * one_add_s_sq

/-- `x` is a fraction `p(s)/(1 + s²)ᵏ`. -/
def IsFrac (x : Frac f₀) : Prop :=
  ∃ (p : Polynomial ℝ) (k : ℕ), x = Polynomial.aeval s p * v ^ k

theorem IsFrac.poly (p : Polynomial ℝ) : IsFrac (Polynomial.aeval s p) := ⟨p, 0, by simp⟩

theorem isFrac_v : IsFrac v := ⟨1, 1, by simp⟩

theorem IsFrac.mul {x y : Frac f₀} (hx : IsFrac x) (hy : IsFrac y) : IsFrac (x * y) := by
  obtain ⟨p, k, rfl⟩ := hx
  obtain ⟨q, l, rfl⟩ := hy
  exact ⟨p * q, k + l, by rw [map_mul, pow_add]; ring⟩

theorem IsFrac.add {x y : Frac f₀} (hx : IsFrac x) (hy : IsFrac y) : IsFrac (x + y) := by
  obtain ⟨p, k, rfl⟩ := hx
  obtain ⟨q, l, rfl⟩ := hy
  refine ⟨p * (1 + Polynomial.X ^ 2) ^ l + q * (1 + Polynomial.X ^ 2) ^ k, k + l, ?_⟩
  have h (n : ℕ) : (1 + s ^ 2) ^ n * v ^ n = 1 := by rw [← mul_pow, s_v, one_pow]
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, pow_add]
  linear_combination (-Polynomial.aeval s p * v ^ k) * h l - Polynomial.aeval s q * v ^ l * h k

theorem isFrac_const (a : ℝ) : IsFrac (algebraMap ℝ _ a) := by
  simpa using IsFrac.poly (Polynomial.C a)

theorem isFrac_two_mul {x : Frac f₀} (hx : IsFrac x) : IsFrac (2 * x) := by
  rw [two_mul]
  exact hx.add hx

theorem isFrac_s : IsFrac s := by simpa using IsFrac.poly Polynomial.X

/-- With `cos t`, `sin t` and real numbers one can write all elements of `T`. -/
theorem isFrac_inc (g : Trig) : IsFrac (inc f₀ g) := by
  have hg : g ∈ Algebra.adjoin ℝ {cos 1, sin 1} := Degree.adjoin_eq_top ▸ Algebra.mem_top
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [cos_eq]
      exact (isFrac_two_mul isFrac_s).mul isFrac_v
    · rw [sin_eq, show (1 : Frac f₀) - 2 * v = algebraMap ℝ _ 1 + algebraMap ℝ _ (-1) * (2 * v) by
        rw [map_neg, map_one]; ring]
      exact (isFrac_const 1).add ((isFrac_const (-1)).mul (isFrac_two_mul isFrac_v))
  | algebraMap a =>
    rw [inc, ← IsScalarTower.algebraMap_apply]
    exact isFrac_const a
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- Step 3. All elements of `T[1/f]` are fractions `p(s)/(1 + s²)ᵏ`. -/
theorem isFrac (x : Frac f₀) : IsFrac x := by
  obtain ⟨g, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f₀) x
  have hr : IsFrac r := by
    rw [r_eq]
    refine (isFrac_const _).mul ?_
    have := IsFrac.poly (1 + Polynomial.X ^ 2)
    rwa [map_add, map_one, map_pow, Polynomial.aeval_X] at this
  have hrn : IsFrac (r ^ n) := by
    induction n with
    | zero => simpa using isFrac_const 1
    | succ n ih => rw [pow_succ]; exact ih.mul hr
  have e : IsLocalization.mk' (Frac f₀) g (⟨f₀ ^ n, n, rfl⟩ : Submonoid.powers f₀) = inc f₀ g * r ^ n := by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    have h : inc f₀ f₀ * r = 1 := IsLocalization.Away.mul_invSelf f₀
    change _ = inc f₀ g * r ^ n * inc f₀ (f₀ ^ n)
    rw [map_pow, mul_assoc, ← mul_pow, mul_comm r, h, one_pow, mul_one]
  change IsFrac (IsLocalization.mk' (Frac f₀) g (⟨f₀ ^ n, n, rfl⟩ : Submonoid.powers f₀))
  rw [e]
  exact (isFrac_inc g).mul hrn

/-- The line through `(0, 1)` and `(cos t, sin t)` meets the line `y = 0` exactly at `(s(t), 0)`. -/
theorem projection {t : ℝ} (ht : Real.sin t ≠ 1) (P : ℝ × ℝ) :
    P ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (Real.cos t, Real.sin t)] ∧ P.2 = 0 ↔
      P = (Real.cos t / (1 - Real.sin t), 0) := by
  have h : 1 - Real.sin t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  obtain ⟨x, y⟩ := P
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, Prod.mk.injEq, vsub_eq_sub, vadd_eq_add, Prod.mk_sub_mk,
    Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, sub_zero, add_zero]
  constructor
  · rintro ⟨⟨l, h1, h2⟩, rfl⟩
    refine ⟨?_, rfl⟩
    rw [eq_div_iff h]
    linear_combination -(1 - Real.sin t) * h1 - Real.cos t * h2
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨1 / (1 - Real.sin t), by ring, ?_⟩, rfl⟩
    field_simp
    ring

/-- `ring.circle.cut`, all parts. -/
theorem cut :
    (∀ f : Trig, f ≠ 0 → List.TFAE [∃ t : ℝ, val t f = 0,
      ∀ J : Ideal (Localization.Away f), ∃ g, J = Ideal.span {g},
      IsDomain (Localization.Away f) ∧ UniqueFactorizationMonoid (Localization.Away f)]) ∧
    -- the ring `T[1/f]` for `f = 1 - sin t` and `s = cos t / (1 - sin t)`
    (∃ s v : Localization.Away (1 - sin 1 : Trig),
      s * algebraMap Trig _ (1 - sin 1) = algebraMap Trig _ (cos 1) ∧ (1 + s ^ 2) * v = 1 ∧
      ∀ x, ∃ (p : Polynomial ℝ) (k : ℕ), x = Polynomial.aeval s p * v ^ k) ∧
    -- the projection from the point `(0, 1)`
    (∀ t : ℝ, Real.sin t ≠ 1 → ∀ P : ℝ × ℝ,
      P ∈ line[ℝ, ((0, 1) : ℝ × ℝ), (Real.cos t, Real.sin t)] ∧ P.2 = 0 ↔
        P = (Real.cos t / (1 - Real.sin t), 0)) := by
  refine ⟨fun f hf => ?_, ⟨s, v, ?_, s_v, isFrac⟩, fun t => projection⟩
  · have := frac_domain hf
    tfae_have 1 → 2 := fun ⟨t, ht⟩ => principal hf ht
    tfae_have 2 → 3 := fun h => by
      exact ⟨this, unique_of_principal (Localization.Away f) h⟩
    tfae_have 3 → 1 := fun h => by
      by_contra no
      exact not_unique hf (not_exists.mp no) h.2
    tfae_finish
  · change inc f₀ (cos 1) * r * inc f₀ f₀ = inc f₀ (cos 1)
    have h : inc f₀ f₀ * r = 1 := IsLocalization.Away.mul_invSelf f₀
    rw [mul_assoc, mul_comm r, h, mul_one]

end

end Arche.Lessons.Next.N1Circle.Cut
