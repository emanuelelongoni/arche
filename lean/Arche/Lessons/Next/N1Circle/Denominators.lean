import Arche.Lessons.Next.N1Circle.FiveHalf
import Arche.Lessons.Next.N1Circle.Gcd
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic

/-!
# Which denominators help?

The solution of `x.ring.circle.which-denominators`: the ring `T[1/q]` for `q = 2 - cos t`, and the
ring `R[1/3]` for the numbers `a + b w`, `w = i √5`.
-/

namespace Arche.Lessons.Next.N1Circle.Denominators

noncomputable section

/-! ## Division by `q = 2 - cos t` -/

section Circle

/-- The function `q = 2 - cos t`. -/
def q : Trig := 2 - cos 1

theorem val_q (t : ℝ) : val t q ≠ 0 := by
  have h : val t q = ((2 - Real.cos t : ℝ) : ℂ) := by
    rw [q, Subalgebra.coe_sub, map_sub, val_cos]
    rw [show ((2 : Trig) : A) = 2 from rfl, map_ofNat]
    push_cast
    simp
  rw [h, Complex.ofReal_ne_zero]
  linarith [Real.cos_le_one t]

theorem q_ne_zero : q ≠ 0 := fun h => val_q 0 (by rw [h]; simp)

variable {S : Type*} [CommRing S] [Algebra Trig S] [IsLocalization.Away q S]

/-- The value of a fraction `g/qⁱ` at `t`; it exists because `q` does not vanish. -/
theorem exists_value (S : Type*) [CommRing S] [Algebra Trig S] [IsLocalization.Away q S] (t : ℝ) :
    ∃ v : S →+* ℂ, ∀ g : Trig, v (algebraMap Trig S g) = val t g := by
  let v₀ : Trig →+* ℂ := (val t).comp Trig.val.toRingHom
  have hu : IsUnit (v₀ q) := isUnit_iff_ne_zero.mpr (val_q t)
  exact ⟨IsLocalization.Away.lift q hu, fun g => IsLocalization.Away.lift_eq q hu g⟩

/-- A multiple of `f` in `T[1/q]` vanishes at the zeros of `f`. -/
theorem val_of_dvd {f g : Trig} {t : ℝ} (hf : val t f = 0)
    (h : algebraMap Trig S f ∣ algebraMap Trig S g) : val t g = 0 := by
  obtain ⟨v, hv⟩ := exists_value S t
  have h1 := map_dvd v h
  rw [hv, hv, hf] at h1
  exact zero_dvd_iff.mp h1

/-- The powers of `q` have no zeros on the circle. -/
theorem circ_pow (n : ℕ) : circ (zeros (q ^ n)) = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun a ha => ?_
  obtain ⟨t, rfl⟩ := exists_angle (mem_circ.mp ha).2
  have h := (mem_circ_zeros (pow_ne_zero n q_ne_zero) t).mp ha
  rw [Subalgebra.coe_pow, map_pow] at h
  exact pow_ne_zero n (val_q t) h

theorem sin_ne_zero : sin 1 ≠ 0 := Degree.sine.2.1.ne_zero

/-- Step 1. If `g h = qⁿ sin t` and `g` has no zero on the circle, then `g` divides `qⁿ`. -/
theorem dvd_pow {g h : Trig} {n : ℕ} (e : g * h = q ^ n * sin 1) (hg : circ (zeros g) = 0) :
    g ∣ q ^ n := by
  have hq := pow_ne_zero n q_ne_zero
  have h0 : g * h ≠ 0 := e ▸ mul_ne_zero hq sin_ne_zero
  have g0 := left_ne_zero_of_mul h0
  rw [dvd_iff g0 hq, Multiset.le_iff_count]
  intro a
  by_cases ha : ‖a‖ = 1
  · have : a ∉ zeros g := fun h => by
      have := mem_circ.mpr ⟨h, ha⟩
      rw [hg] at this
      exact Multiset.notMem_zero _ this
    rw [Multiset.count_eq_zero_of_notMem this]
    exact Nat.zero_le _
  · have h1 := congrArg (Multiset.count a) (congrArg zeros e)
    rw [zeros_mul g0 (right_ne_zero_of_mul h0), zeros_mul hq sin_ne_zero, Multiset.count_add,
      Multiset.count_add, Gcd.zeros_sin] at h1
    have h2 : ({1, -1} : Multiset ℂ).count a = 0 := Multiset.count_eq_zero_of_notMem fun h => by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with rfl | rfl <;> simp at ha
    omega

/-- Step 1. The zeros `0` and `π` do not split: one of the factors has no zero on the circle. -/
theorem no_zero {g h : Trig} {n : ℕ} (e : g * h = q ^ n * sin 1) :
    circ (zeros g) = 0 ∨ circ (zeros h) = 0 := by
  have hq := pow_ne_zero n q_ne_zero
  have h0 : g * h ≠ 0 := e ▸ mul_ne_zero hq sin_ne_zero
  have g0 := left_ne_zero_of_mul h0
  have h0 := right_ne_zero_of_mul h0
  have h1 := congrArg (fun f => (circ (zeros f)).card) e
  simp only [zeros_mul g0 h0, zeros_mul hq sin_ne_zero, circ_add, circ_pow, Gcd.zeros_sin,
    zero_add, Multiset.card_add] at h1
  have h2 : circ ({1, -1} : Multiset ℂ) = {1, -1} := Multiset.filter_eq_self.mpr (by simp)
  rw [h2] at h1
  obtain ⟨i, hi⟩ := (zeros_symm g0).even_iff.mp (even_zeros g0)
  obtain ⟨j, hj⟩ := (zeros_symm h0).even_iff.mp (even_zeros h0)
  have h3 : ({1, -1} : Multiset ℂ).card = 2 := rfl
  rw [← Multiset.card_eq_zero, ← Multiset.card_eq_zero]
  omega

/-- Step 1. In `T[1/q]` the function `sin t` is irreducible. -/
theorem sin_irreducible : Irreducible (algebraMap Trig S (sin 1)) := by
  have qu : IsUnit (algebraMap Trig S q) := IsLocalization.Away.algebraMap_isUnit q
  have inj : Function.Injective (algebraMap Trig S) := IsLocalization.injective S
    (M := Submonoid.powers q) (powers_le_nonZeroDivisors_of_noZeroDivisors q_ne_zero)
  refine ⟨fun hu => ?_, fun x y e => ?_⟩
  · have h := val_of_dvd (S := S) (f := sin 1) (g := 1) (t := 0) (by simp)
      (by rw [map_one]; exact hu.dvd)
    simp at h
  · obtain ⟨i, g, hg⟩ := IsLocalization.Away.surj q x
    obtain ⟨j, h, hh⟩ := IsLocalization.Away.surj q y
    have e1 : g * h = q ^ (i + j) * sin 1 := inj (by
      rw [map_mul, map_mul, ← hg, ← hh, e, map_pow, pow_add]; ring)
    have unit {x : S} {g : Trig} {i n : ℕ} (hg : x * algebraMap Trig S q ^ i = algebraMap Trig S g)
        (hd : g ∣ q ^ n) : IsUnit x := by
      have h1 := isUnit_of_dvd_unit (map_dvd (algebraMap Trig S) hd)
        (by rw [map_pow]; exact qu.pow n)
      rw [← hg] at h1
      exact isUnit_of_mul_isUnit_left h1
    rcases no_zero e1 with h1 | h1
    · exact Or.inl (unit hg (dvd_pow e1 h1))
    · exact Or.inr (unit hh (dvd_pow ((mul_comm h g).trans e1) h1))

/-- Step 2. In `T[1/q]` the function `sin t` is not prime. -/
theorem sin_not_prime : ¬ Prime (algebraMap Trig S (sin 1)) := by
  intro hp
  have h := map_dvd (algebraMap Trig S) Degree.sine.2.2.2.1
  rw [map_mul] at h
  rcases hp.dvd_or_dvd h with h | h
  · -- the first factor is `-2` at `π`
    have := val_of_dvd (t := Real.pi) (by simp) h
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, map_sub, map_add, val_cos, val_sin] at this
    norm_num at this
  · -- the second factor is `2` at `0`
    have := val_of_dvd (t := 0) (by simp) h
    rw [Subalgebra.coe_add, Subalgebra.coe_add, map_add, map_add, val_cos, val_sin] at this
    norm_num at this

end Circle

/-! ## Division by `3` -/

section Three

open FiveHalf (w w_sq coords_unique R el exists_el el_mul)

theorem el_inj {a b c d : ℤ} (h : el a b = el c d) : a = c ∧ b = d :=
  coords_unique (congrArg (Subtype.val : R → ℂ) h)

/-- The ring `R[1/3] = {z / 3 ^ k : z ∈ R, k ≥ 0}`. -/
def K : Subring ℂ where
  carrier := {z | ∃ (r : R) (k : ℕ), z = r / 3 ^ k}
  mul_mem' := by
    rintro _ _ ⟨r, k, rfl⟩ ⟨s, l, rfl⟩
    exact ⟨r * s, k + l, by push_cast; rw [pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨r, k, rfl⟩ ⟨s, l, rfl⟩
    refine ⟨r * 3 ^ l + s * 3 ^ k, k + l, ?_⟩
    simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, show ((3 : R) : ℂ) = 3 from rfl]
    rw [pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨r, k, rfl⟩
    exact ⟨-r, k, by push_cast; ring⟩

@[simp] theorem three_K : ((3 : K) : ℂ) = 3 := rfl

/-- The inclusion of `R` in `R[1/3]`. -/
def inc : R →+* K := Subring.inclusion fun z hz => ⟨⟨z, hz⟩, 0, by simp⟩

@[simp] theorem inc_coe (r : R) : (inc r : ℂ) = r := rfl

theorem inc_injective : Function.Injective inc := Subring.inclusion_injective _

/-- The number `1/3` in `R[1/3]`. -/
def third : K := ⟨1 / 3, 1, 1, by simp⟩

theorem three_third : (3 : K) * third = 1 := Subtype.ext (by simp [third])

theorem exists_inc (x : K) : ∃ (a b : ℤ) (k : ℕ), 3 ^ k * x = inc (el a b) := by
  obtain ⟨_, r, k, rfl⟩ := x
  obtain ⟨a, b, rfl⟩ := exists_el r
  exact ⟨a, b, k, Subtype.ext (by
    simp only [Subring.coe_mul, Subring.coe_pow, three_K, inc_coe]; field_simp)⟩

theorem third_pow_mul (x : K) (k : ℕ) : third ^ k * (3 ^ k * x) = x := by
  rw [← mul_assoc, ← mul_pow, mul_comm third, three_third, one_pow, one_mul]

theorem int_mul_el (n a b : ℤ) : (n : R) * el a b = el (n * a) (n * b) :=
  Subtype.ext (by simp only [el, Subring.coe_mul]; push_cast; ring)

/-- Step 3. In `R` the number `a + b w` is a multiple of `1 + 2 w` exactly if `21` divides
`b - 2 a`. -/
theorem dvd_el_iff (a b : ℤ) : el 1 2 ∣ el a b ↔ 21 ∣ b - 2 * a := by
  have h21 : el 1 2 * el 1 (-2) = ((21 : ℤ) : R) := by
    rw [el_mul]; exact Subtype.ext (by simp only [el]; push_cast; norm_num; rfl)
  have hm : el a b * el 1 (-2) = el (a + 10 * b) (b - 2 * a) := by
    rw [el_mul]; congr 1 <;> ring
  constructor
  · rintro ⟨r, e⟩
    obtain ⟨x, y, rfl⟩ := exists_el r
    have h : el (a + 10 * b) (b - 2 * a) = el (21 * x) (21 * y) := by
      rw [← hm, e, ← int_mul_el, ← h21]; ring
    exact ⟨y, (el_inj h).2⟩
  · rintro ⟨y, hy⟩
    -- then `a + 10 b = 21 a + 10 (b - 2 a)` is divisible by `21`, too
    have hx : a + 10 * b = 21 * (a + 10 * y) := by linear_combination 10 * hy
    refine ⟨el (a + 10 * y) y, ?_⟩
    have h2 : el 1 (-2) ≠ 0 := fun h => by
      have := el_inj (a := 1) (b := -2) (c := 0) (d := 0)
        (h.trans (Subtype.ext (by simp [el])))
      omega
    apply mul_right_cancel₀ h2
    rw [hm, hx, hy, ← int_mul_el, ← h21]; ring

/-- Step 3. In `R[1/3]` it is one exactly if `7` divides `b - 2 a`. -/
theorem inc_dvd_iff (a b : ℤ) : inc (el 1 2) ∣ inc (el a b) ↔ 7 ∣ b - 2 * a := by
  have p7 : Prime (7 : ℤ) := by norm_num
  constructor
  · rintro ⟨x, e⟩
    obtain ⟨c, d, j, hx⟩ := exists_inc x
    have h : el 1 2 ∣ el (3 ^ j * a) (3 ^ j * b) := by
      refine ⟨el c d, inc_injective ?_⟩
      rw [map_mul, ← hx, mul_left_comm, ← e, ← int_mul_el, map_mul, map_intCast]
      push_cast; rfl
    rw [dvd_el_iff] at h
    have h' : (7 : ℤ) ∣ 3 ^ j * (b - 2 * a) :=
      (show (7 : ℤ) ∣ 21 by norm_num).trans (by convert h using 1; ring)
    exact (p7.dvd_or_dvd h').resolve_left fun h => absurd (p7.dvd_of_dvd_pow h) (by norm_num)
  · intro h
    have h' : el 1 2 ∣ el (3 * a) (3 * b) := by
      rw [dvd_el_iff]
      rw [show 3 * b - 2 * (3 * a) = 3 * (b - 2 * a) by ring]
      exact mul_dvd_mul_left 3 h
    have e : inc (el a b) = third * inc (el (3 * a) (3 * b)) := by
      rw [← int_mul_el, map_mul, map_intCast, ← mul_assoc]
      push_cast
      rw [mul_comm third, three_third, one_mul]
    exact e ▸ (map_dvd inc h').mul_left _

/-- `R[1/3]` is the ring of fractions of `R` with powers of `3` as denominators. -/
theorem isLocalization : @IsLocalization.Away R _ 3 K _ inc.toAlgebra := by
  let _ : Algebra R K := inc.toAlgebra
  refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
  · rintro ⟨_, n, rfl⟩
    change IsUnit (inc (3 ^ n))
    rw [map_pow, map_ofNat]
    exact (IsUnit.of_mul_eq_one third three_third).pow n
  · intro x
    obtain ⟨a, b, k, h⟩ := exists_inc x
    refine ⟨(el a b, ⟨3 ^ k, k, rfl⟩), ?_⟩
    change x * inc (3 ^ k) = inc (el a b)
    rw [map_pow, map_ofNat, mul_comm, h]
  · intro x y h
    exact ⟨1, by rw [inc_injective h]⟩

/-- The map `a + b w ↦ a + 3 b` from `R` to `ℤ/7`: modulo `7` the square of `3` is `-5`. -/
theorem exists_mod : ∃ f : R →+* ZMod 7, ∀ a b : ℤ, f (el a b) = a + 3 * b := by
  choose c d h using exists_el
  have hc (a b : ℤ) : c (el a b) = a ∧ d (el a b) = b :=
    (el_inj (h (el a b))).imp Eq.symm Eq.symm
  let g : R → ZMod 7 := fun r => c r + 3 * d r
  have hg (a b : ℤ) : g (el a b) = a + 3 * b := by simp only [g, (hc a b).1, (hc a b).2]
  have h7 : (14 : ZMod 7) = 0 := by decide
  have e1 : (1 : R) = el 1 0 := Subtype.ext (by simp [el])
  have e0 : (0 : R) = el 0 0 := Subtype.ext (by simp [el])
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hg⟩
  · rw [e1, hg]; simp
  · intro x y
    obtain ⟨a, b, rfl⟩ := exists_el x
    obtain ⟨a', b', rfl⟩ := exists_el y
    rw [el_mul, hg, hg, hg]
    push_cast
    linear_combination -(b * b' : ZMod 7) * h7
  · rw [e0, hg]; simp
  · intro x y
    obtain ⟨a, b, rfl⟩ := exists_el x
    obtain ⟨a', b', rfl⟩ := exists_el y
    have : el a b + el a' b' = el (a + a') (b + b') :=
      Subtype.ext (by simp only [el, Subring.coe_add]; push_cast; ring)
    rw [this, hg, hg, hg]
    push_cast
    ring

/-- Step 3. The map `(a + b w)/3ᵏ ↦ (a + 3 b)/3ᵏ` is a ring homomorphism from `R[1/3]` onto `ℤ/7`
that sends exactly the multiples of `1 + 2 w` to `0`. -/
theorem exists_onto : ∃ f : K →+* ZMod 7, (∀ a b : ℤ, f (inc (el a b)) = a + 3 * b) ∧
    Function.Surjective f ∧ ∀ x, f x = 0 ↔ inc (el 1 2) ∣ x := by
  let _ : Algebra R K := inc.toAlgebra
  have := isLocalization
  obtain ⟨f₀, h₀⟩ := exists_mod
  have hu : IsUnit (f₀ 3) := by
    rw [map_ofNat]; exact IsUnit.of_mul_eq_one 5 (by decide)
  let f : K →+* ZMod 7 := IsLocalization.Away.lift (3 : R) hu
  have hf (a b : ℤ) : f (inc (el a b)) = a + 3 * b := by
    rw [← h₀]; exact IsLocalization.Away.lift_eq (3 : R) hu (el a b)
  refine ⟨f, hf, fun z => ⟨inc (el z.val 0), by rw [hf]; simp⟩, fun x => ?_⟩
  obtain ⟨a, b, k, h⟩ := exists_inc x
  have h1 : f x = 0 ↔ f (inc (el a b)) = 0 := by
    have h3 : IsUnit (f (3 ^ k)) := by
      rw [map_pow, map_ofNat, ← map_ofNat f₀]; exact hu.pow k
    rw [← h, map_mul, h3.mul_right_eq_zero]
  have h2 : inc (el 1 2) ∣ x ↔ inc (el 1 2) ∣ inc (el a b) :=
    ⟨fun hd => h ▸ hd.mul_left _, fun hd => by
      rw [← third_pow_mul x k, h]; exact hd.mul_left _⟩
  rw [h1, h2, inc_dvd_iff, hf]
  -- `a + 3 b = 3 (b - 2 a) + 7 a`
  have e : ((a : ZMod 7) + 3 * b) = ((3 * (b - 2 * a) + 7 * a : ℤ) : ZMod 7) := by
    push_cast; ring
  rw [e, ← Int.cast_zero, ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  omega

/-- The number `w` in `R[1/3]`. -/
def wK : K := inc (el 0 1)

theorem wK_sq : wK * wK = -5 := Subtype.ext (by
  simp [wK, el, w_sq, show ((5 : K) : ℂ) = 5 from rfl])

theorem inc_el (a b : ℤ) : inc (el a b) = a + b * wK := Subtype.ext (by simp [wK, el])

/-- Step 3. The quotient by `1 + 2 w` is the field `ℤ/7`. -/
theorem quotient_iso : Nonempty ((K ⧸ Ideal.span {(1 + 2 * wK : K)}) ≃+* ZMod 7) := by
  obtain ⟨f, -, hs, hk⟩ := exists_onto
  have h : Ideal.span {(1 + 2 * wK : K)} = RingHom.ker f := by
    ext x
    rw [Ideal.mem_span_singleton, RingHom.mem_ker, hk, inc_el]
    push_cast; rfl
  rw [h]
  exact ⟨RingHom.quotientKerEquivOfSurjective hs⟩

/-- Step 3. So `1 + 2 w` is prime in `R[1/3]`. -/
theorem prime_plus : Prime (1 + 2 * wK) := by
  obtain ⟨e⟩ := quotient_iso
  have h0 : (1 + 2 * wK : K) ≠ 0 := fun h => by
    have h1 : inc (el 1 2) = inc (el 0 0) := by rw [inc_el, inc_el]; push_cast; rw [h]; ring
    exact absurd (el_inj (inc_injective h1)).1 one_ne_zero
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hd : IsDomain (K ⧸ Ideal.span {(1 + 2 * wK : K)}) := e.injective.isDomain e.toRingHom
  exact (Ideal.span_singleton_prime h0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp hd)

/-- The conjugation `a + b w ↦ a - b w` of `R[1/3]`. -/
theorem exists_conj : ∃ σ : K ≃+* K, σ wK = -wK := by
  have hw : (starRingEnd ℂ) w = -w := by simp [w]
  have h (z : ℂ) (hz : z ∈ K) : (starRingEnd ℂ) z ∈ K := by
    obtain ⟨r, k, rfl⟩ := hz
    obtain ⟨a, b, rfl⟩ := exists_el r
    exact ⟨el a (-b), k, by
      simp only [el, map_div₀, map_pow, map_add, map_mul, map_intCast, hw, map_ofNat]
      push_cast
      ring⟩
  let σ : K →+* K := (starRingEnd ℂ).restrict K K h
  have hσ (x : K) : σ (σ x) = x := Subtype.ext (Complex.conj_conj (x : ℂ))
  exact ⟨RingEquiv.ofRingHom σ σ (RingHom.ext hσ) (RingHom.ext hσ), Subtype.ext (by
    change (starRingEnd ℂ) ((wK : K) : ℂ) = _
    simp [wK, el, hw])⟩

/-- Step 3. Conjugation gives the same for `1 - 2 w`. -/
theorem prime_minus : Prime (1 - 2 * wK) := by
  obtain ⟨σ, hσ⟩ := exists_conj
  have h := (MulEquiv.prime_iff σ).mpr prime_plus
  rw [map_add, map_mul, map_one, map_ofNat, hσ] at h
  convert h using 1
  ring

/-- If a number is a product of two primes, up to a unit, then each of its factorisations into
irreducible elements consists of these two primes, up to units. -/
theorem two_primes {M : Type*} [CommRing M] [IsDomain M] {p r : M} (hp : Prime p) (hr : Prime r)
    {s : Multiset M} (hs : ∀ x ∈ s, Irreducible x) (h : Associated s.prod (p * r)) :
    ∃ x y, s = {x, y} ∧ Associated x p ∧ Associated y r := by
  have take {p : M} (hp : Prime p) {s : Multiset M} (hs : ∀ x ∈ s, Irreducible x)
      (h : p ∣ s.prod) : ∃ x t, s = x ::ₘ t ∧ Associated x p := by
    obtain ⟨x, hx, hd⟩ := hp.exists_mem_multiset_dvd h
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
    exact ⟨x, t, rfl, ((hp.irreducible.associated_of_dvd (hs x hx) hd)).symm⟩
  obtain ⟨x, t, rfl, hx⟩ := take hp hs ((dvd_mul_right p r).trans h.symm.dvd)
  rw [Multiset.prod_cons] at h
  have h1 : Associated t.prod r := h.of_mul_left hx (hs x (by simp)).ne_zero
  obtain ⟨y, v, rfl, hy⟩ := take hr (fun z hz => hs z (Multiset.mem_cons_of_mem hz)) h1.symm.dvd
  rw [Multiset.prod_cons] at h1
  have h2 : IsUnit v.prod := by
    refine associated_one_iff_isUnit.mp (Associated.of_mul_left (a := y) (c := r) ?_ hy
      (hs y (by simp)).ne_zero)
    rwa [mul_one]
  have h3 : v = 0 := Multiset.eq_zero_of_forall_notMem fun z hz =>
    (hs z (by simp [hz])).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hz) h2)
  exact ⟨x, y, by rw [h3]; rfl, hx, hy⟩

theorem twenty_one : (21 : K) = (1 + 2 * wK) * (1 - 2 * wK) := by linear_combination 4 * wK_sq

theorem seven : (7 : K) = third * (1 + 2 * wK) * (1 - 2 * wK) := by
  linear_combination -7 * three_third + third * twenty_one

end Three

/-- **`x.ring.circle.which-denominators.solution`**. (a) In `T[1/q]`, `q = 2 - cos t`, the function
`sin t` is irreducible and not prime. (b) In `R[1/3]` the numbers `1 + 2 w` and `1 - 2 w` are prime,
`R[1/3]/(1 + 2 w)` is the field with `7` elements, `3` is a unit and `7` is `1/3` times the product
of the two primes; and every factorisation of `21` into irreducible elements consists of these two
primes, up to units and order. -/
theorem which_denominators :
    (Irreducible (algebraMap Trig (Localization.Away (2 - cos 1 : Trig)) (sin 1)) ∧
      ¬ Prime (algebraMap Trig (Localization.Away (2 - cos 1 : Trig)) (sin 1))) ∧
    ((wK : ℂ) = Complex.I * (Real.sqrt 5 : ℝ) ∧
      (∀ z : ℂ, z ∈ K ↔ ∃ (a b : ℤ) (k : ℕ), z = (a + b * (wK : ℂ)) / 3 ^ k)) ∧
    (Prime (1 + 2 * wK) ∧ Prime (1 - 2 * wK) ∧
      Nonempty ((K ⧸ Ideal.span {(1 + 2 * wK : K)}) ≃+* ZMod 7)) ∧
    (3 * third = 1 ∧ (7 : K) = third * (1 + 2 * wK) * (1 - 2 * wK) ∧ (21 : K) = 3 * 7 ∧
      (21 : K) = (1 + 2 * wK) * (1 - 2 * wK)) ∧
    ∀ s : Multiset K, (∀ x ∈ s, Irreducible x) → Associated s.prod 21 →
      ∃ x y, s = {x, y} ∧ Associated x (1 + 2 * wK) ∧ Associated y (1 - 2 * wK) := by
  have hw : (wK : ℂ) = FiveHalf.w := by simp [wK, FiveHalf.el]
  have : IsLocalization.Away q (Localization.Away (2 - cos 1 : Trig)) :=
    inferInstanceAs (IsLocalization.Away q (Localization.Away q))
  refine ⟨⟨sin_irreducible (S := Localization.Away (2 - cos 1 : Trig)),
      sin_not_prime (S := Localization.Away (2 - cos 1 : Trig))⟩, ⟨hw, fun z => ⟨?_, ?_⟩⟩,
    ⟨prime_plus, prime_minus, quotient_iso⟩, ⟨three_third, seven, by norm_num, twenty_one⟩,
    fun s hs h => two_primes prime_plus prime_minus hs (twenty_one ▸ h)⟩
  · rintro ⟨r, k, rfl⟩
    obtain ⟨a, b, rfl⟩ := FiveHalf.exists_el r
    exact ⟨a, b, k, by rw [hw]; rfl⟩
  · rintro ⟨a, b, k, rfl⟩
    exact ⟨FiveHalf.el a b, k, by rw [hw]; rfl⟩

end

end Arche.Lessons.Next.N1Circle.Denominators
