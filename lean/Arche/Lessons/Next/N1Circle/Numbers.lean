import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# Eighty-one with two or four factors, and seven in two ways that are one
-/

namespace Arche.Lessons.Next.N1Circle.Numbers

open Zsqrtd

/-! ## Eighty-one -/

/-- The ring of the numbers `a + b w` with `w = i √14`; `⟨a, b⟩` stands for `a + b w`. -/
abbrev W : Type := ℤ√(-14)

theorem norm_eq (z : W) : z.norm = z.re ^ 2 + 14 * z.im ^ 2 := by
  rw [norm_def]; ring

instance : IsDomain W := by
  have : NoZeroDivisors W := ⟨fun {x y} h => by
    have := congrArg Zsqrtd.norm h
    rw [norm_mul, norm_zero, mul_eq_zero, norm_eq_zero_iff (by norm_num),
      norm_eq_zero_iff (by norm_num)] at this
    exact this⟩
  exact NoZeroDivisors.to_isDomain W

/-- For `b ≠ 0` the norm is at least `14`. -/
theorem im_eq_zero {z : W} (h : z.norm < 14) : z.im = 0 := by
  by_contra hb
  have h1 : 0 < z.im ^ 2 := by positivity
  rw [norm_eq] at h
  nlinarith [sq_nonneg z.re]

/-- `N(z) = 1` only for `z = ±1`. -/
theorem norm_one_iff (z : W) : z.norm = 1 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    have hb := im_eq_zero (z := z) (by omega)
    rw [norm_eq, hb] at h
    have : z.re ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.1 this with h1 | h1
    · exact Or.inl (Zsqrtd.ext h1 hb)
    · exact Or.inr (Zsqrtd.ext h1 hb)
  · rintro (rfl | rfl) <;> simp

/-- The units are `±1`. -/
theorem unit_iff (z : W) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg Zsqrtd.norm u.mul_inv
    rw [norm_mul, norm_one] at h
    have h0 := norm_nonneg (by norm_num : (-14 : ℤ) ≤ 0) (u : W)
    exact (norm_one_iff _).1 (Int.eq_one_of_mul_eq_one_right h0 h)
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg

theorem one_lt_norm {z : W} (h0 : z ≠ 0) (hu : ¬ IsUnit z) : 1 < z.norm := by
  have h1 := norm_nonneg (by norm_num : (-14 : ℤ) ≤ 0) z
  have h2 : z.norm ≠ 0 := by rwa [Ne, norm_eq_zero_iff (by norm_num)]
  have h3 : z.norm ≠ 1 := by rwa [Ne, norm_one_iff, ← unit_iff]
  omega

/-- Every nonzero nonunit is a product of irreducible elements, by induction on the norm. -/
theorem factorisations (z : W) (h0 : z ≠ 0) (hu : ¬ IsUnit z) :
    ∃ s : Multiset W, (∀ x ∈ s, Irreducible x) ∧ s.prod = z := by
  induction hn : z.norm.toNat using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    by_cases hz : Irreducible z
    · exact ⟨{z}, by simpa using hz, by simp⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ : ∃ x y, z = x * y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
        by_contra hcon
        push Not at hcon
        exact hz ⟨hu, fun x y e => or_iff_not_imp_left.2 (hcon x y e)⟩
      have hx0 := left_ne_zero_of_mul h0
      have hy0 := right_ne_zero_of_mul h0
      have nx := one_lt_norm hx0 hx
      have ny := one_lt_norm hy0 hy
      rw [norm_mul] at hn
      -- both have a smaller norm
      have lx : x.norm < x.norm * y.norm := by nlinarith
      have ly : y.norm < x.norm * y.norm := by nlinarith
      obtain ⟨s, hs, rfl⟩ := ih _ (by omega) x hx0 hx rfl
      obtain ⟨t, ht, rfl⟩ := ih _ (by omega) y hy0 hy rfl
      exact ⟨s + t, fun a ha => (Multiset.mem_add.1 ha).elim (hs a) (ht a), Multiset.prod_add s t⟩

/-- No element has the norm `3` or `27`: the three cases `b = 0`, `b = ±1` and `|b| ≥ 2`. -/
theorem no_norm (z : W) : z.norm ≠ 3 ∧ z.norm ≠ 27 := by
  have key : ∀ n : ℤ, (n = 3 ∨ n = 27) → z.norm ≠ n := by
    intro n hn h
    rw [norm_eq] at h
    have hn' : n ≤ 27 := by omega
    have ha : -6 < z.re ∧ z.re < 6 := abs_lt.1 (abs_lt_of_sq_lt_sq (by
      nlinarith [sq_nonneg z.im]) (by norm_num))
    have hb : -2 < z.im ∧ z.im < 2 := abs_lt.1 (abs_lt_of_sq_lt_sq (by
      nlinarith [sq_nonneg z.re]) (by norm_num))
    obtain ⟨a1, a2⟩ := ha
    obtain ⟨b1, b2⟩ := hb
    generalize z.re = a at *
    generalize z.im = b at *
    interval_cases b <;> interval_cases a <;> omega
  exact ⟨key 3 (Or.inl rfl), key 27 (Or.inr rfl)⟩

/-- The elements of norm `9` are `±3`. -/
theorem norm_nine (z : W) : z.norm = 9 ↔ z = 3 ∨ z = -3 := by
  constructor
  · intro h
    have hb := im_eq_zero (z := z) (by omega)
    rw [norm_eq, hb] at h
    have : (z.re - 3) * (z.re + 3) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (Zsqrtd.ext (by simp; omega) (by simpa using hb))
    · exact Or.inr (Zsqrtd.ext (by simp; omega) (by simpa using hb))
  · rintro (rfl | rfl) <;> decide

/-- A nonunit is irreducible if no two nonunits have it as product. -/
theorem irreducible_of {z : W} (hu : ¬ IsUnit z)
    (h : ∀ x y, z = x * y → 1 < x.norm → 1 < y.norm → False) (h0 : z ≠ 0) : Irreducible z :=
  ⟨hu, fun x y e => by
    by_contra hn
    push Not at hn
    subst e
    exact h x y rfl (one_lt_norm (left_ne_zero_of_mul h0) hn.1)
      (one_lt_norm (right_ne_zero_of_mul h0) hn.2)⟩

/-- The number `3` is irreducible: the factors would have the norms `3` and `3`. -/
theorem three_irreducible : Irreducible (3 : W) := by
  refine irreducible_of (by rw [unit_iff]; decide) (fun x y e hx hy => ?_) (by decide)
  have h := congrArg Zsqrtd.norm e
  rw [norm_mul, show (3 : W).norm = 9 by decide] at h
  have h1 : x.norm ≤ 4 := by nlinarith
  have h3 := (no_norm x).1
  generalize x.norm = m at *
  generalize y.norm = n at *
  interval_cases m <;> omega

/-- An element of norm `81` that `3` does not divide is irreducible: the factors would have the
norms `3` and `27`, or `9` and `9`. -/
theorem irreducible_81 {z : W} (hz : z.norm = 81) (h3 : ¬ (3 : W) ∣ z) : Irreducible z := by
  refine irreducible_of (fun hu => ?_) (fun x y e hx hy => ?_) ?_
  · rw [unit_iff, ← norm_one_iff] at hu; omega
  · have h := congrArg Zsqrtd.norm e
    rw [norm_mul, hz] at h
    have hd : x.norm ∣ 3 ^ 4 := ⟨y.norm, by rw [← h]; norm_num⟩
    have hdn : x.norm.natAbs ∣ 3 ^ 4 := by
      have := Int.natAbs_dvd_natAbs.2 hd
      simpa using this
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hdn
    have hxk : x.norm = 3 ^ k := by
      have : x.norm = (x.norm.natAbs : ℤ) := by omega
      rw [this, hk']; push_cast; rfl
    interval_cases k
    · omega
    · exact (no_norm x).1 (by simpa using hxk)
    · -- the norms `9` and `9`: one factor is `±3`
      rcases (norm_nine x).1 (by simpa using hxk) with rfl | rfl
      · exact h3 ⟨y, e⟩
      · exact h3 ⟨-y, by rw [e]; ring⟩
    · exact (no_norm x).2 (by simpa using hxk)
    · rw [hxk] at h; omega
  · rintro rfl; simp at hz

theorem three_not_dvd (b : ℤ) : ¬ (3 : W) ∣ ⟨5, b⟩ := by
  rintro ⟨c, h⟩
  have := congrArg Zsqrtd.re h
  simp at this
  omega

/-- The claim `ring.factors.false-length` refutes: in a domain with factorisations into irreducible
elements, any two factorisations of an element have the same number of factors. -/
def LengthClaim : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R],
    (∀ a : R, a ≠ 0 → ¬ IsUnit a → ∃ s : Multiset R, (∀ x ∈ s, Irreducible x) ∧ s.prod = a) →
    ∀ s t : Multiset R, (∀ x ∈ s, Irreducible x) → (∀ x ∈ t, Irreducible x) → s.prod = t.prod →
      s.card = t.card

/-- `ring.factors.false-length.witness`. In the ring of the numbers `a + b w`, `w = i √14`, every
nonzero nonunit is a product of irreducible elements, and `81 = 3·3·3·3 = (5 + 2w)(5 - 2w)` with
irreducible factors. So the claim about the number of factors is false. -/
theorem eightyOne :
    (sqrtd * sqrtd = (-14 : W)) ∧ (∀ z : W, z.norm = z.re ^ 2 + 14 * z.im ^ 2) ∧
    (∀ z : W, IsUnit z ↔ z = 1 ∨ z = -1) ∧
    (∀ z : W, z ≠ 0 → ¬ IsUnit z →
      ∃ s : Multiset W, (∀ x ∈ s, Irreducible x) ∧ s.prod = z) ∧
    (∀ z : W, z.norm ≠ 3 ∧ z.norm ≠ 27) ∧ (∀ z : W, z.norm = 9 ↔ z = 3 ∨ z = -3) ∧
    (81 : W) = 3 * 3 * 3 * 3 ∧ (81 : W) = (5 + 2 * sqrtd) * (5 - 2 * sqrtd) ∧
    Irreducible (3 : W) ∧ Irreducible (5 + 2 * sqrtd : W) ∧ Irreducible (5 - 2 * sqrtd : W) ∧
    ¬ LengthClaim := by
  have h1 : (5 + 2 * sqrtd : W) = ⟨5, 2⟩ := by decide
  have h2 : (5 - 2 * sqrtd : W) = ⟨5, -2⟩ := by decide
  have i1 : Irreducible (5 + 2 * sqrtd : W) :=
    h1 ▸ irreducible_81 (by decide) (three_not_dvd 2)
  have i2 : Irreducible (5 - 2 * sqrtd : W) :=
    h2 ▸ irreducible_81 (by decide) (three_not_dvd (-2))
  refine ⟨by decide, norm_eq, unit_iff, factorisations, no_norm, norm_nine, by decide, by decide,
    three_irreducible, i1, i2, fun H => ?_⟩
  have := H W factorisations {3, 3, 3, 3} {5 + 2 * sqrtd, 5 - 2 * sqrtd}
    (by simpa using three_irreducible) (by simpa using ⟨i1, i2⟩) (by decide)
  simp at this

/-! ## Seven -/

/-- The ring of the real numbers `a + b √2` with whole numbers `a` and `b`. -/
abbrev V : Type := ℤ√2

/-- The unit `e = 3 + 2√2`, with the inverse `3 - 2√2`. -/
def e : Vˣ := ⟨3 + 2 * sqrtd, 3 - 2 * sqrtd, by decide, by decide⟩

/-- The inclusion of the ring in the real numbers. -/
noncomputable def toR : V →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem toR_injective : Function.Injective toR :=
  Zsqrtd.toReal_injective _ fun n h => by
    have : -2 < n ∧ n < 2 := by constructor <;> nlinarith
    obtain ⟨l, u⟩ := this
    interval_cases n <;> omega

instance : IsDomain V := toR_injective.isDomain toR

theorem toR_apply (z : V) : toR z = z.re + z.im * √2 := by
  simp [toR, Zsqrtd.toReal]

theorem toR_e : toR (e : V) = 3 + 2 * √2 := by
  rw [toR_apply, show (e : V) = ⟨3, 2⟩ by decide]
  norm_num

/-- The powers of `e` grow beyond all bounds. -/
theorem growth : Filter.Tendsto (fun n : ℕ => toR ((e : V) ^ n)) Filter.atTop Filter.atTop := by
  simp only [map_pow, toR_e]
  exact tendsto_pow_atTop_atTop_of_one_lt (by linarith [Real.sqrt_nonneg 2])

/-- So they are different units. -/
theorem pow_injective : Function.Injective (fun n : ℕ => e ^ n) := by
  have hm : StrictMono (fun n : ℕ => toR (e : V) ^ n) :=
    pow_right_strictMono₀ (by rw [toR_e]; linarith [Real.sqrt_nonneg 2])
  intro m n h
  apply hm.injective
  have := congrArg (fun u : Vˣ => toR (u : V)) h
  simpa using this

/-- `ring.factors.eg-root-two`. The two products for `7`; the unit `e`; the factors of the second
product are associates of those of the first; the powers of `e` are unbounded and different; and
without identifying associates `7` has infinitely many factorisations, `(3 + √2)eⁿ · (3 - √2)e⁻ⁿ`. -/
theorem seven :
    Function.Injective toR ∧ (∀ z : V, toR z = z.re + z.im * √2) ∧
    (7 : V) = (3 + sqrtd) * (3 - sqrtd) ∧ (7 : V) = (5 + 3 * sqrtd) * (5 - 3 * sqrtd) ∧
    (e : V) = 3 + 2 * sqrtd ∧ (((e⁻¹ : Vˣ) : V) : V) = 3 - 2 * sqrtd ∧
    (5 + 3 * sqrtd : V) = (3 - sqrtd) * (e : V) ∧ (5 - 3 * sqrtd : V) = (3 + sqrtd) * ((e⁻¹ : Vˣ) : V) ∧
    Associated (5 + 3 * sqrtd : V) (3 - sqrtd) ∧ Associated (5 - 3 * sqrtd : V) (3 + sqrtd) ∧
    Filter.Tendsto (fun n : ℕ => toR ((e : V) ^ n)) Filter.atTop Filter.atTop ∧
    Function.Injective (fun n : ℕ => e ^ n) ∧
    (∀ n : ℕ, ((3 + sqrtd) * ((e ^ n : Vˣ) : V)) * ((3 - sqrtd) * (((e ^ n)⁻¹ : Vˣ) : V)) = (7 : V)) ∧
    Irreducible (3 + sqrtd : V) ∧ Irreducible (3 - sqrtd : V) ∧
    {p : V × V | Irreducible p.1 ∧ Irreducible p.2 ∧ p.1 * p.2 = 7}.Infinite := by
  have h7 : (7 : V) = (3 + sqrtd) * (3 - sqrtd) := by decide
  have h1 : (5 + 3 * sqrtd : V) = (3 - sqrtd) * (e : V) := by decide
  have h2 : (5 - 3 * sqrtd : V) = (3 + sqrtd) * ((e⁻¹ : Vˣ) : V) := by decide
  have hn (n : ℕ) :
      ((3 + sqrtd) * ((e ^ n : Vˣ) : V)) * ((3 - sqrtd) * (((e ^ n)⁻¹ : Vˣ) : V)) = (7 : V) := by
    rw [mul_mul_mul_comm, Units.mul_inv, mul_one, h7]
  -- an element whose norm is the prime number `7` is irreducible
  have irr {z : V} (hz : z.norm = 7) : Irreducible z := by
    have hp : Prime (7 : ℤ) := by norm_num
    refine ⟨fun hu => ?_, fun x y exy => ?_⟩
    · rw [isUnit_iff_norm_isUnit, hz] at hu
      exact hp.not_isUnit hu
    · rw [isUnit_iff_norm_isUnit, isUnit_iff_norm_isUnit]
      exact hp.irreducible.isUnit_or_isUnit (by rw [← hz, exy, norm_mul])
  have i1 : Irreducible (3 + sqrtd : V) := irr (by decide)
  have i2 : Irreducible (3 - sqrtd : V) := irr (by decide)
  refine ⟨toR_injective, toR_apply, h7, by decide, by decide, by decide,
    h1, h2, ⟨e⁻¹, by rw [h1, mul_assoc, Units.mul_inv, mul_one]⟩,
    ⟨e, by rw [h2, mul_assoc, Units.inv_mul, mul_one]⟩, growth, pow_injective, hn, i1, i2, ?_⟩
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((3 + sqrtd) * ((e ^ n : Vˣ) : V), (3 - sqrtd) * (((e ^ n)⁻¹ : Vˣ) : V)))
    (fun m n h => ?_) fun n => ⟨?_, ?_, hn n⟩
  · have := mul_left_cancel₀ i1.ne_zero (Prod.ext_iff.1 h).1
    exact pow_injective (Units.ext this)
  · exact (associated_mul_unit_right _ _ (Units.isUnit _)).irreducible i1
  · exact (associated_mul_unit_right _ _ (Units.isUnit _)).irreducible i2

end Arche.Lessons.Next.N1Circle.Numbers
