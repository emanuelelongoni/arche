import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic

/-! Common definitions and the extension of a valuation from a domain to its field of fractions. -/

namespace Arche.Lessons.Valuations.Shared

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- `R`, as a subring of `K`, is the ring `{x : v x ≥ 0}` of the valuation `v`. -/
def IsRingOf (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    (v : AddValuation K (WithTop Γ)) : Prop :=
  ∀ x : K, 0 ≤ v x ↔ ∃ r : R, algebraMap R K r = x

section
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (w : AddValuation A (WithTop Γ)) (hw : ∀ a, w a = ⊤ → a = 0)

omit [IsDomain A] in
include hw in
/-- The value of a fraction does not depend on the representation. -/
lemma fraction_wellDefined {a b c d : A} (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    w a - w b = w c - w d := by
  have e : w a + w d = w c + w b := by rw [← w.map_mul, h, w.map_mul]
  have hb' : w b ≠ ⊤ := fun t => hb (hw b t)
  have hd' : w d ≠ ⊤ := fun t => hd (hw d t)
  lift w b to Γ using hb' with β
  lift w d to Γ using hd' with δ
  cases ha : w a with
  | top =>
    cases hc : w c with
    | top => rfl
    | coe γ => rw [ha, hc] at e; exact absurd e.symm (by simp [← WithTop.coe_add])
  | coe α =>
    cases hc : w c with
    | top => rw [ha, hc] at e; exact absurd e (by simp [← WithTop.coe_add])
    | coe γ =>
      rw [ha, hc] at e
      norm_cast at e ⊢
      rw [sub_eq_sub_iff_add_eq_add]; exact e

/-- `w (a / b) = w a - w b`, for a chosen representation. -/
noncomputable def value (x : K) : WithTop Γ :=
  w (IsLocalization.sec (nonZeroDivisors A) x).1 - w (IsLocalization.sec (nonZeroDivisors A) x).2

include hw in
lemma value_div (a : A) {b : A} (hb : b ≠ 0) :
    value w (algebraMap A K a / algebraMap A K b) = w a - w b := by
  have s := IsLocalization.sec_spec (nonZeroDivisors A) (algebraMap A K a / algebraMap A K b)
  unfold value
  generalize IsLocalization.sec (nonZeroDivisors A) (algebraMap A K a / algebraMap A K b) = p at s ⊢
  have hp : (p.2 : A) ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have hb' : algebraMap A K b ≠ 0 := by simpa using hb
  refine fraction_wellDefined w hw hp hb ?_
  apply IsFractionRing.injective A K
  rw [map_mul, map_mul, ← s]
  field_simp

/-- The extension of a valuation `w` of a domain, with `w a = ∞` only for `a = 0`,
to the field of fractions. For the sum one takes a common denominator. -/
noncomputable def extend : AddValuation K (WithTop Γ) :=
  AddValuation.of (value w)
    (by have h := value_div (K := K) w hw 0 one_ne_zero
        simpa using h)
    (by have h := value_div (K := K) w hw 1 one_ne_zero
        simpa using h)
    (by
      intro x y
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) y
      have hb0 := nonZeroDivisors.ne_zero hb
      have hd0 := nonZeroDivisors.ne_zero hd
      have hbK : algebraMap A K b ≠ 0 := by simpa using hb0
      have hdK : algebraMap A K d ≠ 0 := by simpa using hd0
      have e1 : algebraMap A K a / algebraMap A K b
          = algebraMap A K (a * d) / algebraMap A K (b * d) := by
        rw [map_mul, map_mul]; field_simp
      have e2 : algebraMap A K c / algebraMap A K d
          = algebraMap A K (c * b) / algebraMap A K (b * d) := by
        rw [map_mul, map_mul]; field_simp
      rw [e1, e2, ← add_div, ← map_add, value_div w hw _ (mul_ne_zero hb0 hd0),
        value_div w hw _ (mul_ne_zero hb0 hd0), value_div w hw _ (mul_ne_zero hb0 hd0)]
      have m := w.map_add (a * d) (c * b)
      simp only [sub_eq_add_neg]
      rcases min_le_iff.mp m with h | h
      · exact (min_le_left _ _).trans (by gcongr)
      · exact (min_le_right _ _).trans (by gcongr))
    (by
      intro x y
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := A) y
      have hb0 := nonZeroDivisors.ne_zero hb
      have hd0 := nonZeroDivisors.ne_zero hd
      rw [div_mul_div_comm, ← map_mul, ← map_mul, value_div w hw _ (mul_ne_zero hb0 hd0),
        value_div w hw _ hb0, value_div w hw _ hd0, w.map_mul, w.map_mul]
      have hb' : w b ≠ ⊤ := fun t => hb0 (hw b t)
      have hd' : w d ≠ ⊤ := fun t => hd0 (hw d t)
      lift w b to Γ using hb' with β
      lift w d to Γ using hd' with δ
      cases w a with
      | top => simp [← WithTop.coe_add]
      | coe α =>
        cases w c with
        | top => simp [← WithTop.coe_add]
        | coe γ => norm_cast; abel)

lemma extend_div (a : A) {b : A} (hb : b ≠ 0) :
    extend (K := K) w hw (algebraMap A K a / algebraMap A K b) = w a - w b :=
  value_div w hw a hb

lemma extend_algebraMap (a : A) : extend (K := K) w hw (algebraMap A K a) = w a := by
  have h := extend_div (K := K) w hw a one_ne_zero
  simpa using h

end

section
variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop Γ)}

lemma le_iff_div (v : AddValuation K (WithTop Γ)) {x y : K} (hx : x ≠ 0) :
    v x ≤ v y ↔ 0 ≤ v (y / x) := by
  have e : v y = v x + v (y / x) := by rw [← v.map_mul, mul_div_cancel₀ _ hx]
  rw [e]
  have hx' : v x ≠ ⊤ := fun t => hx (v.top_iff.mp t)
  lift v x to Γ using hx' with α
  cases v (y / x) with
  | top => simp
  | coe β => norm_cast; simp

/-- In the ring of a valuation, `x` divides `y` exactly if `v x ≤ v y`. -/
lemma dvd_iff [IsDomain R] [IsFractionRing R K] (h : IsRingOf R v) (x y : R) :
    x ∣ y ↔ v (algebraMap R K x) ≤ v (algebraMap R K y) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_dvd_iff, map_zero, v.map_zero, top_le_iff, v.top_iff]
    exact (map_eq_zero_iff _ (IsFractionRing.injective R K)).symm
  have hx' : algebraMap R K x ≠ 0 := by simpa using hx
  rw [le_iff_div v hx', h]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [map_mul]; field_simp⟩
  · rintro ⟨r, hr⟩
    refine ⟨r, IsFractionRing.injective R K ?_⟩
    rw [map_mul, hr]; field_simp

end
/-- The ring `{x : v x ≥ 0}` of a valuation. -/
def ringOf {K : Type*} [Field K] (v : AddValuation K (WithTop Γ)) : ValuationSubring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {x y} hx hy := by
    change 0 ≤ v (x * y); rw [v.map_mul]; exact add_nonneg hx hy
  one_mem' := v.map_one.ge
  add_mem' {x y} hx hy := (le_min hx hy).trans (v.map_add x y)
  zero_mem' := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
  neg_mem' {x} hx := by change 0 ≤ v (-x); rw [v.map_neg]; exact hx
  mem_or_inv_mem' x := by
    by_cases hx : x = 0
    · left; change 0 ≤ v x; rw [hx, v.map_zero]; exact le_top
    change 0 ≤ v x ∨ 0 ≤ v x⁻¹
    refine (le_total (v 1) (v x)).imp (fun h => by rwa [v.map_one] at h) fun h => ?_
    rwa [le_iff_div v hx, one_div] at h

lemma isRingOf_ringOf {K : Type*} [Field K] (v : AddValuation K (WithTop Γ)) :
    IsRingOf (ringOf v) v := fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact r.2⟩

end Arche.Lessons.Valuations.Shared
