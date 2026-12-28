import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Gauss
open Zsqrtd
noncomputable section

abbrev Action (n : ℕ) := GaussianInt →+* AddMonoid.End (ZMod n)
abbrev Roots (n : ℕ) := {c : ZMod n // c^2 = -1}

variable {n : ℕ}

lemma scalar (f : AddMonoid.End (ZMod n)) (x : ZMod n) :
    f x = x * f 1 := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  simpa [zsmul_eq_mul] using map_zsmul f j (1 : ZMod n)

def imageI (f : Action n) : Roots n := by
  refine ⟨f sqrtd 1, ?_⟩
  have h : sqrtd * sqrtd = (-1 : GaussianInt) := by simp [dmuld]
  rw [sq, ← scalar (f sqrtd)]
  change (f sqrtd * f sqrtd) (1 : ZMod n) = -1
  rw [← map_mul, h]
  rw [map_neg f, map_one f]
  rfl

def evalRoot (c : Roots n) : GaussianInt →+* ZMod n where
  toFun z := z.re + (z.im : ZMod n)*c.val
  map_zero' := by simp
  map_one' := by simp
  map_add' z w := by simp; ring
  map_mul' z w := by
    simp
    linear_combination -(z.im : ZMod n)*w.im*c.property

def act (c : Roots n) : Action n where
  toFun z := AddMonoidHom.mulLeft (evalRoot c z)
  map_zero' := by rw [map_zero]; ext x; exact zero_mul x
  map_one' := by rw [map_one]; ext x; exact one_mul x
  map_add' z w := by rw [map_add]; ext x; exact add_mul _ _ x
  map_mul' z w := by rw [map_mul]; ext x; exact mul_assoc _ _ x

def classify : Action n ≃ Roots n where
  toFun := imageI
  invFun := act
  left_inv f := by
    have h : act (imageI f) sqrtd = f sqrtd := by
      ext x
      change ((sqrtd (d := -1)).re + ((sqrtd (d := -1)).im : ZMod n)*(f sqrtd 1)) * x =
        f sqrtd x
      rw [scalar (f sqrtd) x]
      simp [mul_comm]
    apply RingHom.ext
    rintro ⟨a,b⟩
    rw [decompose, map_add, map_add, map_mul, map_mul, h]
    simp
  right_inv c := by
    apply Subtype.ext
    change evalRoot c sqrtd * 1 = c.val
    simp [evalRoot]

theorem certificate :
    (∀ n : ℕ, ∀ [NeZero n], ∃ e : Action n ≃ Roots n,
      (∀ f, (e f).val = f sqrtd 1) ∧
      ∀ (f : Action n) (j : ℤ) (x : ZMod n), f j x = j • x) ∧
    IsEmpty (Action 3) := by
  constructor
  · intro n _
    exact ⟨classify, fun _ => rfl, fun f j x => by rw [map_intCast, AddMonoid.End.intCast_apply]⟩
  · have h : ∀ c : ZMod 3, c^2 ≠ -1 := by decide
    exact ⟨fun f => h _ (imageI f).property⟩

abbrev Coord (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0
abbrev Quot (p : ℕ) := GaussianInt ⧸ Ideal.span ({(p : GaussianInt)} : Set GaussianInt)

def reduce (p : ℕ) : GaussianInt →+* Coord p where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

def quotient (p : ℕ) : Quot p ≃+* Coord p := by
  have hs : Function.Surjective (reduce p) := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
    exact ⟨⟨x,y⟩,rfl⟩
  have hk : RingHom.ker (reduce p) = Ideal.span ({(p : GaussianInt)} : Set GaussianInt) := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← Int.cast_natCast, intCast_dvd]
    simp [reduce, QuadraticAlgebra.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold Quot
  rw [← hk]
  exact RingHom.quotientKerEquivOfSurjective hs

def Inverses (p : ℕ) := ∀ x : Quot p, x ≠ 0 → ∃ y, x * y = 1

lemma invert (p : ℕ) [Fact p.Prime] (h : ∀ c : ZMod p, c^2 ≠ -1) : Inverses p := by
  have coord : ∀ z : Coord p, z ≠ 0 → ∃ w, z*w = 1 := by
    rintro ⟨a,b⟩ hz
    have hn : a^2+b^2 ≠ 0 := by
      intro he
      by_cases hb : b = 0
      · subst b
        simp at he
        exact hz (by rw [he]; rfl)
      · apply h (a/b)
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
        linear_combination he
    refine ⟨⟨a / (a^2+b^2), -b / (a^2+b^2)⟩, ?_⟩
    apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_one]
      field_simp
    · simp [QuadraticAlgebra.im_one]
      ring
  intro x hx
  obtain ⟨w,hw⟩ := coord (quotient p x) ((map_ne_zero_iff _ (quotient p).injective).mpr hx)
  refine ⟨(quotient p).symm w, (quotient p).injective ?_⟩
  rw [map_mul, RingEquiv.apply_symm_apply, hw, map_one]

theorem inverses :
    (∀ p : ℕ, ∀ [Fact p.Prime], (∀ c : ZMod p, c^2 ≠ -1) → Inverses p) ∧
    Inverses 3 ∧ Inverses 7 ∧ Inverses 11 := by
  exact ⟨fun p _ => invert p, invert 3 (by decide), @invert 7 ⟨by decide⟩ (by decide), @invert 11 ⟨by decide⟩ (by decide)⟩

end
end Arche.Lessons.Astra.ClaimsDevModScalarsChangeRoomForAQuarterTurn1.Gauss
