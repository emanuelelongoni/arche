import Arche.Lessons.QuadraticIdeals.Five
import Arche.Lessons.NumberFieldUnits.SharedB
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Tactic

namespace Arche.Lessons.NumberFieldUnits.FalseLame
open QuadraticAlgebra NumberField SharedB
open QuadraticIdeals.Five (R)

/-- The refuted claim nt.units.false-lame, for the integers of all number fields. -/
def Claim : Prop := ∀ (K : Type) [Field K] [NumberField K] (α β γ : 𝓞 K) (m : ℕ), 2 ≤ m →
  α*β = γ^m → (∀ d, d ∣ α → d ∣ β → IsUnit d) → ∃ (u : (𝓞 K)ˣ) (δ : 𝓞 K), α = u*δ^m

/-! ### The field `ℚ(√-5)` and its integers `R = ℤ[√-5]` -/


/-- `ℚ(√-5)`. -/
abbrev Q := QuadraticAlgebra ℚ ((-5:ℤ):ℚ) ((0:ℤ):ℚ)
instance : Fact (∀ r : ℚ, r^2 ≠ ((-5:ℤ):ℚ) + ((0:ℤ):ℚ)*r) := ⟨fun r h => by
  push_cast at h; nlinarith [sq_nonneg r]⟩
instance : NumberField Q where

/-- `ℤ[√-5]` is the ring of integers of `ℚ(√-5)`. -/
noncomputable def integers : R ≃+* 𝓞 Q :=
  (QuadraticAlgebra.Int.algEquivIntegralClosure (a := -5) (b := 0) Fact.out).toRingEquiv

/-- `√-5`. -/
def s : R := ⟨0, 1⟩
lemma s_sq : s^2 = -5 := by decide
def α : R := 2 + s
def β : R := 2 - s

lemma norm_value (x : R) : QuadraticAlgebra.norm x = x.re^2 + 5*x.im^2 := by
  rw [norm_def]; ring

/-- The units are `±1`. -/
lemma units (x : R) : IsUnit x ↔ x = 1 ∨ x = -1 :=
  QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one (by decide)

/-! ### The counterexample -/

lemma product : α*β = 3^2 := by decide

/-- `(α, β)` contains `4` and `9`, so it contains `1`. -/
lemma coprime : Ideal.span {α, β} = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have a : α ∈ Ideal.span {α, β} := Ideal.subset_span (by simp)
  have b : β ∈ Ideal.span {α, β} := Ideal.subset_span (by simp)
  have four : (4:R) ∈ Ideal.span {α, β} := by
    rw [show (4:R) = α + β by decide]; exact Ideal.add_mem _ a b
  have nine : (9:R) ∈ Ideal.span {α, β} := by
    rw [show (9:R) = β*α by decide]; exact Ideal.mul_mem_left _ _ a
  rw [show (1:R) = 9 - 2*4 by decide]
  exact Ideal.sub_mem _ nine (Ideal.mul_mem_left _ _ four)

lemma commonDivisors (d : R) (ha : d ∣ α) (hb : d ∣ β) : IsUnit d := by
  rw [← Ideal.span_singleton_eq_top, Ideal.eq_top_iff_one]
  have : Ideal.span {α, β} ≤ Ideal.span {d} := Ideal.span_le.mpr (by
    rintro x (rfl | rfl)
    · exact Ideal.mem_span_singleton.mpr ha
    · exact Ideal.mem_span_singleton.mpr hb)
  exact this (coprime ▸ Submodule.mem_top)

/-- `α = ±(a+b√-5)²` would give `2ab = ±1`. -/
lemma notSquare (u : Rˣ) (c : R) : α ≠ u*c^2 := by
  intro h
  have e : c^2 = ⟨c.re^2 - 5*c.im^2, 2*(c.re*c.im)⟩ := by ext <;> simp [sq] <;> ring
  have i := congrArg QuadraticAlgebra.im h
  have a1 : α.im = 1 := by decide
  rw [a1, e] at i
  rcases (units u).mp u.isUnit with hu | hu <;> rw [hu] at i <;> simp at i <;> omega

theorem refuted : ¬ Claim := by
  intro h
  obtain ⟨u, d, e⟩ := h Q (integers α) (integers β) (integers 3) 2 le_rfl
    (by rw [← map_mul, product, map_pow]) (by
      intro d ha hb
      obtain ⟨d, rfl⟩ := integers.surjective d
      exact (commonDivisors d ((map_dvd_iff integers).mp ha) ((map_dvd_iff integers).mp hb)).map
        integers)
  apply notSquare (Units.map (integers.symm : 𝓞 Q →* R) u) (integers.symm d)
  apply integers.injective
  rw [e, map_mul, map_pow, RingEquiv.apply_symm_apply]
  congr 1
  exact (integers.apply_symm_apply _).symm

/-! ### What is true -/

/-- The ideal `(3, 1-√-5)`. -/
def I : Ideal R := Ideal.span {3, 1 - s}

lemma square : Ideal.span {α} = I^2 := by
  rw [sq, I, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    have a : (3*3:R) ∈ Ideal.span {3*3, 3*(1-s), (1-s)*3, (1-s)*(1-s)} := Ideal.subset_span (by simp)
    have b : (3*(1-s):R) ∈ Ideal.span {3*3, 3*(1-s), (1-s)*3, (1-s)*(1-s)} :=
      Ideal.subset_span (by simp)
    have c : ((1-s)*(1-s):R) ∈ Ideal.span {3*3, 3*(1-s), (1-s)*3, (1-s)*(1-s)} :=
      Ideal.subset_span (by simp)
    convert Ideal.add_mem _ (Ideal.sub_mem _ a b) c using 1
    decide
  · rw [Ideal.span_le]
    rintro x (rfl | rfl | rfl | rfl) <;> apply Ideal.mem_span_singleton.mpr
    · exact ⟨2 - s, by decide⟩
    · exact ⟨-1 - s, by decide⟩
    · exact ⟨-1 - s, by decide⟩
    · exact ⟨-2, by decide⟩

/-- A generator of `(3, 1-√-5)` would have the norm `3`. -/
lemma notPrincipal : ¬ I.IsPrincipal := by
  rintro ⟨g, hg⟩
  have h := square
  rw [show I = Ideal.span {g} from hg, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  have n := congrArg QuadraticAlgebra.norm hu
  rw [map_mul, map_pow, show QuadraticAlgebra.norm (u : R) = 1 by
    rcases (units u).mp u.isUnit with h | h <;> rw [h] <;> decide,
    show QuadraticAlgebra.norm α = 9 by decide, norm_value] at n
  have three : g.re^2 + 5*g.im^2 = 3 := by
    nlinarith [sq_nonneg g.re, sq_nonneg g.im]
  have : g.im = 0 := by
    by_contra h0
    have : 0 < g.im^2 := by positivity
    nlinarith [sq_nonneg g.re]
  rw [this] at three
  have h1 : g.re ≤ 1 := by nlinarith
  have h2 : -1 ≤ g.re := by nlinarith
  interval_cases g.re <;> omega

/-- The claim is true for coprime ideals `(α), (β)` and an exponent `m` without a common divisor
with the class number. -/
theorem corrected (K : Type*) [Field K] [NumberField K] (a b c : 𝓞 K) (m : ℕ) (hm : 2 ≤ m)
    (h : a*b = c^m) (co : IsCoprime (Ideal.span {a}) (Ideal.span {b}))
    (cl : m.Coprime (classNumber K)) : ∃ (u : (𝓞 K)ˣ) (δ : 𝓞 K), a = u*δ^m := by
  by_cases a0 : a = 0
  · exact ⟨1, 0, by rw [a0, zero_pow (by omega), mul_zero]⟩
  -- `(a) = I^m`
  obtain ⟨J, hJ⟩ := idealPowers (s := Finset.univ) (f := ![Ideal.span {a}, Ideal.span {b}])
    (J := Ideal.span {c}) (m := m) (by
      intro i _ j _ ne
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ne | exact co | exact co.symm)
    (by simp [Ideal.span_singleton_mul_span_singleton, h, Ideal.span_singleton_pow])
    0 (Finset.mem_univ _)
  exact powerOfIdeal (by omega) cl a0 hJ

/-- The class number of `ℚ(√-5)` is two. -/
lemma classNumberTwo : classNumber Q = 2 := by
  let e : ClassGroup R ≃* ClassGroup (𝓞 Q) := ClassGroup.mulEquiv integers
  rw [classNumber, ← Nat.card_eq_fintype_card, ← Nat.card_congr e.toEquiv]
  obtain ⟨ne, all⟩ := QuadraticIdeals.Five.classes
  rw [Nat.card_eq_two_iff]
  exact ⟨1, _, ne.symm, Set.eq_univ_of_forall fun C => all C⟩

/-! ### Coprime elements are not enough -/

lemma cube : 2*(-7 - s) = (1 + s)^3 := by decide

/-- The norm of a common divisor divides `4` and `54` and is not `2`. -/
lemma cubeDivisors (d : R) (h2 : d ∣ 2) (h7 : d ∣ -7 - s) : IsUnit d := by
  have n2 : QuadraticAlgebra.norm d ∣ 4 := map_dvd QuadraticAlgebra.norm h2
  have n7 : QuadraticAlgebra.norm d ∣ 54 := map_dvd QuadraticAlgebra.norm h7
  have two : QuadraticAlgebra.norm d ∣ 2 := by simpa using dvd_sub n7 (n2.mul_left 13)
  rw [norm_value] at two
  have pos : 0 ≤ d.re^2 + 5*d.im^2 := by positivity
  have le := Int.le_of_dvd two_pos two
  have im0 : d.im = 0 := by
    by_contra h0
    have : 0 < d.im^2 := by positivity
    nlinarith [sq_nonneg d.re]
  rw [im0] at le two
  have h1 : d.re ≤ 1 := by nlinarith
  have h2 : -1 ≤ d.re := by nlinarith
  rw [units]
  have : d.re = -1 ∨ d.re = 0 ∨ d.re = 1 := by omega
  rcases this with h | h | h
  · right; ext <;> simp [h, im0]
  · rw [h] at two; norm_num at two
  · left; ext <;> simp [h, im0]

/-- The norm `4` of `2` is not a cube. -/
lemma notCube (u : Rˣ) (c : R) : 2 ≠ u*c^3 := by
  intro h
  have n := congrArg QuadraticAlgebra.norm h
  rw [map_mul, map_pow, show QuadraticAlgebra.norm (u : R) = 1 by
    rcases (units u).mp u.isUnit with h | h <;> rw [h] <;> decide,
    show QuadraticAlgebra.norm (2 : R) = 4 by decide, one_mul] at n
  set t := QuadraticAlgebra.norm c
  have h1 : 1 ≤ t := by by_contra h; nlinarith [sq_nonneg t, show t ≤ 0 by omega]
  have h2 : t ≤ 1 := by by_contra h; nlinarith [sq_nonneg (t-2), show 2 ≤ t by omega]
  have : t = 1 := le_antisymm h2 h1
  rw [this] at n; norm_num at n

/-- nt.units.false-lame.witness. The claim is false: in `ℤ[√-5]`, the ring of integers of
`ℚ(√-5)`, the factors of `(2+√-5)(2-√-5) = 3²` generate the unit ideal, but `2+√-5` is not a unit
times a square. As an ideal it is the square of `(3, 1-√-5)`, which is not principal. The claim is
true for coprime ideals and an exponent without a common divisor with the class number. The class
number here is `2`, and with the exponent `3` coprime elements are not enough:
`2(-7-√-5) = (1+√-5)³`. -/
theorem witness :
    ¬ Claim ∧
    (Nonempty (R ≃+* 𝓞 Q) ∧ s^2 = -5 ∧ α*β = 3^2 ∧ Ideal.span {α, β} = ⊤ ∧
      (∀ d, d ∣ α → d ∣ β → IsUnit d) ∧ (∀ x : R, IsUnit x ↔ x = 1 ∨ x = -1) ∧
      ∀ (u : Rˣ) (c : R), α ≠ u*c^2) ∧
    (Ideal.span {α} = (Ideal.span {3, 1 - s})^2 ∧ ¬ (Ideal.span {3, 1 - s} : Ideal R).IsPrincipal) ∧
    (∀ (K : Type) [Field K] [NumberField K] (a b c : 𝓞 K) (m : ℕ), 2 ≤ m → a*b = c^m →
      IsCoprime (Ideal.span {a}) (Ideal.span {b}) → m.Coprime (classNumber K) →
      ∃ (u : (𝓞 K)ˣ) (δ : 𝓞 K), a = u*δ^m) ∧
    classNumber Q = 2 ∧
    (2*(-7 - s) = (1 + s)^3 ∧ (∀ d : R, d ∣ 2 → d ∣ -7 - s → IsUnit d) ∧
      ∀ (u : Rˣ) (c : R), 2 ≠ u*c^3) :=
  ⟨refuted, ⟨⟨integers⟩, s_sq, product, coprime, commonDivisors, units, notSquare⟩,
    ⟨square, notPrincipal⟩, fun K _ _ => corrected K, classNumberTwo, cube, cubeDivisors, notCube⟩
end Arche.Lessons.NumberFieldUnits.FalseLame
