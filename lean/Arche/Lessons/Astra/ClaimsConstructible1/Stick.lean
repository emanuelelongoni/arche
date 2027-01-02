import Mathlib
namespace Arche.Lessons.Astra.ClaimsConstructible1.Stick
open Polynomial
noncomputable section
abbrev A := ↥(algebraicClosure ℚ ℝ)

inductive Reached : ℝ → Prop
  | rat (r : ℚ) : Reached r
  | add {x y} : Reached x → Reached y → Reached (x + y)
  | sub {x y} : Reached x → Reached y → Reached (x - y)
  | mul {x y} : Reached x → Reached y → Reached (x * y)
  | div {x y} : Reached x → Reached y → Reached (x / y)
  | length {x y} : Reached x → Reached y → Reached √(x ^ 2 + y ^ 2)

def Good (x : ℝ) := ∃ a : A, a.val = x ∧ ∀ φ : A →ₐ[ℚ] ℂ, ∃ z : ℝ, φ a = z

lemma squareLift (a : A) (x : ℝ) (h : x ^ 2 = a.val) : ∃ b : A, b.val = x ∧ b ^ 2 = a := by
  have ha := mem_algebraicClosure_iff.mp a.property
  rw [← h] at ha
  exact ⟨⟨x, mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide) ha)⟩, rfl,
    Subtype.ext h⟩

lemma reached_good {x : ℝ} (h : Reached x) : Good x := by
  induction h with
  | rat r =>
    refine ⟨r, ?_, fun φ => ⟨r, by simp⟩⟩
    simp
  | add _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a + b, rfl, fun φ => by
      obtain ⟨z, hz⟩ := ha φ
      obtain ⟨w, hw⟩ := hb φ
      exact ⟨z + w, by simp [hz, hw]⟩⟩
  | sub _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a - b, rfl, fun φ => by
      obtain ⟨z, hz⟩ := ha φ
      obtain ⟨w, hw⟩ := hb φ
      exact ⟨z - w, by simp [hz, hw]⟩⟩
  | mul _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a * b, rfl, fun φ => by
      obtain ⟨z, hz⟩ := ha φ
      obtain ⟨w, hw⟩ := hb φ
      exact ⟨z * w, by simp [hz, hw]⟩⟩
  | div _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    exact ⟨a / b, rfl, fun φ => by
      obtain ⟨z, hz⟩ := ha φ
      obtain ⟨w, hw⟩ := hb φ
      exact ⟨z / w, by simp [hz, hw]⟩⟩
  | length _ _ hx hy =>
    obtain ⟨a, rfl, ha⟩ := hx
    obtain ⟨b, rfl, hb⟩ := hy
    obtain ⟨c, hc, eq⟩ := squareLift (a ^ 2 + b ^ 2) √(a.val ^ 2 + b.val ^ 2)
      (Real.sq_sqrt (by positivity))
    refine ⟨c, hc, fun φ => ?_⟩
    obtain ⟨z, hz⟩ := ha φ
    obtain ⟨w, hw⟩ := hb φ
    have he : φ c ^ 2 = (↑√(z ^ 2 + w ^ 2) : ℂ) ^ 2 := by
      rw [← map_pow, eq, map_add, map_pow, map_pow, hz, hw, ← Complex.ofReal_pow √(z ^ 2 + w ^ 2),
        Real.sq_sqrt (by positivity), Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ⟨_, h⟩
    · exact ⟨-√(z ^ 2 + w ^ 2), by rw [Complex.ofReal_neg, h]⟩

lemma extendRoot (a : A) (z : ℂ) (hz : aeval z (minpoly ℚ a) = 0) :
    ∃ φ : A →ₐ[ℚ] ℂ, φ a = z :=
  IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) hz

lemma total (x : ℝ) (h : Reached x) : IsAlgebraic ℚ x ∧
    ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ∃ r : ℝ, z = r := by
  obtain ⟨a, rfl, ha⟩ := reached_good h
  refine ⟨mem_algebraicClosure_iff.mp a.property, fun z hz => ?_⟩
  have he : minpoly ℚ a.val = minpoly ℚ a :=
    minpoly.algHom_eq (algebraicClosure ℚ ℝ).val (algebraicClosure ℚ ℝ).val.injective a
  rw [he] at hz
  obtain ⟨φ, rfl⟩ := extendRoot a z hz
  exact ha φ

lemma rootTwo : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma bounds : 1.4142 < √(2 : ℝ) ∧ √(2 : ℝ) < 1.4143 := by
  constructor <;> by_contra! h <;> nlinarith [rootTwo, Real.sqrt_nonneg 2]

def t : ℝ := √(2 * √2 - 2)

lemma sq_t : t ^ 2 = 2 * √2 - 2 := Real.sq_sqrt (by linarith [bounds.1])

lemma valTwo : (2 : A).val = 2 := map_ofNat (algebraicClosure ℚ ℝ).val 2

lemma negativeImage : ∃ φ : A →ₐ[ℚ] ℂ, ∃ a : A, a.val = √2 ∧ φ a = -(↑√2 : ℂ) := by
  obtain ⟨a, ha, eq⟩ := squareLift 2 √2 (by rw [valTwo, rootTwo])
  have irr : Irreducible (X ^ 2 - C (2 : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro b hb
    have he : √(2 : ℝ) ^ 2 = (b : ℝ) ^ 2 := by rw [rootTwo]; exact_mod_cast hb.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact irrational_sqrt_two.ne_rat b h
    · exact irrational_sqrt_two.ne_rat (-b) (by rw [Rat.cast_neg, h])
  have mp : X ^ 2 - C (2 : ℚ) = minpoly ℚ a :=
    minpoly.eq_of_irreducible_of_monic irr (by simp [eq]) (monic_X_pow_sub_C _ (by decide))
  obtain ⟨φ, hφ⟩ := extendRoot a (-(↑√2 : ℂ)) (by
    rw [← mp]
    simp [← Complex.ofReal_pow])
  exact ⟨φ, a, ha, hφ⟩

lemma unreachable : ¬Reached t := by
  intro h
  obtain ⟨φ, a, ha, hφ⟩ := negativeImage
  obtain ⟨b, hb, hreal⟩ := reached_good h
  obtain ⟨r, hr⟩ := hreal φ
  have he : b ^ 2 = 2 * a - 2 := by
    apply Subtype.ext
    simp [hb, sq_t, ha, valTwo]
  have hsq := congrArg φ he
  simp only [map_pow, map_sub, map_mul, map_ofNat, hr, hφ] at hsq
  have hbad : r ^ 2 = 2 * -√2 - 2 := by exact_mod_cast hsq
  nlinarith [bounds.1]

abbrev Pt := ℝ × ℝ
def d2 (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The construction only requires line-circle and circle-circle intersections.
A compass radius is a distance between two constructed points. -/
inductive Compass : Pt → Prop
  | origin : Compass (0, 0)
  | unit : Compass (1, 0)
  | lineCircle {a b c p q z : Pt} : Compass a → Compass b → a ≠ b →
      Compass c → Compass p → Compass q →
      (b.1 - a.1) * (z.2 - a.2) = (b.2 - a.2) * (z.1 - a.1) →
      d2 z c = d2 p q → Compass z
  | twoCircles {a b p q r s z : Pt} : Compass a → Compass b → a ≠ b →
      Compass p → Compass q → Compass r → Compass s →
      d2 z a = d2 p q → d2 z b = d2 r s → Compass z

open Compass

lemma axis {x z : ℝ} {p q : Pt} (hx : Compass (x, 0)) (hp : Compass p) (hq : Compass q)
    (he : (z - x) ^ 2 = d2 p q) : Compass (z, 0) :=
  lineCircle origin unit (by simp) hx hp hq (by simp) (by simpa [d2] using he)

lemma shift {x : ℝ} (hx : Compass (x, 0)) :
    Compass (x - 1, 0) ∧ Compass (x + 1, 0) := by
  constructor <;> apply axis hx origin unit <;> simp [d2]

lemma vertical {x y : ℝ} (hx : Compass (x, 0)) (he : x ^ 2 + y ^ 2 = 1) :
    Compass (x, y) := by
  obtain ⟨hm, hp⟩ := shift hx
  have hne : (x - 1, (0 : ℝ)) ≠ (x + 1, 0) := by simp; linarith
  have hh : Compass (x, √3) := by
    apply twoCircles hm hp hne hm hp hm hp <;> simp [d2] <;> ring
  exact lineCircle hx hh (by simp; exact ne_of_lt (by positivity)) origin origin unit (by simp) (by simpa [d2] using he)

lemma construction : Compass (t, 0) := by
  have hj : Compass (0, 1) := vertical origin (by norm_num)
  have hs : Compass (√2, 0) := axis origin unit hj (by norm_num [d2])
  have hx := (shift hs).1
  have hp : Compass (√2 - 1, t) := vertical hx (by nlinarith [rootTwo, sq_t])
  exact axis origin hx hp (by simp [d2])

theorem certificate :
    (∀ x : ℝ, Reached x → IsAlgebraic ℚ x ∧
      ∀ z : ℂ, aeval z (minpoly ℚ x) = 0 → ∃ r : ℝ, z = r) ∧
    (0.910 < t ∧ t < 0.911) ∧ Compass (t, 0) ∧ ¬Reached t := by
  refine ⟨total, ?_, construction, unreachable⟩
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  constructor <;> by_contra! h <;> nlinarith [bounds.1, bounds.2, sq_t]

end
end Arche.Lessons.Astra.ClaimsConstructible1.Stick
