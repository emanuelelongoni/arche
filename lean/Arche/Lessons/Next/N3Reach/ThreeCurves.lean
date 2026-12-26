import Arche.Lessons.Next.N3Reach.OneRoot
import Mathlib.Algebra.MvPolynomial.Basic

/-! Two circles, two parabolas with parallel axes, and two parabolas with perpendicular axes. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.ThreeCurves

open Arche.Straightedge IntermediateField OneRoot

/-! Step 1. -/

/-- The common points of the two circles. -/
lemma circles :
    {p : ℝ × ℝ | p.1^2 + p.2^2 = 1 ∧ (p.1-1)^2 + (p.2-1)^2 = 2} =
      {((1+√7)/4, (1-√7)/4), ((1-√7)/4, (1+√7)/4)} := by
  have s : √7^2 = 7 := Real.sq_sqrt (by norm_num)
  ext ⟨x, y⟩
  change x^2 + y^2 = 1 ∧ (x-1)^2 + (y-1)^2 = 2 ↔
    (x, y) = ((1+√7)/4, (1-√7)/4) ∨ (x, y) = ((1-√7)/4, (1+√7)/4)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h, k⟩
    have second : x^2 + y^2 - 2*x - 2*y = 0 := by linear_combination k
    have line : 2*x + 2*y = 1 := by linear_combination h - second
    have hy : y = 1/2 - x := by linear_combination line/2
    have quad : 8*x^2 - 4*x - 3 = 0 := by
      rw [hy] at h
      linear_combination 4*h
    have split : (x - (1+√7)/4) * (x - (1-√7)/4) = 0 := by linear_combination quad/8 - s/16
    rcases mul_eq_zero.mp split with z | z
    · exact .inl ⟨by linear_combination z, by linear_combination hy - z⟩
    · exact .inr ⟨by linear_combination z, by linear_combination hy - z⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> linear_combination s/8

/-- The square root of 7 is the one that is needed. -/
lemma field_seven {p : ℝ × ℝ}
    (h : p = ((1+√7)/4, (1-√7)/4) ∨ p = ((1-√7)/4, (1+√7)/4)) :
    adjoin ℚ {p.1, p.2} = ℚ⟮√7⟯ := by
  have r : √7 ∈ ℚ⟮√7⟯ := mem_adjoin_simple_self ℚ √7
  have four : ∀ K : FieldR, (4 : ℝ) ∈ K := fun K => by norm_num
  have plus : (1+√7)/4 ∈ ℚ⟮√7⟯ := div_mem (add_mem (one_mem _) r) (four _)
  have minus : (1-√7)/4 ∈ ℚ⟮√7⟯ := div_mem (sub_mem (one_mem _) r) (four _)
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro z (rfl | rfl) <;> rcases h with rfl | rfl <;> assumption
  · rw [adjoin_simple_le_iff]
    have m : p.1 ∈ adjoin ℚ {p.1, p.2} := subset_adjoin _ _ (.inl rfl)
    have q := mul_mem (four _) m
    rcases h with rfl | rfl
    · convert sub_mem q (one_mem _) using 1; ring
    · convert sub_mem (one_mem _) q using 1; ring

/-! Step 2. -/

/-- The curve `y = ax² + bx + c`. -/
def graph (a b c : ℝ) : Set (ℝ × ℝ) := {p | p.2 = a*p.1^2 + b*p.1 + c}

lemma parabolas {F : FieldR} {a b c a' b' c' : ℝ} (h : Coeff F a b c) (k : Coeff F a' b' c')
    (ne : graph a b c ≠ graph a' b' c') {p : ℝ × ℝ} (hp : p ∈ graph a b c)
    (hq : p ∈ graph a' b' c') : OneSqrt F p := by
  obtain ⟨x, y⟩ := p
  change y = a*x^2 + b*x + c at hp
  change y = a'*x^2 + b'*x + c' at hq
  obtain ⟨ha, hb, hc⟩ := h
  obtain ⟨ha', hb', hc'⟩ := k
  have eq : (a-a')*x^2 + (b-b')*x + (c-c') = 0 := by linear_combination hq - hp
  have second : ∀ d : ℝ, x ∈ F⟮√d⟯ → y ∈ F⟮√d⟯ := fun d m => by
    rw [hp]
    exact add_mem (add_mem (mul_mem (lift d ha) (pow_mem m 2)) (mul_mem (lift d hb) m)) (lift d hc)
  by_cases q : a = a'
  · have nb : b - b' ≠ 0 := by
      intro z
      have cc : c = c' := by
        rw [q, z] at eq
        linarith
      exact ne (by rw [q, sub_eq_zero.mp z, cc])
    have xF : x ∈ F := by
      rw [show x = -(c-c')/(b-b') by
        rw [eq_div_iff nb]
        rw [q] at eq
        linear_combination eq]
      exact F.div_mem (F.neg_mem (F.sub_mem hc hc')) (F.sub_mem hb hb')
    exact ⟨0, F.zero_mem, le_rfl, lift _ xF, second _ (lift _ xF)⟩
  · obtain ⟨dF, d0, xd⟩ := quadratic_root (F.sub_mem ha ha') (F.sub_mem hb hb')
      (F.sub_mem hc hc') (sub_ne_zero.mpr q) eq
    exact ⟨_, dF, d0, xd, second _ xd⟩

/-! Step 3. -/

/-- The common points of the parabolas with perpendicular axes. -/
lemma perpendicular :
    {p : ℝ × ℝ | p.2 = p.1^2 ∧ p.2^2 = 2*p.1} =
      {(0, 0), ((2:ℝ)^(1/3:ℝ), (4:ℝ)^(1/3:ℝ))} := by
  have cube : ((2:ℝ)^(1/3:ℝ))^3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have four : (4:ℝ)^(1/3:ℝ) = ((2:ℝ)^(1/3:ℝ))^2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]
  rw [four]
  generalize (2:ℝ)^(1/3:ℝ) = r at *
  ext ⟨x, y⟩
  change y = x^2 ∧ y^2 = 2*x ↔ (x, y) = (0, 0) ∨ (x, y) = (r, r^2)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    have quartic : x * (x^3 - 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp quartic with z | z
    · exact .inl ⟨z, by rw [z]; norm_num⟩
    · have : x = r := (Odd.strictMono_pow (by decide : Odd 3)).injective
        (show x^3 = r^3 by linear_combination z - cube)
      exact .inr ⟨this, by rw [this]⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · exact ⟨rfl, by linear_combination x*cube⟩

open MvPolynomial in
/-- The combination of the equations `y - x² = 0` and `y² - 2x = 0` with the factors `s`, `t`. -/
def combination (s t : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C s * (X 1 - X 0 ^ 2) + C t * (X 1 ^ 2 - 2 * X 0)

/-- The coefficients of `x²` and `y²` in a combination. -/
lemma squares (s t : ℝ) :
    (combination s t).coeff (Finsupp.single 0 2) = -s ∧
      (combination s t).coeff (Finsupp.single 1 2) = t := by
  have two : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
  constructor <;>
    simp [combination, two, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X,
      Finsupp.single_eq_single_iff]

/-- x.fld.reach.three-curves.solution. (a) The common points of the circles, and the field that
their coordinates generate. (b) One square root is enough for two different curves
`y = ax² + bx + c` over `F`. (c) The common points, and in every combination of the two equations
other than `0 = 0` in which one square vanishes the other one remains. -/
theorem three_curves :
    ({p : ℝ × ℝ | p.1^2 + p.2^2 = 1 ∧ (p.1-1)^2 + (p.2-1)^2 = 2} =
        {((1+√7)/4, (1-√7)/4), ((1-√7)/4, (1+√7)/4)} ∧
      (∀ p : ℝ × ℝ, p.1^2 + p.2^2 = 1 → (p.1-1)^2 + (p.2-1)^2 = 2 →
        adjoin ℚ {p.1, p.2} = ℚ⟮√7⟯) ∧ Irrational √7) ∧
    (∀ (F : FieldR) (a b c a' b' c' : ℝ), Coeff F a b c → Coeff F a' b' c' →
      graph a b c ≠ graph a' b' c' → ∀ p ∈ graph a b c, p ∈ graph a' b' c' →
        ∃ d ∈ F, 0 ≤ d ∧ p.1 ∈ F⟮√d⟯ ∧ p.2 ∈ F⟮√d⟯) ∧
    ({p : ℝ × ℝ | p.2 = p.1^2 ∧ p.2^2 = 2*p.1} =
        {(0, 0), ((2:ℝ)^(1/3:ℝ), (4:ℝ)^(1/3:ℝ))} ∧
      ∀ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) →
        ((combination s t).coeff (Finsupp.single 0 2) = 0 →
          (combination s t).coeff (Finsupp.single 1 2) ≠ 0) ∧
        ((combination s t).coeff (Finsupp.single 1 2) = 0 →
          (combination s t).coeff (Finsupp.single 0 2) ≠ 0)) := by
  refine ⟨⟨circles, fun p h k => ?_, ?_⟩, fun F a b c a' b' c' h k ne p hp hq =>
    parabolas h k ne hp hq, perpendicular, fun s t ne => ?_⟩
  · have m : p ∈ {p : ℝ × ℝ | p.1^2 + p.2^2 = 1 ∧ (p.1-1)^2 + (p.2-1)^2 = 2} := ⟨h, k⟩
    rw [circles] at m
    exact field_seven m
  · exact_mod_cast (show Nat.Prime 7 by decide).irrational_sqrt
  · rw [(squares s t).1, (squares s t).2]
    refine ⟨fun z => ne.resolve_left (not_not.mpr (neg_eq_zero.mp z)), fun z => ?_⟩
    exact neg_ne_zero.mpr (ne.resolve_right (not_not.mpr z))

end Arche.Lessons.Next.N3Reach.ThreeCurves
