import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim9

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m9` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the solution of the problem "Jumps at all fractions".
-/

/-- `f` is `1/q` at `p/q` in lowest terms and 0 at the irrational numbers, on `[0, 1]`. -/
def JumpsAtFractions (f : ℝ → ℝ) : Prop :=
  (∀ p q : ℕ, 0 < q → p ≤ q → Nat.Coprime p q → f (p / q) = 1 / q) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, Irrational x → f x = 0

/-- The value of the function of the lesson at a fraction in lowest terms. -/
theorem popcorn_div (p q : ℕ) (hq : 0 < q) (h : Nat.Coprime p q) :
    Classes.popcorn (p / q) = 1 / q := by
  have e : ((p / q : ℚ) : ℝ) = p / q := by push_cast; rfl
  have d : (p / q : ℚ).den = q := by
    have := Rat.den_div_eq_of_coprime (a := p) (b := q) (by exact_mod_cast hq) (by simpa using h)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    exact Int.natCast_inj.1 this
  rw [← e, Classes.ratValue, d]

/-- A rational number from 0 to 1 is a fraction `p/q` in lowest terms with `p ≤ q`. -/
theorem exists_div (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (h : ¬ Irrational x) :
    ∃ p q : ℕ, 0 < q ∧ p ≤ q ∧ Nat.Coprime p q ∧ x = p / q := by
  obtain ⟨r, rfl⟩ := not_not.1 h
  have r0 : 0 ≤ r := by exact_mod_cast hx.1
  have r1 : r ≤ 1 := by exact_mod_cast hx.2
  have n0 : 0 ≤ r.num := Rat.num_nonneg.2 r0
  have E : (r : ℝ) = (r.num.natAbs : ℕ) / (r.den : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg n0]
    exact Rat.cast_def r
  refine ⟨r.num.natAbs, r.den, r.den_pos, ?_, r.reduced, E⟩
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have := hx.2
  rw [E, div_le_one hd] at this
  exact_mod_cast this

theorem eq_popcorn {f : ℝ → ℝ} (h : JumpsAtFractions f) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = Classes.popcorn x := by
  intro x hx
  by_cases i : Irrational x
  · rw [h.2 x hx i, Classes.irrValue x i]
  · obtain ⟨p, q, hq, l, c, rfl⟩ := exists_div x hx i
    rw [h.1 p q hq l c, popcorn_div p q hq c]

/-- The pairs `(p, q)` in lowest terms with `p ≤ q ≤ 10` and `q ≥ 1`. -/
def pairs : Finset (ℕ × ℕ) :=
  (Finset.range 11 ×ˢ Finset.range 11).filter fun z => 0 < z.2 ∧ z.1 ≤ z.2 ∧ Nat.Coprime z.1 z.2

theorem pairs_injOn : Set.InjOn (fun z : ℕ × ℕ => (z.1 : ℝ) / z.2) pairs := by
  rintro ⟨p, q⟩ h ⟨r, s⟩ k e
  simp only [pairs, Finset.coe_filter, mem_ofPred_eq] at h k e
  obtain ⟨-, hq, -, c⟩ := h
  obtain ⟨-, hs, -, d⟩ := k
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [div_eq_div_iff hq' hs'] at e
  have e' : p * s = r * q := by exact_mod_cast e
  have a : q ∣ s := c.symm.dvd_of_dvd_mul_left ⟨r, by rw [e', mul_comm]⟩
  have b : s ∣ q := d.symm.dvd_of_dvd_mul_left ⟨p, by rw [← e', mul_comm]⟩
  obtain rfl := Nat.dvd_antisymm a b
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq e') rfl

theorem large_eq {f : ℝ → ℝ} (h : JumpsAtFractions f) :
    {x | x ∈ Icc (0 : ℝ) 1 ∧ 1 / 10 ≤ f x} = pairs.image fun z : ℕ × ℕ => (z.1 : ℝ) / z.2 := by
  ext x
  simp only [mem_ofPred_eq, pairs, Finset.coe_image, Finset.coe_filter, mem_image, Prod.exists,
    Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hx, H⟩
    by_cases i : Irrational x
    · rw [h.2 x hx i] at H; norm_num at H
    · obtain ⟨p, q, hq, l, c, rfl⟩ := exists_div x hx i
      rw [h.1 p q hq l c] at H
      have : (q : ℝ) ≤ 10 := le_of_one_div_le_one_div (by norm_num) H
      have : q ≤ 10 := by exact_mod_cast this
      exact ⟨p, q, ⟨⟨by omega, by omega⟩, hq, l, c⟩, rfl⟩
  · rintro ⟨p, q, ⟨⟨-, b⟩, hq, l, c⟩, rfl⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    refine ⟨⟨by positivity, (div_le_one hq').2 (by exact_mod_cast l)⟩, ?_⟩
    rw [h.1 p q hq l c]
    exact one_div_le_one_div_of_le hq' (by exact_mod_cast Nat.lt_succ_iff.1 b)

/-- The function is continuous at the irrational numbers: near such a number only finitely many
values are at least `ε`, and those points can be avoided. -/
theorem continuous_irrational (x : ℝ) (i : Irrational x) :
    ContinuousWithinAt Classes.popcorn (Icc 0 1) x := by
  rw [Metric.continuousWithinAt_iff']
  intro ε E
  obtain ⟨S, H⟩ := Classes.exceptions E
  have N : ((S.erase x : Finset ℝ) : Set ℝ)ᶜ ∈ nhds x :=
    (S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds N] with y hy hn
  rw [Classes.irrValue x i, Real.dist_eq, sub_zero, abs_of_nonneg (Classes.limits y).1]
  by_contra! h
  apply hn
  refine Finset.mem_erase.2 ⟨?_, H y hy h⟩
  rintro rfl
  rw [Classes.irrValue y i] at h
  exact h.not_gt E

/-- The claim `m9`. The values outside of `[0, 1]` do not matter, and at 0 and 1 continuity and
slope are one-sided, from inside the interval. -/
theorem certificate :
    (∃ f, JumpsAtFractions f) ∧ ∀ f : ℝ → ℝ, JumpsAtFractions f →
      -- exactly 33 points have a value of at least 1/10
      {x | x ∈ Icc (0 : ℝ) 1 ∧ 1 / 10 ≤ f x}.ncard = 33 ∧
      -- all lower sums are 0, the function is integrable, and the integral is 0
      ((∀ p : Defs.Partition 0 1, lower f p = 0) ∧ Integrable f 0 1 ∧ integral f 0 1 = 0) ∧
      -- the area up to `x` is 0 for every `x`
      (∀ x ∈ Icc (0 : ℝ) 1, integral f 0 x = 0) ∧
      -- its slope is 0 everywhere, so it is the height exactly at the irrational numbers
      (∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun y => integral f 0 y) 0 (Icc 0 1) x ∧
        (HasDerivWithinAt (fun y => integral f 0 y) (f x) (Icc 0 1) x ↔ Irrational x)) ∧
      -- the function is continuous at the irrational numbers and at no rational number
      (∀ x ∈ Icc (0 : ℝ) 1, ContinuousWithinAt f (Icc 0 1) x ↔ Irrational x) := by
  refine ⟨⟨Classes.popcorn, fun p q hq _ c => popcorn_div p q hq c,
    fun x _ i => Classes.irrValue x i⟩, fun f h => ?_⟩
  have E := eq_popcorn h
  obtain ⟨J, L, I, Z⟩ := Classes.examplePopcorn
  have If : Integrable f 0 1 := (integral_congr zero_le_one E).1 I
  have Zf : integral f 0 1 = 0 := (integral_congr zero_le_one E).2.trans Z
  have nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f t := fun t ht => by
    rw [E t ht]; exact (Classes.limits t).1
  have pos : ∀ x ∈ Icc (0 : ℝ) 1, ¬ Irrational x → f x ≠ 0 := by
    intro x hx i
    obtain ⟨p, q, hq, l, c, rfl⟩ := exists_div x hx i
    rw [h.1 p q hq l c]
    positivity
  -- an area between 0 and the whole area 0
  have area : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → 0 ≤ integral f x y := by
    intro x hx y hy l
    rcases l.eq_or_lt with rfl | l
    · simp
    · obtain ⟨K, -⟩ := Fundamental.increment If hx.1 hy.2 l
      have := Rules.mono (Classes.continuous l (continuousOn_const (c := (0 : ℝ)))) K
        fun t ht => nonneg t (Icc_subset_Icc hx.1 hy.2 ht)
      rwa [Fundamental.constInt _ l, zero_mul] at this
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have u : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have zero : ∀ x ∈ Icc (0 : ℝ) 1, integral f 0 x = 0 := by
    intro x hx
    have A := area 0 o x hx hx.1
    have B := area x hx 1 u hx.2
    rw [integral_between If hx u, Zf] at B
    linarith
  have flat : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => integral f 0 y) 0 (Icc 0 1) x := fun x hx =>
    (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).congr zero (zero x hx)
  refine ⟨?_, ⟨fun p => (sums_congr p E).1.trans (L p), If, Zf⟩, zero, fun x hx =>
    ⟨flat x hx, fun d => ?_, fun i => ?_⟩, fun x hx => ⟨fun c => ?_, fun i => ?_⟩⟩
  · rw [large_eq h, Set.ncard_coe_finset, Finset.card_image_of_injOn pairs_injOn]
    decide +kernel
  · by_contra i
    exact pos x hx i ((uniqueDiffOn_Icc zero_lt_one x hx).eq_deriv _ d (flat x hx))
  · rw [h.2 x hx i]; exact flat x hx
  · by_contra i
    obtain ⟨q, rfl⟩ := not_not.1 i
    exact J q hx (c.congr (fun t ht => (E t ht).symm) (E _ hx).symm)
  · exact (continuous_irrational x i).congr E (E x hx)

end Arche.Developments.BrokenMilometer.Claim9
