import Arche.Lessons.CStarAlgebras.Order
import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# Squares are monotone only in commutative algebras

`ana.cstar.monotone-squares`, the theorem of Ogasawara.
-/

namespace Arche.Lessons.CStarAlgebras.MonotoneSquares

open Filter Topology
open Arche.Lessons.CStarAlgebras.Positive Arche.Lessons.CStarAlgebras.Order

/-- The rule "`0 ≤ a ≤ b` implies `a ^ 2 ≤ b ^ 2`". -/
def Rule (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ a b : A, Pos a → Le a b → Le (a ^ 2) (b ^ 2)

/-- Step 1. The rule holds in a commutative algebra, because it is an algebra of functions. -/
theorem rule_of_comm (A : Type*) [i : CStarAlgebra A] (h : ∀ a b : A, a * b = b * a) :
    Rule A := by
  let _ : CommCStarAlgebra A := { i with mul_comm := h }
  let φ := gelfandStarTransform A
  have spec : ∀ a : A, spectrum ℂ a = Set.range (φ a) := fun a => by
    rw [← ContinuousMap.spectrum_eq_range (𝕜 := ℂ) (φ a)]
    exact (AlgEquiv.spectrum_eq φ a).symm
  intro a b ha hab
  refine ⟨ha.1.pow 2, hab.2.1.pow 2, (hab.2.1.pow 2).sub (ha.1.pow 2), fun z hz => ?_⟩
  rw [spec] at hz
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨s, hs, es⟩ := ha.2 (φ a x) (by rw [spec]; exact ⟨x, rfl⟩)
  obtain ⟨t, ht, et⟩ := hab.2.2.2 (φ (b - a) x) (by rw [spec]; exact ⟨x, rfl⟩)
  refine ⟨t * (t + 2 * s), by positivity, ?_⟩
  have e : b ^ 2 - a ^ 2 = (b - a) * ((b - a) + (a + a)) := by ring
  rw [e, map_mul, map_add, map_add, mul_apply, add_apply,
    add_apply, es, et]
  push_cast
  ring

variable {A : Type*} [CStarAlgebra A]

/-- `c = (a b + b a) / 2`. -/
noncomputable def cPart (a b : A) : A := (1 / 2 : ℂ) • (a * b + b * a)

/-- `d = (a b - b a) / (2 i)`. -/
noncomputable def dPart (a b : A) : A := (-Complex.I / 2 : ℂ) • (a * b - b * a)

theorem I_half : Complex.I * (-Complex.I / 2) = 1 / 2 := by
  linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I

theorem mul_eq (a b : A) : a * b = cPart a b + Complex.I • dPart a b := by
  rw [cPart, dPart, smul_smul, I_half]; module

theorem mul_eq' (a b : A) : b * a = cPart a b - Complex.I • dPart a b := by
  rw [cPart, dPart, smul_smul, I_half]; module

theorem dPart_isSelfAdjoint {a b : A} (ha : Pos a) (hb : Pos b) : IsSelfAdjoint (dPart a b) := by
  rw [isSelfAdjoint_iff, dPart, star_smul, star_sub, star_mul, star_mul, ha.1.star_eq,
    hb.1.star_eq, ← neg_sub (a * b), smul_neg, ← neg_smul]
  congr 1
  simp [neg_div]

/-- Step 2. -/
theorem add_pos (R : Rule A) {a b : A} (ha : Pos a) (hb : Pos b) : Pos (a * b + b * a) := by
  have step : ∀ ε : ℝ, 0 < ε → Pos (a * b + b * a + ε • (b * b)) := fun ε hε => by
    have hle : Le a (a + ε • b) :=
      ⟨ha.1, ha.1.add (hb.smul hε.le).1, by simpa using hb.smul hε.le⟩
    have h := ((R _ _ ha hle).2.2).smul (inv_nonneg.mpr hε.le)
    have e : ε⁻¹ • ((a + ε • b) ^ 2 - a ^ 2) = a * b + b * a + ε • (b * b) := by
      have : (a + ε • b) ^ 2 - a ^ 2 = ε • (a * b + b * a + ε • (b * b)) := by
        simp only [sq, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add]; abel
      rw [this, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    rwa [e] at h
  have lim : Tendsto (fun ε : ℝ => a * b + b * a + ε • (b * b)) (𝓝[>] 0) (𝓝 (a * b + b * a)) := by
    have : Continuous fun ε : ℝ => a * b + b * a + ε • (b * b) := by fun_prop
    have := this.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact isClosed_pos.mem_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε hε => step ε hε)

theorem half_smul (x : A) : (1 / 2 : ℂ) • x = (1 / 2 : ℝ) • x := by
  rw [← Complex.coe_smul]; norm_num

theorem cPart_pos (R : Rule A) {a b : A} (ha : Pos a) (hb : Pos b) : Pos (cPart a b) := by
  rw [cPart, half_smul]; exact (add_pos R ha hb).smul (by norm_num)

theorem conj_pos {a x : A} (ha : Pos a) (hx : IsSelfAdjoint x) : Pos (x * a * x) := by
  have := (conj_le_self (a := 0) ⟨.zero A, ha.1, by simpa using ha⟩ hx).2.2
  simpa using this

/-- Step 3 and 4. The parts of the product of `a` and `b a b`. -/
theorem parts_conj (a b : A) :
    cPart a (b * a * b) = cPart a b * cPart a b - dPart a b * dPart a b ∧
    dPart a (b * a * b) = cPart a b * dPart a b + dPart a b * cPart a b := by
  have h1 : a * (b * a * b) = (cPart a b + Complex.I • dPart a b) *
      (cPart a b + Complex.I • dPart a b) := by rw [← mul_eq]; simp only [mul_assoc]
  have h2 : b * a * b * a = (cPart a b - Complex.I • dPart a b) *
      (cPart a b - Complex.I • dPart a b) := by rw [← mul_eq']; simp only [mul_assoc]
  generalize cPart a b = c at *
  generalize dPart a b = d at *
  have e1 : a * (b * a * b) = (c * c - d * d) + Complex.I • (c * d + d * c) := by
    rw [h1]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      Complex.I_mul_I]
    module
  have e2 : b * a * b * a = (c * c - d * d) - Complex.I • (c * d + d * c) := by
    rw [h2]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
      Complex.I_mul_I]
    module
  constructor
  · rw [cPart, e1, e2]; module
  · rw [dPart, e1, e2]
    have : (c * c - d * d) + Complex.I • (c * d + d * c) -
        ((c * c - d * d) - Complex.I • (c * d + d * c)) =
        (2 * Complex.I) • (c * d + d * c) := by module
    rw [this, smul_smul, show -Complex.I / 2 * (2 * Complex.I) = 1 by
      linear_combination -Complex.I_mul_I, one_smul]

/-- The inequality `l d ^ 2 ≤ c ^ 2` for all positive `a` and `b`. -/
def Bound (A : Type*) [CStarAlgebra A] (l : ℝ) : Prop :=
  ∀ a b : A, Pos a → Pos b → Pos (cPart a b * cPart a b - l • (dPart a b * dPart a b))

/-- Step 3. -/
theorem bound_one (R : Rule A) : Bound A 1 := fun a b ha hb => by
  have := cPart_pos R ha (conj_pos ha hb.1)
  rwa [(parts_conj a b).1, ← one_smul ℝ (dPart a b * dPart a b)] at this

/-- Step 4. A better constant. -/
theorem bound_step [Nontrivial A] (R : Rule A) {l : ℝ} (hl : 1 ≤ l) (h : Bound A l) :
    Bound A (√(l ^ 2 + 2 * l - 1)) := fun a b ha hb => by
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have hm : 0 ≤ l ^ 2 + 2 * l - 1 := by nlinarith
  have hc := cPart_pos R ha hb
  have hd := dPart_isSelfAdjoint ha hb
  have h1 := h a b ha hb
  have h2 := h a (b * a * b) ha (conj_pos ha hb.1)
  rw [(parts_conj a b).1, (parts_conj a b).2] at h2
  generalize cPart a b = c at *
  generalize dPart a b = d at *
  have hdd : Pos (d * d) := pos_mul_self hd
  -- the three terms of `(c d + d c) ^ 2`
  have t1 : Pos (c * (d * d) * c) := conj_pos hdd hc.1
  have t2 : Pos (d * (c * c - l • (d * d)) * d) := conj_pos h1 hd
  have t3 : Pos (c * (d * c * d) + d * c * d * c) := add_pos R hc (conj_pos hc hd)
  have t4 := ((t1.add t2).add t3).smul hl0
  have t5 : Pos ((c * c - l • (d * d)) * (d * d) + d * d * (c * c - l • (d * d))) :=
    add_pos R h1 hdd
  have key : Pos ((c * c) * (c * c) - (l ^ 2 + 2 * l - 1) • ((d * d) * (d * d))) := by
    have e : (c * c) * (c * c) - (l ^ 2 + 2 * l - 1) • ((d * d) * (d * d)) =
        ((c * c - d * d) * (c * c - d * d) - l • ((c * d + d * c) * (c * d + d * c))) +
        l • (c * (d * d) * c + d * (c * c - l • (d * d)) * d + (c * (d * c * d) + d * c * d * c)) +
        ((c * c - l • (d * d)) * (d * d) + d * d * (c * c - l • (d * d))) := by
      simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    rw [e]
    exact (h2.add t4).add t5
  have hdddd : Pos ((l ^ 2 + 2 * l - 1) • ((d * d) * (d * d))) := (pos_mul_self hdd.1).smul hm
  have hcc : Pos (c * c) := pos_mul_self hc.1
  have hroot := root_le hdddd ⟨hdddd.1, (pos_mul_self hcc.1).1, key⟩
  rw [← root_unique hcc rfl, ← root_unique (hdd.smul (Real.sqrt_nonneg (l ^ 2 + 2 * l - 1)))
    (by rw [smul_mul_smul_comm, Real.mul_self_sqrt hm])] at hroot
  exact hroot.2.2

theorem Bound.mono {l m : ℝ} (h : Bound A l) (hm : m ≤ l) : Bound A m := fun a b ha hb => by
  have := (h a b ha hb).add
    ((pos_mul_self (dPart_isSelfAdjoint ha hb)).smul (sub_nonneg.mpr hm))
  convert this using 1
  module

/-- Step 5. After `n` steps the constant is at least `√(n + 1)`. -/
theorem bound_sqrt [Nontrivial A] (R : Rule A) (n : ℕ) : Bound A (√(n + 1)) := by
  induction n with
  | zero => simpa using bound_one R
  | succ n ih =>
    have h1 : 1 ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [n.cast_nonneg (α := ℝ)])
    refine (bound_step R h1 ih).mono (Real.sqrt_le_sqrt ?_)
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    linarith

/-- Step 5. Positive elements commute. -/
theorem comm_of_pos [Nontrivial A] (R : Rule A) {a b : A} (ha : Pos a) (hb : Pos b) :
    a * b = b * a := by
  have hB := fun n => bound_sqrt R n a b ha hb
  have e := mul_eq a b
  have e' := mul_eq' a b
  have hd := dPart_isSelfAdjoint ha hb
  generalize cPart a b = c at *
  generalize dPart a b = d at *
  have step : ∀ n : ℕ, Pos ((√((n : ℝ) + 1))⁻¹ • (c * c) - d * d) := fun n => by
    have h0 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have := (hB n).smul (inv_nonneg.mpr h0.le)
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul] at this
  have l0 : Tendsto (fun n : ℕ => (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  have lim := (l0.smul_const (c * c)).sub_const (d * d)
  rw [zero_smul, zero_sub] at lim
  have hn : Pos (-(d * d)) := isClosed_pos.mem_of_tendsto lim (.of_forall step)
  have hdd : d * d = 0 := (pos_mul_self hd).eq_zero hn
  have hd0 : d = 0 := by
    rw [← norm_eq_zero, ← mul_self_eq_zero, ← CStarRing.norm_star_mul_self, hd.star_eq, hdd,
      norm_zero]
  rw [e, e', hd0, smul_zero, add_zero, sub_zero]

/-- Step 5. All elements commute. -/
theorem comm_of_rule [Nontrivial A] (R : Rule A) (a b : A) : a * b = b * a := by
  have sa : ∀ {x y : A}, IsSelfAdjoint x → IsSelfAdjoint y → Commute x y := fun {x y} hx hy => by
    rw [plus_sub_minus hx, plus_sub_minus hy]
    have c : ∀ {p q : A}, Pos p → Pos q → Commute p q := fun hp hq => comm_of_pos R hp hq
    exact ((c (plus_pos hx) (plus_pos hy)).sub_right (c (plus_pos hx) (minus_pos hy))).sub_left
      ((c (minus_pos hx) (plus_pos hy)).sub_right (c (minus_pos hx) (minus_pos hy)))
  obtain ⟨h, k, hh, hk, e, -⟩ := exists_parts a
  obtain ⟨h', k', hh', hk', e', -⟩ := exists_parts b
  rw [e, e']
  exact ((sa hh hh').add_right ((sa hh hk').smul_right _)).add_left
    (((sa hk hh').add_right ((sa hk hk').smul_right _)).smul_left _)

/-- `ana.cstar.monotone-squares.proof`. -/
theorem monotoneSquares (A : Type*) [CStarAlgebra A] [Nontrivial A] :
    (∀ a b : A, Pos a → Le a b → Le (a ^ 2) (b ^ 2)) ↔ ∀ a b : A, a * b = b * a :=
  ⟨comm_of_rule, rule_of_comm A⟩

end Arche.Lessons.CStarAlgebras.MonotoneSquares
