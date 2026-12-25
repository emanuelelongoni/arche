import Arche.Developments.FewSets.Claim2
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Int.ModEq

set_option autoImplicit false

open Set Topology

namespace Arche.Developments.FewSets

/-!
Certificate for the claim `m5` of `dev.top.nearness.base-criterion.a-few-sets`, the three problems.
-/

open Arche.Lessons.First.W4Topology.Bases
open Arche.Lessons.First.W4Topology.Progressions
open Arche.Lessons.First.W4Topology.BasesOfTheLine (B₃ usual small)

/-- The topology of the intervals with one end: `U` is open if with each of its points `x` it contains
all `y` with `x ≤ y < x + r`, for some `r > 0`. -/
@[instance_reducible]
def rightTop : TopologicalSpace ℝ where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, ∀ y, x ≤ y → y < x + r → y ∈ U
  isOpen_univ _ _ := ⟨1, one_pos, fun _ _ _ => trivial⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨r, hr, h⟩ := hU x hx.1
    obtain ⟨s, hs, k⟩ := hV x hx.2
    exact ⟨min r s, lt_min hr hs, fun y h1 h2 =>
      ⟨h y h1 (by linarith [min_le_left r s]), k y h1 (by linarith [min_le_right r s])⟩⟩
  isOpen_sUnion S hS := by
    rintro x ⟨U, hU, hx⟩
    obtain ⟨r, hr, h⟩ := hS U hU x hx
    exact ⟨r, hr, fun y h1 h2 => ⟨U, hU, h y h1 h2⟩⟩

/-- The sets `[a, b)` are a base of it. -/
theorem rightTop_isBase : IsBase rightTop B₃ := by
  constructor
  · rintro _ ⟨a, b, -, rfl⟩ x hx
    exact ⟨b - x, sub_pos.2 hx.2, fun y h1 h2 => ⟨hx.1.trans h1, by linarith⟩⟩
  · intro U hU x hx
    obtain ⟨r, hr, h⟩ := hU x hx
    exact ⟨Ico x (x + r), ⟨x, x + r, by linarith, rfl⟩, ⟨le_rfl, by linarith⟩,
      fun y hy => h y hy.1 hy.2⟩

/-- A usual open set is open here. -/
theorem rightTop_of_usual (U : Set ℝ) (hU : IsOpen[usual] U) : IsOpen[rightTop] U := by
  intro x hx
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨r, hr, fun y h1 h2 => h ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- A limit here is a limit in the usual sense, and there a sequence has only one. -/
theorem right_unique {s : ℕ → ℝ} {x y : ℝ} (hx : Converges rightTop s x)
    (hy : Converges usual s y) : x = y :=
  Arche.Lessons.First.W4Topology.BasesOfTheLine.usual_unique
    (fun U hU h => hx U (rightTop_of_usual U hU) h) hy

/-- The topology in which the steps are powers of 2. -/
@[instance_reducible]
def twoTop : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ k : ℕ, P a (2 ^ k) ⊆ U
  isOpen_univ _ _ := ⟨0, subset_univ _⟩
  isOpen_inter U V hU hV a ha := by
    obtain ⟨k, h⟩ := hU a ha.1
    obtain ⟨m, h'⟩ := hV a ha.2
    refine ⟨max k m, fun x hx => ⟨h ?_, h' ?_⟩⟩ <;> rw [mem_P] at hx ⊢
    · exact (pow_dvd_pow 2 (le_max_left k m)).trans hx
    · exact (pow_dvd_pow 2 (le_max_right k m)).trans hx
  isOpen_sUnion S hS := by
    rintro a ⟨U, hU, ha⟩
    obtain ⟨k, h⟩ := hS U hU a ha
    exact ⟨k, h.trans (subset_sUnion_of_mem hU)⟩

theorem twoTop_P (a : ℤ) (k : ℕ) : IsOpen[twoTop] (P a (2 ^ k)) := fun _ hx =>
  ⟨k, (P_eq hx).symm.subset⟩

namespace Claim5

theorem sum_two (n : ℕ) : ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The sums converge to `-1` and to nothing else. -/
theorem sums_converge (b : ℤ) :
    Converges twoTop (fun n => ∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ i) b ↔ b = -1 := by
  have key (k n : ℕ) (hn : k ≤ n) : (2 : ℤ) ^ k ∣ 2 ^ (n + 1) := pow_dvd_pow 2 (by omega)
  constructor
  · intro h
    by_contra hb
    have hk : ¬ (2 : ℤ) ^ (b + 1).natAbs ∣ b + 1 := fun h => by
      have h1 := Int.le_of_dvd (abs_pos.2 (by omega)) ((dvd_abs _ _).2 h)
      have h2 : ((b + 1).natAbs : ℤ) < 2 ^ (b + 1).natAbs := by exact_mod_cast Nat.lt_two_pow_self
      rw [Int.natCast_natAbs] at h2
      omega
    obtain ⟨N, hN⟩ := h _ (twoTop_P b (b + 1).natAbs) (self_mem _ _)
    have h1 := hN (max N (b + 1).natAbs) (le_max_left _ _)
    simp only [sum_two] at h1
    rw [mem_P] at h1
    have h2 := key _ _ (le_max_right N (b + 1).natAbs)
    refine hk ?_
    have h3 := dvd_sub h2 h1
    rwa [show ∀ t : ℤ, t - (t - 1 - b) = b + 1 by intro t; ring] at h3
  · rintro rfl U hU h
    obtain ⟨k, hk⟩ := hU _ h
    refine ⟨k, fun n hn => hk ?_⟩
    simp only [sum_two]
    rw [mem_P, show (2 : ℤ) ^ (n + 1) - 1 - -1 = 2 ^ (n + 1) by ring]
    exact key k n hn

/-- The claim `m5`. `usual` is the usual topology of the line. -/
theorem certificate :
    -- (1) the sets `[a, b)` are a base of a topology
    ((∃ T : TopologicalSpace ℝ, IsBase T {S | ∃ a b : ℝ, a < b ∧ S = Ico a b}) ∧
      ∀ T : TopologicalSpace ℝ, IsBase T {S | ∃ a b : ℝ, a < b ∧ S = Ico a b} →
        (∀ U : Set ℝ, IsOpen[usual] U → IsOpen[T] U) ∧
        (∀ x : ℝ, Converges T (fun n => 1 / ((n : ℝ) + 1)) x ↔ x = 0) ∧
        ∀ x : ℝ, ¬ Converges T (fun n => -(1 / ((n : ℝ) + 1))) x) ∧
    -- (2) polynomials with integer coefficients, and the absolute value
    ((∀ (f : Polynomial ℤ) (d x y : ℤ), x ≡ y [ZMOD d] → f.eval x ≡ f.eval y [ZMOD d]) ∧
      (∀ f : Polynomial ℤ, Continuous[progTop, progTop] fun x => f.eval x) ∧
      ¬ Continuous[progTop, progTop] (fun x : ℤ => |x|) ∧
      ∀ d : ℤ, 1 ≤ d → 1 - 3 * d ∈ P 1 d ∧ |1 - 3 * d| ∉ P 1 3) ∧
    -- (3) steps that are powers of 2
    ((∀ U : Set ℤ, IsOpen[twoTop] U ↔ ∀ a ∈ U, ∃ k : ℕ, P a (2 ^ k) ⊆ U) ∧
      Converges twoTop (fun n => 2 ^ n) 0 ∧
      (∀ n : ℕ, ∑ i ∈ Finset.range n, (2 : ℤ) ^ i = 2 ^ n - 1) ∧
      ∀ b : ℤ, Converges twoTop (fun n => ∑ i ∈ Finset.range (n + 1), (2 : ℤ) ^ i) b ↔ b = -1) := by
  have poly (f : Polynomial ℤ) (d x y : ℤ) (h : d ∣ x - y) : d ∣ f.eval x - f.eval y :=
    h.trans (Polynomial.sub_dvd_eval_sub x y f)
  have far (d : ℤ) (hd : 1 ≤ d) : 1 - 3 * d ∈ P 1 d ∧ |1 - 3 * d| ∉ P 1 3 := by
    refine ⟨⟨-3, by ring⟩, ?_⟩
    rw [mem_P, abs_of_neg (by omega)]
    omega
  refine ⟨⟨⟨_, rightTop_isBase⟩, fun T hT => ?_⟩, ⟨fun f d x y h => ?_,
    fun f => @Continuous.mk _ _ progTop progTop _ fun V hV x hx => ?_,
    fun h => ?_, far⟩, fun _ => Iff.rfl, fun U hU h => ?_, sum_two, sums_converge⟩
  · obtain rfl : T = rightTop := (base_criterion _).2.1 _ _ hT rightTop_isBase
    have z := Arche.Lessons.First.W4Topology.BasesOfTheLine.zero_mem_usual
    refine ⟨rightTop_of_usual, fun x => ⟨fun h => right_unique h z.1, ?_⟩, fun x h => ?_⟩
    · rintro rfl U hU h0
      obtain ⟨r, hr, h⟩ := hU 0 h0
      obtain ⟨N, hN⟩ := small hr
      exact ⟨N, fun n hn => h _ (by positivity) (by rw [zero_add]; exact hN n hn)⟩
    · obtain rfl : x = 0 := right_unique h z.2
      obtain ⟨N, hN⟩ := h _ (hT.1 _ ⟨0, 1, one_pos, rfl⟩) ⟨le_rfl, one_pos⟩
      have h1 : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
      linarith [(hN N le_rfl).1]
  · exact (Int.modEq_iff_dvd.2 (poly f d y x (Int.modEq_iff_dvd.1 h)))
  · obtain ⟨d, hd, h⟩ := hV _ hx
    exact ⟨d, hd, fun y hy => h (mem_P.2 (poly f d y x (mem_P.1 hy)))⟩
  · obtain ⟨d, hd, k⟩ := @Continuous.isOpen_preimage _ _ progTop progTop _ h _
      (open_P 1 (by norm_num : (1 : ℤ) ≤ 3)) 1
      (by rw [mem_preimage, abs_one]; exact self_mem 1 3)
    exact (far d hd).2 (k (far d hd).1)
  · obtain ⟨k, hk⟩ := hU 0 h
    refine ⟨k, fun n hn => hk ?_⟩
    rw [mem_P, sub_zero]
    exact pow_dvd_pow 2 hn

end Claim5

end Arche.Developments.FewSets
