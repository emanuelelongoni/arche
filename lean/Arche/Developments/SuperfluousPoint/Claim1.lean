import Arche.Developments.SameSpace.Claim3
import Arche.Lessons.First.W4Topology.GluedCircle
import Arche.Lessons.First.W4Topology.Quotients

set_option autoImplicit false

namespace Arche.Developments.SuperfluousPoint.Claim1

/-!
Certificate for the claim `m1` of `dev.top.built.quotient-map.the-superfluous-point`, stated in the
opening, in the section "The open sets of a glued space" and in its pause.

An equivalence relation on `X` is a `Setoid X`, the set of the classes is `Quotient s`, and
`Quotient.mk s` is the map `q` that sends each point to its class. `GluedCircle.I` is the interval
`[0, 1]`, `GluedCircle.ends` the smallest equivalence relation on it for which `0` and `1` are
equivalent, and `GluedCircle.S1` the unit circle in the plane `ℝ × ℝ`.
-/

open Set Topology
open Arche.Lessons.First.W4Topology.GluedCircle (I S1 ends ends_iff e₀_eq_iff)
open Arche.Lessons.First.W4Topology.Quotients (quotientTopology continuous_quotientTopology
  quotientTopology_finest)

/-- In `[0, 1]` with its ends glued two numbers are in one class only if they are equal or the two
ends. -/
theorem glued_iff (t t' : I) :
    ends t t' ↔ t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0) :=
  (ends_iff t t').trans (e₀_eq_iff t t')

/-- The two ends lie in one class. -/
theorem glued_ends : Quotient.mk ends (0 : I) = Quotient.mk ends 1 :=
  Quotient.sound ((glued_iff 0 1).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))

/-- The numbers behind the classes of the elements of `A`: those of `A`, and with one end also the
other. -/
theorem behind (A : Set I) (t : I) :
    t ∈ Quotient.mk ends ⁻¹' (Quotient.mk ends '' A) ↔
      t ∈ A ∨ (t = 0 ∧ 1 ∈ A) ∨ (t = 1 ∧ 0 ∈ A) := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases (glued_iff s t).1 (Quotient.exact h) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl hs, Or.inr (Or.inr ⟨rfl, hs⟩), Or.inr (Or.inl ⟨rfl, hs⟩)]
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    exacts [⟨t, h, rfl⟩, ⟨1, h, glued_ends.symm⟩, ⟨0, h, glued_ends⟩]

/-- An open set of `[0, 1]` that contains `1` contains all numbers near `1`. -/
theorem near_one {U : Set I} (hU : IsOpen U) (h : (1 : I) ∈ U) :
    ∃ r > 0, ∀ t : I, 1 - r < (t : ℝ) → t ∈ U := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU 1 h
  refine ⟨r, hr, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have := t.2.2
  constructor <;> simp only [Icc.coe_one] <;> linarith

/-- An open set of `[0, 1]` that contains `0` contains all numbers near `0`. -/
theorem near_zero {U : Set I} (hU : IsOpen U) (h : (0 : I) ∈ U) :
    ∃ r > 0, ∀ t : I, (t : ℝ) < r → t ∈ U := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hU 0 h
  refine ⟨r, hr, fun t ht => hb ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  have := t.2.1
  constructor <;> simp only [Icc.coe_zero] <;> linarith

/-- A set `A` of numbers that contains `0`, but no number between some `c < 1` and `1`, has classes
that do not form an open set: behind them lies `1`, and no number just below it. -/
theorem not_open_of_gap {A : Set I} {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (h0 : (0 : I) ∈ A)
    (hA : ∀ t ∈ A, (t : ℝ) ≤ c) : ¬ IsOpen (Quotient.mk ends '' A) := by
  intro h
  have hb : IsOpen (Quotient.mk ends ⁻¹' (Quotient.mk ends '' A)) :=
    h.preimage continuous_quotient_mk'
  obtain ⟨r, hr, hn⟩ := near_one hb ((behind A 1).2 (Or.inr (Or.inr ⟨rfl, h0⟩)))
  have hm1 : c < max (1 - r) c / 2 + 1 / 2 := by linarith [le_max_right (1 - r) c]
  have hm2 : max (1 - r) c < 1 := max_lt (by linarith) hc1
  have hm3 : 1 - r < max (1 - r) c / 2 + 1 / 2 := by linarith [le_max_left (1 - r) c]
  let t : I := ⟨max (1 - r) c / 2 + 1 / 2, by linarith, by linarith⟩
  have ht : (t : ℝ) = max (1 - r) c / 2 + 1 / 2 := rfl
  rcases (behind A t).1 (hn t (by rw [ht]; exact hm3)) with h | ⟨h, -⟩ | ⟨h, -⟩
  · have := hA t h
    linarith
  · have := congrArg Subtype.val h
    simp only [Icc.coe_zero] at this
    linarith
  · have := congrArg Subtype.val h
    simp only [Icc.coe_one] at this
    linarith

/-- `m1`. -/
theorem certificate :
    -- the topology of a glued space, for every space and every equivalence relation
    (∀ (X : Type*) [TopologicalSpace X] (s : Setoid X),
      ∃ T : TopologicalSpace (Quotient s),
        (∀ V : Set (Quotient s), IsOpen[T] V ↔ IsOpen (Quotient.mk s ⁻¹' V)) ∧
        Continuous[_, T] (Quotient.mk s) ∧
        (∀ T' : TopologicalSpace (Quotient s), Continuous[_, T'] (Quotient.mk s) →
          ∀ V, IsOpen[T'] V → IsOpen[T] V) ∧
        -- it is the one that is used everywhere below
        T = instTopologicalSpaceQuotient) ∧
    -- in `[0, 1]` the two ends are glued and nothing else
    (∀ t t' : I, Quotient.mk ends t = Quotient.mk ends t' ↔
      t = t' ∨ (t = 0 ∧ t' = 1) ∨ (t = 1 ∧ t' = 0)) ∧
    -- behind an open set around the class of `0` there are all numbers near `0` and near `1`
    (∀ V : Set (Quotient ends), IsOpen V → Quotient.mk ends 0 ∈ V →
      ∃ r > 0, ∀ t : I, (t : ℝ) < r ∨ 1 - r < (t : ℝ) → Quotient.mk ends t ∈ V) ∧
    -- the pause: what lies behind the classes of the `t < 1/4`, and that it is not open
    (Quotient.mk ends ⁻¹' (Quotient.mk ends '' {t : I | (t : ℝ) < 1 / 4}) =
        {t : I | (t : ℝ) < 1 / 4} ∪ {1} ∧
      ¬ IsOpen (Quotient.mk ends '' {t : I | (t : ℝ) < 1 / 4})) ∧
    -- `[0, 1)` is not the circle
    IsEmpty (Ico (0 : ℝ) 1 ≃ₜ S1) := by
  refine ⟨fun X _ s => ⟨quotientTopology (Quotient.mk s), fun _ => Iff.rfl,
      continuous_quotientTopology _, quotientTopology_finest _, rfl⟩,
    fun t t' => Quotient.eq.trans (glued_iff t t'), fun V hV h => ?_, ⟨?_, ?_⟩,
    SameSpace.Claim3.differ SameSpace.Claim3.gate_half' SameSpace.Claim3.not_gate_circle⟩
  · have hb : IsOpen (Quotient.mk ends ⁻¹' V) := hV.preimage continuous_quotient_mk'
    obtain ⟨r, hr, h0⟩ := near_zero hb h
    obtain ⟨r', hr', h1⟩ := near_one hb (show Quotient.mk ends 1 ∈ V from glued_ends ▸ h)
    refine ⟨min r r', lt_min hr hr', fun t ht => ?_⟩
    rcases ht with ht | ht
    · exact h0 t (ht.trans_le (min_le_left _ _))
    · exact h1 t (by linarith [min_le_right r r'])
  · ext t
    rw [behind]
    have h1 : ¬ (1 : I) ∈ {t : I | (t : ℝ) < 1 / 4} := by simp; norm_num
    have h0 : (0 : I) ∈ {t : I | (t : ℝ) < 1 / 4} := by simp
    simp only [h1, h0, and_false, and_true, false_or, mem_union, mem_singleton_iff]
  · exact not_open_of_gap (c := 1 / 4) (by norm_num) (by norm_num) (by simp)
      fun t ht => le_of_lt ht

end Arche.Developments.SuperfluousPoint.Claim1
