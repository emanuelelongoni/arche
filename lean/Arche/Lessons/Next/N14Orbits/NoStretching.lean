import Arche.Lessons.Next.N14Orbits.TailAndCycle
import Arche.Lessons.Next.N14Orbits.FalseUnpredictable
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-! A map that increases no distance and leads from everywhere to everywhere has no periodic point,
if the space is infinite. -/

namespace Arche.Lessons.Next.N14Orbits.NoStretching

open Arche.Lessons.Next.N14Orbits.Shared Arche.Lessons.Next.N14Orbits.TailAndCycle

variable {X : Type*} [MetricSpace X] {T : X → X}

/-- Step 1. No distance ever grows. -/
theorem dist_iterate_le (hT : ∀ x y, dist (T x) (T y) ≤ dist x y) (x y : X) (n : ℕ) :
    dist (T^[n] x) (T^[n] y) ≤ dist x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hT _ _).trans ih

/-- Step 1, the consequence: part (a), for a space with at least one point. -/
theorem not_sensitive [Nonempty X] (hT : ∀ x y, dist (T x) (T y) ≤ dist x y) :
    ¬ Sensitive T := by
  rintro ⟨c, hc, h⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, n, hn⟩ := h x c hc
  exact absurd (dist_iterate_le hT x y n) (not_le.2 (hy.trans_le hn))

omit [MetricSpace X] in
/-- The orbit of a periodic point is finite, by `top.orbits.tail-and-cycle`. -/
theorem finite_cycle {p : X} (hp : Periodic T p) : (Set.range fun n => T^[n] p).Finite := by
  obtain ⟨-, hb, hev, -⟩ := tail_and_cycle T
  obtain ⟨t, q, h⟩ := (hev p).1 ⟨0, hp⟩
  exact (hb p t q h).2.1.1

/-- Step 2. Every point lies on the cycle of a periodic point. -/
theorem mem_cycle (hT : ∀ x y, dist (T x) (T y) ≤ dist x y)
    (htrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, ∃ y ∈ U, T^[n] y ∈ V)
    {p : X} (hp : Periodic T p) (z : X) : z ∈ Set.range fun n => T^[n] p := by
  -- points of the cycle come as near to `z` as one likes
  have hnear : ∀ ε > 0, ∃ n : ℕ, dist (T^[n] p) z < 2 * ε := fun ε hε => by
    obtain ⟨n, y, hy, hz⟩ := htrans (Metric.ball p ε) (Metric.ball z ε) Metric.isOpen_ball
      Metric.isOpen_ball ⟨p, Metric.mem_ball_self hε⟩ ⟨z, Metric.mem_ball_self hε⟩
    refine ⟨n, ?_⟩
    have h1 := dist_iterate_le hT p y n
    have h2 := dist_triangle (T^[n] p) (T^[n] y) z
    rw [Metric.mem_ball] at hy hz
    rw [dist_comm] at hy
    linarith
  -- the cycle is finite, so one of its points has the least distance from `z`, and this is `0`
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (finite_cycle hp).exists_minimalFor (fun q => dist q z) _ ⟨p, 0, rfl⟩
  refine ⟨m, dist_le_zero.1 (not_lt.1 fun hpos => ?_)⟩
  obtain ⟨n, hn⟩ := hnear (dist (T^[m] p) z / 2) (half_pos hpos)
  have hlt : dist (T^[n] p) z < dist (T^[m] p) z := by linarith
  exact absurd (hm ⟨n, rfl⟩ hlt.le) (not_le.2 hlt)

/-- Certifies `x.top.orbits.no-cycle-without-stretching.solution`, parts (a) and (b). Step 3 is the
end of the proof. -/
theorem no_stretching [Infinite X] (hT : ∀ x y, dist (T x) (T y) ≤ dist x y)
    (htrans : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, ∃ y ∈ U, T^[n] y ∈ V) :
    ¬ Sensitive T ∧ ¬ ∃ p, Periodic T p := by
  refine ⟨not_sensitive hT, fun ⟨p, hp⟩ => ?_⟩
  exact Set.infinite_univ ((finite_cycle hp).subset fun z _ => mem_cycle hT htrans hp z)

/-- The remark: the turn of the circle by an irrational number is an example of such a map. -/
theorem remark_turn {α : ℝ} (ia : Irrational α) :
    Infinite UnitAddCircle ∧
    (∀ x y, dist (FalseUnpredictable.turn α x) (FalseUnpredictable.turn α y) ≤ dist x y) ∧
    ∀ U V : Set UnitAddCircle, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, ∃ y ∈ U, (FalseUnpredictable.turn α)^[n] y ∈ V := by
  refine ⟨FalseUnpredictable.circle_infinite, fun x y => (FalseUnpredictable.keeps α 1 x y).le, ?_⟩
  rintro U V - hV ⟨u, hu⟩ ⟨v, hv⟩
  -- the orbit of `0` meets the open set `V - u`
  obtain ⟨_, hw, n, rfl⟩ := (FalseUnpredictable.dense_orbit ia).inter_open_nonempty
    ((fun w => u + w) ⁻¹' V) (hV.preimage (continuous_const.add continuous_id))
    ⟨v - u, by simpa using hv⟩
  refine ⟨n, u, hu, ?_⟩
  simpa [FalseUnpredictable.turn_iterate] using hw

end Arche.Lessons.Next.N14Orbits.NoStretching
