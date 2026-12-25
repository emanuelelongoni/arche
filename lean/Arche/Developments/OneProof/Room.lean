import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
Lemmas shared by the certificates of the prose of
`dev.ana.contract.banach.one-proof-many-spaces`: Banach's theorem with a real factor, and "room for
the walk".
-/

namespace Arche.Developments.OneProof.Room

open Set Filter Topology Metric Function

/-- Banach's theorem with a real factor `0 ≤ q < 1`: one fixed point, the bound for the error after
`n` steps, and convergence of every walk. -/
theorem banach {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {q : ℝ} (q0 : 0 ≤ q)
    (q1 : q < 1) (T : X → X) (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧
      (∀ x n, dist (T^[n] x) p ≤ dist x (T x) * q ^ n / (1 - q)) ∧
      ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  have c : ContractingWith ⟨q, q0⟩ T := ⟨q1, LipschitzWith.of_dist_le_mul h⟩
  exact ⟨ContractingWith.fixedPoint T c, c.fixedPoint_isFixedPt,
    fun y hy => c.fixedPoint_unique hy, fun x n => c.apriori_dist_iterate_fixedPoint_le x n,
    fun x => c.tendsto_iterate_fixedPoint x⟩

/-- The same without a sign for `q`, and without the bound. -/
theorem banach' {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {q : ℝ}
    (q1 : q < 1) (T : X → X) (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y) :
    ∃ p, T p = p ∧ (∀ y, T y = y → y = p) ∧ ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  obtain ⟨p, a, b, -, c⟩ := banach (le_max_right q 0) (max_lt q1 one_pos) T fun x y =>
    (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  exact ⟨p, a, b, c⟩

/-- Room for the walk: `T` is defined only on the closed ball of radius `r` round `a`, and its first
step from `a` is at most `(1 - q) r` long. Then `T` stays in the ball and leaves exactly one point
of it alone. -/
theorem room {X : Type*} [MetricSpace X] [CompleteSpace X] {a : X} {r q : ℝ} (hr : 0 < r)
    (q0 : 0 ≤ q) (q1 : q < 1) (T : closedBall a r → X)
    (h : ∀ x y, dist (T x) (T y) ≤ q * dist x y)
    (first : dist (T ⟨a, mem_closedBall_self hr.le⟩) a ≤ (1 - q) * r) :
    (∀ x, T x ∈ closedBall a r) ∧ ∃! x : closedBall a r, T x = x := by
  have maps (x : closedBall a r) : T x ∈ closedBall a r := by
    have hx : dist (x : X) a ≤ r := x.2
    have k : dist (T x) (T ⟨a, mem_closedBall_self hr.le⟩) ≤ q * dist (x : X) a := h x _
    have := dist_triangle (T x) (T ⟨a, mem_closedBall_self hr.le⟩) a
    rw [mem_closedBall]
    nlinarith [mul_le_mul_of_nonneg_left hx q0]
  have : CompleteSpace (closedBall a r) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall a r) := ⟨⟨a, mem_closedBall_self hr.le⟩⟩
  obtain ⟨p, fix, uniq, -⟩ := banach' q1 (fun x => (⟨T x, maps x⟩ : closedBall a r)) h
  exact ⟨maps, p, congrArg Subtype.val fix, fun y hy => uniq y (Subtype.ext hy)⟩

/-- Room for the walk, for a step that is defined on the whole space but shortens distances only in
the ball. -/
theorem room_on {X : Type*} [MetricSpace X] [CompleteSpace X] {a : X} {r q : ℝ} (hr : 0 < r)
    (q0 : 0 ≤ q) (q1 : q < 1) (T : X → X)
    (h : ∀ x ∈ closedBall a r, ∀ y ∈ closedBall a r, dist (T x) (T y) ≤ q * dist x y)
    (first : dist (T a) a ≤ (1 - q) * r) : ∃! x, x ∈ closedBall a r ∧ T x = x := by
  obtain ⟨-, p, fix, uniq⟩ := room hr q0 q1 (fun x => T x) (fun x y => h x x.2 y y.2) first
  exact ⟨p, ⟨p.2, fix⟩, fun y hy => congrArg Subtype.val (uniq ⟨y, hy.1⟩ hy.2)⟩

end Arche.Developments.OneProof.Room
