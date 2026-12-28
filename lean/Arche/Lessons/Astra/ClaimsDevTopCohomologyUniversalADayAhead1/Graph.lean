import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Graph
open MeasureTheory Set Real Filter Topology
noncomputable section

open SimpleGraph
variable {V A : Type*} [AddCommGroup A] {G : SimpleGraph V}

def total (f : V → V → A) : {u v : V} → G.Walk u v → A
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => f u v + total f p

lemma join (f : V → V → A) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    total f (p.append q) = total f p + total f q := by
  induction p with
  | nil => simp [total]
  | cons h p ih => simp [total, ih, add_assoc]

theorem clocks (G : SimpleGraph V) (f : V → V → A) :
    (∃ g : V → A, ∀ u v, G.Adj u v → f u v = g v - g u) ↔
    ∀ u (p : G.Walk u u), total f p = 0 := by
  constructor
  · rintro ⟨g,hg⟩
    have tel {u v : V} (p : G.Walk u v) : total f p = g v - g u := by
      induction p with
      | nil => simp [total]
      | cons h p ih => rw [total,hg _ _ h,ih]; abel
    intro u p
    rw [tel,sub_self]
  intro loops
  have same {u v : V} (p q : G.Walk u v) : total f p = total f q := by
    suffices total f p + total f p.reverse = total f q + total f p.reverse from add_right_cancel this
    rw [← join, ← join, loops, loops]
  let root (u : V) := (G.connectedComponentMk u).out
  have reach (u : V) : G.Reachable (root u) u :=
    ConnectedComponent.exact (G.connectedComponentMk u).out_eq
  let p (u : V) := (reach u).some
  refine ⟨fun u => total f (p u), ?_⟩
  intro u v h
  have e : root u = root v := congrArg (fun c : G.ConnectedComponent => c.out)
    (ConnectedComponent.sound h.reachable)
  have aux (a b : V) (hab : a = b) (s : G.Walk a u) (t : G.Walk b v) :
      f u v = total f t - total f s := by
    subst b
    rw [← same (s.append (.cons h .nil)) t, join, total, total]
    abel
  exact aux _ _ e (p u) (p v)

theorem ports (a b c d n₀ n₁ n₂ n₃ : ℝ) :
    ((a + n₁ = n₀ ∧ b + n₂ = n₁ ∧ c + n₃ = n₂ ∧ d + n₀ = n₃) →
      a+b+c+d = 0) ∧
    (a = 5 → b = 4 → c = 7 → d = 8 →
      a + n₁ ≠ n₀ ∨ b + n₂ ≠ n₁ ∨ c + n₃ ≠ n₂ ∨ d + n₀ ≠ n₃) := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    linarith
  · intro h₁ h₂ h₃ h₄
    by_contra! h
    obtain ⟨ha,hb,hc,hd⟩ := h
    linarith

end
end Arche.Lessons.Astra.ClaimsDevTopCohomologyUniversalADayAhead1.Graph
