import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Modular machines (grp.undecidable.modular-machine). -/
namespace Arche.Lessons.Undecidable.ModularMachine

/-- A quadruple `(a, b, c, D)`. The direction `D` is `true` for `R` and `false` for `L`. -/
abbrev Quad := ℕ × ℕ × ℕ × Bool

/-- A modular machine: a modulus `m ≥ 2` and finitely many quadruples `(a, b, c, D)` with
`a, b < m` and `c < m²`, at most one for each pair `(a, b)`. -/
structure Machine where
  m : ℕ
  two_le : 2 ≤ m
  quads : List Quad
  bound : ∀ q ∈ quads, q.1 < m ∧ q.2.1 < m ∧ q.2.2.1 < m ^ 2
  unique : ∀ q ∈ quads, ∀ q' ∈ quads, q.1 = q'.1 → q.2.1 = q'.2.1 → q = q'

/-- One step of the machine on pairs of numbers. -/
inductive Step (M : Machine) : ℕ × ℕ → ℕ × ℕ → Prop
  | right {a b c : ℕ} (u v : ℕ) (h : (a, b, c, true) ∈ M.quads) :
      Step M (u * M.m + a, v * M.m + b) (u * M.m ^ 2 + c, v)
  | left {a b c : ℕ} (u v : ℕ) (h : (a, b, c, false) ∈ M.quads) :
      Step M (u * M.m + a, v * M.m + b) (u, v * M.m ^ 2 + c)

/-- The machine stops at `(0, 0)`. -/
def StopsAtZero (M : Machine) : Prop := ∀ y, ¬ Step M (0, 0) y

/-- The pairs from which the machine reaches `(0, 0)` after finitely many steps. -/
def H₀ (M : Machine) : Set (ℕ × ℕ) := {x | Relation.ReflTransGen (Step M) x (0, 0)}

lemma digits {m u v a b : ℕ} (ha : a < m) (hb : b < m) (h : u * m + a = v * m + b) :
    u = v ∧ a = b := by
  have h1 := congrArg (· / m) h
  have h2 := congrArg (· % m) h
  have hm : 0 < m := by omega
  simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  simp only [mul_comm _ m, Nat.mul_add_div hm, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    add_zero] at h1
  exact ⟨h1, h2⟩

/-- Each pair has at most one next pair. -/
lemma deterministic (M : Machine) {x y z : ℕ × ℕ} (h : Step M x y) (h' : Step M x z) : y = z := by
  rcases h with ⟨u, v, h⟩ | ⟨u, v, h⟩ <;> generalize hx : (_, _) = x at h' <;>
  rcases h' with ⟨u', v', h'⟩ | ⟨u', v', h'⟩ <;>
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.mp hx
    obtain ⟨rfl, rfl⟩ := digits (M.bound _ h).1 (M.bound _ h').1 e1
    obtain ⟨rfl, rfl⟩ := digits (M.bound _ h).2.1 (M.bound _ h').2.1 e2
    have := M.unique _ h _ h' rfl rfl
    simp_all

/-- If the machine stops at `(0, 0)`, then a pair is in `H₀(M)` exactly if the next pair is. -/
lemma step_iff {M : Machine} (h0 : StopsAtZero M) {x y : ℕ × ℕ} (h : Step M x y) :
    x ∈ H₀ M ↔ y ∈ H₀ M := by
  constructor
  · intro hx
    rcases Relation.ReflTransGen.cases_head hx with rfl | ⟨z, hz, hz'⟩
    · exact absurd h (h0 _)
    · rwa [deterministic M h hz]
  · exact fun hy => Relation.ReflTransGen.head h hy

end Arche.Lessons.Undecidable.ModularMachine
