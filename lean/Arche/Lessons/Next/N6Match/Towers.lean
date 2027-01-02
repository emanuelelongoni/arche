import Arche.Lessons.Next.N6Match.Chain
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Does the chain have an end?

`towers` certifies `x.cat.match.towers.solution`. Part (e) uses the theorem on endless chains of finite sets
from `Chain.lean`.
-/

namespace Arche.Lessons.Next.N6Match.Towers

/-- A family in a chain: each `x (n + 1)` goes to `x n`. -/
def Family {X : ℕ → Type} (r : ∀ n, X (n + 1) → X n) (x : ∀ n, X n) : Prop :=
  ∀ n, r n (x (n + 1)) = x n

/-! ## Step 1: adding one -/

/-- `x n = x 0 - n`. -/
theorem value {x : ℕ → ℤ} (h : ∀ n, x (n + 1) + 1 = x n) (n : ℕ) : x n = x 0 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := h n
    push_cast
    linarith

theorem part_a (x : ℕ → ℕ) : ¬ Family (X := fun _ => ℕ) (fun _ x => x + 1) x := by
  intro h
  have := value (x := fun n => (x n : ℤ)) (fun n => by exact_mod_cast h n) (x 0 + 1)
  push_cast at this
  have pos : (0 : ℤ) ≤ x (x 0 + 1) := Int.natCast_nonneg _
  linarith

theorem part_b (x : ℕ → ℤ) :
    Family (X := fun _ => ℤ) (fun _ x => x + 1) x ↔ ∃ x₀ : ℤ, x = fun n : ℕ => x₀ - n := by
  constructor
  · exact fun h => ⟨x 0, funext (value h)⟩
  · rintro ⟨x₀, rfl⟩ n
    change x₀ - ((n + 1 : ℕ) : ℤ) + 1 = x₀ - n
    push_cast
    ring

/-- Exactly one family for each integer. -/
theorem part_b' (x₀ : ℤ) :
    ∃! x : ℕ → ℤ, Family (X := fun _ => ℤ) (fun _ x => x + 1) x ∧ x 0 = x₀ :=
  ⟨fun n : ℕ => x₀ - n, ⟨(part_b _).mpr ⟨x₀, rfl⟩, by simp⟩, fun y ⟨hy, h0⟩ =>
    funext fun n => by rw [value hy n, h0]⟩

/-! ## Step 2: doubling -/

/-- `x n = 2 ^ k * x (n + k)`. -/
theorem doubled {x : ℕ → ℤ} (h : ∀ n, 2 * x (n + 1) = x n) (n k : ℕ) :
    x n = 2 ^ k * x (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, ← h (n + k), pow_succ, mul_assoc]
    rfl

/-- An integer that is divisible by all powers of `2` is `0`. -/
theorem zero_of_dvd {z : ℤ} (h : ∀ k : ℕ, 2 ^ k ∣ z) : z = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd (h z.natAbs) ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_two_pow_self

theorem part_c (x : ℕ → ℤ) :
    Family (X := fun _ => ℤ) (fun _ x => 2 * x) x ↔ x = fun _ => 0 := by
  constructor
  · exact fun h => funext fun n => zero_of_dvd fun k => ⟨_, doubled h n k⟩
  · rintro rfl n
    exact mul_zero 2

/-! ## Step 3: shrinking intervals -/

/-- The real numbers `t` with `0 < t < 1 / (n + 1)`. -/
abbrev Interval (n : ℕ) : Type := {t : ℝ // 0 < t ∧ t < 1 / ((n : ℝ) + 1)}

/-- The inclusion of the smaller interval in the larger one. -/
noncomputable def incl (n : ℕ) (t : Interval (n + 1)) : Interval n :=
  ⟨t.1, t.2.1, t.2.2.trans_le (by push_cast; gcongr; linarith)⟩

theorem part_d (x : ∀ n, Interval n) : ¬ Family incl x := by
  intro h
  have same : ∀ n, (x n).1 = (x 0).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih]; exact congrArg Subtype.val (h n)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (x 0).2.1
  have := (x n).2.2
  rw [same] at this
  exact lt_asymm this hn

/-! ## Step 4: colourings -/

section Colourings

variable (G : SimpleGraph ℕ)

/-- The allowed colourings of the vertices `0, …, n` with three colours. -/
abbrev Colourings (n : ℕ) : Type :=
  {c : Fin (n + 1) → Fin 3 // ∀ i j : Fin (n + 1), G.Adj i j → c i ≠ c j}

/-- Forget the colour of the vertex `n + 1`. -/
def forget (n : ℕ) (c : Colourings G (n + 1)) : Colourings G n :=
  ⟨fun i => c.1 i.castSucc, fun i j h => c.2 i.castSucc j.castSucc h⟩

/-- There are at most `3 ^ (n + 1)` allowed colourings. -/
theorem card_colourings (n : ℕ) : Nat.card (Colourings G n) ≤ 3 ^ (n + 1) := by
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
  simp

theorem part_e (h : ∀ n, Nonempty (Colourings G n)) :
    ∃ c : ℕ → Fin 3, ∀ i j, G.Adj i j → c i ≠ c j := by
  obtain ⟨x, hx⟩ := (Chain.chain (Colourings G) (forget G)).1 fun _ => inferInstance
  -- each colouring continues the one before
  have continues : ∀ i n (hi : i ≤ n),
      (x n).1 ⟨i, Nat.lt_succ_of_le hi⟩ = (x i).1 ⟨i, i.lt_succ_self⟩ := by
    intro i n hi
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih, ← hx n]
      rfl
  refine ⟨fun i => (x i).1 ⟨i, i.lt_succ_self⟩, fun i j hij => ?_⟩
  -- both ends are among `0, …, max i j`
  dsimp only
  rw [← continues i (max i j) (le_max_left _ _), ← continues j (max i j) (le_max_right _ _)]
  exact (x (max i j)).2 _ _ hij

end Colourings

/-- `x.cat.match.towers.solution`: (a) no family; (b) exactly one family for each integer, namely
`x n = x 0 - n`; (c) only the family of zeros; (d) no family; (e) if for each `n` the vertices
`0, …, n` can be coloured with three colours, then all vertices together can. -/
theorem towers :
    (¬ ∃ x : ℕ → ℕ, Family (X := fun _ => ℕ) (fun _ x => x + 1) x) ∧
    ((∀ x : ℕ → ℤ, Family (X := fun _ => ℤ) (fun _ x => x + 1) x ↔
        ∃ x₀ : ℤ, x = fun n : ℕ => x₀ - n) ∧
      ∀ x₀ : ℤ, ∃! x : ℕ → ℤ, Family (X := fun _ => ℤ) (fun _ x => x + 1) x ∧ x 0 = x₀) ∧
    (∀ x : ℕ → ℤ, Family (X := fun _ => ℤ) (fun _ x => 2 * x) x ↔ x = fun _ => 0) ∧
    (¬ ∃ x : ∀ n, Interval n, Family incl x) ∧
    (∀ G : SimpleGraph ℕ, (∀ n, Nonempty (Colourings G n)) → Nonempty (G.Coloring (Fin 3))) :=
  ⟨fun ⟨x, h⟩ => part_a x h, ⟨part_b, part_b'⟩, part_c, fun ⟨x, h⟩ => part_d x h,
    fun G h => let ⟨c, hc⟩ := part_e G h; ⟨SimpleGraph.Coloring.mk c fun {i j} => hc i j⟩⟩

end Arche.Lessons.Next.N6Match.Towers
