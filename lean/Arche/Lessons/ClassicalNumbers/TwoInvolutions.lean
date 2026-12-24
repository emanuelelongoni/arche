import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# A walk between two symmetries

Two involutions of a finite set are applied alternately, beginning at a fixed point of the
second one. The first repetition is a standstill.
-/

namespace Arche.Lessons.ClassicalNumbers.TwoInvolutions

variable {S : Type*}

/-- The symmetry that is applied at the step with the number `l`: `f` for even `l`, and `g`
for odd `l`. -/
def turn (f g : S → S) (l : ℕ) : S → S := if Even l then f else g

/-- The walk `s₀, s₁ = f s₀, s₂ = g s₁, …`. -/
def walk (f g : S → S) (s₀ : S) : ℕ → S
  | 0 => s₀
  | l + 1 => turn f g l (walk f g s₀ l)

lemma turn_eq (f g : S → S) {k l : ℕ} (h : Even k ↔ Even l) : turn f g k = turn f g l := by
  simp only [turn, h]

variable {f g : S → S} {s₀ : S}

/-- `s_l = h_l (s_{l+1})`. -/
lemma back (hf : ∀ s, f (f s) = s) (hg : ∀ s, g (g s) = s) (l : ℕ) :
    turn f g l (walk f g s₀ (l + 1)) = walk f g s₀ l := by
  change turn f g l (turn f g l _) = _
  unfold turn
  split_ifs
  · exact hf _
  · exact hg _

/-- Step 1: without a standstill the points are different. -/
theorem different (hf : ∀ s, f (f s) = s) (hg : ∀ s, g (g s) = s) (h₀ : g s₀ = s₀) :
    ∀ j : ℕ, 1 ≤ j → (∀ l < j, walk f g s₀ (l + 1) ≠ walk f g s₀ l) →
      Set.InjOn (walk f g s₀) (Set.Iic j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro h
    have h01 := h 0 one_pos
    intro a ha b hb e
    rw [Set.mem_Iic] at ha hb
    interval_cases a <;> interval_cases b
    · rfl
    · exact absurd e.symm h01
    · exact absurd e h01
    · rfl
  | succ j hj ih =>
    intro h
    have ih := ih fun l hl => h l (by omega)
    -- the new point `s_{j+1}` is none of the earlier ones
    have new : ∀ i ≤ j, walk f g s₀ (j + 1) ≠ walk f g s₀ i := by
      intro i hi e
      have hij : i ≠ j := by
        rintro rfl
        exact h i (by omega) e
      have b : walk f g s₀ j = turn f g j (walk f g s₀ i) := by rw [← e, back hf hg]
      by_cases par : Even j ↔ Even i
      · -- both even or both odd
        rw [turn_eq f g par] at b
        have b : walk f g s₀ j = walk f g s₀ (i + 1) := b
        have := ih (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega)) b
        rw [this, Nat.even_add_one] at par
        tauto
      · rcases Nat.eq_zero_or_pos i with rfl | hi'
        · -- the case `i = 0`: here `s_{-1} = s₀`, because `g` fixes `s₀`
          have odd : ¬ Even j := by simpa using par
          have b : walk f g s₀ j = walk f g s₀ 0 := by
            rw [b, turn, ite_eq_right odd]
            exact h₀
          have := ih (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega)) b
          omega
        · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi'
          have par' : Even j ↔ Even i := by
            rw [Nat.even_add_one] at par
            tauto
          rw [turn_eq f g par', back hf hg] at b
          have := ih (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (by omega)) b
          omega
    intro a ha b hb e
    rw [Set.mem_Iic] at ha hb
    rcases Nat.lt_or_eq_of_le ha with ha' | rfl <;> rcases Nat.lt_or_eq_of_le hb with hb' | rfl
    · exact ih (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) e
    · exact absurd e.symm (new a (by omega))
    · exact absurd e (new b (by omega))
    · rfl

/-- Step 2: the walk comes to a standstill, because the set is finite. -/
theorem standstill [Finite S] (hf : ∀ s, f (f s) = s) (hg : ∀ s, g (g s) = s) (h₀ : g s₀ = s₀) :
    ∃ m, walk f g s₀ (m + 1) = walk f g s₀ m := by
  by_contra! h
  refine not_injective_infinite_finite (walk f g s₀) fun a b e => ?_
  exact different hf hg h₀ (max a b + 1) (by omega) (fun l _ => h l)
    (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) e

/-- Certifies nt.second-proofs.two-involutions.proof: (a) there is a least `m` with
`s_{m+1} = s_m`, and `s₀, …, s_m` are different; (b) `s_m` is a fixed point of `f` for even `m`,
and a fixed point of `g` different from `s₀` for odd `m`; and the conclusion for a map `g` with
only one fixed point. -/
theorem twoInvolutions [Finite S] (hf : ∀ s, f (f s) = s) (hg : ∀ s, g (g s) = s)
    (h₀ : g s₀ = s₀) :
    ∃ m, IsLeast {m | walk f g s₀ (m + 1) = walk f g s₀ m} m ∧
      Set.InjOn (walk f g s₀) (Set.Iic m) ∧
      (Even m → f (walk f g s₀ m) = walk f g s₀ m) ∧
      (Odd m → g (walk f g s₀ m) = walk f g s₀ m ∧ walk f g s₀ m ≠ s₀) ∧
      ((∀ s, g s = s → s = s₀) → f (walk f g s₀ m) = walk f g s₀ m) := by
  classical
  have ex := standstill hf hg h₀
  obtain ⟨m, hm, least⟩ : ∃ m, walk f g s₀ (m + 1) = walk f g s₀ m ∧
      ∀ l < m, walk f g s₀ (l + 1) ≠ walk f g s₀ l :=
    ⟨Nat.find ex, Nat.find_spec ex, fun l hl => Nat.find_min ex hl⟩
  have inj : Set.InjOn (walk f g s₀) (Set.Iic m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · intro a ha b hb _
      rw [Set.mem_Iic] at ha hb
      omega
    · exact different hf hg h₀ m hpos least
  -- Step 3
  have fixed : turn f g m (walk f g s₀ m) = walk f g s₀ m := hm
  have even : Even m → f (walk f g s₀ m) = walk f g s₀ m := by
    intro h
    rwa [turn, ite_eq_left h] at fixed
  have odd : Odd m → g (walk f g s₀ m) = walk f g s₀ m ∧ walk f g s₀ m ≠ s₀ := by
    intro h
    rw [turn, ite_eq_right (Nat.not_even_iff_odd.mpr h)] at fixed
    refine ⟨fixed, fun e => ?_⟩
    have : m = 0 := inj (Set.mem_Iic.mpr le_rfl) (Set.mem_Iic.mpr (Nat.zero_le m)) e
    rw [this] at h
    exact absurd h (by decide)
  refine ⟨m, ⟨hm, fun l hl => ?_⟩, inj, even, odd, fun only => ?_⟩
  · by_contra! h
    exact least l h hl
  · rcases Nat.even_or_odd m with h | h
    · exact even h
    · exact absurd (only _ (odd h).1) (odd h).2

end Arche.Lessons.ClassicalNumbers.TwoInvolutions
