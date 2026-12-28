import Arche.Lessons.Next.N13Machines.Shared

/-! A register that is larger than the number of steps is never found empty. -/
namespace Arche.Lessons.Next.N13Machines.Shift
open Arche.Lessons.MachinesAndEquations.Shared (Prog Line)
open Shared Function

/-- The contents with one more unit in the first register. -/
def up (s : ℕ → ℕ) : ℕ → ℕ := update s 0 (s 0 + 1)

/-- The contents `x` in the first register and `0` in all others. -/
def start (x : ℕ) : ℕ → ℕ := update (fun _ => 0) 0 x

lemma up_start (x : ℕ) : up (start x) = start (x + 1) := by simp [up, start]

section
variable {C : Type*} {s : Sys C}

lemma split {t u : ℕ} {c e : C} (h : Steps s (t + u) c e) : ∃ m, Steps s t c m ∧ Steps s u m e := by
  induction u generalizing e with
  | zero => exact ⟨e, h, .zero e⟩
  | succ u ih =>
    cases h with
    | succ h hs => obtain ⟨m, h1, h2⟩ := ih h; exact ⟨m, h1, h2.succ hs⟩

/-- A run does not go on after it has stopped. -/
lemma stopped {t u : ℕ} {c d e : C} (h : StopsIn s t c d) (k : Steps s u c e) : u ≤ t := by
  by_contra hu
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hu)
  rw [show t + v + 1 = t + (1 + v) by omega] at k
  obtain ⟨m, h1, h2⟩ := split k
  cases h.1.unique h1
  obtain ⟨m', h3, -⟩ := split h2
  cases h3 with
  | succ h4 hs => cases h4; rw [h.2] at hs; cases hs

/-- The number of steps of a run is determined. -/
lemma time_unique {t u : ℕ} {c d e : C} (h : StopsIn s t c d) (k : StopsIn s u c e) : t = u :=
  le_antisymm (stopped k h.1) (stopped h k.1)

lemma end_unique {t u : ℕ} {c d e : C} (h : StopsIn s t c d) (k : StopsIn s u c e) : d = e := by
  cases time_unique h k
  exact h.1.unique k.1

end

variable {prog : Prog}

/-- In each step a register loses at most `1`. -/
lemma loses {c d : ℕ × (ℕ → ℕ)} (h : reg prog c = some d) (r : ℕ) : c.2 r ≤ d.2 r + 1 := by
  unfold reg at h
  split at h
  · simp at h
  · cases h
    simp only [update_apply]
    split_ifs with e
    · subst e; omega
    · omega
  · split_ifs at h <;> cases h
    · simp
    · simp only [update_apply]
      split_ifs with e
      · subst e; omega
      · omega

/-- After `i` steps a register that began with `x` contains at least `x - i`. -/
lemma left {i : ℕ} {c d : ℕ × (ℕ → ℕ)} (h : Steps (reg prog) i c d) (r : ℕ) :
    c.2 r ≤ d.2 r + i := by
  induction h with
  | zero => simp
  | succ _ hs ih => have := loses hs r; omega

/-- If the first register is not empty, the same line acts in the same way with one more unit. -/
lemma same {c d : ℕ × (ℕ → ℕ)} (h : reg prog c = some d) (h0 : 1 ≤ c.2 0) :
    reg prog (c.1, up c.2) = some (d.1, up d.2) := by
  obtain ⟨m, s⟩ := c
  dsimp only at h0 ⊢
  cases e : prog[m]? with
  | none => simp [reg, e] at h
  | some l =>
  cases l with
  | inc j a =>
    simp only [reg, e, Option.some.injEq] at h ⊢
    subst h
    refine Prod.ext rfl (funext fun r => ?_)
    simp only [up, update_apply]
    grind
  | dec j a b =>
    simp only [reg, e] at h ⊢
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_right (by omega)] at h
      cases h
      rw [ite_eq_right (by simp [up])]
      refine congrArg some (Prod.ext rfl (funext fun r => ?_))
      simp only [up, update_apply]
      grind
    · have hu : up s j = s j := by simp [up, hj]
      rw [hu]
      split_ifs at h ⊢ <;> cases h
      · rfl
      · refine congrArg some (Prod.ext rfl (funext fun r => ?_))
        simp only [up, update_apply]
        grind

/-- Step 1: for `i ≤ x` the run with `x + 1` is after `i` steps in the same line, with the same
contents except for one more unit in the first register. -/
lemma sameLines {i : ℕ} {c d : ℕ × (ℕ → ℕ)} (h : Steps (reg prog) i c d) (hi : i ≤ c.2 0) :
    Steps (reg prog) i (c.1, up c.2) (d.1, up d.2) := by
  induction h with
  | zero => exact .zero _
  | succ k hs ih =>
    have := left k 0
    exact (ih (by omega)).succ (same hs (by omega))

/-- Part (a) of logic.machines.shift. -/
theorem shift {t : ℕ} {s : ℕ → ℕ} {d : ℕ × (ℕ → ℕ)} (h : StopsIn (reg prog) t (0, s) d)
    (ht : t ≤ s 0) : StopsIn (reg prog) t (0, up s) (d.1, up d.2) := by
  refine ⟨sameLines h.1 ht, ?_⟩
  have := h.2
  unfold reg at this ⊢
  split at this
  · next e => simp [e]
  · simp at this
  · split_ifs at this

/-- logic.machines.shift.proof. (a) A run that stops after `t ≤ x` steps, where `x` is the content
of the first register, also stops after `t` steps with one more unit there, in the same line and
with the same contents except for this unit. (b) A machine that finds out in the second register
whether `x` is even makes more than `x` steps. -/
theorem cert (prog : Prog) :
    (∀ (t : ℕ) (s : ℕ → ℕ) (d : ℕ × (ℕ → ℕ)), StopsIn (reg prog) t (0, s) d → t ≤ s 0 →
      ∃ d', StopsIn (reg prog) t (0, update s 0 (s 0 + 1)) d' ∧ d'.1 = d.1 ∧
        (∀ r ≠ 0, d'.2 r = d.2 r) ∧ d'.2 0 = d.2 0 + 1) ∧
    ((∀ x, ∃ d, StopsAt (reg prog) (0, start x) d ∧ d.2 1 = if Even x then 1 else 0) →
      ∀ x t d, StopsIn (reg prog) t (0, start x) d → x < t) := by
  refine ⟨fun t s d h ht => ⟨_, shift h ht, rfl, fun r hr => by simp [up, hr], by simp [up]⟩, ?_⟩
  -- Step 2
  intro H x t d h
  by_contra hx
  have h' := shift h (by simp [start]; omega)
  rw [up_start] at h'
  obtain ⟨e, ⟨u, he⟩, e1⟩ := H x
  obtain ⟨e', ⟨u', he'⟩, e1'⟩ := H (x + 1)
  rw [end_unique he h] at e1
  rw [end_unique he' h'] at e1'
  have : up d.2 1 = d.2 1 := by simp [up]
  dsimp only at e1'
  rw [this, e1] at e1'
  by_cases p : Even x <;> simp [p, Nat.even_add_one] at e1'

end Arche.Lessons.Next.N13Machines.Shift
