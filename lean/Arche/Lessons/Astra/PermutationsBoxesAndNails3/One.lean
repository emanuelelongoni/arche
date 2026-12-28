import Mathlib

namespace Arche.Lessons.Astra.PermutationsBoxesAndNails3.One

open Finset
open scoped Classical
noncomputable section

abbrev Plan (n : ℕ) := Fin n → Option (Fin n)
abbrev Arr (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

/-- Before the only look there is no information. A choice of none sees no slip. -/
def Wins (f : Plan n) (s : Arr n) := ∀ p, ∃ b, f p = some b ∧ s b = p

def winners (f : Plan n) : Finset (Arr n) := {s | Wins f s}

def chance (f : Plan n) : ℝ := (#(winners f) : ℝ) / Fintype.card (Arr n)

def chooses (e : Arr n) : Plan n := fun p => some (e p)

/-- Every person opens a box, and two people opening the same box must coincide. -/
def Distinct (f : Plan n) : Prop :=
  (∀ p, ∃ b, f p = some b) ∧
  ∀ p q b, f p = some b → f q = some b → p = q

theorem distinct_iff (f : Plan n) : Distinct f ↔ ∃ e : Arr n, f = chooses e := by
  constructor
  · rintro ⟨all, unique⟩
    choose g hg using all
    have inj : Function.Injective g := by
      intro p q eq
      exact unique p q (g q) ((hg p).trans (congrArg some eq)) (hg q)
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), funext hg⟩
  · rintro ⟨e,rfl⟩
    exact ⟨fun p => ⟨e p, rfl⟩, fun p q _ hp hq => e.injective (Option.some.inj (hp.trans hq.symm))⟩

theorem win_iff (f : Plan n) (s : Arr n) : Wins f s ↔ f = chooses s.symm := by
  constructor
  · intro h
    funext p
    obtain ⟨b,hb,rfl⟩ := h p
    simpa [chooses] using hb
  · rintro rfl p
    exact ⟨s.symm p,rfl,s.apply_symm_apply p⟩

theorem inverse (e s : Arr n) : Wins (chooses e) s ↔ s = e.symm := by
  rw [win_iff]
  constructor
  · intro h
    have eq : e = s.symm := Equiv.ext (fun p => Option.some.inj (congrFun h p))
    rw [eq, Equiv.symm_symm]
  · rintro rfl
    rw [Equiv.symm_symm]

theorem count (f : Plan n) : #(winners f) = if Distinct f then 1 else 0 := by
  split
  · rename_i hf
    obtain ⟨e,rfl⟩ := (distinct_iff _).mp hf
    have he : winners (chooses e) = {e.symm} := by
      ext s
      simp [winners, inverse]
    rw [he, card_singleton]
  · rename_i hf
    rw [winners, card_eq_zero, filter_eq_empty_iff]
    exact fun s _ hs => hf ((distinct_iff _).mpr ⟨s.symm,(win_iff _ _).mp hs⟩)

theorem prob (f : Plan n) :
    chance f = if Distinct f then 1 / (n.factorial : ℝ) else 0 := by
  rw [chance, count, Fintype.card_perm, Fintype.card_fin]
  split <;> simp

theorem bound (f : Plan n) : chance f ≤ 1 / (n.factorial : ℝ) := by
  rw [prob]
  split
  · exact le_rfl
  · positivity

theorem optimal (f : Plan n) : chance f = 1 / (n.factorial : ℝ) ↔ Distinct f := by
  rw [prob]
  have hp : 0 < 1 / (n.factorial : ℝ) := by positivity
  split
  · exact iff_of_true rfl (by assumption)
  · exact iff_of_false hp.ne (by assumption)

/-- A random plan independent of the arrangement is a distribution on the finite
set of deterministic choices, allowing arbitrary correlations within the team. -/
theorem random (w : Plan n → ℝ) (hw : ∀ f, 0 ≤ w f) (total : ∑ f, w f = 1) :
    (∑ f, w f * chance f) ≤ 1 / (n.factorial : ℝ) := by
  refine (sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (bound f) (hw f)).trans ?_
  rw [← sum_mul, total, one_mul]

theorem cycles (s : Arr n) :
    (∀ p, #{q | s.SameCycle p q} ≤ 1) ↔ s = 1 := by
  constructor
  · intro h
    apply Equiv.ext
    intro p
    exact card_le_one.mp (h p) (s p) (mem_filter.mpr ⟨mem_univ _, ⟨1, by simp⟩⟩)
      p (mem_filter.mpr ⟨mem_univ _, .refl _ _⟩)
  · rintro rfl p
    simp [Equiv.Perm.sameCycle_one, card_le_one]

/-- Collision avoidance alone permits the plan in which nobody opens a box. -/
theorem abstain (n : ℕ) (hn : 2 ≤ n) :
    let f : Plan n := fun _ => none
    (∀ p q b, f p = some b → f q = some b → p = q) ∧
    (∀ s, ¬ Wins f s) ∧ chance f = 0 ∧ chance f < 1 / (n.factorial : ℝ) := by
  intro f
  have h : ¬ Distinct f := by
    intro hf
    obtain ⟨b,hb⟩ := hf.1 ⟨0,by omega⟩
    contradiction
  rw [prob, ite_eq_right h]
  refine ⟨fun _ _ _ he => by contradiction, ?_, rfl, by positivity⟩
  exact fun s hs => h ((distinct_iff _).mpr ⟨s.symm,(win_iff _ _).mp hs⟩)

theorem certificate (n : ℕ) :
    (∀ s : Arr n, (∀ p, #{q | s.SameCycle p q} ≤ 1) ↔ s = 1) ∧
    (∀ e s : Arr n, Wins (chooses e) s ↔ s = e.symm) ∧
    (∀ f : Plan n, (Distinct f ↔ ∃ e : Arr n, f = chooses e) ∧
      #(winners f) = (if Distinct f then 1 else 0) ∧
      chance f = (if Distinct f then 1 / (n.factorial : ℝ) else 0) ∧
      (chance f = 1 / (n.factorial : ℝ) ↔ Distinct f)) ∧
    IsGreatest (Set.range (chance (n := n))) (1 / (n.factorial : ℝ)) ∧
    chance (chooses (1 : Arr n)) = 1 / (n.factorial : ℝ) ∧
    ∀ w : Plan n → ℝ, (∀ f, 0 ≤ w f) → (∑ f, w f = 1) →
      (∑ f, w f * chance f) ≤ 1 / (n.factorial : ℝ) := by
  have id_wins : chance (chooses (1 : Arr n)) = 1 / (n.factorial : ℝ) :=
    (optimal _).mpr ((distinct_iff _).mpr ⟨1,rfl⟩)
  refine ⟨cycles, inverse, fun f => ⟨distinct_iff f, count f, prob f, optimal f⟩,
    ⟨⟨_,id_wins⟩, ?_⟩, id_wins, random⟩
  rintro _ ⟨f,rfl⟩
  exact bound f

end
end Arche.Lessons.Astra.PermutationsBoxesAndNails3.One
