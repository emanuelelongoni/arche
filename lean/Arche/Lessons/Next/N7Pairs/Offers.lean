import Arche.Lessons.Matchings.Stable
import Mathlib.Tactic

/-! Three applicants and three places: repairs that go round for ever, and a place that lies.
The applicants `1, 2, 3` are `0, 1, 2`, and the places `x, y, z` are `0, 1, 2`. A preference is
given by ranks, and a larger rank is better, as in the file of the cited proof. -/

namespace Arche.Lessons.Next.N7Pairs.Offers
open Finset Arche.Lessons.Matchings.Stable

/-- `1: x,y,z`, `2: x,y,z`, `3: y,x,z`. -/
def p : Fin 3 → Fin 3 → ℕ := ![![2, 1, 0], ![2, 1, 0], ![1, 2, 0]]
/-- `x: 3,1,2`, `y: 1,3,2`, `z: 1,2,3`. -/
def q : Fin 3 → Fin 3 → ℕ := ![![1, 0, 2], ![2, 0, 1], ![2, 1, 0]]
/-- The place `x` names the order `3,2,1`. The others name the true ones. -/
def lie : Fin 3 → Fin 3 → ℕ := ![![0, 1, 2], ![2, 0, 1], ![2, 1, 0]]

lemma p_inj : ∀ a, Function.Injective (p a) := by decide
lemma q_inj : ∀ b, Function.Injective (q b) := by decide
lemma lie_inj : ∀ b, Function.Injective (lie b) := by decide

/-! ### Repairs -/

/-- `a` and `b` prefer each other to what they have. Then `a` gets `b`, the applicant who had `b`
gets the former place of `a`, and all others keep their places. -/
def Repair {n : ℕ} (p q : Fin n → Fin n → ℕ) (f f' : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  (f a ≠ b ∧ p a (f a) < p a b ∧ q b (f.symm b) < q b a) ∧
  f' a = b ∧ f' (f.symm b) = f a ∧ ∀ c, c ≠ a → c ≠ f.symm b → f' c = f c

instance {n : ℕ} (p q : Fin n → Fin n → ℕ) (f f' a b) : Decidable (Repair p q f f' a b) := by
  unfold Repair; infer_instance

/-- The bijections of the example: `1x,2y,3z`, then `1z,2y,3x`, then `1z,2x,3y`, then `1y,2x,3z`. -/
def g₀ : Equiv.Perm (Fin 3) := ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
def g₁ : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
def g₂ : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def g₃ : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

/-- The course that goes round. -/
def course (n : ℕ) : Equiv.Perm (Fin 3) :=
  if n % 4 = 0 then g₀ else if n % 4 = 1 then g₁ else if n % 4 = 2 then g₂ else g₃

lemma four : Repair p q g₀ g₁ 2 0 ∧ Repair p q g₁ g₂ 2 1 ∧ Repair p q g₂ g₃ 0 1 ∧
    Repair p q g₃ g₀ 0 0 := by decide

lemma forever (n : ℕ) : ∃ a b, Repair p q (course n) (course (n + 1)) a b := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := four
  have : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold course
  interval_cases h : n % 4
  · exact ⟨2, 0, by simpa [show (n + 1) % 4 = 1 by omega] using h₀⟩
  · exact ⟨2, 1, by simpa [show (n + 1) % 4 = 2 by omega] using h₁⟩
  · exact ⟨0, 1, by simpa [show (n + 1) % 4 = 3 by omega] using h₂⟩
  · exact ⟨0, 0, by simpa [show (n + 1) % 4 = 0 by omega] using h₃⟩

/-- comb.pairs.false-repair.witness. Four repairs lead back to the beginning, so the claim that
repairs always end is false. In the third repair both of those who are left lose. -/
theorem falseRepair :
    (Repair p q g₀ g₁ 2 0 ∧ Repair p q g₁ g₂ 2 1 ∧ Repair p q g₂ g₃ 0 1 ∧ Repair p q g₃ g₀ 0 0) ∧
    (g₂.symm 1 = 2 ∧ g₂ 0 = 2 ∧ g₃ 2 = 2 ∧ p 2 (g₃ 2) < p 2 (g₂ 2) ∧
      q 2 (g₃.symm 2) < q 2 (g₂.symm 2)) ∧
    ¬ ∀ (n : ℕ) (p q : Fin n → Fin n → ℕ), (∀ a, Function.Injective (p a)) →
      (∀ b, Function.Injective (q b)) →
      ¬ ∃ f : ℕ → Equiv.Perm (Fin n), ∀ i, ∃ a b, Repair p q (f i) (f (i + 1)) a b :=
  ⟨four, by decide, fun h => h 3 p q p_inj q_inj ⟨course, forever⟩⟩

/-! ### The procedure with requests and refusals

A state is the set `r` of the refusals so far, and `asks p r a b` says that `b` is the best place
that has not yet refused `a`. In a round every applicant asks this place, or is still kept there, and
each place refuses all but the best one of those who ask. -/

instance (r : Finset (Fin 3 × Fin 3)) (p : Fin 3 → Fin 3 → ℕ) (a b) : Decidable (asks p r a b) := by
  unfold asks; infer_instance

/-- The pairs of an applicant and the place that he or she asks. -/
def requests (p : Fin 3 → Fin 3 → ℕ) (r : Finset (Fin 3 × Fin 3)) : Finset (Fin 3 × Fin 3) :=
  univ.filter fun x => asks p r x.1 x.2

/-- The refusals after one more round. -/
def round (p q : Fin 3 → Fin 3 → ℕ) (r : Finset (Fin 3 × Fin 3)) : Finset (Fin 3 × Fin 3) :=
  r ∪ (requests p r).filter fun x => ∃ d, (d, x.2) ∈ requests p r ∧ q x.2 x.1 < q x.2 d

/-- The procedure stops in the state `r` with the bijection `f`: everybody asks another place, and
nobody is refused any more. -/
def Ends (p q : Fin 3 → Fin 3 → ℕ) (r : Finset (Fin 3 × Fin 3)) (f : Equiv.Perm (Fin 3)) : Prop :=
  requests p r = univ.image (fun a => (a, f a)) ∧ round p q r = r

/-- `1x,2z,3y`. -/
def honest : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
/-- `1y,2z,3x`. -/
def other : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Step 1. The requests and the refusals with the true preferences. -/
def HonestRun : Prop :=
    requests p ∅ = {(0, 0), (1, 0), (2, 1)} ∧ round p q ∅ = {(1, 0)} ∧
    requests p {(1, 0)} = {(0, 0), (1, 1), (2, 1)} ∧
    round p q {(1, 0)} = {(1, 0), (1, 1)} ∧
    Ends p q {(1, 0), (1, 1)} honest

lemma step1 : HonestRun := by
  unfold HonestRun Ends; decide

/-- The refusals of the first step were never by a place that `2` has in a stable bijection. So `2`
has the last choice `z` in every stable bijection. -/
lemma two_has_z {g : Equiv.Perm (Fin 3)} (hg : IsStable p q g) : g 1 = 2 := by
  have s₀ : Safe p q ∅ := by simp [Safe]
  have s₁ : Safe p q (insert (1, 0) ∅) :=
    firstRefusal p q s₀ (d := 0) (by decide) (by decide) (p_inj 0)
  have s₂ : Safe p q (insert (1, 1) (insert (1, 0) ∅)) :=
    firstRefusal p q s₁ (d := 2) (by decide) (by decide) (p_inj 2)
  have := s₂ g hg 1
  revert this
  generalize g 1 = b
  revert b
  decide

lemma honest_stable : IsStable p q honest := by
  unfold Matchings.Stable.IsStable; decide
lemma other_stable : IsStable p q other := by
  unfold Matchings.Stable.IsStable; decide

/-- Step 2. There are exactly two stable bijections. -/
lemma step2 (g : Equiv.Perm (Fin 3)) : IsStable p q g ↔ g = honest ∨ g = other := by
  constructor
  · intro hg
    have := two_has_z hg
    clear hg
    revert g
    decide
  · rintro (rfl | rfl)
    · exact honest_stable
    · exact other_stable

/-- Step 3. The requests and the refusals when `x` names the order `3,2,1`. -/
def LyingRun : Prop :=
    requests p ∅ = {(0, 0), (1, 0), (2, 1)} ∧ round p lie ∅ = {(0, 0)} ∧
    requests p {(0, 0)} = {(0, 1), (1, 0), (2, 1)} ∧
    round p lie {(0, 0)} = {(0, 0), (2, 1)} ∧
    requests p {(0, 0), (2, 1)} = {(0, 1), (1, 0), (2, 0)} ∧
    round p lie {(0, 0), (2, 1)} = {(0, 0), (2, 1), (1, 0)} ∧
    requests p {(0, 0), (2, 1), (1, 0)} = {(0, 1), (1, 1), (2, 0)} ∧
    round p lie {(0, 0), (2, 1), (1, 0)} = {(0, 0), (2, 1), (1, 0), (1, 1)} ∧
    Ends p lie {(0, 0), (2, 1), (1, 0), (1, 1)} other

lemma step3 : LyingRun := by
  unfold LyingRun Ends; decide

/-- x.comb.pairs.lie.solution. (a) With the true preferences the procedure ends after two rounds with
refusals with `1x,2z,3y`, so `x, y, z` get `1, 3, 2`, and the stable bijections are this one and
`1y,2z,3x`. (b) If `x` names `3,2,1`, the procedure ends with `1y,2z,3x`, and `x` gets `3`. -/
theorem theLie :
    (HonestRun ∧ Ends p q ((round p q)^[2] ∅) honest ∧
      (honest.symm 0 = 0 ∧ honest.symm 1 = 2 ∧ honest.symm 2 = 1) ∧
      ∀ g : Equiv.Perm (Fin 3), IsStable p q g ↔ g = honest ∨ g = other) ∧
    (LyingRun ∧ Ends p lie ((round p lie)^[4] ∅) other ∧ other.symm 0 = 2 ∧ (∀ a, q 0 a ≤ q 0 2) ∧
      (∀ b, Function.Injective (lie b)) ∧ ∀ b, b ≠ 0 → lie b = q b) := by
  obtain ⟨-, a₁, -, a₂, a₃⟩ := step1
  obtain ⟨-, b₁, -, b₂, -, b₃, -, b₄, b₅⟩ := step3
  refine ⟨⟨step1, ?_, by decide, step2⟩, step3, ?_, by decide, by decide, lie_inj, by decide⟩
  · simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, a₁, a₂] using a₃
  · simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, b₁, b₂, b₃, b₄]
      using b₅

end Arche.Lessons.Next.N7Pairs.Offers
