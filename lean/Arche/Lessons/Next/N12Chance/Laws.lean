import Mathlib
import Arche.Lessons.FiniteChance.Space

/-! The law of a random variable on a finite probability space, and what a map does to it. -/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Laws
open Finset Arche.Lessons.FiniteChance.Space
open scoped Classical

variable {Ω S T : Type} [Fintype Ω]

/-- Step 1. Each outcome has exactly one value, so a sum can be collected by the values. -/
theorem pieces [Fintype S] (X : Ω → S) (f : Ω → ℝ) :
    ∑ i, f i = ∑ s, ∑ i with X i = s, f i := by
  have once (i : Ω) : ∑ s, (if X i = s then f i else 0) = f i := by
    rw [sum_eq_single (X i)]
    · simp
    · intro s _ h
      simp [h.symm]
    · simp
  simp_rw [sum_filter]
  rw [sum_comm]
  exact (sum_congr rfl fun i _ => once i).symm

lemma prob (p : Law Ω) (A : Ω → Prop) : P p A = ∑ i, if A i then p.w i else 0 := by
  simp [P, E]

lemma prob_filter (p : Law Ω) (A : Ω → Prop) : P p A = ∑ i with A i, p.w i := by
  rw [prob, sum_filter]

/-- Part (a): the set `S` with the weights `P(X = s)` is a finite probability space. -/
def law [Fintype S] (p : Law Ω) (X : Ω → S) : Law S where
  w s := P p (fun i => X i = s)
  pos s := by
    rw [prob_filter]
    exact sum_nonneg fun i _ => p.pos i
  total := by
    simp_rw [prob_filter]
    rw [← pieces X, p.total]

/-- Part (a): the probability of `B` in this space is `P(X ∈ B)`. -/
theorem law_event [Fintype S] (p : Law Ω) (X : Ω → S) (B : Set S) :
    P (law p X) (fun s => s ∈ B) = P p (fun i => X i ∈ B) := by
  rw [prob p, pieces X, prob]
  refine sum_congr rfl fun s _ => ?_
  have k : ∀ i ∈ ({i | X i = s} : Finset Ω),
      (if X i ∈ B then p.w i else 0) = if s ∈ B then p.w i else 0 := by
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl k]
  split
  · exact prob_filter p _
  · simp

/-- Two random variables, perhaps on different spaces, have the same law. -/
def SameLaw {Ω' : Type} [Fintype Ω'] (p : Law Ω) (X : Ω → S) (q : Law Ω') (Y : Ω' → S) : Prop :=
  ∀ B : Set S, P p (fun i => X i ∈ B) = P q (fun i => Y i ∈ B)

/-- The law of `g(X)` depends only on `g` and on the law of `X`. -/
theorem same_after {Ω' : Type} [Fintype Ω'] {p : Law Ω} {X : Ω → S} {q : Law Ω'} {Y : Ω' → S}
    (h : SameLaw p X q Y) (g : S → T) :
    SameLaw p (fun i => g (X i)) q (fun i => g (Y i)) :=
  fun C => h (g ⁻¹' C)

/-- prob.chance.transport.proof. Parts (a), (b) and (c). -/
theorem transport [Fintype S] (p : Law Ω) (X : Ω → S) :
    ((∀ s, (law p X).w s = P p (fun i => X i = s)) ∧
      ∀ B : Set S, P (law p X) (fun s => s ∈ B) = P p (fun i => X i ∈ B)) ∧
    (∀ (T : Type) (g : S → T),
      (∀ C : Set T, P p (fun i => g (X i) ∈ C) = P (law p X) (fun s => s ∈ g ⁻¹' C)) ∧
      SameLaw p (fun i => g (X i)) (law p X) g ∧
      ∀ (Ω' : Type) [Fintype Ω'] (q : Law Ω') (Y : Ω' → S), SameLaw p X q Y →
        SameLaw p (fun i => g (X i)) q (fun i => g (Y i))) ∧
    ∀ g : S → ℝ, E p (fun i => g (X i)) = ∑ s, g s * P p (fun i => X i = s) := by
  have b (T : Type) (g : S → T) (C : Set T) :
      P p (fun i => g (X i) ∈ C) = P (law p X) (fun s => s ∈ g ⁻¹' C) := by
    -- `g (X i) ∈ C` says the same as `X i ∈ g ⁻¹' C`
    change P p (fun i => X i ∈ g ⁻¹' C) = _
    rw [law_event]
  refine ⟨⟨fun _ => rfl, law_event p X⟩, fun T g => ⟨b T g, b T g, fun Ω' _ q Y h =>
    same_after h g⟩, fun g => ?_⟩
  unfold E
  rw [pieces X]
  refine sum_congr rfl fun s _ => ?_
  rw [prob_filter, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [(mem_filter.mp hi).2]

/-! ### The top and the bottom of a die -/

/-- The six sides are equally likely. -/
def die : Law (Fin 6) := uniform (Fin 6)

def top (i : Fin 6) : ℝ := (i : ℕ) + 1
def bottom (i : Fin 6) : ℝ := 7 - top i

lemma die_prob (A : Fin 6 → Prop) : P die A = (#{i | A i} : ℝ) / 6 := by
  rw [prob_filter]
  simp [die, uniform, div_eq_mul_inv]

lemma one_side (A : Fin 6 → Prop) (k : Fin 6) (h : ∀ i, A i ↔ i = k) : P die A = 1 / 6 := by
  have e : ({i | A i} : Finset (Fin 6)) = {k} := by
    ext i
    simp [h]
  rw [die_prob, e]
  simp

lemma top_value (k : Fin 6) : P die (fun i => top i = (k : ℕ) + 1) = 1 / 6 := by
  apply one_side _ k
  intro i
  simp [top, Fin.ext_iff]

lemma bottom_value (k : Fin 6) : P die (fun i => bottom i = (k : ℕ) + 1) = 1 / 6 := by
  apply one_side _ (Fin.rev k)
  intro i
  fin_cases i <;> fin_cases k <;> norm_num [bottom, top, Fin.rev, Fin.ext_iff]

/-- Turning the die over exchanges top and bottom, so the laws agree. -/
lemma same : SameLaw die top die bottom := by
  intro B
  have t (i : Fin 6) : bottom (Fin.rev i) = top i := by
    fin_cases i <;> norm_num [bottom, top, Fin.rev]
  rw [prob, prob, ← Equiv.sum_comp Fin.revPerm (fun i => if bottom i ∈ B then die.w i else 0)]
  refine sum_congr rfl fun i _ => ?_
  simp [t, die, uniform]

/-- prob.chance.false-same-law.witness. The claim fails for the top `X`, the bottom `Y = 7 - X`
and `Z = X` of one die. -/
theorem not_interchangeable :
    (∀ k : Fin 6, P die (fun i => top i = (k : ℕ) + 1) = 1 / 6 ∧
      P die (fun i => bottom i = (k : ℕ) + 1) = 1 / 6) ∧
    SameLaw die top die bottom ∧ (∀ i, top i ≠ bottom i) ∧
    (∀ k : Fin 6, P die (fun i => top i + top i = 2 * ((k : ℕ) + 1)) = 1 / 6) ∧
    (∀ i, bottom i + top i = 7) ∧
    ¬ SameLaw die (fun i => top i + top i) die (fun i => bottom i + top i) ∧
    ¬ (∀ (Ω : Type) [Fintype Ω] (p : Law Ω) (X Y Z : Ω → ℝ), SameLaw p X p Y →
      SameLaw p (fun i => X i + Z i) p (fun i => Y i + Z i)) := by
  have never (i) : top i ≠ bottom i := by
    intro h
    have k : ((2 * ((i : ℕ) + 1) : ℕ) : ℝ) = (7 : ℕ) := by
      push_cast
      unfold bottom top at h
      linarith
    have := Nat.cast_injective (R := ℝ) k
    omega
  have seven (i) : bottom i + top i = 7 := by simp [bottom]
  have no : ¬ SameLaw die (fun i => top i + top i) die (fun i => bottom i + top i) := by
    intro h
    have k := h {7}
    have z (i) : top i + top i ≠ 7 := fun e => never i (by unfold bottom; linarith)
    simp [seven, z, die_prob] at k
  refine ⟨fun k => ⟨top_value k, bottom_value k⟩, same, never, fun k => ?_, seven, no,
    fun h => no (h _ die top bottom top same)⟩
  apply one_side _ k
  intro i
  rw [← two_mul]
  simp [top, Fin.ext_iff]

/-- The section "What is true": the law of the pair determines the law of the sum, but the laws
of `X` and `Z` alone do not determine the law of the pair. -/
theorem what_is_true :
    (∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (p : Law Ω) (q : Law Ω') (X Z : Ω → ℝ)
      (Y W : Ω' → ℝ), SameLaw p (fun i => (X i, Z i)) q (fun i => (Y i, W i)) →
      SameLaw p (fun i => X i + Z i) q (fun i => Y i + W i)) ∧
    SameLaw die top die bottom ∧ SameLaw die top die top ∧
    ¬ SameLaw die (fun i => (top i, top i)) die (fun i => (bottom i, top i)) := by
  refine ⟨fun Ω Ω' _ _ p q X Z Y W h => same_after h (fun a : ℝ × ℝ => a.1 + a.2), same,
    fun _ => rfl, fun h => ?_⟩
  exact not_interchangeable.2.2.2.2.2.1 (same_after h (fun a : ℝ × ℝ => a.1 + a.2))

end Arche.Lessons.Next.N12Chance.Laws
