import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.AddingAndScaling.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.spaces.laws.adding-and-scaling`: the picture of four
parts of the plane, and the paragraph "Two subspaces have a part in common".

The plane is `ℝ × ℝ`, with addition and scaling in each coordinate.
-/

/-- The part `S` is closed under sums. -/
def ClosedAdd {V : Type*} [Add V] (S : Set V) : Prop := ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S

/-- The part `S` is closed under multiples with scalars from `K`. -/
def ClosedSmul (K : Type*) {V : Type*} [SMul K V] (S : Set V) : Prop :=
  ∀ (r : K), ∀ v ∈ S, r • v ∈ S

/-- A subspace, as the reading defines it: it contains 0 and is closed under sums and multiples. -/
def IsSubspace (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V] (S : Set V) :
    Prop := (0 : V) ∈ S ∧ ClosedAdd S ∧ ClosedSmul K S

/-- The line through the point `a` in the direction `d`. -/
def line (a d : ℝ × ℝ) : Set (ℝ × ℝ) := {p | ∃ t : ℝ, p = a + t • d}

/-- The quarter of the plane with `x ≥ 0` and `y ≥ 0`. -/
def quarter : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- The union of the two axes. -/
def axes : Set (ℝ × ℝ) := {p | p.2 = 0} ∪ {p | p.1 = 0}

/-- The claim `m3`. -/
theorem certificate :
    -- a line through 0 is a subspace
    (∀ a d : ℝ × ℝ, d ≠ 0 → 0 ∈ line a d → IsSubspace ℝ (line a d)) ∧
    -- a line that does not pass through 0 is not a subspace, and such lines exist
    (∀ a d : ℝ × ℝ, d ≠ 0 → 0 ∉ line a d → ¬ IsSubspace ℝ (line a d)) ∧
    (∃ a d : ℝ × ℝ, d ≠ 0 ∧ 0 ∉ line a d) ∧
    -- the quarter contains 0 and is closed under sums, but not under multiples
    (0 ∈ quarter ∧ ClosedAdd quarter ∧ ¬ ClosedSmul ℝ quarter) ∧
    -- the two axes together contain 0 and are closed under multiples, but not under sums
    (0 ∈ axes ∧ ClosedSmul ℝ axes ∧ ¬ ClosedAdd axes) ∧
    -- in any space over any field the intersection of any family of subspaces is a subspace
    (∀ (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] (S : ι → Set V),
      (∀ i, IsSubspace K (S i)) → IsSubspace K (⋂ i, S i)) ∧
    -- the triples with `x + y + z = 0` and `x = 2y` form a subspace, over any field
    (∀ (K : Type*) [Field K],
      IsSubspace K {p : K × K × K | p.1 + p.2.1 + p.2.2 = 0 ∧ p.1 = 2 * p.2.1}) := by
  refine ⟨?_, fun a d _ h hS => h hS.1, ⟨(0, 1), (1, 0), by simp, ?_⟩,
    ⟨by simp [quarter], ?_, ?_⟩, ⟨by simp [axes], ?_, ?_⟩, ?_, ?_⟩
  · rintro a d - ⟨t₀, h₀⟩
    have ha : a = -(t₀ • d) := eq_neg_of_add_eq_zero_left h₀.symm
    subst ha
    refine ⟨⟨t₀, h₀⟩, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      exact ⟨s + t - t₀, by module⟩
    · rintro r _ ⟨s, rfl⟩
      exact ⟨r * s - r * t₀ + t₀, by module⟩
  · rintro ⟨t, h⟩
    simpa using congrArg Prod.snd h
  · rintro v ⟨h1, h2⟩ w ⟨h3, h4⟩
    exact ⟨add_nonneg h1 h3, add_nonneg h2 h4⟩
  · intro h
    have := (h (-1) (1, 0) ⟨zero_le_one, le_rfl⟩).1
    norm_num at this
  · rintro r v (h | h)
    · exact Or.inl (by simpa using Or.inr h)
    · exact Or.inr (by simpa using Or.inr h)
  · intro h
    have := h (1, 0) (Or.inl rfl) (0, 1) (Or.inr rfl)
    simp [axes] at this
  · intro K V ι _ _ _ S h
    simp only [IsSubspace, ClosedAdd, ClosedSmul, Set.mem_iInter]
    exact ⟨fun i => (h i).1, fun v hv w hw i => (h i).2.1 v (hv i) w (hw i),
      fun r v hv i => (h i).2.2 r v (hv i)⟩
  · intro K _
    refine ⟨by simp, ?_, ?_⟩
    · rintro v ⟨h1, h2⟩ w ⟨h3, h4⟩
      refine ⟨?_, ?_⟩
      · simp only [Prod.fst_add, Prod.snd_add]
        linear_combination h1 + h3
      · simp only [Prod.fst_add, Prod.snd_add]
        linear_combination h2 + h4
    · rintro r v ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination r * h1
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination r * h2

end Arche.Developments.AddingAndScaling.Claim3
