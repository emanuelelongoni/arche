import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Functions

noncomputable section

abbrev Fn := ℝ → ℝ

/-- A representation on all functions, restricted to an invariant class. -/
def Stable {G : Type*} [Group G] (ρ : G →* Module.End ℝ Fn) (X : Set Fn) : Prop :=
  ∀ g, Set.MapsTo (ρ g) X X

def average {G : Type*} [Group G] [Fintype G] (ρ : G →* Module.End ℝ Fn) (f : Fn) : Fn :=
  fun x => (∑ g : G, ρ g f x) / Fintype.card G

def Always (X : Set Fn) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* Module.End ℝ Fn),
    Stable ρ X → ∀ f ∈ X, average ρ f ∈ X

abbrev C2 := Multiplicative (ZMod 2)

/-- The generator acts by negation. -/
def flip : C2 →* Module.End ℝ Fn where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro g h
    have cases : ∀ a : C2, a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    have sq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    have ne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
    rcases cases g with rfl | rfl <;> rcases cases h with rfl | rfl <;> simp [sq, ne]
    ext f x
    simp

private lemma bad (X : Set Fn) (neg : ∀ f ∈ X, -f ∈ X) (one : (1 : Fn) ∈ X)
    (zero : (0 : Fn) ∉ X) : ¬ Always X := by
  intro h
  have stable : Stable flip X := by
    intro g f hf
    change (if g = 1 then (1 : Module.End ℝ Fn) else -1) f ∈ X
    split
    · exact hf
    · simpa using neg f hf
  have cancel : average flip 1 = 0 := by
    funext x
    have elems : (Finset.univ : Finset C2) = {1, Multiplicative.ofAdd 1} := by decide
    have ne : (1 : C2) ≠ Multiplicative.ofAdd 1 := by decide
    simp [average, elems, ne, flip, ne.symm]
  exact zero (cancel ▸ h C2 flip stable 1 one)

theorem which_sets :
    Always {f | f 0 = 1} ∧ Always {f | f 0 ≥ 1} ∧ ¬ Always {f | f 0 ^ 2 = 1} ∧
    Always {f | ∀ x, f x = f 0 + x} ∧ ¬ Always {f | ∀ x, f x ≠ 0} := by
  refine ⟨?_, ?_, bad _ ?_ ?_ ?_, ?_, bad _ ?_ ?_ ?_⟩
  · intro G _ _ ρ h f hf
    have e (g : G) : ρ g f 0 = 1 := h g hf
    change (∑ g, ρ g f 0) / (Fintype.card G : ℝ) = 1
    simp [e, Fintype.card_ne_zero]
  · intro G _ _ ρ h f hf
    have e (g : G) : (1 : ℝ) ≤ ρ g f 0 := h g hf
    change 1 ≤ (∑ g, ρ g f 0) / (Fintype.card G : ℝ)
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun g _ => e g)
  · intro f hf; change (-f 0) ^ 2 = 1; rw [neg_sq]; exact hf
  · simp
  · simp
  · intro G _ _ ρ h f hf x
    have e (g : G) : ρ g f x = ρ g f 0 + x := h g hf x
    have ne : (Fintype.card G : ℝ) ≠ 0 := by positivity
    simp only [average, e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro f hf x; simpa using hf x
  · simp
  · simp

end

end Arche.Lessons.Astra.ClaimsDevGeoAffineAverageAskEverybody2.Functions
