import Mathlib
import Arche.Lessons.FiniteChance.Shearer

noncomputable section
namespace Arche.Lessons.Entropy.Submodular
open FiniteChance.Space FiniteChance.Entropy FiniteChance.Shearer Finset
open scoped Classical
variable {Ω : Type} [Fintype Ω] {n : ℕ} {D : Fin n → Type}
  (p : Law Ω) (X : Ω → ∀ i, D i)

local instance finBlock (s : Finset (Fin n)) :
    Fintype (Set.range (fun w => proj s (X w))) := Fintype.ofFinite _

/-- The entropy, in bits, of the variables with an index in `S`. -/
def h (S : Finset (Fin n)) : ℝ := H p (block X S)

lemma empty : h p X ∅ = 0 :=
  (same p (block X ∅) (fun _ => ()) (by simp [eqBlock])).trans (trivialH p)

/-- What the variables of `R` add to those of `S`. -/
lemma added (R S U : Finset (Fin n)) (e : R ∪ S = U) :
    h p X U - h p X S = C p (block X R) (block X S) := by
  subst e
  rw [C, h, h, same p (block X (R ∪ S)) (pair (block X R) (block X S))]
  intro i j
  simp only [pair, Prod.mk.injEq, eqBlock, mem_union, or_imp, forall_and]

/-- The variables of `S ∩ T` are a part of those of `S`, so `S` is the stronger condition. -/
lemma condition (R S T : Finset (Fin n)) :
    C p (block X R) (block X S) ≤ C p (block X R) (block X (S ∩ T)) := by
  have m := more p (block X R) (block X (S ∩ T)) (block X S)
  have absorb (i j) : pair (block X (S ∩ T)) (block X S) i =
      pair (block X (S ∩ T)) (block X S) j ↔ block X S i = block X S j := by
    simp only [pair, Prod.mk.injEq, eqBlock]
    exact and_iff_right_of_imp fun q k hk => q k (mem_inter.mp hk).1
  unfold C at m ⊢
  rwa [same p _ _ absorb, same p (pair (block X R) (pair (block X (S ∩ T)) (block X S)))
    (pair (block X R) (block X S)) (by
      intro i j
      have a := absorb i j
      simp only [pair, Prod.mk.injEq] at a ⊢
      rw [a])] at m

/-- prob.entropy.submodular.proof: `H(X_∅) = 0`, submodularity and monotonicity. -/
theorem certify :
    h p X ∅ = 0 ∧
    (∀ S T : Finset (Fin n), h p X (S ∪ T) + h p X (S ∩ T) ≤ h p X S + h p X T) ∧
    ∀ S T : Finset (Fin n), S ⊆ T → h p X S ≤ h p X T := by
  refine ⟨empty p X, fun S T => ?_, fun S T st => ?_⟩
  · have left := added p X (T \ S) S (S ∪ T) (by ext; simp; tauto)
    have right := added p X (T \ S) (S ∩ T) T (by ext; simp; tauto)
    linarith [condition p X (T \ S) S T]
  · have e := added p X T S T (union_eq_left.mpr st)
    linarith [(joint p (block X T) (block X S)).1]

end Arche.Lessons.Entropy.Submodular
