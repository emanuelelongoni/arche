import Arche.Lessons.Astra.LevelsAboveTreatises.PicturesCounts

namespace Arche.Lessons.Astra.LevelsAboveTreatises.PicturesMaps
open Arche.Lessons.Astra.LevelsAboveTreatises.PicturesLines
open Arche.Lessons.Astra.LevelsAboveTreatises.PicturesCounts
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

abbrev Incoming (K : Type*) [Field K] (n : ℕ) := Fin n → (K →ₗ[K] Plane K)
def columns (f : Incoming K n) : Fin n → Plane K := fun i => f i 1

/-- The arrow squares commute with an invertible linear change at every vertex
exactly when the images of one give equivalent columns. -/
theorem squares (f h : Incoming K n) :
    Same (columns f) (columns h) ↔
      ∃ g : Change K, ∃ u : Fin n → (K ≃ₗ[K] K), ∀ i t, g (f i t) = h i (u i t) := by
  constructor
  · rintro ⟨g,hg⟩
    have e (i : Fin n) : ∃ a : Kˣ, (a : K) • h i 1 = g (f i 1) := scalar.mp (hg i).symm
    choose a ha using e
    refine ⟨g, fun i => LinearEquiv.smulOfNeZero K _ (a i : K) (a i).ne_zero, fun i t => ?_⟩
    calc
      g (f i t) = t • g (f i 1) := by rw [← map_smul, ← map_smul]; simp
      _ = h i ((a i : K) • t) := by rw [← ha, ← map_smul, ← map_smul]; simp [mul_comm]
  · rintro ⟨g,u,hu⟩
    refine ⟨g, fun i => ?_⟩
    have hn : (u i) 1 ≠ 0 := by rw [ne_eq, (u i).map_eq_zero_iff]; exact one_ne_zero
    change line (g (f i 1)) = line (h i 1)
    rw [hu, ← scaled hn (h i 1), ← map_smul]
    simp

abbrev maps (K : Type*) [Field K] (n : ℕ) := Setoid.comap columns (relation K n)

def forget (K : Type*) [Field K] (n : ℕ) : Quotient (maps K n) → Classes K n :=
  Quotient.map columns (fun _ _ h => h)

theorem bijective (K : Type*) [Field K] (n : ℕ) : Function.Bijective (forget K n) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ f =>
      induction y using Quotient.inductionOn with
      | _ h =>
        intro e
        exact Quotient.sound (eqCl.mp (show cl (columns f) = cl (columns h) from e))
  · intro x
    induction x using Quotient.inductionOn with
    | _ p =>
      let f : Incoming K n := fun i => (LinearMap.id : K →ₗ[K] K).smulRight (p i)
      have e : columns f = p := by ext i <;> simp [columns, f]
      exact ⟨Quotient.mk _ f, congrArg cl e⟩

theorem counts (K : Type*) [Field K] [Finite K] :
    Nat.card (Quotient (maps K 3)) = 15 ∧ Nat.card (Quotient (maps K 4)) = Nat.card K + 49 :=
  ⟨(Nat.card_congr (Equiv.ofBijective _ (bijective K 3))).trans (countThree K),
   (Nat.card_congr (Equiv.ofBijective _ (bijective K 4))).trans (countFour K)⟩

end
end Arche.Lessons.Astra.LevelsAboveTreatises.PicturesMaps
