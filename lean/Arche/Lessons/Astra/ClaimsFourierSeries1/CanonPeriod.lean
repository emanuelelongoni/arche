import Mathlib
namespace Arche.Lessons.Astra.ClaimsFourierSeries1.CanonPeriod
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- For each beat, the chosen stroke determines the start by subtraction. -/
def Tiles {G : Type} [AddGroup G] {ι : Type} (a : ι → G) (B : Set G) :=
  ∀ x : G, ∃! i : ι, x - a i ∈ B

variable {A : Finset ℤ} {B : Set ℤ}

lemma forced (H : Tiles (fun i : A => i.val) B) (x d : ℤ) (i : A)
    (known : ∀ j : A, j ≠ i → (x - j.val ∈ B ↔ x+d-j.val ∈ B)) :
    x - i.val ∈ B ↔ x+d-i.val ∈ B := by
  obtain ⟨u,hu,un⟩ := H x
  obtain ⟨v,hv,vn⟩ := H (x+d)
  have eq : u = v := by
    by_cases he : u = i
    · by_contra h
      exact h ((un v ((known v (by grind)).mpr hv)).symm)
    · exact vn u ((known u he).mp hu)
  subst v
  constructor
  · intro h
    rw [un i h]
    exact hv
  · intro h
    rw [vn i h]
    exact hu

lemma extend (H : Tiles (fun i : A => i.val) B) (z : 0 ∈ A) (L : ℤ)
    (e : L ∈ A) (b : ∀ a ∈ A, 0 ≤ a ∧ a ≤ L) (x d : ℤ)
    (agree : ∀ y : ℤ, x ≤ y → y ≤ x + L → (y ∈ B ↔ y+d ∈ B)) :
    Function.Periodic (fun y => y ∈ B) d := by
  have all (n : ℕ) (y : ℤ) (lo : x-n ≤ y) (hi : y ≤ x+L+n) : y ∈ B ↔ y+d ∈ B := by
    induction n generalizing y with
    | zero => exact agree y (by omega) (by omega)
    | succ n ih =>
      by_cases a : x - n ≤ y
      · by_cases c : y ≤ x+L+n
        · exact ih y a c
        have r := forced H y d ⟨0,z⟩ (by
          intro j hj
          have hj0 : j.val ≠ 0 := fun h => hj (Subtype.ext h)
          have := b j j.property
          rw [show y+d-j.val = y-j.val+d by ring]
          exact ih _ (by omega) (by omega))
        simpa using r
      · have r := forced H (y+L) d ⟨L,e⟩ (by
          intro j hj
          have hj0 : j.val ≠ L := fun h => hj (Subtype.ext h)
          have := b j j.property
          rw [show y+L+d-j.val = y+L-j.val+d by ring]
          exact ih _ (by omega) (by omega))
        simpa [show y+L+d-L = y+d by ring] using r
  intro y
  exact propext (all ((x-y).natAbs) y (by omega) (by have := b 0 z; omega)).symm

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.CanonPeriod
