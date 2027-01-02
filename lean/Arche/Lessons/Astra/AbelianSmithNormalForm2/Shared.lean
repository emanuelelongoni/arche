import Mathlib
namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Shared

abbrev Model (s : ℕ) {r : ℕ} (d : Fin r → ℕ) := (Fin s → ℤ) × ((i : Fin r) → ZMod (d i))

def Unique : Prop := ∀ {s t r u : ℕ} (d : Fin r → ℕ) (e : Fin u → ℕ),
  (∀ i, 1 < d i) → (∀ i j, i ≤ j → d i ∣ d j) →
  (∀ i, 1 < e i) → (∀ i j, i ≤ j → e i ∣ e j) →
  (Model s d ≃+ Model t e) → s = t ∧ (⟨r,d⟩ : Σ r, Fin r → ℕ) = ⟨u,e⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Shared
