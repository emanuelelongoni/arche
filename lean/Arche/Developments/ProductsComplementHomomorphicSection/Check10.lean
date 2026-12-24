import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check10

set_option maxHeartbeats 2000000

abbrev C := Fin 12
def count (d : ℕ) :=
  (Finset.univ.filter fun k : C =>
    (∀ x : C, k*(k*x) = k*x) ∧ (∀ x : C, k*x = 0 ↔ x.val % d = 0)).card

-- A complement is a subgroup meeting each residue class exactly once.
def Comp (d : ℕ) (H : C → Prop) :=
  H 0 ∧ (∀ x y, H x → H y → H (x+y)) ∧ (∀ x, H x → H (-x)) ∧
  (∀ x : C, ∃ y, H y ∧ y.val % d = x.val % d) ∧
  (∀ x y, H x → H y → x.val % d = y.val % d → x = y)

lemma bound {H : C → Prop} {d : ℕ} (h : Comp d H)
    (hd : d = 4 ∨ d = 6 ∨ d = 3 ∨ d = 2) (x : C) (hx : H x) :
    (⟨d % 12, Nat.mod_lt _ (by decide)⟩ : C) * x = 0 := by
  have add := h.2.1
  have z := h.2.2.2.2
  have h2 := add _ _ hx hx
  have h3 := add _ _ h2 hx
  rcases hd with rfl|rfl|rfl|rfl
  · have eq : ∀ t : C, (4:C)*t = (t+t)+(t+t) := by decide
    change (4:C)*x = 0
    apply z _ _ (by rw [eq]; exact add _ _ h2 h2) h.1
    exact (by decide : ∀ t : C, ((4:C)*t).val % 4 = (0:C).val % 4) x
  · have eq : ∀ t : C, (6:C)*t = ((t+t)+t)+((t+t)+t) := by decide
    change (6:C)*x = 0
    apply z _ _ (by rw [eq]; exact add _ _ h3 h3) h.1
    exact (by decide : ∀ t : C, ((6:C)*t).val % 6 = (0:C).val % 6) x
  · have eq : ∀ t : C, (3:C)*t = (t+t)+t := by decide
    change (3:C)*x = 0
    apply z _ _ (by rw [eq]; exact h3) h.1
    exact (by decide : ∀ t : C, ((3:C)*t).val % 3 = (0:C).val % 3) x
  · have eq : ∀ t : C, (2:C)*t = t+t := by decide
    change (2:C)*x = 0
    apply z _ _ (by rw [eq]; exact h2) h.1
    exact (by decide : ∀ t : C, ((2:C)*t).val % 2 = (0:C).val % 2) x

theorem certificate :
    count 4 = 1 ∧ count 6 = 0 ∧ count 3 = 1 ∧ count 2 = 0 ∧
    (∃! H, Comp 4 H) ∧ (¬ ∃ H, Comp 6 H) ∧
    (∃! H, Comp 3 H) ∧ (¬ ∃ H, Comp 2 H) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => (4:C)*x = 0, by unfold Comp; decide, ?_⟩
    intro H h
    funext x
    apply propext
    refine ⟨bound h (by decide) x, fun hx => ?_⟩
    obtain ⟨y,hy,e⟩ := h.2.2.2.1 x
    have eq : ∀ a b : C, (4:C)*a = 0 → (4:C)*b = 0 →
        a.val % 4 = b.val % 4 → a = b := by decide
    exact (eq y x (bound h (by decide) y hy) hx e) ▸ hy
  · rintro ⟨H,h⟩
    obtain ⟨y,hy,e⟩ := h.2.2.2.1 1
    exact (by decide : ∀ t : C, (6:C)*t = 0 → t.val % 6 ≠ (1:C).val % 6)
      y (bound h (by decide) y hy) e
  · refine ⟨fun x => (3:C)*x = 0, by unfold Comp; decide, ?_⟩
    intro H h
    funext x
    apply propext
    refine ⟨bound h (by decide) x, fun hx => ?_⟩
    obtain ⟨y,hy,e⟩ := h.2.2.2.1 x
    have eq : ∀ a b : C, (3:C)*a = 0 → (3:C)*b = 0 →
        a.val % 3 = b.val % 3 → a = b := by decide
    exact (eq y x (bound h (by decide) y hy) hx e) ▸ hy
  · rintro ⟨H,h⟩
    obtain ⟨y,hy,e⟩ := h.2.2.2.1 1
    exact (by decide : ∀ t : C, (2:C)*t = 0 → t.val % 2 ≠ (1:C).val % 2)
      y (bound h (by decide) y hy) e

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check10
