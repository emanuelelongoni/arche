import Arche.Lessons.First.W2Sequences.Short
import Arche.Lessons.First.W2Sequences.ShortFive

/-! Multiplication by an integer as a map of a short exact sequence to itself. -/

namespace Arche.Lessons.First.W2Sequences.Ladder

open Function Ends Short

/-- Multiplication by the integer `n` on an abelian group. -/
def scale (n : ℤ) (M : Type*) [AddCommGroup M] : M →ₗ[ℤ] M := n • LinearMap.id

@[simp] theorem scale_apply (n : ℤ) {M : Type*} [AddCommGroup M] (x : M) :
    scale n M x = n • x := rfl

section General

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Multiplication by `n` respects all linear maps. -/
theorem scale_comm (n : ℤ) (f : A →ₗ[ℤ] B) : scale n B ∘ₗ f = f ∘ₗ scale n A :=
  LinearMap.ext fun x => (map_smul f n x).symm

/-- What the ends tell about the middle: the short five lemma for the ladder of `n`. -/
theorem middle (n : ℤ) {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C} (h : ShortExact f g) :
    (Injective (scale n A) → Injective (scale n C) → Injective (scale n B)) ∧
    (Surjective (scale n A) → Surjective (scale n C) → Surjective (scale n B)) ∧
    (Bijective (scale n A) → Bijective (scale n C) → Bijective (scale n B)) := by
  have hf := (exact_left f).mp h.1
  have ex : Exact f g := h.2.1.mem_iff
  have hg := (exact_right g).mp h.2.2
  obtain ⟨a, b, -⟩ := ShortFive.shortFive (scale_comm n f) (scale_comm n g)
    hf ex hg hf ex hg
  exact ⟨a, b, fun p q => ⟨a p.1 q.1, b p.2 q.2⟩⟩

end General

/-- Certifies `mod.sequences.eg-ladder`. In each ladder `α`, `β`, `γ` are multiplication by `n` on
the three terms, from left to right. -/
theorem eg_ladder :
    -- The diagram, and what the ends tell
    (∀ (n : ℤ) (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C), ShortExact f g →
      (scale n B ∘ₗ f = f ∘ₗ scale n A ∧ scale n C ∘ₗ g = g ∘ₗ scale n B) ∧
      (Injective (scale n A) → Injective (scale n C) → Injective (scale n B)) ∧
      (Surjective (scale n A) → Surjective (scale n C) → Surjective (scale n B)) ∧
      (Bijective (scale n A) → Bijective (scale n C) → Bijective (scale n B))) ∧
    -- Over the integers
    ShortExact (times 2) (residue 2) ∧
    -- `n = -1`
    ((∀ a : ℤ, scale (-1) ℤ a = -a) ∧ (-1 : ZMod 2) = 1 ∧ scale (-1) (ZMod 2) = LinearMap.id ∧
      Bijective (scale (-1) ℤ) ∧ Bijective (scale (-1) (ZMod 2)) ∧ Bijective (scale (-1) ℤ)) ∧
    -- `n = 3`
    (Injective (scale 3 ℤ) ∧ Injective (scale 3 (ZMod 2)) ∧ Bijective (scale 3 (ZMod 2)) ∧
      (¬ ∃ a : ℤ, 3 * a = 1) ∧ ¬ Surjective (scale 3 ℤ)) ∧
    -- Modulo four, `n = 2`
    (two 1 = 2 ∧ ShortExact two rem2 ∧ scale 2 (ZMod 2) = 0 ∧ scale 2 (ZMod 4) ≠ 0 ∧
      scale 2 (ZMod 4) 1 = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ scale 2 (ZMod 4) 1 = two 1 ∧
      scale 2 (ZMod 4) ∘ₗ scale 2 (ZMod 4) = 0) ∧
    -- the ends do not tell whether the middle map is zero: for `n = 4` all three maps are zero
    (scale 4 (ZMod 2) = 0 ∧ scale 4 (ZMod 4) = 0) := by
  have neg : scale (-1) (ZMod 2) = LinearMap.id := LinearMap.ext (by decide)
  have bZ : Bijective (scale (-1) ℤ) := by
    have h : ∀ a : ℤ, scale (-1) ℤ a = -a := fun a => by simp
    exact ⟨fun a b e => by simpa [h] using e, fun a => ⟨-a, by rw [h, neg_neg]⟩⟩
  have b2 : Bijective (scale (-1) (ZMod 2)) := by rw [neg]; exact bijective_id
  have i3 : Injective (scale 3 ℤ) := fun a b e => by
    have e' : (3 : ℤ) * a = 3 * b := e
    omega
  have g3 : Bijective (scale 3 (ZMod 2)) := by
    rw [show scale 3 (ZMod 2) = LinearMap.id from LinearMap.ext (by decide)]; exact bijective_id
  have no : ¬ ∃ a : ℤ, 3 * a = 1 := by rintro ⟨a, h⟩; omega
  have ex := exact_times 2 (by norm_num)
  refine ⟨fun n A B C _ _ _ f g h => ⟨⟨scale_comm n f, scale_comm n g⟩, middle n h⟩, ex,
    ⟨fun a => by simp, by decide, neg, bZ, b2, (middle (-1) ex).2.2 bZ b2⟩,
    ⟨(middle 3 ex).1 i3 g3.1, g3.1, g3, no, fun h => no (h 1)⟩,
    ⟨by decide, exact_four, LinearMap.ext (by decide), fun h => ?_, by decide, by decide, by decide,
      LinearMap.ext (by decide)⟩, LinearMap.ext (by decide), LinearMap.ext (by decide)⟩
  exact absurd (LinearMap.congr_fun h 1) (by decide)

end Arche.Lessons.First.W2Sequences.Ladder
