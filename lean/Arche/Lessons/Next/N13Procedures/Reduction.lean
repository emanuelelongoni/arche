import Arche.Lessons.Next.N13Procedures.Reducible
import Arche.Lessons.Next.N13Procedures.Together
import Arche.Lessons.Next.N13Procedures.Programs

/-! What a translation of one question into another carries. -/
namespace Arche.Lessons.Next.N13Procedures.Reduction
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Reducible Together

variable {S R : Set ℕ} {h : ℕ → ℕ}

/-- Step 1, part (a): if `c` decides `R`, then `c ∘ h` decides `S`. -/
theorem decidable (H : ReducibleBy h S R) (hR : DecSet R) : DecSet S := by
  obtain ⟨c, hc, one, zero⟩ := decSet_iff_indicator.mp hR
  exact decSet_iff_indicator.mpr ⟨c ∘ h, hc.comp H.1,
    fun x hx => one _ ((H.2 x).mp hx), fun x hx => zero _ (mt (H.2 x).mpr hx)⟩

/-- Step 1, part (b): if `R` is the domain of `g`, then `S` is the domain of `g ∘ h`. -/
theorem listed (H : ReducibleBy h S R) (hR : ListSet R) : ListSet S := by
  obtain ⟨g, hg, G⟩ := (listable _).1.mp hR
  exact (listable _).1.mpr ⟨fun x => g (h x), hg.comp H.1, fun x => (H.2 x).trans (G (h x))⟩

/-- Step 1, part (c): the definition with both sides negated. -/
theorem complements (H : ReducibleBy h S R) : ReducibleBy h Sᶜ Rᶜ :=
  ⟨H.1, fun x => not_congr (H.2 x)⟩

/-- Step 2: a listable set `A`, the domain of `g`, is reducible to `K`. The input `x` is built into
a program that computes `g x` for every `y`. -/
theorem to_K {A : Set ℕ} (hA : ListSet A) : Reducible A {e | K e} := by
  obtain ⟨g, hg, G⟩ := (listable _).1.mp hA
  obtain ⟨s, hs, H⟩ := specializeInput (g := fun x _ => g x) (hg.comp fst)
  refine ⟨s, hs, fun x => ?_⟩
  have defined : (φ (s x) (s x)).Dom ↔ x ∈ A := by rw [H]; exact (G x).symm
  exact defined.symm

/-- Step 3: the converse, since `K` is listable. -/
theorem of_K {A : Set ℕ} : Reducible A {e | K e} → ListSet A
  | ⟨_, H⟩ => listed H haltListed.1

/-- logic.procedures.reduction.proof. Parts (a), (b), (c) and (d). -/
theorem reduction :
    (∀ (S R : Set ℕ) (h : ℕ → ℕ), ReducibleBy h S R →
      (DecSet R → DecSet S) ∧ (ListSet R → ListSet S) ∧ ReducibleBy h Sᶜ Rᶜ) ∧
    ∀ A : Set ℕ, ListSet A ↔ Reducible A {e | K e} :=
  ⟨fun _ _ _ H => ⟨decidable H, listed H, complements H⟩, fun _ => ⟨to_K, of_K⟩⟩

/-- The use that is made of part (b): a set to which the complement of `K` is reducible is not
listable. -/
theorem not_listed (H : Reducible {e | K e}ᶜ R) : ¬ ListSet R := fun hR => by
  obtain ⟨h, H⟩ := H
  exact haltListed.2 (listed H hR)

end Arche.Lessons.Next.N13Procedures.Reduction
