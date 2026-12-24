import Mathlib
import Arche.Lessons.FiniteChance.Space
noncomputable section
open Finset Real
namespace Arche.Lessons.FiniteChance.Martingale
open scoped Classical
variable {Ω : Type} [Fintype Ω] (P : Space.Law Ω)

-- H t records the tuple of observations through round t.
variable {I : Type*} (H : ℕ → Ω → I) (M : ℕ → Ω → ℝ) {n : ℕ}

def cell (t : ℕ) (i : I) := univ.filter fun x => H t x = i

lemma split_sum (t : ℕ) (f : Ω → ℝ) :
    ∑ i ∈ univ.image (H t), ∑ x ∈ cell H t i, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (H t)) f

def Fair (k : ℕ) := ∀ t < k, ∀ i,
    ∑ x ∈ cell H t i, P.w x * M (t+1) x =
    ∑ x ∈ cell H t i, P.w x * M t x

lemma gain (h : Fair P H M n) {t : ℕ} (ht : t < n) (i : I) :
    ∑ x ∈ cell H t i, P.w x * (M (t+1) x - M t x) = 0 := by
  simp only [mul_sub, sum_sub_distrib, h t ht i, sub_self]

variable (τ : Ω → ℕ)
def Stops (k : ℕ) := ∀ t < k, ∀ x y, H t x = H t y → (τ x ≤ t ↔ τ y ≤ t)

lemma played (h : Fair P H M n) (hs : Stops H τ n) {t : ℕ} (ht : t < n) :
    ∑ x, P.w x * (if t < τ x then M (t+1) x - M t x else 0) = 0 := by
  rw [← split_sum H t]
  apply sum_eq_zero
  intro i hi
  obtain ⟨y, _, rfl⟩ := mem_image.mp hi
  by_cases hy : τ y ≤ t
  · apply sum_eq_zero
    intro x hx
    have := (hs t ht x y (mem_filter.mp hx).2).mpr hy
    simp [not_lt.mpr this]
  · rw [← gain P H M h ht (H t y)]
    apply sum_congr rfl
    intro x hx
    have := mt (hs t ht x y (mem_filter.mp hx).2).mp hy
    simp [lt_of_not_ge this]

/-- prob.finite.optional-stopping.proof. Sum the gains of rounds actually played. -/
theorem stopping (h : Fair P H M n) (hs : Stops H τ n) (hb : ∀ x, τ x ≤ n) :
    Space.E P (fun x => M (τ x) x) = Space.E P (M 0) := by
  have telescopes (x : Ω) :
      M (τ x) x - M 0 x =
        ∑ t ∈ range n, if t < τ x then M (t+1) x - M t x else 0 := by
    rw [← sum_filter, show (range n).filter (fun t => t < τ x) = range (τ x) by
      ext t
      simp only [mem_filter, mem_range]
      exact and_iff_right_of_imp fun ht => lt_of_lt_of_le ht (hb x)]
    exact (sum_range_sub (fun t => M t x) (τ x)).symm
  unfold Space.E
  simp only [mul_comm _ (P.w _)]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp only [← mul_sub, telescopes, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun t ht => played P H M τ h hs (mem_range.mp ht)
