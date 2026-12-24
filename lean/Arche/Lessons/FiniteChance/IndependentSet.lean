import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.IndependentSet
open Finset Arche.Lessons.FiniteChance.Space

open Equiv
open scoped Classical
variable {V : Type} [Fintype V]
abbrev OrderOf (V : Type) [Fintype V] := V ≃ Fin (Fintype.card V)
instance : Nonempty (OrderOf V) := ⟨Fintype.equivFin V⟩

def first (s : Finset V) (x : V) (o : OrderOf V) : Prop :=
  ∀ y ∈ s, o x ≤ o y

lemma equalFirst (s : Finset V) (x y : V) (hx : x ∈ s) (hy : y ∈ s) :
    P (uniform (OrderOf V)) (first s x) = P (uniform (OrderOf V)) (first s y) := by
  let f := fun o : OrderOf V => (swap x y).trans o
  have inv : Function.Involutive f := by
    intro o
    ext z
    simp [f]
  have maps (z) (hz : z ∈ s) : swap x y z ∈ s := by
    by_cases h : z = x
    · simpa [h]
    by_cases k : z = y
    · simpa [k]
    rw [swap_apply_of_ne_of_ne h k]
    exact hz
  have iff' (o) : first s x (f o) ↔ first s y o := by
    constructor
    · intro h z hz
      simpa [f] using h _ (maps z hz)
    · intro h z hz
      simpa [f] using h _ (maps z hz)
  unfold P
  rw [uniformE,uniformE,← Equiv.sum_comp inv.toPerm]
  simp [show ∀ o, (inv.toPerm : Perm (OrderOf V)) o = f o from fun _ => rfl,iff']

lemma probability (s : Finset V) (x : V) (hx : x ∈ s) :
    P (uniform (OrderOf V)) (first s x) = 1 / s.card := by
  let p := uniform (OrderOf V)
  have one (o : OrderOf V) : (∑ y ∈ s, if first s y o then (1:ℝ) else 0) = 1 := by
    obtain ⟨z,hz,h⟩ := exists_min_image s o ⟨x,hx⟩
    rw [sum_eq_single_of_mem z hz]
    · simp [show first s z o from h]
    · intro y hy ne
      have hn : ¬ first s y o := fun a => ne (o.injective (le_antisymm (a _ hz) (h _ hy)))
      simp [hn]
  have total : ∑ y ∈ s, P p (first s y) = 1 := by
    unfold P
    rw [← sums]
    simp_rw [one]
    exact const p 1
  rw [sum_congr rfl (fun y hy => equalFirst s y x hy hx),sum_const,nsmul_eq_mul] at total
  rw [eq_div_iff (by exact_mod_cast (card_pos.mpr ⟨x,hx⟩).ne'),mul_comm]
  exact total

variable (G : SimpleGraph V)
def close (v : V) := insert v (G.neighborFinset v)
def chosen (o : OrderOf V) := univ.filter fun v => first (close G v) v o

/-- prob.finite.independent-set.proof, taking the earliest in each closed neighbourhood. -/
theorem bound : ∃ s : Finset V, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
    (∑ v, (1:ℝ) / (G.degree v + 1 : ℝ)) ≤ s.card := by
  have stable (o) : ∀ x ∈ chosen G o, ∀ y ∈ chosen G o, ¬ G.Adj x y := by
    intro x hx y hy a
    have le := (mem_filter.mp hx).2 y (by simp [close,a])
    have ge := (mem_filter.mp hy).2 x (by simp [close,a.symm])
    exact a.ne (o.injective (le_antisymm le ge))
  let p := uniform (OrderOf V)
  have mean : E p (fun o => ((chosen G o).card : ℝ)) =
      ∑ v, (1:ℝ) / (G.degree v + 1 : ℝ) := by
    calc
      _ = ∑ v, P p (first (close G v) v) := by
        unfold P
        rw [← sums]
        congr 1
        funext o
        simp [chosen]
      _ = _ := by
        apply sum_congr rfl
        intro v _
        rw [probability _ _ (by simp [close])]
        simp [close]
  obtain ⟨o,h⟩ := reaches p (fun o => ((chosen G o).card : ℝ))
  rw [mean] at h
  exact ⟨_,stable o,h⟩
end Arche.Lessons.FiniteChance.IndependentSet
