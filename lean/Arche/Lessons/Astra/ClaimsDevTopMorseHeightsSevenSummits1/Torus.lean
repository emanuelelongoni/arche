import Arche.Lessons.Morse.TorusHeights

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopMorseHeightsSevenSummits1.Torus
open Arche.Lessons.Morse HeightsSurface Paths TorusHeights
open Arche.Lessons.Simplicial.Chains (Complex Face)
open Arche.Lessons.Simplicial.Components (Vertex)
open Finset

abbrev V (m n : ℕ) := ZMod m × ZMod n
variable {m n : ℕ} [NeZero m] [NeZero n]

def e : V m n := (1,0)
def f : V m n := (0,1)
def grid (m n : ℕ) [NeZero m] [NeZero n] : Complex (V m n) where
  faces := {s | ∃ v, s ⊆ {v,v+e,v+e+f} ∨ s ⊆ {v,v+f,v+e+f}}
  empty := ⟨0, .inl (empty_subset _)⟩
  down := fun ⟨i,h⟩ sub => ⟨i,h.imp sub.trans sub.trans⟩

def delta : Fin 6 → V m n := ![e,e+f,f,-e,-e-f,-f]
def nb (v : V m n) (i : ZMod 6) := v + delta i

lemma diff {k : ℕ} (hk : 3 ≤ k) :
    (0 : ZMod k) ≠ 1 ∧ (1 : ZMod k) ≠ -1 := by
  refine ⟨by simpa using neOne hk 0, fun h => neTwo hk 0 ?_⟩
  calc
    (0 : ZMod k) = -1 + 1 := by simp
    _ = 0 + 1 + 1 := by rw [← h, zero_add]

lemma separate (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Function.Injective (delta (m := m) (n := n)) ∧ ∀ i : Fin 6, delta (m := m) (n := n) i ≠ 0 := by
  obtain ⟨a,b⟩ := diff hm
  obtain ⟨c,d⟩ := diff hn
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [delta, e, f, Prod.ext_iff, sub_eq_add_neg, a, a.symm, b, b.symm, c, c.symm, d, d.symm]
  · intro i
    fin_cases i <;> simp [delta, e, f, Prod.ext_iff, sub_eq_add_neg, a.symm, c.symm]

lemma triangle (v : V m n) (i : ZMod 6) :
    {v, nb v i, nb v (i+1)} ∈ (grid m n).faces := by
  change Fin 6 at i
  fin_cases i
  · exact ⟨v, .inl (by simp [nb, delta, add_assoc])⟩
  · exact ⟨v, .inr (by simp [nb, delta, add_assoc])⟩
  · exact ⟨v-e, .inl (by simp [nb, delta, sub_eq_add_neg, ← add_assoc])⟩
  · exact ⟨v-e-f, .inr (by simp [nb, delta, sub_eq_add_neg, ← add_assoc])⟩
  · exact ⟨v-e-f, .inl (by simp [nb, delta, sub_eq_add_neg, ← add_assoc]; grind)⟩
  · exact ⟨v-f, .inr (by simp [nb, delta, sub_eq_add_neg, ← add_assoc]; grind)⟩
#check SurfaceMatching.chiThree
#check TorusHeights.dim
#check Set.ncard_range_of_injective
#check Set.ncard_pos
#check LinearOrder.lift'
