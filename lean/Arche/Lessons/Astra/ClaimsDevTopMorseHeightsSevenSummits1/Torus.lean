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

omit [NeZero m] [NeZero n] in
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

def tri (v : V m n) (i : ZMod 6) : Finset (V m n) := {v, nb v i, nb v (i+1)}

section
omit [NeZero m] [NeZero n]
lemma t0 (v : V m n) : tri v 0 = {v, v+e, v+e+f} := by
  change ({v, v+e, v+(e+f)} : Finset _) = _
  rw [add_assoc]
lemma t1 (v : V m n) : tri v 1 = {v, v+f, v+e+f} := by
  change ({v, v+(e+f), v+f} : Finset _) = _
  rw [add_assoc, pair_comm]

lemma t2 (v : V m n) : tri (v+e) 2 = tri v 0 := by
  rw [t0]
  change ({v+e, v+e+f, v+e+ -e} : Finset _) = _
  rw [add_neg_cancel_right, pair_comm, insert_comm]
lemma t3 (v : V m n) : tri (v+e+f) 3 = tri v 1 := by
  rw [t1]
  change ({v+e+f, v+e+f+ -e, v+e+f+(-e-f)} : Finset _) = _
  rw [show v+e+f+ -e = v+f by abel, show v+e+f+(-e-f) = v by abel,
      pair_comm, insert_comm, pair_comm]
lemma t4 (v : V m n) : tri (v+e+f) 4 = tri v 0 := by
  rw [t0]
  change ({v+e+f, v+e+f+(-e-f), v+e+f+ -f} : Finset _) = _
  rw [add_neg_cancel_right, show v+e+f+(-e-f) = v by abel, insert_comm, pair_comm]
lemma t5 (v : V m n) : tri (v+f) 5 = tri v 1 := by
  rw [t1]
  change ({v+f, v+f+ -f, v+f+e} : Finset _) = _
  rw [add_neg_cancel_right, show v+f+e = v+e+f by abel, insert_comm]

end
lemma triangle (v : V m n) (i : ZMod 6) : tri v i ∈ (grid m n).faces := by
  have a (u : V m n) : tri u 0 ∈ (grid m n).faces := ⟨u, .inl (t0 u).subset⟩
  have b (u : V m n) : tri u 1 ∈ (grid m n).faces := ⟨u, .inr (t1 u).subset⟩
  change Fin 6 at i
  fin_cases i
  · exact a v
  · exact b v
  · have eq := t2 (v-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ a (v-e)
  · have eq := t3 (v-f-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ b (v-f-e)
  · have eq := t4 (v-f-e)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ a (v-f-e)
  · have eq := t5 (v-f)
    simp only [sub_add_cancel] at eq
    exact eq.symm ▸ b (v-f)

lemma incident {v : V m n} {s : Finset (V m n)} (h : insert v s ∈ (grid m n).faces) :
    ∃ i, insert v s ⊆ tri v i := by
  obtain ⟨u, a|b⟩ := h
  · have hv := a (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at hv
    rw [← t0] at a
    rcases hv with rfl | rfl | rfl
    · exact ⟨0,a⟩
    · exact ⟨2, by rwa [t2]⟩
    · exact ⟨4, by rwa [t4]⟩
  · have hv := b (mem_insert_self _ _)
    simp only [mem_insert, mem_singleton] at hv
    rw [← t1] at b
    rcases hv with rfl | rfl | rfl
    · exact ⟨1,b⟩
    · exact ⟨5, by rwa [t5]⟩
    · exact ⟨3, by rwa [t3]⟩

lemma pairCases {A : Type} [DecidableEq A] {s : Finset A} {a b : A} (h : s ⊆ {a,b}) :
    s = ∅ ∨ s = {a} ∨ s = {b} ∨ s = {a,b} := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · right; right; right; exact Subset.antisymm h (by simp [ha,hb])
  · right; left; ext x; specialize @h x; simp at *; grind
  · right; right; left; ext x; specialize @h x; simp at *; grind
  · left; ext x; specialize @h x; simp at *; grind

lemma cycle (hm : 3 ≤ m) (hn : 3 ≤ n) (v : V m n) : IsCycle (grid m n) v 6 (nb v) := by
  obtain ⟨hi, hz⟩ := separate hm hn
  have out (i : ZMod 6) : v ≠ nb v i := fun h =>
    hz i (add_left_cancel (show v + delta i = v + 0 from h.symm.trans (add_zero v).symm))
  refine ⟨by decide, fun i j h => hi (add_left_cancel h), fun s => ⟨?_, ?_⟩⟩
  · rintro ⟨hv,h⟩
    obtain ⟨i, hs⟩ := incident h
    have sub : s ⊆ {nb v i, nb v (i+1)} := (insert_subset_insert_iff hv).mp hs
    rcases pairCases sub with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨i,rfl⟩)
    · exact .inr (.inl ⟨i+1,rfl⟩)
    · exact .inr (.inr ⟨i,rfl⟩)
  · rintro (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨notMem_empty _, ⟨v,.inl (by simp)⟩⟩
    · exact ⟨by simp [out], (grid m n).down (triangle v i) (by simp [tri, insert_subset_iff])⟩
    · exact ⟨by simp [out], triangle v i⟩

#check @IsSurface
#check @Adj
#check @heights
#check @dim
#check @chi
#check @passes
#check @Vertex
#check Set.ncard_univ
#check finsum_const
