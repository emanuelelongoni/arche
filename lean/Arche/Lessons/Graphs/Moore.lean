import Mathlib
import Arche.Lessons.Graphs.Basic
import Arche.Lessons.Graphs.Friendship

namespace Arche.Lessons.Graphs.Moore
open SimpleGraph Finset Matrix Arche.Lessons.Graphs.Friendship
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- The two forbidden cycles, expressed by their successive edges.
def ShortFree : Prop :=
  (∀ x y u, G.Adj x y → G.Adj x u → ¬ G.Adj y u) ∧
  (∀ x y u v, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v)

lemma layers {d : ℕ} (r : G.IsRegularOfDegree d) (free : ShortFree G) (x : V) :
    d^2+1 ≤ Fintype.card V ∧ (Fintype.card V = d^2+1 →
    ∀ y, x ≠ y → ((G.neighborFinset x).filter (G.Adj y)).card +
      (if G.Adj x y then 1 else 0) = 1) := by
  classical
  let f := fun y => ((G.neighborFinset x).filter (G.Adj y)).card +
      (if G.Adj x y then 1 else 0)
  have bound (y : V) (hy : y ∈ univ.erase x) : f y ≤ 1 := by
    unfold f
    split
    · rename_i e
      have empty : (G.neighborFinset x).filter (G.Adj y) = ∅ := by
        ext u
        simp only [mem_filter,mem_neighborFinset,notMem_empty,iff_false]
        exact fun h => free.1 x y u e h.1 h.2
      simp [empty]
    · rw [add_zero,card_le_one]
      intro u hu v hv
      simp only [mem_filter,mem_neighborFinset] at hu hv
      exact free.2 x y u v (mem_erase.mp hy).1.symm hu.1 hu.2 hv.1 hv.2
  have count : ∑ y ∈ univ.erase x, f y = d^2 := by
    have row : ∑ y, f y = d^2+d := by
      have a := rows G ℕ r 2 x
      have b := rows G ℕ r 1 x
      simp only [sq,entry,Nat.cast_id] at a
      simp only [pow_one,adjMatrix_apply,Nat.cast_id] at b
      unfold f
      rw [sum_add_distrib,a,b,sq]
    have fx : f x = d := by
      have e := G.adjMatrix_mul_self_apply_self (α := ℕ) x
      rw [entry,r x] at e
      simpa [f] using e
    rw [← add_sum_erase _ _ (mem_univ x),fx] at row
    omega
  have le := sum_le_sum bound
  rw [count] at le
  simp at le
  constructor
  · have := Fintype.card_pos_iff.mpr ⟨x⟩; omega
  intro eq y ne
  exact (sum_eq_sum_iff_of_le bound).mp (by rw [count]; simp [eq]) y
    (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)

lemma possible (d a b : ℕ) (lo : 2 ≤ d) (ab : a+b = d^2)
    (tr : 2*(d:ℝ) - (a+b:ℝ)*1 + (a-b:ℝ)*Real.sqrt (1^2+4*(d-1:ℝ)) = 0) :
    d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57 := by
  have sum : (a:ℝ)+b = (d:ℝ)^2 := by exact_mod_cast ab
  rw [sum,show 1^2+4*(d-1:ℝ) = ↑(4*d-3:ℕ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring] at tr
  by_cases zero : (a:ℝ)-b = 0
  · rw [zero] at tr
    left
    have : (d:ℝ) = 2 := by nlinarith [(show (2:ℝ) ≤ d by exact_mod_cast lo)]
    exact_mod_cast this
  obtain ⟨s,hs,root⟩ := integralRoot (m := 4*d-3) (a-b) ((d:ℤ)^2-2*d)
    (by push_cast; exact zero) (by push_cast; linarith)
  rw [root] at tr
  have sub : (s:ℝ)^2+3 = 4*d := by
    exact_mod_cast (show s^2+3 = 4*d by rw [sq]; omega)
  have identity : 16*((a:ℝ)-b)*s = (s:ℝ)^4-2*s^2-15 := by
    linear_combination 16*tr - (s^2+4*(d:ℝ)-5)*sub
  have div : s ∣ 15 := by
    have w : (15:ℝ) = s*((s:ℝ)^3-2*s-16*(a-b:ℝ)) := by linarith
    have j : (15:ℤ) = s*((s:ℤ)^3-2*s-16*(a-b:ℤ)) := by exact_mod_cast w
    exact_mod_cast (show (s:ℤ) ∣ 15 from ⟨_,j⟩)
  have casesS : s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 15 := by
    have bound := Nat.le_of_dvd (by decide : 0 < 15) div
    interval_cases s <;> norm_num at *
  rcases casesS with rfl|rfl|rfl|rfl <;> omega

/-- comb.graphs.moore.proof, both the lower bound and the equality restriction. -/
theorem moore {d : ℕ} (lo : 2 ≤ d) (r : G.IsRegularOfDegree d) (free : ShortFree G) :
    (Nonempty V → d^2+1 ≤ Fintype.card V) ∧
    (Fintype.card V = d^2+1 → d = 2 ∨ d = 3 ∨ d = 7 ∨ d = 57) := by
  classical
  refine ⟨fun ⟨x⟩ => (layers G r free x).1,fun n => ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have eq : G.adjMatrix ℝ * G.adjMatrix ℝ + (1:ℝ) • G.adjMatrix ℝ -
      ((d:ℝ)-1) • (1 : Matrix V V ℝ) = ones V := by
    ext x y
    simp only [one_smul,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,ones,of_apply]
    by_cases ne : x = y
    · subst y
      rw [adjMatrix_mul_self_apply_self,r x,one_apply_eq,adjMatrix_apply]
      simp
    rw [entry,adjMatrix_apply,one_apply_ne ne,smul_zero,sub_zero]
    have e := (layers G r free x).2 n y ne
    split <;> rename_i hh <;> simp [hh] at e ⊢ <;> exact_mod_cast e
  obtain ⟨a,b,c,tr⟩ := spectral G r 1 (by rw [n]; push_cast; ring) eq
  exact possible d a b lo (by omega) tr
end Arche.Lessons.Graphs.Moore
