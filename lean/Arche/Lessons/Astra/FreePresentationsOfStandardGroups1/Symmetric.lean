import Mathlib

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

open Subgroup Equiv
variable {G : Type*} [Group G] {n : ℕ}

lemma exchange {x y : G} (hx : x^2 = 1) (hy : y^2 = 1) :
    ((x*y)^3 = 1 ↔ x*y*x = y*x*y) ∧ ((x*y)^2 = 1 ↔ x*y = y*x) := by
  have a : x⁻¹ = x := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  have b : y⁻¹ = y := inv_eq_iff_mul_eq_one.mpr (by rwa [← sq])
  constructor
  · rw [show (x*y)^3 = (x*y*x)*(y*x*y) by simp [pow_succ,mul_assoc],
      mul_eq_one_iff_eq_inv,mul_inv_rev,mul_inv_rev,a,b,mul_assoc]
    simp only [mul_assoc]
  · rw [sq,mul_eq_one_iff_eq_inv,mul_inv_rev,a,b]

def rels (n : ℕ) (braid : Bool) : Set (FreeGroup (Fin n)) :=
  let s := FreeGroup.of (α := Fin n)
  {w | (∃ i, w = s i ^ 2) ∨
    (∃ i j : Fin n, i.val + 1 = j.val ∧ w =
      if braid then (s i*s j*s i)*(s j*s i*s j)⁻¹ else (s i*s j)^3) ∨
    (∃ i j : Fin n, i.val + 2 ≤ j.val ∧ w =
      if braid then (s i*s j)*(s j*s i)⁻¹ else (s i*s j)^2)}

structure Rules (s : Fin n → G) : Prop where
  sq : ∀ i, s i ^ 2 = 1
  braid : ∀ i j, i.val + 1 = j.val → s i*s j*s i = s j*s i*s j
  far : ∀ i j, i.val + 2 ≤ j.val → s i*s j = s j*s i

lemma test (f : FreeGroup (Fin n) →* G) (v : Bool) :
    (∀ w ∈ rels n v, f w = 1) ↔ Rules (fun i => f (.of i)) := by
  constructor
  · intro h
    have a (i : Fin n) : f (.of i)^2 = 1 := by rw [← map_pow]; exact h _ (.inl ⟨i,rfl⟩)
    refine ⟨a,?_,?_⟩
    · intro i j e
      cases v
      · apply (exchange (a i) (a j)).1.mp
        rw [← map_mul,← map_pow]
        exact h _ (.inr (.inl ⟨i,j,e,rfl⟩))
      · apply mul_inv_eq_one.mp
        simp only [← map_mul,← map_inv]
        exact h _ (.inr (.inl ⟨i,j,e,rfl⟩))
    · intro i j e
      cases v
      · apply (exchange (a i) (a j)).2.mp
        rw [← map_mul,← map_pow]
        exact h _ (.inr (.inr ⟨i,j,e,rfl⟩))
      · apply mul_inv_eq_one.mp
        simp only [← map_mul,← map_inv]
        exact h _ (.inr (.inr ⟨i,j,e,rfl⟩))
  · rintro h _ (⟨i,rfl⟩|⟨i,j,e,rfl⟩|⟨i,j,e,rfl⟩)
    · rw [map_pow]; exact h.sq i
    · cases v
      · simp only [Bool.false_eq_true,↓reduceIte,map_pow,map_mul]
        exact (exchange (h.sq i) (h.sq j)).1.mpr (h.braid i j e)
      · simp only [↓reduceIte,map_mul,map_inv,mul_inv_eq_one]
        exact h.braid i j e
    · cases v
      · simp only [Bool.false_eq_true,↓reduceIte,map_pow,map_mul]
        exact (exchange (h.sq i) (h.sq j)).2.mpr (h.far i j e)
      · simp only [↓reduceIte,map_mul,map_inv,mul_inv_eq_one]
        exact h.far i j e

lemma same (n : ℕ) : normalClosure (rels n false) = normalClosure (rels n true) := by
  have inc (v w : Bool) : normalClosure (rels n v) ≤ normalClosure (rels n w) := by
    apply normalClosure_le_normal
    intro x hx
    apply PresentedGroup.mk_eq_one_iff.mp
    exact (test _ v).mpr ((test (PresentedGroup.mk (rels n w)) w).mp
      (fun _ h => PresentedGroup.one_of_mem h)) x hx
  exact le_antisymm (inc _ _) (inc _ _)

/-- The parameter n counts generators, so there are n+1 points. -/
abbrev W (n : ℕ) := PresentedGroup (rels n false)

def s (n i : ℕ) : W n := if h : i < n then PresentedGroup.of ⟨i,h⟩ else 1

lemma rules (n : ℕ) : Rules (PresentedGroup.of : Fin n → W n) :=
  (test (PresentedGroup.mk (rels n false)) false).mp (fun _ h => PresentedGroup.one_of_mem h)

lemma invol {j : ℕ} (hj : j < n) : s n j * s n j = 1 := by
  rw [← sq,s,dif_pos hj]
  exact (rules n).sq _

lemma far {i j : ℕ} (h : i+2 ≤ j) (hj : j < n) : s n i * s n j = s n j * s n i := by
  simp only [s,dif_pos (show i < n by omega),dif_pos hj]
  exact (rules n).far _ _ h

lemma braid {i : ℕ} (h : i+1 < n) :
    s n i * s n (i+1) * s n i = s n (i+1) * s n i * s n (i+1) := by
  simp only [s,dif_pos (show i < n by omega),dif_pos h]
  exact (rules n).braid _ _ rfl

/-- Descending suffix of the new row, with the empty suffix at k = m. -/
def run (n m k : ℕ) : W n :=
  if _ : k < m then run n m (k+1) * s n k else 1
termination_by m-k

lemma peel {m k : ℕ} (h : k < m) : run n m k = run n m (k+1) * s n k := by
  rw [run, dif_pos h]

lemma low {m k j : ℕ} (hm : m ≤ n) (h : j+2 ≤ k) :
    run n m k * s n j = s n j * run n m k := by
  by_cases hk : k < m
  · rw [peel hk,mul_assoc,← far h (by omega : k < n),← mul_assoc,
      low hm (by omega : j+2 ≤ k+1),mul_assoc]
  · rw [run,dif_neg hk,one_mul,mul_one]
termination_by m-k

lemma high {m k j : ℕ} (hm : m ≤ n) (hj : j+1 < m) (hk : k ≤ j) :
    run n m k * s n (j+1) = s n j * run n m k := by
  rcases hk.eq_or_lt with rfl|e
  · rw [peel (by omega : k < m),peel hj]
    calc
      _ = run n m (k+1+1) * (s n (k+1)*s n k*s n (k+1)) := by simp only [mul_assoc]
      _ = _ := by
        rw [← braid (by omega : k+1 < n),← mul_assoc,← mul_assoc,← mul_assoc,
          low hm (by omega : k+2 ≤ k+1+1)]
        simp only [mul_assoc]
  · rw [peel (by omega : k < m),mul_assoc,far (by omega : k+2 ≤ j+1) (by omega : j+1 < n),
      ← mul_assoc,high hm hj (by omega : k+1 ≤ j),mul_assoc]
termination_by m-k

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric
