import Arche.Lessons.Astra.NtRemaindersNumbers1.Shared

namespace Arche.Lessons.Astra.NtRemaindersNumbers1.Triangle
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtRemaindersNumbers1.Shared
open Finset


/-- Coordinates (x+y,x) in the standard lattice triangle. -/
def tri (m : ℕ) := (Finset.range (m+1)).sigma fun s => Finset.range (s+1)

theorem area (m : ℕ) : (tri m).card * 2 = (m+1)*(m+2) := by
  simp only [tri, Finset.card_sigma, Finset.card_range, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one]
  rw [add_mul, Finset.sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

theorem digits {u i j x y : ℕ} (hi : i < u) (hj : j < u) (e : i + u*x = j + u*y) :
    i=j ∧ x=y := by
  have rem := congrArg (· % u) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at rem
  exact ⟨rem,Nat.eq_of_mul_eq_mul_left (by omega : 0 < u) (by omega)⟩

/-- Replace each grid point by a disjoint u by v rectangle of integer
points. Their union fits in the triangle enlarged by u+v. -/
theorem weighted (A : Finset Grid) (u v m : ℕ)
    (bound : ∀ z ∈ A, u*z.1+v*z.2 ≤ m) :
    2*A.card*(u*v) ≤ (m+u+v+1)*(m+u+v+2) := by
  let L := A ×ˢ (Finset.range u ×ˢ Finset.range v)
  let a (z : Grid × Grid) := z.2.1 + u*z.1.1
  let b (z : Grid × Grid) := z.2.2 + v*z.1.2
  let f (z : Grid × Grid) : Σ _ : ℕ, ℕ := ⟨a z + b z,a z⟩
  have split (z) (hz : z ∈ L) : z.1 ∈ A ∧ z.2.1 < u ∧ z.2.2 < v := by
    simpa only [L,Finset.mem_product,Finset.mem_range] using hz
  have maps : MapsTo f (↑L : Set (Grid × Grid)) ↑(tri (m+u+v)) := by
    intro z hz
    obtain ⟨h,i,j⟩ := split z hz
    have := bound z.1 h
    simp only [Finset.mem_coe,tri,Finset.mem_sigma,Finset.mem_range,f,a,b]
    omega
  have inj : Set.InjOn f (↑L : Set (Grid × Grid)) := by
    intro z hz w hw e
    obtain ⟨_,i,j⟩ := split z hz
    obtain ⟨_,k,l⟩ := split w hw
    have ea : a z = a w := congrArg (fun t : Σ _ : ℕ, ℕ => t.2) e
    have es : a z + b z = a w + b w := congrArg Sigma.fst e
    have eb : b z = b w := by omega
    obtain ⟨p,q⟩ := digits i k ea
    obtain ⟨r,s⟩ := digits j l eb
    exact Prod.ext (Prod.ext q s) (Prod.ext p r)
  have size : L.card = A.card*(u*v) := by simp [L]
  rw [← area]
  convert Nat.mul_le_mul_right 2 (Finset.card_le_card_of_injOn f maps inj) using 1
  rw [size]
  ring
end
end Arche.Lessons.Astra.NtRemaindersNumbers1.Triangle

