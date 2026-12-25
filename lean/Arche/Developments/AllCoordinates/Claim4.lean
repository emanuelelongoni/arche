import Arche.Lessons.First.W4Topology.Products
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-!
Certificate for the claim `m4` of `dev.top.built.product-map.all-coordinates`, stated in the section
"Coming near, one entry at a time". Sequences and lists have the numbers `1, 2, 3, …`, so both are
functions on `ℕ+`.
-/

namespace Arche.Developments.AllCoordinates.Claim4

open Set Topology
open Arche.Lessons.First.W4Topology.Products

universe u v

/-- The sequence `a 1, a 2, a 3, …` converges to `x`: each open set around `x` contains all terms
from some place on. -/
def Goes {Y : Type*} [TopologicalSpace Y] (a : ℕ+ → Y) (x : Y) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∃ N, ∀ n ≥ N, a n ∈ U

/-- The same with the numbers `0, 1, 2, …`. -/
theorem goes_iff_convergesTo {Y : Type*} [TopologicalSpace Y] (a : ℕ+ → Y) (x : Y) :
    Goes a x ↔ ConvergesTo (fun k : ℕ => a k.succPNat) x := by
  refine forall₃_congr fun U _ _ => ⟨?_, ?_⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => hN _ (PNat.coe_le_coe _ _ |>.1 (by rw [Nat.succPNat_coe]; omega))⟩
  · rintro ⟨N, hN⟩
    refine ⟨N.succPNat, fun n hn => ?_⟩
    have h : N + 1 ≤ (n : ℕ) := (PNat.coe_le_coe _ _).2 hn
    have : a n.natPred.succPNat ∈ U := hN n.natPred (by unfold PNat.natPred; omega)
    rwa [PNat.succPNat_natPred] at this

theorem goes_iff {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    (a : ℕ+ → ∀ i, X i) (x : ∀ i, X i) : Goes a x ↔ ∀ i, Goes (fun n => a n i) (x i) := by
  simp only [goes_iff_convergesTo]
  exact convergesTo_iff _ x

/-- A sequence that is equal to `x` from some place on converges to `x`. -/
theorem goes_of_eq {Y : Type*} [TopologicalSpace Y] {a : ℕ+ → Y} {x : Y} (N : ℕ+)
    (h : ∀ n ≥ N, a n = x) : Goes a x := fun _ _ hx => ⟨N, fun n hn => (h n hn).symm ▸ hx⟩

/-- The `n`-th list has the entry `a n` at the place `n`, and `0` elsewhere. -/
def wandering (a : ℕ+ → ℝ) (n k : ℕ+) : ℝ := if k = n then a n else 0

theorem wandering_goes (a : ℕ+ → ℝ) : Goes (wandering a) fun _ => 0 :=
  (goes_iff _ _).2 fun k => goes_of_eq (k + 1) fun _ hn =>
    ite_eq_right ((PNat.lt_add_right k 1).trans_le hn).ne

/-- Certifies the claim. Convergence in a product is convergence of each coordinate. The lists with
`a n` at the place `n` and `0` elsewhere converge to the list of zeros for all numbers `a n`, so in
particular for `1`, for `n`, and for a million times `n`. -/
theorem certificate :
    (∀ (ι : Type u) (X : ι → Type v) [∀ i, TopologicalSpace (X i)] (a : ℕ+ → ∀ i, X i)
      (x : ∀ i, X i), Goes a x ↔ ∀ i, Goes (fun n => a n i) (x i)) ∧
    (∀ a : ℕ+ → ℝ, Goes (wandering a) fun _ => 0) ∧
    Goes (wandering fun _ => 1) (fun _ => 0) ∧
    Goes (wandering fun n => n) (fun _ => 0) ∧
    Goes (wandering fun n => 1000000 * n) (fun _ => 0) :=
  ⟨fun _ _ _ => goes_iff, wandering_goes, wandering_goes _, wandering_goes _, wandering_goes _⟩

end Arche.Developments.AllCoordinates.Claim4
