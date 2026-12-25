import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NineJunctions.Claim6

/-!
Certificate for the claim `m6` of `dev.mod.sequences.graph.nine-junctions`, stated in the problem
"What the counting knows".

The complex is given by spaces `C 0, C 1, …` and maps `d i : C (i + 1) → C i`, with `C i = 0` for
`i > n`. At the place `0` everything dies.
-/

variable {k : Type*} [Field k] {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)]

/-- What dies at the place `i`: everything at the place `0`, and the kernel of `d i` at the place
`i + 1`. -/
def Z (d : ∀ i, C (i + 1) →ₗ[k] C i) : ∀ i, Submodule k (C i)
  | 0 => ⊤
  | i + 1 => LinearMap.ker (d i)

/-- What arrives at the place `i`. -/
def B (d : ∀ i, C (i + 1) →ₗ[k] C i) (i : ℕ) : Submodule k (C i) := LinearMap.range (d i)

/-- The homology at the place `i`: what dies modulo what arrives. -/
abbrev H (d : ∀ i, C (i + 1) →ₗ[k] C i) (i : ℕ) : Type _ := Z d i ⧸ (B d i).submoduleOf (Z d i)

variable [∀ i, FiniteDimensional k (C i)] (d : ∀ i, C (i + 1) →ₗ[k] C i)

omit [∀ i, FiniteDimensional k (C i)] in
/-- In a complex what arrives dies. -/
theorem B_le_Z (hd : ∀ i x, d i (d (i + 1) x) = 0) (i : ℕ) : B d i ≤ Z d i := by
  cases i with
  | zero => exact le_top
  | succ i => rintro _ ⟨x, rfl⟩; exact hd i x

/-- `dim H_i = z_i - b_i`. -/
theorem finrank_H (hd : ∀ i x, d i (d (i + 1) x) = 0) (i : ℕ) :
    Module.finrank k (H d i) + Module.finrank k (B d i) = Module.finrank k (Z d i) := by
  rw [← Submodule.finrank_quotient_add_finrank ((B d i).submoduleOf (Z d i)),
    (Submodule.submoduleOfEquivOfLe (B_le_Z d hd i)).finrank_eq]

/-- `dim C_{i+1} = z_{i+1} + b_i`. -/
theorem finrank_C (i : ℕ) :
    Module.finrank k (C (i + 1)) = Module.finrank k (Z d (i + 1)) + Module.finrank k (B d i) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (d i), add_comm]; rfl

/-- The alternating sums up to the place `m` differ by `b_m`, with the sign of `m`. -/
theorem partial_sum (hd : ∀ i x, d i (d (i + 1) x) = 0) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (C i) =
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (H d i) +
        (-1) ^ m * Module.finrank k (B d m) := by
  induction m with
  | zero =>
    have h := finrank_H d hd 0
    have h0 : Module.finrank k (Z d 0) = Module.finrank k (C 0) := finrank_top k (C 0)
    rw [h0] at h
    simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul]
    exact_mod_cast h.symm
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1), finrank_C d m,
      ← finrank_H d hd (m + 1)]
    push_cast
    ring

/-- The claim `m6`, over any field. -/
theorem certificate (n : ℕ) (hn : ∀ i, n < i → Subsingleton (C i))
    (hd : ∀ i x, d i (d (i + 1) x) = 0) :
    -- the two alternating sums are equal
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (C i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (H d i)) ∧
    -- if the complex is exact at every place, the alternating sum of the dimensions is `0`
    ((∀ i ≤ n, B d i = Z d i) →
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (C i) = 0) ∧
    -- for corners, edges and faces with homology of the dimensions `1, 0, 1`:
    -- corners minus edges plus faces is `2`
    (n = 2 → Module.finrank k (H d 0) = 1 → Module.finrank k (H d 1) = 0 →
      Module.finrank k (H d 2) = 1 →
      (Module.finrank k (C 0) : ℤ) - Module.finrank k (C 1) + Module.finrank k (C 2) = 2) := by
  have main : ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (C i) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (H d i) := by
    have := hn (n + 1) (Nat.lt_succ_self n)
    have hB : Module.finrank k (B d n) = 0 := by
      have h : Module.finrank k (B d n) ≤ Module.finrank k (C (n + 1)) :=
        LinearMap.finrank_range_le (d n)
      rw [Module.finrank_zero_of_subsingleton (M := C (n + 1))] at h
      exact Nat.le_zero.1 h
    rw [partial_sum d hd n, hB]
    simp
  refine ⟨main, fun h => ?_, ?_⟩
  · rw [main]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 := finrank_H d hd i
    have h3 := congrArg (fun W : Submodule k (C i) => Module.finrank k W)
      (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    have h2 : Module.finrank k (H d i) = 0 := by omega
    rw [h2]; simp
  · rintro rfl h0 h1 h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2] at main
    norm_num at main
    linarith

end Arche.Developments.NineJunctions.Claim6
