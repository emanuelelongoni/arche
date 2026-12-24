import Arche.Lessons.CoveringDimension.Inductive
import Arche.Lessons.CoveringDimension.Sum

/-!
# The fewest parts of dimension zero

The solution `x.top.dimension.rational-coordinates.solution`: the space of `n` coordinates is
divided by the number of rational coordinates. The claim `dim (D n k) ≤ 0` of step 1 is
`Inductive.covLE_D`: the pieces with given rational values are closed in `D n k`, rational boxes
are a clopen base of a piece, and the sum theorem puts the pieces together.
-/

namespace Arche.Lessons.CoveringDimension.RationalCoordinates
open Set Basic
open Inductive (D covLE_D)

variable {n : ℕ}

/-- The indices of the rational coordinates of `x`. -/
def rat (x : Fin n → ℝ) : Set (Fin n) := {i | ∃ q : ℚ, x i = q}

/-- Step 1: `D n k` is not empty for `k ≤ n`. -/
theorem D_nonempty {n k : ℕ} (hk : k ≤ n) : (D n k).Nonempty := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin n)).card by simpa using hk)
  refine ⟨fun i => if i ∈ S then 0 else √2, ?_⟩
  have : rat (fun i => if i ∈ S then 0 else √2) = S := by
    ext i
    by_cases hi : i ∈ S
    · simpa [rat, hi] using ⟨0, by simp⟩
    · simpa [rat, hi] using fun q hq => irrational_sqrt_two ⟨q, hq.symm⟩
  show (rat _).encard = k
  rw [this, encard_coe_eq_coe_finsetCard, hS]

/-- Step 1: the sets `D n 0, …, D n n` have the union of all points. -/
theorem D_cover (x : Fin n → ℝ) : ∃ k ≤ n, x ∈ D n k := by
  classical
  refine ⟨(rat x).toFinset.card, ?_, encard_eq_coe_toFinset_card _⟩
  simpa using (rat x).toFinset.card_le_univ

/-- Step 2: `n` subsets of dimension at most `0` are not enough. -/
theorem not_fewer (hn : 1 ≤ n) (Z : Fin n → Set (Fin n → ℝ)) (hZ : ∀ i, CovLE (Z i) 1) :
    ⋃ i, Z i ≠ univ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro h
  have := Subspace.several n Z hZ
  rw [h, covLE_univ_iff] at this
  exact Sum.coordinates_not_le _ this

/-- The set of all points with only rational coordinates is `D n n`. -/
lemma rational_points : {x : Fin n → ℝ | ∀ i, ∃ q : ℚ, x i = q} = D n n := by
  ext x
  constructor
  · intro h
    have : rat x = univ := eq_univ_of_forall h
    show (rat x).encard = n
    rw [this, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  · intro h i
    have h : (rat x).encard = n := h
    have : rat x = univ := (finite_univ).eq_of_subset_of_encard_le' (subset_univ _) (by
      rw [h, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin])
    exact (this ▸ mem_univ i : i ∈ rat x)

/-- Step 3: without the points of `S = ℚ^n` the dimension is `n - 1`. -/
theorem without_rational_points (hn : 1 ≤ n) :
    CovLE ({x : Fin n → ℝ | ∀ i, ∃ q : ℚ, x i = q}ᶜ : Set (Fin n → ℝ)) n ∧
    ¬ CovLE ({x : Fin n → ℝ | ∀ i, ∃ q : ℚ, x i = q}ᶜ : Set (Fin n → ℝ)) (n - 1) := by
  rw [rational_points]
  constructor
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := Subspace.several n (fun k => D (n + 1) k) fun k => covLE_D _ _
    refine Subspace.subset_of_subset (fun x hx => ?_) this
    obtain ⟨k, hk, hxk⟩ := D_cover x
    have ne : k ≠ n + 1 := fun h => hx (h ▸ hxk)
    exact mem_iUnion.mpr ⟨⟨k, by omega⟩, hxk⟩
  · intro h
    have := Subspace.union (compl_union_self (D n n)) h (covLE_D n n)
    rw [Nat.sub_add_cancel hn] at this
    exact Sum.coordinates_not_le n this

/-- x.top.dimension.rational-coordinates.solution -/
theorem rational_coordinates (hn : 1 ≤ n) :
    (∃ Z : Fin (n + 1) → Set (Fin n → ℝ), ⋃ k, Z k = univ ∧
      ∀ k, CovLE (Z k) 1 ∧ ¬ CovLE (Z k) 0) ∧
    (¬ ∃ Z : Fin n → Set (Fin n → ℝ), ⋃ k, Z k = univ ∧ ∀ k, CovLE (Z k) 1 ∧ ¬ CovLE (Z k) 0) ∧
    (CovLE ({x : Fin n → ℝ | ∀ i, ∃ q : ℚ, x i = q}ᶜ : Set (Fin n → ℝ)) n ∧
      ¬ CovLE ({x : Fin n → ℝ | ∀ i, ∃ q : ℚ, x i = q}ᶜ : Set (Fin n → ℝ)) (n - 1)) := by
  refine ⟨⟨fun k => D n k, eq_univ_of_forall fun x => ?_, fun k => ⟨covLE_D _ _, fun h => ?_⟩⟩,
    fun ⟨Z, hZ, h⟩ => not_fewer hn Z (fun k => (h k).1) hZ, without_rational_points hn⟩
  · obtain ⟨k, hk, hx⟩ := D_cover x
    exact mem_iUnion.mpr ⟨⟨k, by omega⟩, hx⟩
  · obtain ⟨x, hx⟩ := D_nonempty (n := n) (k := k) (by omega)
    exact (covLE_zero_iff.mp h).elim ⟨x, hx⟩

end Arche.Lessons.CoveringDimension.RationalCoordinates
