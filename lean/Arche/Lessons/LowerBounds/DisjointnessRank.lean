import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Rat.Defs
import Arche.Lessons.LowerBounds.Fooling

/-!
# Disjointness and equality by the rank over `ℚ`
-/

namespace Arche.Lessons.LowerBounds.DisjointnessRank

open Protocol Fooling Matrix

/-- The subsets of `{1, …, n + 1}`: first those without the last element, then those with it. -/
def split (n : ℕ) : Finset (Fin n) ⊕ Finset (Fin n) → Finset (Fin (n + 1)) :=
  Sum.elim (fun s => s.map Fin.castSuccEmb)
    (fun s => insert (Fin.last n) (s.map Fin.castSuccEmb))

theorem last_notMem (n : ℕ) (s : Finset (Fin n)) : Fin.last n ∉ s.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

theorem split_injective (n : ℕ) : Function.Injective (split n) := by
  rintro (s | s) (t | t) h
  · exact congrArg _ (Finset.map_injective _ h)
  · exact absurd ((Finset.ext_iff.1 h _).2 (Finset.mem_insert_self _ _)) (last_notMem n s)
  · exact absurd ((Finset.ext_iff.1 h _).1 (Finset.mem_insert_self _ _)) (last_notMem n t)
  · refine congrArg _ (Finset.map_injective Fin.castSuccEmb ?_)
    have := congrArg (fun u => Finset.erase u (Fin.last n)) h
    simpa [split, Finset.erase_insert (last_notMem n _)] using this

/-- The division of the subsets as a bijection. -/
noncomputable def splitEquiv (n : ℕ) :
    Finset (Fin n) ⊕ Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
  Equiv.ofBijective (split n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨split_injective n, by simp [pow_succ]; omega⟩)

/-- The table of disjointness over `ℚ`. -/
abbrev D (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℚ := table ℚ (disjointness n)

/-- Two sets that contain the last element are not disjoint. In all other cases this element plays
no role. So `D (n + 1)` consists of three copies of `D n` and a zero block. -/
theorem blocks (n : ℕ) :
    (D (n + 1)).submatrix (splitEquiv n) (splitEquiv n) = fromBlocks (D n) (D n) (D n) 0 := by
  have h1 := last_notMem n
  ext (s | s) (t | t) <;>
    simp [D, table, disjointness, splitEquiv, split, h1, Finset.disjoint_map]

/-- Step 2. The rows of `D n` have no relation: if `D n` maps `w` to `0`, then `w = 0`. -/
theorem kernel (n : ℕ) : ∀ w, D n *ᵥ w = 0 → w = 0 := by
  induction n with
  | zero =>
    intro w h
    funext s
    have := congrFun h s
    have e : ∀ t : Finset (Fin 0), t = s := fun t => Subsingleton.elim _ _
    simpa [mulVec, dotProduct, D, table, disjointness, Finset.eq_empty_of_isEmpty] using this
  | succ n ih =>
    intro w h
    let u : Finset (Fin n) → ℚ := fun s => w (splitEquiv n (Sum.inl s))
    let v : Finset (Fin n) → ℚ := fun s => w (splitEquiv n (Sum.inr s))
    have hb : fromBlocks (D n) (D n) (D n) 0 *ᵥ Sum.elim u v = 0 := by
      have e : Sum.elim u v = w ∘ splitEquiv n := by ext (s | s) <;> rfl
      have e' : (w ∘ splitEquiv n) ∘ (splitEquiv n).symm = w := by ext s; simp
      rw [← blocks, e, submatrix_mulVec_equiv, e', h]
      rfl
    rw [fromBlocks_mulVec] at hb
    have h2 : D n *ᵥ u = 0 := by
      funext s; simpa using congrFun hb (Sum.inr s)
    have hu : u = 0 := ih u h2
    have h3 : D n *ᵥ v = 0 := by
      funext s; simpa [hu] using congrFun hb (Sum.inl s)
    have hv : v = 0 := ih v h3
    funext s
    obtain ⟨s | s, rfl⟩ := (splitEquiv n).surjective s
    · exact congrFun hu s
    · exact congrFun hv s

/-- Step 2. The rank of the table of disjointness is `2 ^ n`. -/
theorem rank_disjointness (n : ℕ) : (table ℚ (disjointness n)).rank = 2 ^ n := by
  have h : IsUnit (D n) := mulVec_injective_iff_isUnit.1 fun v w h => by
    refine sub_eq_zero.1 (kernel n _ ?_)
    rw [mulVec_sub]
    exact sub_eq_zero.2 h
  rw [rank_of_isUnit _ h]
  simp

/-- Step 2. The table of equality is the identity matrix, with the rank `2 ^ n`. -/
theorem rank_equality (n : ℕ) : (table ℚ (equality n)).rank = 2 ^ n := by
  have h : table ℚ (equality n) = 1 := by
    ext x y
    simp [table, equality, Matrix.one_apply]
  rw [h, rank_one]
  simp

/-- `logic.lower-bounds.disjointness.proof-by-rank`. For `n ≥ 1` the least cost of a protocol for
disjointness is `n + 1`, and so is the least cost of a protocol for equality. -/
theorem least_cost {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {c | ∃ P : Prot (Finset (Fin n)) (Finset (Fin n)) Bool,
      P.Computes (disjointness n) ∧ P.cost = c} (n + 1) ∧
    IsLeast {c | ∃ P : Prot (Fin n → Bool) (Fin n → Bool) Bool,
      P.Computes (equality n) ∧ P.cost = c} (n + 1) := by
  refine ⟨⟨exists_disjointness n, ?_⟩, ⟨exists_equality n, ?_⟩⟩
  · rintro _ ⟨P, hP, rfl⟩
    have h := rank_le ℚ hP
    rw [rank_disjointness] at h
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_two_pow hP h (disjointness_zero hn))
  · rintro _ ⟨P, hP, rfl⟩
    have h := rank_le ℚ hP
    rw [rank_equality] at h
    exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_two_pow hP h (equality_zero hn))

end Arche.Lessons.LowerBounds.DisjointnessRank
