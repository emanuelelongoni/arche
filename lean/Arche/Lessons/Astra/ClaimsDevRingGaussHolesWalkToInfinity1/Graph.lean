import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.Graph

def norm (z : GaussianInt) : ℕ := (z.re ^ 2 + z.im ^ 2).toNat

/-- The parameter is the squared step length. -/
def component (s : ℕ) : Set GaussianInt :=
  {z | Relation.ReflTransGen (fun x y => Prime x ∧ Prime y ∧ norm (x-y) ≤ s)
    (⟨1,1⟩ : GaussianInt) z}

lemma step (s : ℕ) (x y : GaussianInt) :
    norm (x-y) ≤ s ↔ dist (x : ℂ) (y : ℂ) ≤ Real.sqrt s := by
  have a : (norm (x-y) : ℤ) = (x-y).norm := by
    rw [norm, Int.toNat_of_nonneg (by positivity)]
    simp [Zsqrtd.norm, sq]
    ring
  have b : (norm (x-y) : ℝ) = dist (x : ℂ) (y : ℂ) ^ 2 := by
    rw [← Int.cast_natCast, a, GaussianInt.intCast_real_norm,
      Complex.normSq_eq_norm_sq, dist_eq_norm, GaussianInt.toComplex_sub]
  rw [Real.le_sqrt dist_nonneg (by positivity), ← b, Nat.cast_le]

lemma reverse (x y : GaussianInt) : norm (x-y) = norm (y-x) := by
  apply le_antisymm
  · rw [step, dist_comm, ← step]
  · rw [step, dist_comm, ← step]

/-- An earlier neighbour certifies reachability. Closure of each row under
prime neighbours certifies that the table covers the component. -/
theorem certify (P : ℕ → GaussianInt) (inv : GaussianInt → ℕ) (n s bound : ℕ)
    (hn : 0 < n) (h0 : P 0 = ⟨1,1⟩) (hm : ∃ k < n, norm (P k) = bound)
    (rows : ∀ i < n, inv (P i) = i ∧ Prime (P i) ∧ norm (P i) ≤ bound ∧
      (i = 0 ∨ ∃ j < i, norm (P i - P j) ≤ s) ∧
      ∀ z : GaussianInt, Prime z → norm (P i - z) ≤ s → ∃ j < n, P j = z) :
    (component s).ncard = n ∧ IsGreatest (norm '' component s) bound := by
  have reach (i : ℕ) (hi : i < n) : P i ∈ component s := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,hp,_,h,_⟩ := rows i hi
      rcases h with rfl|⟨j,ji,near⟩
      · rw [h0]; exact Relation.ReflTransGen.refl
      have hj := ji.trans hi
      exact Relation.ReflTransGen.tail (ih j ji hj)
        ⟨(rows j hj).2.1, hp, (reverse _ _).trans_le near⟩
  have complete (z) (hz : z ∈ component s) : ∃ i < n, P i = z := by
    unfold component at hz
    rw [Set.mem_ofPred_eq] at hz
    induction hz with
    | refl => exact ⟨0,hn,h0⟩
    | tail _ h ih =>
      obtain ⟨i,hi,rfl⟩ := ih
      exact (rows i hi).2.2.2.2 _ h.2.1 h.2.2
  let f := fun i : Fin n => P i.val
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.ext (((rows i i.isLt).1.symm.trans (congrArg inv e)).trans (rows j j.isLt).1)
  constructor
  · have eq : component s = Set.range f := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := complete z hz
        exact ⟨⟨i,hi⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        exact reach i i.isLt
    rw [eq, Set.ncard_range_of_injective inj, Nat.card_fin]
  obtain ⟨k,hk,hb⟩ := hm
  refine ⟨⟨P k,reach k hk,hb⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi,rfl⟩ := complete z hz
  exact (rows i hi).2.2.1

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity1.Graph
