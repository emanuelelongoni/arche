import Arche.Lessons.Actions.CommutingTorsors
import Arche.Lessons.LinearSystems.Rank

set_option autoImplicit false

namespace Arche.Developments.LinearSystems.Shared
open Matrix Module Arche.Pivots Arche.Lessons.LinearSystems.Reduction
  Arche.Lessons.LinearSystems.Rank Arche.Lessons.Actions.CommutingTorsors

/-!
Lemmas for the certificates of `dev.lin.systems.how-many-solutions`. A system with exactly one
solution has a trivial homogeneous system, and then no system with this matrix has two. The rank of `A`, compared with the numbers of rows and of
columns, says whether every right side is reached and whether solutions are unique. And there are
matrices of every size and every possible rank.
-/

variable {K : Type*} [Field K] {m n : ℕ}

/-- If `Av = b` has exactly one solution, then `Av = 0` has only the solution `0`: by
`grp.actions.eg-linear-equation-as-a-torsor` there are as many solutions as elements of `N`. -/
theorem homogeneous_trivial (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (h : ∃! v, A *ᵥ v = b) (k : Fin n → K) (hk : A *ᵥ k = 0) : k = 0 := by
  obtain ⟨v, hv, uniq⟩ := h
  have one : Subsingleton {x // A.mulVecLin x = b} :=
    ⟨fun x y => Subtype.ext ((uniq x.val x.property).trans (uniq y.val y.property).symm)⟩
  have : Subsingleton (LinearMap.ker A.mulVecLin) :=
    (atSolution A.mulVecLin b ⟨v, hv⟩).injective.subsingleton
  exact congrArg Subtype.val (Subsingleton.elim (⟨k, hk⟩ : LinearMap.ker A.mulVecLin) 0)

/-- If `Av = 0` has only the solution `0`, then no system `Av = c` has two solutions. -/
theorem at_most_one (A : Matrix (Fin m) (Fin n) K) (h : ∀ k, A *ᵥ k = 0 → k = 0)
    (c : Fin m → K) (u v : Fin n → K) (hu : A *ᵥ u = c) (hv : A *ᵥ v = c) : u = v := by
  have : Subsingleton (LinearMap.ker A.mulVecLin) :=
    ⟨fun x y => Subtype.ext ((h x.val x.property).trans (h y.val y.property).symm)⟩
  have : Subsingleton {x // A.mulVecLin x = c} :=
    (atSolution A.mulVecLin c ⟨u, hu⟩).symm.injective.subsingleton
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨u, hu⟩ : {x // A.mulVecLin x = c}) ⟨v, hv⟩)

/-- The rank is the dimension of the image. -/
theorem rank_eq (A : Matrix (Fin m) (Fin n) K) :
    finrank K (LinearMap.range A.mulVecLin) = A.rank :=
  A.finrank_range_mulVecLin

/-- `dim N = n - r`. -/
theorem nullity (A : Matrix (Fin m) (Fin n) K) :
    finrank K (LinearMap.ker A.mulVecLin) = n - A.rank := by
  obtain ⟨P, h⟩ := eliminate A
  rw [← rank_eq]
  exact (rankSteps A P h).2.1

theorem rank_le (A : Matrix (Fin m) (Fin n) K) : A.rank ≤ n := by
  obtain ⟨P, h⟩ := eliminate A
  rw [← rank_eq]
  exact (rankSteps A P h).2.2.2.1

/-- If the rank is the number of rows, every right side is reached. -/
theorem reached (A : Matrix (Fin m) (Fin n) K) (h : A.rank = m) (b : Fin m → K) :
    ∃ v, A *ᵥ v = b := by
  have top : LinearMap.range A.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((rank_eq A).trans (h.trans (Module.finrank_fin_fun K).symm))
  exact LinearMap.range_eq_top.mp top b

/-- If the rank is not the number of rows, some right side is not reached. -/
theorem missed (A : Matrix (Fin m) (Fin n) K) (h : A.rank ≠ m) : ∃ b, ¬ ∃ v, A *ᵥ v = b := by
  by_contra! all
  have top : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr all
  apply h
  rw [← rank_eq, top, finrank_top, Module.finrank_fin_fun]

/-- If the rank is the number of columns, no right side has two solutions. -/
theorem unique (A : Matrix (Fin m) (Fin n) K) (h : A.rank = n) (u v : Fin n → K)
    (e : A *ᵥ u = A *ᵥ v) : u = v := by
  have bot : LinearMap.ker A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (by rw [nullity, h, Nat.sub_self])
  exact LinearMap.ker_eq_bot.mp bot e

/-- If the rank is not the number of columns, every solution has another one beside it. -/
theorem another (A : Matrix (Fin m) (Fin n) K) (h : A.rank ≠ n) (u : Fin n → K) :
    ∃ v, v ≠ u ∧ A *ᵥ v = A *ᵥ u := by
  have ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun bot => by
    have := Submodule.finrank_eq_zero.mpr bot
    have := nullity A
    have := rank_le A
    omega
  obtain ⟨k, hk, k0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have hk' : A *ᵥ k = 0 := hk
  exact ⟨u + k, by simpa using k0, by rw [mulVec_add, hk', add_zero]⟩

/-- The `m` by `n` matrix with `s` ones on the diagonal and zeros elsewhere. -/
def ones (K : Type*) [Field K] (m n s : ℕ) : Matrix (Fin m) (Fin n) K :=
  fun i j => if i.val = j.val ∧ i.val < s then 1 else 0

theorem ones_reduced (s : ℕ) (hn : s ≤ n) : Reduced (ones K m n s) := by
  intro i
  by_cases hi : i.val < s
  · right
    refine ⟨⟨i.val, by omega⟩, fun a => ?_, fun b hb => ?_, fun a ha => ?_⟩
    · by_cases e : a = i
      · subst e
        simp [ones, hi]
      · have : a.val ≠ i.val := fun h => e (Fin.ext h)
        simp [ones, e, this]
    · have hb' : b.val < i.val := hb
      simp [ones, hb'.ne']
    · have ha' : a.val < i.val := ha
      exact ⟨⟨a.val, by omega⟩, ha', by simp [ones, ha'.trans hi]⟩
  · left
    intro j
    simp [ones, hi]

/-- For `s ≤ m` and `s ≤ n` this matrix has rank `s`. -/
theorem ones_rank (s : ℕ) (hm : s ≤ m) (hn : s ≤ n) : (ones K m n s).rank = s := by
  have red := ones_reduced (K := K) (m := m) s hn
  have count := (rankSteps (ones K m n s) 1 (by rwa [Units.val_one, Matrix.one_mul])).1
  rw [Units.val_one, Matrix.one_mul] at count
  have e : rows (ones K m n s) = Finset.univ.image (Fin.castLE hm) := by
    ext i
    simp only [rows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      by_contra out
      refine h fun j => ?_
      have : ¬ i.val < s := fun hi => out ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      simp [ones, this]
    · rintro ⟨a, rfl⟩ h
      have := h ⟨a.val, by omega⟩
      simp [ones] at this
  rw [e, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_univ,
    Fintype.card_fin] at count
  exact (rank_eq _).symm.trans count.symm

end Arche.Developments.LinearSystems.Shared
