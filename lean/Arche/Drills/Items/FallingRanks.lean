import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.FallingRanks

/-!
Certificates for the drills of
`library/drills/dev.lin.rank.products.falling-ranks.yaml`.

`K` is any field, so the real and the rational numbers are among them. `finrank K U` is the dimension
of `U`, `U.map T` is `T(U)`, and `U ⊓ W` is the intersection. For a matrix `A` the map `v ↦ Av` is
`A.mulVecLin`; its range is the image of `A` and its `ker` the kernel of `A`.
-/

open Module Submodule Matrix

section General
variable {K : Type*} [Field K]

/-- On a subspace `U` a linear map loses as many dimensions as `U` shares with the kernel. -/
lemma loss {V Y : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [FiniteDimensional K V] (T : V →ₗ[K] Y) (U : Submodule K V) :
    finrank K (U.map T) + finrank K ↥(U ⊓ LinearMap.ker T) = finrank K U := by
  have h := (T.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← finrank_map_subtype_eq U (comap U.subtype (LinearMap.ker T)), map_comap_subtype]

/-- The image of `AB` is what `A` makes of the image of `B`, so `A` loses there the dimension that the
image of `B` shares with the kernel of `A`. -/
lemma loss_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) :
    (A * B).rank + finrank K ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin) =
      B.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, mulVecLin_mul, LinearMap.range_comp]
  exact loss _ _

/-- The dimension of the kernel is the number of columns minus the rank. -/
lemma rank_add_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = n := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rwa [finrank_range_mulVecLin, finrank_fin_fun] at this

/-- In the list of the ranks of the powers of a square matrix the drops never grow. -/
lemma drops {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    (A ^ (k + 1)).rank + (A ^ (k + 1)).rank ≤ (A ^ k).rank + (A ^ (k + 2)).rank := by
  have h1 := loss_mul A (A ^ k)
  have h2 := loss_mul A (A ^ (k + 1))
  rw [← pow_succ'] at h1 h2
  change (A ^ (k + 2)).rank + _ = _ at h2
  have hle : LinearMap.range (A ^ (k + 1)).mulVecLin ≤ LinearMap.range (A ^ k).mulVecLin := by
    rw [pow_succ, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h3 := finrank_mono (inf_le_inf_right (LinearMap.ker A.mulVecLin) hle)
  omega

/-- The rank of a sum is at most the sum of the ranks. -/
lemma rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  simp only [← finrank_range_mulVecLin]
  refine (finrank_mono ?_).trans (finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨v, rfl⟩
  rw [mulVecLin_add]
  exact add_mem (mem_sup_left ⟨v, rfl⟩) (mem_sup_right ⟨v, rfl⟩)

/-- `B` and `-B` have the same image and so the same rank. -/
lemma rank_neg' {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) : (-B).rank = B.rank := by
  have h : ∀ C : Matrix (Fin m) (Fin n) K, (-C).rank ≤ C.rank := fun C => by
    have := rank_mul_le_right (-1 : Matrix (Fin m) (Fin m) K) C
    rwa [Matrix.neg_mul, Matrix.one_mul] at this
  exact le_antisymm (h B) (by simpa using h (-B))

/-- Undo the change: `A = (A + B) + (-B)`. -/
lemma rank_le_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) K) :
    A.rank ≤ (A + B).rank + B.rank := by
  have := rank_add_le (A + B) (-B)
  rwa [rank_neg', add_neg_cancel_right] at this

/-- The matrix with `m` rows and `n` columns that sends the basis vector `e j` to the basis vector
`e i` if `f j = some i`, and to `0` if `f j = none`. -/
def send (K : Type*) [Field K] {m n : ℕ} (f : Fin n → Option (Fin m)) :
    Matrix (Fin m) (Fin n) K :=
  of fun i j => if f j = some i then 1 else 0

/-- Such a matrix sends each basis vector to a basis vector or to `0`. -/
lemma send_basis {m n : ℕ} (f : Fin n → Option (Fin m)) (j : Fin n) :
    send K f *ᵥ Pi.single j 1 = (f j).elim 0 fun i => Pi.single i 1 := by
  ext i
  rw [mulVec_single_one]
  rcases h : f j with _ | k
  · simp [send, h]
  · simp [send, h, Pi.single_apply, eq_comm]

/-- The product of two such matrices: first `g`, then `f`. -/
lemma send_mul {l m n : ℕ} (f : Fin m → Option (Fin l)) (g : Fin n → Option (Fin m)) :
    send K f * send K g = send K fun j => (g j).bind f := by
  ext i j
  rcases h : g j with _ | k
  · simp [send, Matrix.mul_apply, h]
  · simp [send, Matrix.mul_apply, h]

/-- The rank of such a matrix is the number of basis vectors that are reached. -/
lemma rank_send {m n : ℕ} (f : Fin n → Option (Fin m)) :
    (send K f).rank = (Finset.univ.filter fun i => ∃ j, f j = some i).card := by
  apply le_antisymm
  · apply rank_le_card_of_support_subset
    intro i hi
    by_contra h
    apply hi
    ext j
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, not_exists] at h
    simp [send, h j]
  · let s := Finset.univ.filter fun i => ∃ j, f j = some i
    have hs : ∀ i : s, ∃ j, f j = some i.1 := fun i => (Finset.mem_filter.1 i.2).2
    choose g hg using hs
    have h1 : (send K f).submatrix (Subtype.val : s → Fin m) g = 1 := by
      ext i j
      change (if f (g j) = some i.1 then (1 : K) else 0) = _
      rw [hg, Matrix.one_apply]
      simp only [Option.some.injEq, Subtype.coe_inj, eq_comm]
    have h2 := rank_submatrix_le (send K f) (Subtype.val : s → Fin m) g
    rwa [h1, rank_one, Fintype.card_coe] at h2

/-- The rank of a diagonal matrix is the number of the places `s` where its diagonal is not `0`. -/
lemma rank_diag {n : ℕ} (w : Fin n → K) (s : Finset (Fin n)) (h : ∀ i, w i ≠ 0 ↔ i ∈ s) :
    (diagonal w).rank = s.card := by
  classical
  rw [rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  simp [h]

end General

/-! ### What is lost on the way -/

/-- Drill `dev.lin.rank.products.falling-ranks/image-of-a-subspace`. Let `V` have dimension `6`. For
every linear map `T` on `V` whose kernel has dimension `2`, the least dimension of `T(U)` is `3` and the
greatest is `4`, for the subspaces `U` of dimension `5`, and both occur. So this holds for all `T`
together as well, and the second part says that there are such `T`. The last part is the explanation:
the dimension of `T(U)` is `5 - dim(U ∩ ker T)`, it is `3` exactly if the kernel lies in `U`, and `U`
and the kernel never meet in `0` alone. -/
theorem image_of_a_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 6) :
    (∀ {Y : Type*} [AddCommGroup Y] [Module K Y] (T : V →ₗ[K] Y),
      finrank K (LinearMap.ker T) = 2 →
      IsLeast {d | ∃ U : Submodule K V, finrank K U = 5 ∧ finrank K (U.map T) = d} 3 ∧
      IsGreatest {d | ∃ U : Submodule K V, finrank K U = 5 ∧ finrank K (U.map T) = d} 4 ∧
      ∀ U : Submodule K V, finrank K U = 5 →
        finrank K (U.map T) = 5 - finrank K ↥(U ⊓ LinearMap.ker T) ∧
        (finrank K (U.map T) = 3 ↔ LinearMap.ker T ≤ U) ∧ U ⊓ LinearMap.ker T ≠ ⊥) ∧
    ∃ T : V →ₗ[K] V, finrank K (LinearMap.ker T) = 2 := by
  have : FiniteDimensional K V := .of_finrank_pos (by omega)
  -- in every subspace of dimension at least `k` there is one of dimension `k`
  have sub : ∀ (W : Submodule K V) (k : ℕ), k ≤ finrank K W → ∃ X ≤ W, finrank K X = k := by
    intro W k hk
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
    refine ⟨(span K (Set.range f)).map W.subtype, map_subtype_le _ _, ?_⟩
    rw [finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]
  constructor
  · intro Y _ _ T hT
    obtain ⟨C, hC⟩ := (LinearMap.ker T).exists_isCompl
    have hc := finrank_add_eq_of_isCompl hC
    have key : ∀ U : Submodule K V, finrank K U = 5 →
        finrank K (U.map T) = 5 - finrank K ↥(U ⊓ LinearMap.ker T) ∧
        1 ≤ finrank K ↥(U ⊓ LinearMap.ker T) ∧ finrank K ↥(U ⊓ LinearMap.ker T) ≤ 2 := by
      intro U hU
      have h1 := loss T U
      have h2 := finrank_sup_add_finrank_inf_eq U (LinearMap.ker T)
      have h3 := (U ⊔ LinearMap.ker T).finrank_le
      have h4 := finrank_mono (inf_le_right : U ⊓ LinearMap.ker T ≤ LinearMap.ker T)
      omega
    have three : ∀ U : Submodule K V, finrank K U = 5 →
        (finrank K (U.map T) = 3 ↔ LinearMap.ker T ≤ U) := by
      intro U hU
      have := key U hU
      refine ⟨fun h => inf_eq_right.1 (eq_of_le_of_finrank_eq inf_le_right (by omega)), fun h => ?_⟩
      rw [inf_eq_right.2 h] at this
      omega
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun U hU => ⟨(key U hU).1, three U hU, fun h => ?_⟩⟩
    · obtain ⟨X, hX, hx⟩ := sub C 3 (by omega)
      have hU : finrank K ↥(LinearMap.ker T ⊔ X) = 5 := by
        have := finrank_sup_add_finrank_inf_eq (LinearMap.ker T) X
        rw [(hC.disjoint.mono_right hX).eq_bot, finrank_bot] at this
        omega
      exact ⟨_, hU, (three _ hU).2 le_sup_left⟩
    · rintro d ⟨U, hU, rfl⟩
      have := key U hU
      omega
    · obtain ⟨L, hL, hl⟩ := sub (LinearMap.ker T) 1 (by omega)
      have hU : finrank K ↥(L ⊔ C) = 5 := by
        have := finrank_sup_add_finrank_inf_eq L C
        rw [(hC.disjoint.mono_left hL).eq_bot, finrank_bot] at this
        omega
      refine ⟨_, hU, ?_⟩
      have h1 := finrank_sup_add_finrank_inf_eq (L ⊔ C) (LinearMap.ker T)
      have h2 : L ⊔ C ⊔ LinearMap.ker T = ⊤ :=
        top_unique (hC.symm.sup_eq_top.ge.trans (sup_le_sup_right le_sup_right _))
      rw [h2, finrank_top] at h1
      have := key _ hU
      omega
    · rintro d ⟨U, hU, rfl⟩
      have := key U hU
      omega
    · have := key U hU
      rw [h, finrank_bot] at this
      omega
  · obtain ⟨W, -, hW⟩ := sub ⊤ 2 (by rw [finrank_top]; omega)
    obtain ⟨C, hC⟩ := W.exists_isCompl
    exact ⟨C.subtype ∘ₗ C.projectionOnto W hC.symm, by
      rw [LinearMap.ker_comp_of_ker_eq_bot _ C.ker_subtype, ker_projectionOnto, hW]⟩

/-- `a`, `b`, `c` are the ranks of `A`, `A²`, `A³` for some rational matrix `A` with `6` rows and `6`
columns. -/
def Occurs (a b c : ℕ) : Prop :=
  ∃ A : Matrix (Fin 6) (Fin 6) ℚ, A.rank = a ∧ (A ^ 2).rank = b ∧ (A ^ 3).rank = c

/-- `a`, `b`, `c` occur already for a matrix that sends each basis vector to a basis vector or
to `0`. -/
def OccursOnBasis (a b c : ℕ) : Prop :=
  ∃ A : Matrix (Fin 6) (Fin 6) ℚ,
    (∀ j, A *ᵥ Pi.single j 1 = 0 ∨ ∃ i, A *ᵥ Pi.single j 1 = Pi.single i 1) ∧
    A.rank = a ∧ (A ^ 2).rank = b ∧ (A ^ 3).rank = c

/-- How a list is read off from the map on the basis vectors. -/
lemma occurs_send (f : Fin 6 → Option (Fin 6)) (a b c : ℕ)
    (ha : (Finset.univ.filter fun i => ∃ j, f j = some i).card = a)
    (hb : (Finset.univ.filter fun i => ∃ j, (f j).bind f = some i).card = b)
    (hc : (Finset.univ.filter fun i => ∃ j, ((f j).bind f).bind f = some i).card = c) :
    OccursOnBasis a b c := by
  refine ⟨send ℚ f, fun j => ?_, by rw [rank_send, ha], by rw [pow_two, send_mul, rank_send, hb],
    by rw [pow_succ', pow_two, send_mul, send_mul, rank_send, hc]⟩
  rw [send_basis]
  rcases f j with _ | i
  · exact .inl rfl
  · exact .inr ⟨i, rfl⟩

/-- Drill `dev.lin.rank.products.falling-ranks/lists-of-ranks`. The lists `4, 2, 0` and `3, 0, 0` and
`5, 4, 4` are the ranks of `A`, `A²`, `A³` for some rational matrix `A` with six rows and columns, and
`4, 3, 1` and `4, 1, 0` are not. The other parts are the explanation: the identity has rank `6`; the
drops from one power to the next never grow, for every square matrix over every field; the drops in
the five lists; and the three possible lists occur for matrices that send each basis vector to a basis
vector or to `0`. -/
theorem lists_of_ranks :
    (Occurs 4 2 0 ∧ ¬ Occurs 4 3 1 ∧ Occurs 3 0 0 ∧ Occurs 5 4 4 ∧ ¬ Occurs 4 1 0) ∧
    (1 : Matrix (Fin 6) (Fin 6) ℚ).rank = 6 ∧
    (∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : ℕ),
      (A ^ (k + 1)).rank ≤ (A ^ k).rank ∧
      (A ^ (k + 1)).rank - (A ^ (k + 2)).rank ≤ (A ^ k).rank - (A ^ (k + 1)).rank) ∧
    ((6 - 4, 4 - 2, 2 - 0) = (2, 2, 2) ∧ (6 - 4, 4 - 3, 3 - 1) = (2, 1, 2) ∧
      (6 - 3, 3 - 0, 0 - 0) = (3, 3, 0) ∧ (6 - 5, 5 - 4, 4 - 4) = (1, 1, 0) ∧
      (6 - 4, 4 - 1, 1 - 0) = (2, 3, 1)) ∧
    OccursOnBasis 4 2 0 ∧ OccursOnBasis 3 0 0 ∧ OccursOnBasis 5 4 4 := by
  have e1 : OccursOnBasis 4 2 0 :=
    occurs_send ![some 1, some 2, none, some 4, some 5, none] _ _ _
      (by decide) (by decide) (by decide)
  have e2 : OccursOnBasis 3 0 0 :=
    occurs_send ![some 1, none, some 3, none, some 5, none] _ _ _
      (by decide) (by decide) (by decide)
  have e3 : OccursOnBasis 5 4 4 :=
    occurs_send ![some 1, none, some 2, some 3, some 4, some 5] _ _ _
      (by decide) (by decide) (by decide)
  have weak : ∀ {a b c : ℕ}, OccursOnBasis a b c → Occurs a b c := fun ⟨A, _, h⟩ => ⟨A, h⟩
  have h6 : (1 : Matrix (Fin 6) (Fin 6) ℚ).rank = 6 := by rw [rank_one, Fintype.card_fin]
  refine ⟨⟨weak e1, ?_, weak e2, weak e3, ?_⟩, h6, fun A k => ⟨?_, ?_⟩, by decide, e1, e2, e3⟩
  · rintro ⟨A, h1, h2, h3⟩
    have : (A ^ 2).rank + (A ^ 2).rank ≤ (A ^ 1).rank + (A ^ 3).rank := drops A 1
    rw [pow_one] at this
    omega
  · rintro ⟨A, h1, h2, h3⟩
    have := drops A 0
    rw [pow_zero, zero_add, zero_add, pow_one] at this
    omega
  · rw [pow_succ]
    exact rank_mul_le_left _ _
  · have := drops A k
    omega

/-! ### Two factors -/

/-- Drill `dev.lin.rank.products.falling-ranks/bounds-for-a-product`. For `A` with `4` rows and `6`
columns of rank `3` and `B` with `6` rows and `5` columns of rank `5`, the least rank of `AB` is `2` and
the greatest is `3`, and both occur. The last part is the explanation: the rank of `AB` is at most that
of `A`; the kernel of `A` has dimension `3`; and what is lost of the `5` dimensions of the image of `B`
is what this image shares with the kernel of `A`, so at most `3`. -/
theorem bounds_for_a_product {K : Type*} [Field K] :
    IsLeast {r | ∃ (A : Matrix (Fin 4) (Fin 6) K) (B : Matrix (Fin 6) (Fin 5) K),
      A.rank = 3 ∧ B.rank = 5 ∧ (A * B).rank = r} 2 ∧
    IsGreatest {r | ∃ (A : Matrix (Fin 4) (Fin 6) K) (B : Matrix (Fin 6) (Fin 5) K),
      A.rank = 3 ∧ B.rank = 5 ∧ (A * B).rank = r} 3 ∧
    ∀ (A : Matrix (Fin 4) (Fin 6) K) (B : Matrix (Fin 6) (Fin 5) K), A.rank = 3 → B.rank = 5 →
      (A * B).rank ≤ A.rank ∧ finrank K (LinearMap.ker A.mulVecLin) = 3 ∧
      finrank K (LinearMap.range B.mulVecLin) = 5 ∧
      5 - (A * B).rank = finrank K ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin) ∧
      5 - (A * B).rank ≤ 3 := by
  have key : ∀ (A : Matrix (Fin 4) (Fin 6) K) (B : Matrix (Fin 6) (Fin 5) K),
      A.rank = 3 → B.rank = 5 →
      (A * B).rank ≤ A.rank ∧ finrank K (LinearMap.ker A.mulVecLin) = 3 ∧
      finrank K (LinearMap.range B.mulVecLin) = 5 ∧
      5 - (A * B).rank = finrank K ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin) ∧
      5 - (A * B).rank ≤ 3 := by
    intro A B hA hB
    have h1 := loss_mul A B
    have h2 := rank_add_ker A
    have h3 := finrank_mono (inf_le_right :
      LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    exact ⟨rank_mul_le_left _ _, by omega, by rw [finrank_range_mulVecLin, hB], by omega, by omega⟩
  let f : Fin 6 → Option (Fin 4) := ![some 0, some 1, some 2, none, none, none]
  refine ⟨⟨⟨send K f, send K ![some 3, some 4, some 5, some 0, some 1], ?_, ?_, ?_⟩, ?_⟩,
    ⟨⟨send K f, send K ![some 0, some 1, some 2, some 3, some 4], ?_, ?_, ?_⟩, ?_⟩, key⟩
  · rw [rank_send]; decide
  · rw [rank_send]; decide
  · rw [send_mul, rank_send]; decide
  · rintro r ⟨A, B, hA, hB, rfl⟩
    have := key A B hA hB
    omega
  · rw [rank_send]; decide
  · rw [rank_send]; decide
  · rw [send_mul, rank_send]; decide
  · rintro r ⟨A, B, hA, hB, rfl⟩
    have := key A B hA hB
    omega

/-- Drill `dev.lin.rank.products.falling-ranks/product-zero`. If `A` and `B` are square matrices with
`n` rows over a field and `AB = 0`, then the ranks of `A` and `B` add up to at most `n`. The other parts
are the explanation: the image of `B` lies in the kernel of `A`, and so the rank of `B` is at most
`n - rank A`. -/
theorem product_zero {K : Type*} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (h : A * B = 0) :
    A.rank + B.rank ≤ n ∧
    LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin ∧
    finrank K (LinearMap.ker A.mulVecLin) = n - A.rank ∧ B.rank ≤ n - A.rank := by
  have hle : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, h, mulVecLin_zero]
  have h1 := finrank_mono hle
  rw [finrank_range_mulVecLin] at h1
  have h2 := rank_add_ker A
  exact ⟨by omega, hle, by omega, by omega⟩

/-! ### Sums and small changes -/

/-- Drill `dev.lin.rank.products.falling-ranks/bounds-for-a-sum`. For matrices `A` of rank `5` and `B`
of rank `2` with ten rows and columns, the least rank of `A + B` is `3` and the greatest is `7`. Both
occur for matrices that have only zeros outside the diagonal, which is the last part. -/
theorem bounds_for_a_sum {K : Type*} [Field K] :
    IsLeast {r | ∃ A B : Matrix (Fin 10) (Fin 10) K,
      A.rank = 5 ∧ B.rank = 2 ∧ (A + B).rank = r} 3 ∧
    IsGreatest {r | ∃ A B : Matrix (Fin 10) (Fin 10) K,
      A.rank = 5 ∧ B.rank = 2 ∧ (A + B).rank = r} 7 ∧
    ∀ r ∈ ({3, 7} : Set ℕ), ∃ A B : Matrix (Fin 10) (Fin 10) K, A.IsDiag ∧ B.IsDiag ∧
      A.rank = 5 ∧ B.rank = 2 ∧ (A + B).rank = r := by
  have three : ∃ A B : Matrix (Fin 10) (Fin 10) K, A.IsDiag ∧ B.IsDiag ∧
      A.rank = 5 ∧ B.rank = 2 ∧ (A + B).rank = 3 := by
    refine ⟨diagonal ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0], diagonal ![-1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
      isDiag_diagonal _, isDiag_diagonal _, ?_, ?_, ?_⟩
    · rw [rank_diag _ {0, 1, 2, 3, 4} (by intro i; fin_cases i <;> simp)]; rfl
    · rw [rank_diag _ {0, 1} (by intro i; fin_cases i <;> simp)]; rfl
    · rw [diagonal_add, rank_diag _ {2, 3, 4} (by intro i; fin_cases i <;> simp)]; rfl
  have seven : ∃ A B : Matrix (Fin 10) (Fin 10) K, A.IsDiag ∧ B.IsDiag ∧
      A.rank = 5 ∧ B.rank = 2 ∧ (A + B).rank = 7 := by
    refine ⟨diagonal ![1, 1, 1, 1, 1, 0, 0, 0, 0, 0], diagonal ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0],
      isDiag_diagonal _, isDiag_diagonal _, ?_, ?_, ?_⟩
    · rw [rank_diag _ {0, 1, 2, 3, 4} (by intro i; fin_cases i <;> simp)]; rfl
    · rw [rank_diag _ {5, 6} (by intro i; fin_cases i <;> simp)]; rfl
    · rw [diagonal_add, rank_diag _ {0, 1, 2, 3, 4, 5, 6} (by intro i; fin_cases i <;> simp)]; rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨A, B, -, -, h⟩ := three
    exact ⟨A, B, h⟩
  · rintro r ⟨A, B, hA, hB, rfl⟩
    have := rank_le_add A B
    omega
  · obtain ⟨A, B, -, -, h⟩ := seven
    exact ⟨A, B, h⟩
  · rintro r ⟨A, B, hA, hB, rfl⟩
    have := rank_add_le A B
    omega
  · rintro r (rfl | rfl)
    exacts [three, seven]

/-- `B` comes from `A` by a change of a single entry. -/
def OneEntryChanged {K : Type*} {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ i j, B i j ≠ A i j ∧ ∀ k l, (k, l) ≠ (i, j) → B k l = A k l

/-- Drill `dev.lin.rank.products.falling-ranks/one-entry`. If one entry of an invertible matrix with
`n ≥ 2` rows and columns over a field is changed, the new matrix does not have rank `n - 2`. The other
parts are the explanation: the change adds a matrix with one entry other than `0`, which has rank `1`;
the new rank is `n` or `n - 1`; and for every field and every `n ≥ 2` both occur. -/
theorem one_entry {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (¬ ∃ A B : Matrix (Fin n) (Fin n) K, IsUnit A ∧ OneEntryChanged A B ∧ B.rank = n - 2) ∧
    (∀ A B : Matrix (Fin n) (Fin n) K, OneEntryChanged A B →
      ∃ i j, ∃ c : K, c ≠ 0 ∧ B = A + single i j c ∧ (single i j c).rank = 1) ∧
    (∀ A B : Matrix (Fin n) (Fin n) K, IsUnit A → OneEntryChanged A B →
      B.rank = n ∨ B.rank = n - 1) ∧
    (∃ A B : Matrix (Fin n) (Fin n) K, IsUnit A ∧ OneEntryChanged A B ∧ B.rank = n) ∧
    ∃ A B : Matrix (Fin n) (Fin n) K, IsUnit A ∧ OneEntryChanged A B ∧ B.rank = n - 1 := by
  have change : ∀ A B : Matrix (Fin n) (Fin n) K, OneEntryChanged A B →
      ∃ i j, ∃ c : K, c ≠ 0 ∧ B = A + single i j c ∧ (single i j c).rank = 1 := by
    rintro A B ⟨i, j, hij, h⟩
    have hc : B i j - A i j ≠ 0 := sub_ne_zero.2 hij
    refine ⟨i, j, B i j - A i j, hc, ?_, ?_⟩
    · ext k l
      by_cases hkl : (k, l) = (i, j)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkl
        simp
      · have : ¬ (i = k ∧ j = l) := fun e => hkl (by rw [e.1, e.2])
        rw [h k l hkl, Matrix.add_apply, single_apply, ite_eq_right this, add_zero]
    · apply le_antisymm
      · have e : single i j (B i j - A i j) =
            vecMulVec (Pi.single i (B i j - A i j)) (Pi.single j 1) := by
          ext k l
          simp [single, vecMulVec, ite_and, Pi.single_apply, eq_comm]
          split_ifs <;> rfl
        rw [e]
        exact rank_vecMulVec_le _ _
      · have h2 := rank_submatrix_le (single i j (B i j - A i j)) (fun _ : Fin 1 => i)
          (fun _ : Fin 1 => j)
        rwa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by simpa using hc)),
          Fintype.card_fin] at h2
  have two : ∀ A B : Matrix (Fin n) (Fin n) K, IsUnit A → OneEntryChanged A B →
      B.rank = n ∨ B.rank = n - 1 := by
    intro A B hA hAB
    obtain ⟨i, j, c, -, rfl, h1⟩ := change A B hAB
    have h2 := rank_le_add A (single i j c)
    rw [rank_of_isUnit A hA, Fintype.card_fin] at h2
    have h3 := (A + single i j c).rank_le_width
    omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  refine ⟨?_, change, two, ⟨1, transvection a b 1, isUnit_one, ⟨a, b, ?_, ?_⟩, ?_⟩,
    ⟨1, diagonal fun i => if i = a then 0 else 1, isUnit_one, ⟨a, a, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨A, B, hA, hAB, h⟩
    have := two A B hA hAB
    omega
  · simp [transvection, hab]
  · intro k l hkl
    have : ¬ (a = k ∧ b = l) := fun e => hkl (by rw [e.1, e.2])
    simp [transvection, this]
  · rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (by simp [det_transvection_of_ne _ _ hab])),
      Fintype.card_fin]
  · simp
  · intro k l hkl
    by_cases h : k = l
    · subst h
      have : k ≠ a := fun e => hkl (by rw [e])
      simp [this]
    · simp [h]
  · rw [rank_diag _ (Finset.univ.erase a) (by intro i; simp)]
    simp

end Arche.Drills.Items.FallingRanks
