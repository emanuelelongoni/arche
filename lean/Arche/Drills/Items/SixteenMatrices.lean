import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.SixteenMatrices

/-!
Certificates for the drills of `library/drills/dev.lin.rank.normal.sixteen-matrices.yaml`.

The rank of a linear map `T` is `finrank K (range T)`, the dimension of its image. The space `K^n` is
`Fin n → K`, and `!![a, b; c, d]` is the matrix with the rows `a, b` and `c, d`. Rows, columns and basis
vectors are counted from `0`. `LinearMap.toMatrix b c T` is the matrix of `T` in the bases `b` of the
source and `c` of the target.
-/

open Module Matrix LinearMap

/-! ### Choose good bases -/

/-- The map `T(x, y, z) = (x + y, 2x + 2y)` from `ℚ³` to `ℚ²`. -/
def sumMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun p := ![p 0 + p 1, 2 * p 0 + 2 * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring

/-- The list `v` can be used: it is a basis `b` of `ℚ³`, and there is a basis `c` of `ℚ²` such that the
map sends the first vector of `b` to the first of `c`, and the other two vectors of `b` to `0`. -/
def Usable (v : Fin 3 → Fin 3 → ℚ) : Prop :=
  ∃ (b : Basis (Fin 3) ℚ (Fin 3 → ℚ)) (c : Basis (Fin 2) ℚ (Fin 2 → ℚ)),
    (∀ i, b i = v i) ∧ sumMap (b 0) = c 0 ∧ sumMap (b 1) = 0 ∧ sumMap (b 2) = 0

lemma sumMap_eq_zero (p : Fin 3 → ℚ) : sumMap p = 0 ↔ p 0 + p 1 = 0 := by
  constructor
  · intro h
    simpa [sumMap] using congrFun h 0
  · intro h
    ext i
    fin_cases i
    · simpa [sumMap] using h
    · simp only [sumMap, coe_mk, AddHom.coe_mk]
      change 2 * p 0 + 2 * p 1 = 0
      linarith

/-- The criterion of the explanation: the last two vectors are a basis of the kernel, and the first one
lies outside the kernel. -/
lemma usable_iff (v : Fin 3 → Fin 3 → ℚ) :
    Usable v ↔ LinearIndependent ℚ ![v 1, v 2] ∧ Submodule.span ℚ {v 1, v 2} = ker sumMap ∧
      v 0 ∉ ker sumMap := by
  constructor
  · rintro ⟨b, c, hb, h0, h1, h2⟩
    have hv : LinearIndependent ℚ v := by
      have : (b : Fin 3 → Fin 3 → ℚ) = v := funext hb
      exact this ▸ b.linearIndependent
    rw [hb] at h0 h1 h2
    refine ⟨?_, le_antisymm ?_ ?_, ?_⟩
    · have := hv.comp ![1, 2] (by decide)
      convert this using 1
      ext i : 1
      fin_cases i <;> rfl
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact h1
      · exact h2
    · intro x hx
      have e := b.sum_repr x
      simp only [Fin.sum_univ_three, hb] at e
      have hx' : sumMap x = 0 := hx
      rw [← e, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h0, smul_zero, smul_zero,
        add_zero, add_zero] at hx'
      have r0 := (smul_eq_zero.1 hx').resolve_right (c.ne_zero 0)
      rw [r0, zero_smul, zero_add] at e
      exact Submodule.mem_span_pair.2 ⟨_, _, e⟩
    · intro h
      exact c.ne_zero 0 (h0 ▸ (h : sumMap (v 0) = 0))
  · rintro ⟨hi, hs, h0⟩
    have h1 : sumMap (v 1) = 0 := by
      have : v 1 ∈ ker sumMap := hs ▸ Submodule.subset_span (by simp)
      exact this
    have h2 : sumMap (v 2) = 0 := by
      have : v 2 ∈ ker sumMap := hs ▸ Submodule.subset_span (by simp)
      exact this
    have h0' : sumMap (v 0) ≠ 0 := h0
    have hv : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have e := congrArg sumMap hg
      rw [map_add, map_add, map_smul, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero,
        add_zero, map_zero] at e
      have g0 := (smul_eq_zero.1 e).resolve_right h0'
      rw [g0, zero_smul, zero_add] at hg
      have := LinearIndependent.pair_iff.1 hi _ _ hg
      intro i
      fin_cases i
      exacts [g0, this.1, this.2]
    have hw : LinearIndependent ℚ ![sumMap (v 0), ![0, 1]] := by
      have ha : v 0 0 + v 0 1 ≠ 0 := fun h => h0' ((sumMap_eq_zero _).2 h)
      rw [LinearIndependent.pair_iff]
      intro s t h
      have e0 : s * (v 0 0 + v 0 1) = 0 := by simpa [sumMap] using congrFun h 0
      have s0 := (mul_eq_zero.1 e0).resolve_right ha
      refine ⟨s0, ?_⟩
      simpa [sumMap, s0] using congrFun h 1
    classical
    refine ⟨basisOfPiSpaceOfLinearIndependent hv, basisOfPiSpaceOfLinearIndependent hw,
      fun i => by simp, by simp, by simpa using h1, by simpa using h2⟩

/-- Drill `dev.lin.rank.normal.sixteen-matrices/which-basis-of-the-source`. The first and the fourth
list can be used, and the second, the third and the last cannot. The other parts are the explanation:
the kernel, the criterion for every list, and what fails in the three wrong lists. -/
theorem which_basis_of_the_source :
    (Usable ![![1, 0, 0], ![1, -1, 0], ![0, 0, 1]] ∧
      ¬ Usable ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] ∧
      ¬ Usable ![![1, -1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
      Usable ![![0, 1, 0], ![0, 0, 1], ![1, -1, 0]] ∧
      ¬ Usable ![![1, 1, 0], ![1, -1, 0], ![2, -2, 0]]) ∧
    (∀ x y z : ℚ, sumMap ![x, y, z] = ![x + y, 2 * x + 2 * y]) ∧
    (∀ p, p ∈ ker sumMap ↔ p 0 + p 1 = 0) ∧
    (∀ v, Usable v ↔ LinearIndependent ℚ ![v 1, v 2] ∧
      Submodule.span ℚ {v 1, v 2} = ker sumMap ∧ v 0 ∉ ker sumMap) ∧
    sumMap ![0, 1, 0] ≠ 0 ∧ ![1, -1, 0] ∈ ker sumMap ∧
    ¬ LinearIndependent ℚ (![![1, 1, 0], ![1, -1, 0], ![2, -2, 0]] : Fin 3 → Fin 3 → ℚ) := by
  have hdep : ¬ LinearIndependent ℚ
      (![![1, 1, 0], ![1, -1, 0], ![2, -2, 0]] : Fin 3 → Fin 3 → ℚ) := by
    intro h
    have := Fintype.linearIndependent_iff.1 h ![0, 2, -1] (by
      rw [Fin.sum_univ_three]
      ext i; fin_cases i <;> norm_num) 1
    norm_num at this
  have h010 : sumMap ![0, 1, 0] ≠ 0 := by rw [Ne, sumMap_eq_zero]; norm_num
  have hk : (![1, -1, 0] : Fin 3 → ℚ) ∈ ker sumMap := by rw [mem_ker, sumMap_eq_zero]; norm_num
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x y z => rfl, fun p => by rw [mem_ker, sumMap_eq_zero],
    usable_iff, h010, hk, hdep⟩
  · rw [usable_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 2⟩
    · ext p
      rw [mem_ker, sumMap_eq_zero, Submodule.mem_span_pair]
      constructor
      · rintro ⟨s, t, rfl⟩
        simp
      · intro h
        refine ⟨p 0, p 2, ?_⟩
        ext i; fin_cases i <;> simp
        linarith
    · rw [mem_ker, sumMap_eq_zero]; norm_num
  · rintro ⟨b, c, hb, -, h1, -⟩
    rw [hb] at h1
    exact h010 h1
  · rw [usable_iff]
    exact fun h => h.2.2 hk
  · rw [usable_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [LinearIndependent.pair_iff]
      intro s t h
      exact ⟨by simpa using congrFun h 2, by simpa using congrFun h 0⟩
    · ext p
      rw [mem_ker, sumMap_eq_zero, Submodule.mem_span_pair]
      constructor
      · rintro ⟨s, t, rfl⟩
        simp
      · intro h
        refine ⟨p 2, p 0, ?_⟩
        ext i; fin_cases i <;> simp
        linarith
    · rw [mem_ker, sumMap_eq_zero]; norm_num
  · rintro ⟨b, c, hb, -⟩
    have : (b : Fin 3 → Fin 3 → ℚ) = _ := funext hb
    exact hdep (this ▸ b.linearIndependent)

section OnesAndZeros

variable {K V Y ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The matrix has only the entries `0` and `1`, and at most one `1` in each row and each column. -/
def OneInEach (M : Matrix κ ι K) : Prop :=
  (∀ i j, M i j = 0 ∨ M i j = 1) ∧
    (∀ i j j', M i j = 1 → M i j' = 1 → j = j') ∧ (∀ i i' j, M i j = 1 → M i' j = 1 → i = i')

/-- A column with a `1` in the row `i` belongs to a basis vector that is sent to `c i`. -/
lemma image_of_one [DecidableEq κ] (b : Basis ι K V) (c : Basis κ K Y) (T : V →ₗ[K] Y)
    (h : OneInEach (LinearMap.toMatrix b c T)) {i : κ} {j : ι}
    (hij : LinearMap.toMatrix b c T i j = 1) : T (b j) = c i := by
  apply c.repr.injective
  ext k
  rw [← LinearMap.toMatrix_apply, c.repr_self, Finsupp.single_apply]
  split_ifs with hk
  · subst hk
    exact hij
  · exact (h.1 k j).resolve_right fun hkj => hk (h.2.2 _ _ _ hkj hij)

/-- The number of ones is the rank. -/
lemma card_ones (b : Basis ι K V) (c : Basis κ K Y) (T : V →ₗ[K] Y)
    (h : OneInEach (LinearMap.toMatrix b c T)) :
    Nat.card {p : κ × ι // LinearMap.toMatrix b c T p.1 p.2 = 1} = finrank K (range T) := by
  classical
  let f : {p : κ × ι // LinearMap.toMatrix b c T p.1 p.2 = 1} → κ := fun p => p.1.1
  have hf : Function.Injective f := by
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hq⟩ (e : i = i')
    subst e
    have : j = j' := h.2.1 _ _ _ hp hq
    subst this
    rfl
  have hr : range T = Submodule.span K (Set.range (c ∘ f)) := by
    rw [range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : ∃ i, LinearMap.toMatrix b c T i j = 1
      · obtain ⟨i, hi⟩ := hj
        exact Submodule.subset_span ⟨⟨(i, j), hi⟩, (image_of_one b c T h hi).symm⟩
      · have : T (b j) = 0 := by
          apply c.repr.injective
          ext k
          rw [← LinearMap.toMatrix_apply, map_zero]
          exact (h.1 k j).resolve_right fun hkj => hj ⟨k, hkj⟩
        simp [this]
    · rw [Submodule.span_le]
      rintro _ ⟨⟨⟨i, j⟩, hp⟩, rfl⟩
      exact Submodule.subset_span ⟨j, image_of_one b c T h hp⟩
  rw [hr, finrank_span_eq_card (c.linearIndependent.comp f hf), Nat.card_eq_fintype_card]

end OnesAndZeros

/-- Drill `dev.lin.rank.normal.sixteen-matrices/ones-and-zeros`, over every field. For every such map and
all bases for which the matrix has the form of the drill, `3` entries are `1` and `32` are `0`. The rank
is `3` and there are `35` entries. A column with a `1` in the row `i` belongs to a basis vector that is
sent to `c i`, and two such columns have different rows. The last part shows that every such map has
bases of this kind. -/
theorem ones_and_zeros {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y]
    [Module K Y] (hV : finrank K V = 7) (hY : finrank K Y = 5) (T : V →ₗ[K] Y)
    (hT : finrank K (ker T) = 4) :
    (∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K Y),
      OneInEach (LinearMap.toMatrix b c T) →
      Nat.card {p : κ × ι // LinearMap.toMatrix b c T p.1 p.2 = 1} = 3 ∧
      Nat.card {p : κ × ι // LinearMap.toMatrix b c T p.1 p.2 = 0} = 32 ∧
      Nat.card (κ × ι) = 35 ∧
      (∀ i j, LinearMap.toMatrix b c T i j = 1 → T (b j) = c i) ∧
      (∀ i j j', LinearMap.toMatrix b c T i j = 1 → LinearMap.toMatrix b c T i j' = 1 → j = j')) ∧
    finrank K (range T) = 3 ∧
    ∃ (b : Basis (Fin 7) K V) (c : Basis (Fin 5) K Y), OneInEach (LinearMap.toMatrix b c T) := by
  have : FiniteDimensional K V := finite_of_finrank_pos (by omega)
  have : FiniteDimensional K Y := finite_of_finrank_pos (by omega)
  have hr : finrank K (range T) = 3 := by
    have := T.finrank_range_add_finrank_ker
    omega
  refine ⟨?_, hr, ?_⟩
  · intro ι κ _ _ _ b c h
    classical
    have h1 := card_ones b c T h
    rw [hr] at h1
    have ht : Nat.card (κ × ι) = 35 := by
      rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← finrank_eq_card_basis b, ← finrank_eq_card_basis c, hV, hY]
    refine ⟨h1, ?_, ht, fun i j => image_of_one b c T h, h.2.1⟩
    have e : ∀ p : κ × ι, LinearMap.toMatrix b c T p.1 p.2 = 0 ↔
        ¬ LinearMap.toMatrix b c T p.1 p.2 = 1 := fun p =>
      ⟨fun h0 h1 => zero_ne_one (h0.symm.trans h1), (h.1 p.1 p.2).resolve_right⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ht, h1]
  · obtain ⟨C, hC⟩ := Submodule.exists_isCompl (ker T)
    obtain ⟨D, hD⟩ := Submodule.exists_isCompl (range T)
    let e := T.kerComplementEquivRange hC.symm
    have hDd : finrank K D = 2 := by
      have := Submodule.finrank_add_eq_of_isCompl hD
      omega
    let r : Basis (Fin 3) K (range T) := finBasisOfFinrankEq K _ hr
    let b' : Basis (Fin 3 ⊕ Fin 4) K V := ((r.map e.symm).prod (finBasisOfFinrankEq K _ hT)).map
      (Submodule.prodEquivOfIsCompl C (ker T) hC.symm)
    let c' : Basis (Fin 3 ⊕ Fin 2) K Y := (r.prod (finBasisOfFinrankEq K _ hDd)).map
      (Submodule.prodEquivOfIsCompl (range T) D hD)
    have hl : ∀ i, T (b' (Sum.inl i)) = c' (Sum.inl i) := by
      intro i
      have : ((e (e.symm (r i)) : range T) : Y) = r i := by rw [e.apply_symm_apply]
      simpa [b', c', e] using this
    have hz : ∀ i, T (b' (Sum.inr i)) = 0 := by
      intro i
      simp [b']
    refine ⟨b'.reindex finSumFinEquiv, c'.reindex finSumFinEquiv, ?_⟩
    have ent : ∀ i j, LinearMap.toMatrix (b'.reindex finSumFinEquiv) (c'.reindex finSumFinEquiv) T
        (finSumFinEquiv i) (finSumFinEquiv j) =
        if ∃ k, i = Sum.inl k ∧ j = Sum.inl k then 1 else 0 := by
      intro i j
      rw [LinearMap.toMatrix_apply]
      simp only [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.repr_reindex,
        Finsupp.equivMapDomain_apply]
      rcases j with j | j
      · rw [hl, c'.repr_self, Finsupp.single_apply]
        congr 1
        simp only [Sum.inl.injEq, exists_eq_right']
      · simp [hz]
    have key : ∀ i j, LinearMap.toMatrix (b'.reindex finSumFinEquiv) (c'.reindex finSumFinEquiv) T
        (finSumFinEquiv i) (finSumFinEquiv j) = 1 ↔ ∃ k, i = Sum.inl k ∧ j = Sum.inl k := by
      intro i j
      rw [ent]
      split_ifs with h <;> simp [h]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective i
      obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective j
      rw [ent]
      split_ifs <;> simp
    · intro i j j' h h'
      obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective i
      obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective j
      obtain ⟨j', rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective j'
      obtain ⟨k, rfl, rfl⟩ := (key _ _).1 h
      obtain ⟨l, hk, rfl⟩ := (key _ _).1 h'
      exact congrArg finSumFinEquiv (congrArg Sum.inl (Sum.inl.inj hk))
    · intro i i' j h h'
      obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective i
      obtain ⟨i', rfl⟩ := (finSumFinEquiv (m := 3) (n := 2)).surjective i'
      obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := 3) (n := 4)).surjective j
      obtain ⟨k, rfl, rfl⟩ := (key _ _).1 h
      obtain ⟨l, rfl, hk⟩ := (key _ _).1 h'
      exact congrArg finSumFinEquiv (congrArg Sum.inl (Sum.inl.inj hk))

/-! ### Classes of matrices -/

/-- One row operation: two rows are exchanged, or a row is multiplied by a number that is not `0`, or a
multiple of one row is added to another row. -/
def RowStep (A B : Matrix (Fin 2) (Fin 2) ℚ) : Prop :=
  (∃ i j, B = A.submatrix (Equiv.swap i j) id) ∨
  (∃ (i : Fin 2) (t : ℚ), t ≠ 0 ∧ B = A.updateRow i (t • A i)) ∨
  (∃ (i j : Fin 2) (t : ℚ), i ≠ j ∧ B = A.updateRow i (A i + t • A j))

/-- One row operation or one column operation. A column operation is a row operation on the transposed
matrix. -/
def Step (A B : Matrix (Fin 2) (Fin 2) ℚ) : Prop := RowStep A B ∨ RowStep Aᵀ Bᵀ

/-- From `A` one can reach `B` by finitely many row and column operations, in any order. -/
def Reach : Matrix (Fin 2) (Fin 2) ℚ → Matrix (Fin 2) (Fin 2) ℚ → Prop :=
  Relation.ReflTransGen Step

lemma rowStep_mul {A B : Matrix (Fin 2) (Fin 2) ℚ} (h : RowStep A B) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℚ, IsUnit P.det ∧ B = P * A := by
  rcases h with ⟨i, j, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨i, j, t, hij, rfl⟩
  · refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ).submatrix (Equiv.swap i j) id, ?_, ?_⟩
    · rw [det_permute, det_one, mul_one]
      exact (Units.isUnit _).map (Int.castRingHom ℚ)
    · ext k l
      simp [Matrix.mul_apply, Matrix.one_apply]
  · refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ).updateRow i (t • (1 : Matrix (Fin 2) (Fin 2) ℚ) i),
      ?_, ?_⟩
    · fin_cases i <;> simpa [det_fin_two, updateRow_apply, Matrix.one_apply] using ht
    · ext k l
      fin_cases i <;> fin_cases k <;>
        simp [Matrix.mul_apply, updateRow_apply, Matrix.one_apply]
  · refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ).updateRow i
      ((1 : Matrix (Fin 2) (Fin 2) ℚ) i + t • (1 : Matrix (Fin 2) (Fin 2) ℚ) j), ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [det_fin_two, updateRow_apply, Matrix.one_apply] at hij ⊢
    · ext k l
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, updateRow_apply, Matrix.one_apply] at hij ⊢
      ring

lemma Step.rank_eq {A B : Matrix (Fin 2) (Fin 2) ℚ} (h : Step A B) : A.rank = B.rank := by
  rcases h with h | h
  · obtain ⟨P, hP, rfl⟩ := rowStep_mul h
    exact (rank_mul_eq_right_of_isUnit_det P A hP).symm
  · obtain ⟨P, hP, e⟩ := rowStep_mul h
    rw [← rank_transpose A, ← rank_transpose B, e]
    exact (rank_mul_eq_right_of_isUnit_det P _ hP).symm

lemma Reach.rank_eq {A B : Matrix (Fin 2) (Fin 2) ℚ} (h : Reach A B) : A.rank = B.rank := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.rank_eq

section Ranks
variable {K : Type*} [Field K]

lemma rank_eq_two_iff (A : Matrix (Fin 2) (Fin 2) K) : A.rank = 2 ↔ A.det ≠ 0 := by
  constructor
  · intro h
    have hs := mulVec_surjective_iff_rank_eq_card.2 (h.trans (Fintype.card_fin 2).symm)
    exact ((isUnit_iff_isUnit_det A).1 (mulVec_surjective_iff_isUnit.1 hs)).ne_zero
  · intro h
    simpa using rank_of_det_ne_zero h

lemma rank_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) K) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [← finrank_range_mulVecLin, Submodule.finrank_eq_zero, range_eq_bot] at h
    exact Matrix.toLin'.injective (by rw [Matrix.toLin'_apply', h, map_zero])
  · rintro rfl
    exact rank_zero

lemma rank_eq_one_iff (A : Matrix (Fin 2) (Fin 2) K) : A.rank = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
  have h2 : A.rank ≤ 2 := A.rank_le_width
  have a := rank_eq_two_iff A
  have b := rank_eq_zero_iff A
  constructor
  · intro h
    exact ⟨fun h0 => by have := b.2 h0; omega, by_contra fun h0 => by have := a.2 h0; omega⟩
  · rintro ⟨h0, h1⟩
    have : A.rank ≠ 0 := fun h => h0 (b.1 h)
    have : A.rank ≠ 2 := fun h => a.1 h h1
    omega

end Ranks

/-- A matrix with a first entry that is not `0` and with determinant `0` becomes `1, 0; 0, 0`. -/
lemma clear {a b c d : ℚ} (ha : a ≠ 0) (h : a * d - b * c = 0) :
    Reach !![a, b; c, d] !![1, 0; 0, 0] := by
  have s1 : Step !![a, b; c, d] !![1, b / a; c, d] := by
    refine Or.inl (Or.inr (Or.inl ⟨0, a⁻¹, inv_ne_zero ha, ?_⟩))
    ext i j; fin_cases i <;> fin_cases j <;> simp [updateRow_apply, ha]; ring
  have s2 : Step !![1, b / a; c, d] !![1, b / a; 0, 0] := by
    refine Or.inl (Or.inr (Or.inr ⟨1, 0, -c, by decide, ?_⟩))
    ext i j; fin_cases i <;> fin_cases j <;> simp [updateRow_apply]
    field_simp
    linarith
  have s3 : Step !![1, b / a; 0, 0] !![1, 0; 0, 0] := by
    refine Or.inr (Or.inr (Or.inr ⟨1, 0, -(b / a), by decide, ?_⟩))
    ext i j; fin_cases i <;> fin_cases j <;> simp [updateRow_apply]
  exact ((Relation.ReflTransGen.single s1).tail s2).tail s3

/-- Every matrix of rank `1` with two rows and two columns becomes `1, 0; 0, 0`. -/
lemma reach_normal {A : Matrix (Fin 2) (Fin 2) ℚ} (h : A.rank = 1) :
    Reach A !![1, 0; 0, 0] := by
  obtain ⟨h0, hd⟩ := (rank_eq_one_iff A).1 h
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = !![a, b; c, d] := ⟨_, _, _, _, eta_fin_two A⟩
  rw [det_fin_two_of] at hd
  have rows : ∀ a b c d : ℚ, Step !![a, b; c, d] !![c, d; a, b] := by
    intro a b c d
    refine Or.inl (Or.inl ⟨0, 1, ?_⟩)
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have cols : ∀ a b c d : ℚ, Step !![a, b; c, d] !![b, a; d, c] := by
    intro a b c d
    refine Or.inr (Or.inl ⟨0, 1, ?_⟩)
    ext i j; fin_cases i <;> fin_cases j <;> simp
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · by_cases hc : c = 0
      · have hd' : d ≠ 0 := by
          rintro rfl
          apply h0
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]
        exact ((clear hd' (by linarith)).head (cols _ _ _ _)).head (rows _ _ _ _)
      · exact (clear hc (by linarith)).head (rows _ _ _ _)
    · exact (clear hb (by linarith)).head (cols _ _ _ _)
  · exact clear ha hd

/-- The matrix with the rows `1, 2` and `3, 6`. -/
def goal : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 6]

lemma rank_goal : goal.rank = 1 := by
  rw [rank_eq_one_iff]
  refine ⟨fun h => ?_, by norm_num [goal, det_fin_two_of]⟩
  simpa [goal] using congrFun (congrFun h 0) 0

/-- From a matrix one reaches `1, 2; 3, 6` exactly if it has rank `1`. -/
lemma reach_goal_iff (A : Matrix (Fin 2) (Fin 2) ℚ) : Reach A goal ↔ A.rank = 1 := by
  refine ⟨fun h => h.rank_eq.trans rank_goal, fun h => ?_⟩
  have s1 : Step !![1, 0; 0, 0] !![1, 0; 3, 0] := by
    refine Or.inl (Or.inr (Or.inr ⟨1, 0, 3, by decide, ?_⟩))
    ext i j; fin_cases i <;> fin_cases j <;> simp [updateRow_apply]
  have s2 : Step !![1, 0; 3, 0] goal := by
    refine Or.inr (Or.inr (Or.inr ⟨1, 0, 2, by decide, ?_⟩))
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [updateRow_apply, goal]
  exact ((reach_normal h).tail s1).tail s2

/-- Drill `dev.lin.rank.normal.sixteen-matrices/same-class`. The second and the fourth matrix can be
turned into `1, 2; 3, 6` by row and column operations, and the first, the third and the last cannot. In
general one reaches it exactly from the matrices of rank `1`. The ranks are those of the explanation. -/
theorem same_class :
    (¬ Reach !![1, 0; 0, 1] goal ∧ Reach !![0, 0; 0, 5] goal ∧ ¬ Reach !![0, 0; 0, 0] goal ∧
      Reach !![2, 2; 2, 2] goal ∧ ¬ Reach !![1, 1; 1, 2] goal) ∧
    (∀ A, Reach A goal ↔ A.rank = 1) ∧
    (goal 1 = (3 : ℚ) • goal 0 ∧ goal.rank = 1) ∧
    ((!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 ∧
      (!![0, 0; 0, 5] : Matrix (Fin 2) (Fin 2) ℚ).rank = 1 ∧
      (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).rank = 0 ∧
      (!![2, 2; 2, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 1 ∧
      (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2) := by
  have r0 : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
    rw [rank_eq_two_iff, det_fin_two_of]; norm_num
  have r1 : (!![0, 0; 0, 5] : Matrix (Fin 2) (Fin 2) ℚ).rank = 1 := by
    rw [rank_eq_one_iff, det_fin_two_of]
    exact ⟨fun h => by simpa using congrFun (congrFun h 1) 1, by norm_num⟩
  have r2 : (!![0, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).rank = 0 := by
    rw [rank_eq_zero_iff]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have r3 : (!![2, 2; 2, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 1 := by
    rw [rank_eq_one_iff, det_fin_two_of]
    exact ⟨fun h => by simpa using congrFun (congrFun h 1) 1, by norm_num⟩
  have r4 : (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
    rw [rank_eq_two_iff, det_fin_two_of]; norm_num
  refine ⟨?_, reach_goal_iff, ⟨?_, rank_goal⟩, r0, r1, r2, r3, r4⟩
  · simp only [reach_goal_iff, r0, r1, r2, r3, r4]
    norm_num
  · ext j; fin_cases j <;> norm_num [goal]

/-- Drill `dev.lin.rank.normal.sixteen-matrices/three-elements`, for every field with three elements. Of
the `81` matrices `48` have rank `2`, `32` have rank `1` and one has rank `0`. The other parts are the
explanation: there are `8` columns that are not `0`, each has `3` multiples, `6` columns are not multiples
of it, and a matrix has rank `2` exactly if the first column is not `0` and the second is not a multiple
of the first. -/
theorem three_elements {K : Type*} [Field K] (hK : Nat.card K = 3) :
    (Nat.card (Matrix (Fin 2) (Fin 2) K) = 81 ∧
      Nat.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 2} = 48 ∧
      Nat.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 1} = 32 ∧
      Nat.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 0} = 1) ∧
    Nat.card {u : Fin 2 → K // u ≠ 0} = 8 ∧
    (∀ u : Fin 2 → K, u ≠ 0 →
      Nat.card {w : Fin 2 → K // ∃ t : K, w = t • u} = 3 ∧
      Nat.card {w : Fin 2 → K // ¬ ∃ t : K, w = t • u} = 6) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) K, A.rank = 2 ↔ A.col 0 ≠ 0 ∧ ¬ ∃ t : K, A.col 1 = t • A.col 0) := by
  classical
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  have hq : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hK]
  have hv : Fintype.card (Fin 2 → K) = 9 := by simp [hq]
  have hall : Fintype.card (Matrix (Fin 2) (Fin 2) K) = 81 := by
    change Fintype.card (Fin 2 → Fin 2 → K) = 81
    simp [hq]
  have h2 : Fintype.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 2} = 48 := by
    have e : GL (Fin 2) K ≃ {A : Matrix (Fin 2) (Fin 2) K // A.rank = 2} :=
      Equiv.ofBijective (fun g => ⟨g.val, by simpa using rank_unit g⟩)
        ⟨fun g h e => Units.ext (congrArg Subtype.val e), fun A => by
          have hu : IsUnit A.val :=
            (Matrix.isUnit_iff_isUnit_det _).2 (((rank_eq_two_iff _).1 A.2).isUnit)
          exact ⟨hu.unit, Subtype.ext hu.unit_spec⟩⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr e, card_GL_field, hq, Fin.prod_univ_two]
    rfl
  have h0 : Fintype.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 0} = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight rank_eq_zero_iff), Fintype.card_subtype_eq]
  have h1 : Fintype.card {A : Matrix (Fin 2) (Fin 2) K // A.rank = 1} = 32 := by
    rw [Fintype.card_subtype] at h0 h2 ⊢
    have hs := Finset.card_eq_sum_card_fiberwise (f := fun A : Matrix (Fin 2) (Fin 2) K => A.rank)
      (s := Finset.univ) (t := Finset.range 3) (fun A _ => by
        have : A.rank ≤ 2 := A.rank_le_width
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
    rw [Finset.card_univ, hall] at hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
    omega
  refine ⟨?_, ?_, fun u hu => ?_, fun A => ?_⟩
  · simp only [Nat.card_eq_fintype_card]
    exact ⟨hall, h2, h1, h0⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hv, Fintype.card_subtype_eq]
  · have h3 : Fintype.card {w : Fin 2 → K // ∃ t : K, w = t • u} = 3 := by
      rw [← hq]
      refine (Fintype.card_congr (Equiv.ofBijective (fun t : K => ⟨t • u, t, rfl⟩) ⟨?_, ?_⟩)).symm
      · intro s t e
        exact smul_left_injective K hu (congrArg Subtype.val e)
      · rintro ⟨_, t, rfl⟩
        exact ⟨t, rfl⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hv, h3]
    exact ⟨rfl, rfl⟩
  · rw [rank_eq_two_iff, det_fin_two]
    constructor
    · refine fun h => ⟨fun h0 => h ?_, ?_⟩
      · have a : A 0 0 = 0 := congrFun h0 0
        have b : A 1 0 = 0 := congrFun h0 1
        rw [a, b]; ring
      · rintro ⟨t, ht⟩
        have a : A 0 1 = t * A 0 0 := congrFun ht 0
        have b : A 1 1 = t * A 1 0 := congrFun ht 1
        apply h
        rw [a, b]; ring
    · rintro ⟨h0, h1⟩ h
      by_cases a : A 0 0 = 0
      · have b : A 1 0 ≠ 0 := by
          intro b
          apply h0
          ext i; fin_cases i
          exacts [a, b]
        have c : A 0 1 = 0 := by
          rw [a, zero_mul, zero_sub, neg_eq_zero] at h
          exact (mul_eq_zero.1 h).resolve_right b
        refine h1 ⟨A 1 1 / A 1 0, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.col, a, c]
        · simp [Matrix.col, b]
      · refine h1 ⟨A 0 1 / A 0 0, ?_⟩
        ext i; fin_cases i
        · simp [Matrix.col, a]
        · simp only [Matrix.col, transpose_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one]
          field_simp
          linear_combination h

/-! ### One space, one basis -/

/-- The first two vectors of a basis of four vectors span a space of dimension `2`. -/
lemma finrank_first_two {V : Type*} [AddCommGroup V] [Module ℝ V] (b : Basis (Fin 4) ℝ V) :
    finrank ℝ (Submodule.span ℝ {b 0, b 1}) = 2 := by
  have h := finrank_span_eq_card (b.linearIndependent.comp ![0, 1] (by decide))
  have e : Set.range (⇑b ∘ ![0, 1]) = {b 0, b 1} := by
    rw [Set.range_comp, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty]
    simp [Set.image_insert_eq, Set.pair_comm]
  rwa [e, Fintype.card_fin] at h

/-- Drill `dev.lin.rank.normal.sixteen-matrices/rank-of-the-square`. In every real vector space of
dimension `4`, among the ranks of `T ∘ T` for all `T` of rank `2` the smallest is `0` and the greatest is
`2`. The other parts are the explanation: the image of `T ∘ T` lies in the image of `T`, and for every
basis the two maps described there exist, have rank `2`, and have squares of rank `2` and `0`. -/
theorem rank_of_the_square {V : Type*} [AddCommGroup V] [Module ℝ V] (hV : finrank ℝ V = 4) :
    (IsLeast {r | ∃ T : V →ₗ[ℝ] V, finrank ℝ (range T) = 2 ∧ finrank ℝ (range (T ∘ₗ T)) = r} 0 ∧
      IsGreatest {r | ∃ T : V →ₗ[ℝ] V, finrank ℝ (range T) = 2 ∧
        finrank ℝ (range (T ∘ₗ T)) = r} 2) ∧
    (∀ T : V →ₗ[ℝ] V, range (T ∘ₗ T) ≤ range T) ∧
    (∀ b : Basis (Fin 4) ℝ V,
      (∃ T : V →ₗ[ℝ] V, T (b 0) = b 0 ∧ T (b 1) = b 1 ∧ T (b 2) = 0 ∧ T (b 3) = 0) ∧
      (∃ T : V →ₗ[ℝ] V, T (b 2) = b 0 ∧ T (b 3) = b 1 ∧ T (b 0) = 0 ∧ T (b 1) = 0) ∧
      (∀ T : V →ₗ[ℝ] V, T (b 0) = b 0 → T (b 1) = b 1 → T (b 2) = 0 → T (b 3) = 0 →
        finrank ℝ (range T) = 2 ∧ finrank ℝ (range (T ∘ₗ T)) = 2) ∧
      (∀ T : V →ₗ[ℝ] V, T (b 2) = b 0 → T (b 3) = b 1 → T (b 0) = 0 → T (b 1) = 0 →
        finrank ℝ (range T) = 2 ∧ finrank ℝ (range (T ∘ₗ T)) = 0)) := by
  have : FiniteDimensional ℝ V := finite_of_finrank_pos (by omega)
  have hle : ∀ T : V →ₗ[ℝ] V, range (T ∘ₗ T) ≤ range T := fun T => range_comp_le_range T T
  have hrange : ∀ (b : Basis (Fin 4) ℝ V) (T : V →ₗ[ℝ] V),
      range T = Submodule.span ℝ {T (b 0), T (b 1), T (b 2), T (b 3)} := by
    intro b T
    rw [range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have keep : ∀ (b : Basis (Fin 4) ℝ V) (T : V →ₗ[ℝ] V), T (b 0) = b 0 → T (b 1) = b 1 →
      T (b 2) = 0 → T (b 3) = 0 →
      finrank ℝ (range T) = 2 ∧ finrank ℝ (range (T ∘ₗ T)) = 2 := by
    intro b T h0 h1 h2 h3
    have hs : Submodule.span ℝ {b 0, b 1, (0 : V), 0} = Submodule.span ℝ {b 0, b 1} := by
      rw [show ({b 0, b 1, 0, 0} : Set V) = insert 0 {b 0, b 1} by ext x; simp; tauto,
        Submodule.span_insert_zero]
    constructor
    · rw [hrange b, h0, h1, h2, h3, hs, finrank_first_two]
    · rw [hrange b]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        h0, h1, h2, h3, h0, h1, map_zero T, hs, finrank_first_two]
  have shift : ∀ (b : Basis (Fin 4) ℝ V) (T : V →ₗ[ℝ] V), T (b 2) = b 0 → T (b 3) = b 1 →
      T (b 0) = 0 → T (b 1) = 0 →
      finrank ℝ (range T) = 2 ∧ finrank ℝ (range (T ∘ₗ T)) = 0 := by
    intro b T h2 h3 h0 h1
    constructor
    · rw [hrange b, h0, h1, h2, h3, Submodule.span_insert_zero, Submodule.span_insert_zero,
        finrank_first_two]
    · rw [hrange b]
      simp [LinearMap.comp_apply, h0, h1, h2, h3]
  have exK : ∀ b : Basis (Fin 4) ℝ V,
      ∃ T : V →ₗ[ℝ] V, T (b 0) = b 0 ∧ T (b 1) = b 1 ∧ T (b 2) = 0 ∧ T (b 3) = 0 := fun b =>
    ⟨b.constr ℝ ![b 0, b 1, 0, 0], by simp⟩
  have exS : ∀ b : Basis (Fin 4) ℝ V,
      ∃ T : V →ₗ[ℝ] V, T (b 2) = b 0 ∧ T (b 3) = b 1 ∧ T (b 0) = 0 ∧ T (b 1) = 0 := fun b =>
    ⟨b.constr ℝ ![0, 0, b 0, b 1], by simp⟩
  let b : Basis (Fin 4) ℝ V := finBasisOfFinrankEq ℝ V hV
  refine ⟨⟨⟨?_, fun r _ => Nat.zero_le r⟩, ?_, ?_⟩, hle, fun b => ⟨exK b, exS b, keep b, shift b⟩⟩
  · obtain ⟨T, h2, h3, h0, h1⟩ := exS b
    exact ⟨T, shift b T h2 h3 h0 h1⟩
  · obtain ⟨T, h0, h1, h2, h3⟩ := exK b
    exact ⟨T, keep b T h0 h1 h2 h3⟩
  · rintro r ⟨T, hT, rfl⟩
    exact hT ▸ Submodule.finrank_mono (hle T)

/-- The map `(x, y) ↦ (x, 0)` of the plane over `K`. -/
def keepFirst (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun p := ![p 0, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- The map `(x, y) ↦ (y, 0)` of the plane over `K`. -/
def moveSecond (K : Type*) [Field K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) where
  toFun p := ![p 1, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- If `S = P⁻¹ ∘ T ∘ P`, then the images of `S` and `T` have the same dimension. -/
lemma finrank_conj {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V)
    (P : V ≃ₗ[K] V) :
    finrank K (range (P.symm.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap)) = finrank K (range T) := by
  rw [range_comp, range_comp_of_range_eq_top _ P.range]
  exact P.symm.finrank_map_eq _

/-- If `S = P⁻¹ ∘ T ∘ P`, then `S ∘ S = P⁻¹ ∘ T ∘ T ∘ P`, and the squares have the same rank. -/
lemma conj {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (S T : V →ₗ[K] V)
    (P : V ≃ₗ[K] V) (h : S = P.symm.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap) :
    S ∘ₗ S = P.symm.toLinearMap ∘ₗ (T ∘ₗ T) ∘ₗ P.toLinearMap ∧
      finrank K (range (S ∘ₗ S)) = finrank K (range (T ∘ₗ T)) := by
  have e : S ∘ₗ S = P.symm.toLinearMap ∘ₗ (T ∘ₗ T) ∘ₗ P.toLinearMap := by
    rw [h]; ext v; simp
  exact ⟨e, by rw [e, finrank_conj]⟩

/-- Drill `dev.lin.rank.normal.sixteen-matrices/one-isomorphism`. The answer is no, over every field: on
`K²` the maps `(x, y) ↦ (x, 0)` and `(x, y) ↦ (y, 0)` both have rank `1`, and there is no isomorphism `P`
with `S = P⁻¹ ∘ T ∘ P`, whichever of the two is `S`. Their squares have the ranks `1` and `0`. The last
part is the reason, for every vector space: from `S = P⁻¹ ∘ T ∘ P` follows
`S ∘ S = P⁻¹ ∘ T ∘ T ∘ P`, and `S ∘ S` and `T ∘ T` have the same rank. -/
theorem one_isomorphism (K : Type*) [Field K] :
    ((¬ ∀ S T : (Fin 2 → K) →ₗ[K] (Fin 2 → K), finrank K (range S) = finrank K (range T) →
        ∃ P : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K), S = P.symm.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap) ∧
      (¬ ∃ P : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
        keepFirst K = P.symm.toLinearMap ∘ₗ moveSecond K ∘ₗ P.toLinearMap) ∧
      (¬ ∃ P : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
        moveSecond K = P.symm.toLinearMap ∘ₗ keepFirst K ∘ₗ P.toLinearMap)) ∧
    (∀ x y : K, keepFirst K ![x, y] = ![x, 0] ∧ moveSecond K ![x, y] = ![y, 0]) ∧
    (finrank K (range (keepFirst K)) = 1 ∧ finrank K (range (moveSecond K)) = 1 ∧
      finrank K (range (keepFirst K ∘ₗ keepFirst K)) = 1 ∧
      finrank K (range (moveSecond K ∘ₗ moveSecond K)) = 0) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module K V] (S T : V →ₗ[K] V) (P : V ≃ₗ[K] V),
      S = P.symm.toLinearMap ∘ₗ T ∘ₗ P.toLinearMap →
      S ∘ₗ S = P.symm.toLinearMap ∘ₗ (T ∘ₗ T) ∘ₗ P.toLinearMap ∧
      finrank K (range (S ∘ₗ S)) = finrank K (range (T ∘ₗ T))) := by
  have hu : (![1, 0] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have rk : range (keepFirst K) = Submodule.span K {![1, 0]} := by
    ext p
    rw [mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q 0, by ext i; fin_cases i <;> simp [keepFirst]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨![t, 0], by ext i; fin_cases i <;> simp [keepFirst]⟩
  have rm : range (moveSecond K) = Submodule.span K {![1, 0]} := by
    ext p
    rw [mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q 1, by ext i; fin_cases i <;> simp [moveSecond]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨![0, t], by ext i; fin_cases i <;> simp [moveSecond]⟩
  have k1 : finrank K (range (keepFirst K)) = 1 := by rw [rk, finrank_span_singleton hu]
  have m1 : finrank K (range (moveSecond K)) = 1 := by rw [rm, finrank_span_singleton hu]
  have k2 : finrank K (range (keepFirst K ∘ₗ keepFirst K)) = 1 := by
    have : keepFirst K ∘ₗ keepFirst K = keepFirst K := by
      apply LinearMap.ext; intro p; simp [keepFirst]
    rw [this, k1]
  have m2 : finrank K (range (moveSecond K ∘ₗ moveSecond K)) = 0 := by
    have : moveSecond K ∘ₗ moveSecond K = 0 := by
      apply LinearMap.ext; intro p; ext i; fin_cases i <;> simp [moveSecond]
    rw [this, range_zero, finrank_bot]
  have no1 : ¬ ∃ P : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      keepFirst K = P.symm.toLinearMap ∘ₗ moveSecond K ∘ₗ P.toLinearMap := by
    rintro ⟨P, h⟩
    have := (conj _ _ P h).2
    omega
  have no2 : ¬ ∃ P : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
      moveSecond K = P.symm.toLinearMap ∘ₗ keepFirst K ∘ₗ P.toLinearMap := by
    rintro ⟨P, h⟩
    have := (conj _ _ P h).2
    omega
  exact ⟨⟨fun h => no1 (h _ _ (k1.trans m1.symm)), no1, no2⟩, fun x y => ⟨rfl, rfl⟩,
    ⟨k1, m1, k2, m2⟩, fun S T P h => conj S T P h⟩

end Arche.Drills.Items.SixteenMatrices
