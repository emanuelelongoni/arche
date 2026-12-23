import Arche.Lessons.DiscreteGeometry.NoRightAngles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Borsuk's question

The certificate for `geo.discrete.false-borsuk.witness` (Kahn and Kalai), with `p = 11`, `n = 44`.
-/

namespace Arche.Lessons.DiscreteGeometry.FalseBorsuk

open Finset Arche.Lessons.DiscreteGeometry.NoRightAngles

variable {n : ℕ}

/-- The pairs `i < j` of places. -/
abbrev Pairs (n : ℕ) := {q : Fin n × Fin n // q.1 < q.2}

/-- Real `n × n` matrices with the Euclidean distance. -/
abbrev Mat (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- The matrix `x ⊗ x` with the entries `x_i x_j`. -/
noncomputable def tensor (x : Fin n → ℤ) : Mat n := WithLp.toLp 2 fun q => (x q.1 : ℝ) * x q.2

/-- There are `d = C(44, 2) = 946` places above the diagonal. -/
lemma card_pairs : Fintype.card (Pairs 44) = 946 := by
  rw [Fintype.card_subtype]; decide +kernel

/-- The affine space of the symmetric matrices with diagonal `1`. -/
def space : Set (Mat n) := {M | (∀ i, M (i, i) = 1) ∧ ∀ i j, M (i, j) = M (j, i)}

/-- The coordinates on this space, scaled to keep distances: the entries above the diagonal
times `√2`. -/
noncomputable def coord (M : Mat n) : EuclideanSpace ℝ (Pairs n) :=
  WithLp.toLp 2 fun q => √2 * M q.1

/-- The affine space `space` is a copy of `ℝ ^ 946`: the coordinates keep distances. -/
lemma dist_coord {M N : Mat n} (hM : M ∈ space) (hN : N ∈ space) :
    dist (coord M) (coord N) = dist M N := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  have h1 : ∑ q : Pairs n, dist ((coord M) q) ((coord N) q) ^ 2 =
      ∑ q : Fin n × Fin n, if q.1 < q.2 then 2 * (M q - N q) ^ 2 else 0 := by
    rw [← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
    refine sum_congr rfl fun q _ => ?_
    simp only [coord, Real.dist_eq, sq_abs]
    rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num)]
  have h2 : ∑ q : Fin n × Fin n, (if q.1 < q.2 then (M q - N q) ^ 2 else 0) =
      ∑ q : Fin n × Fin n, if q.2 < q.1 then (M q - N q) ^ 2 else 0 := by
    rw [← Equiv.sum_comp (Equiv.prodComm _ _)]
    refine sum_congr rfl fun q _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [Prod.swap, hM.2, hN.2]; rfl
  rw [h1]
  have h3 : ∀ q : Fin n × Fin n, dist (M q) (N q) ^ 2 =
      (if q.1 < q.2 then (M q - N q) ^ 2 else 0) + if q.2 < q.1 then (M q - N q) ^ 2 else 0 := by
    rintro ⟨i, j⟩
    rw [Real.dist_eq, sq_abs]
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [hM.1, hN.1]
    · simp [h, h.not_gt]
  simp_rw [h3, sum_add_distrib]
  rw [← h2, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  split_ifs <;> ring

lemma tensor_mem {x : Fin n → ℤ} {o : Fin n} (hx : x ∈ signs o) : tensor x ∈ space := by
  refine ⟨fun i => ?_, fun i j => mul_comm _ _⟩
  rcases (mem_signs.1 hx).1 i with h | h <;> simp [tensor, h]

/-- As `x_1 = 1`, different `x` give different matrices. -/
lemma tensor_inj {x y : Fin n → ℤ} {o : Fin n} (hx : x ∈ signs o) (hy : y ∈ signs o) (h : tensor x = tensor y) :
    x = y := by
  funext i
  have := congrArg (fun M : Mat n => M (o, i)) h
  simp only [tensor, (mem_signs.1 hx).2.1, (mem_signs.1 hy).2.1] at this
  simpa using this

/-- The inner product of `x ⊗ x` and `y ⊗ y` is `⟨x, y⟩²`. -/
lemma inner_tensor (x y : Fin n → ℤ) :
    inner ℝ (tensor x) (tensor y) = ((∑ i, x i * y i : ℤ) : ℝ) ^ 2 := by
  rw [PiLp.inner_apply, sq]
  push_cast
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [tensor]; ring

/-- All these matrices have the same length, so the distance is given by the inner product. -/
lemma dist_tensor {x y : Fin n → ℤ} {o : Fin n} (hx : x ∈ signs o) (hy : y ∈ signs o) :
    dist (tensor x) (tensor y) ^ 2 = 2 * (n : ℝ) ^ 2 - 2 * ((∑ i, x i * y i : ℤ) : ℝ) ^ 2 := by
  have hl : ∀ {z : Fin n → ℤ}, z ∈ signs o → ‖tensor z‖ ^ 2 = (n : ℝ) ^ 2 := by
    intro z hz
    have h := inner_eq (mem_signs.1 hz).1 (mem_signs.1 hz).1
    rw [← real_inner_self_eq_norm_sq, inner_tensor, h]; simp
  rw [dist_eq_norm, norm_sub_sq_real, hl hx, hl hy, inner_tensor]; ring

/-- The set `X`, moved into `ℝ ^ 946`. -/
noncomputable abbrev X (o : Fin n) : Set (EuclideanSpace ℝ (Pairs n)) :=
  (fun x => coord (tensor x)) '' ((signs o : Finset (Fin n → ℤ)) : Set (Fin n → ℤ))

lemma dist_X {x y : Fin n → ℤ} {o : Fin n} (hx : x ∈ signs o) (hy : y ∈ signs o) :
    dist (coord (tensor x)) (coord (tensor y)) ^ 2 =
      2 * (n : ℝ) ^ 2 - 2 * ((∑ i, x i * y i : ℤ) : ℝ) ^ 2 := by
  rw [dist_coord (tensor_mem hx) (tensor_mem hy), dist_tensor hx hy]

/-- Two vectors of `V` that differ at exactly `22` places are orthogonal. -/
lemma exists_orthogonal : ∃ x ∈ signs (⟨0, by norm_num⟩ : Fin 44), ∃ y ∈ signs (⟨0, by norm_num⟩ : Fin 44), ∑ i, x i * y i = 0 := by
  refine ⟨ofSet ∅, ?_, ofSet (univ.filter fun i : Fin 44 => 22 ≤ i.val), ?_, by decide +kernel⟩
  · rw [mem_signs]; decide +kernel
  · rw [mem_signs]; decide +kernel

lemma bounded_X (o : Fin n) : Bornology.IsBounded (X o) :=
  ((signs o).finite_toSet.image _).isBounded

/-- The diameter of `X` is attained by any two orthogonal vectors. -/
lemma diam_le {x y : Fin n → ℤ} {o : Fin n} (hx : x ∈ signs o) (hy : y ∈ signs o) (h : ∑ i, x i * y i = 0) :
    Metric.diam (X o) ≤ dist (coord (tensor x)) (coord (tensor y)) := by
  refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_X ha hb, dist_X hx hy, h]
  have := sq_nonneg (((∑ i, a i * b i : ℤ) : ℝ))
  simp only [Int.cast_zero]; linarith

/-- If `X` is covered by `m` pieces of smaller diameter, then `m ∑_{i<p} C(n-1, i) ≥ 2 ^ (n-2)`,
as no piece contains two orthogonal vectors. -/
theorem count_pieces (p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) (h0 : 0 < 4 * p) (m : ℕ)
    (Y : Fin m → Set (EuclideanSpace ℝ (Pairs (4 * p))))
    (hcov : X ⟨0, h0⟩ ⊆ ⋃ i, Y i) (hsub : ∀ i, Y i ⊆ X ⟨0, h0⟩)
    (hd : ∀ i, Metric.diam (Y i) < Metric.diam (X (⟨0, h0⟩ : Fin (4 * p)))) :
    2 ^ (4 * p - 2) ≤ m * ∑ j ∈ range p, (4 * p - 1).choose j := by
  classical
  have h11 := noRightAngles p hp hodd h0
  generalize (⟨0, h0⟩ : Fin (4 * p)) = o at *
  -- the vectors of one piece
  let Q : Fin m → Finset (Fin (4 * p) → ℤ) := fun i =>
    (signs o).filter fun x => coord (tensor x) ∈ Y i
  have hQ : ∀ i, (Q i).card ≤ ∑ j ∈ range p, (4 * p - 1).choose j := by
    intro i
    refine h11.2 (Q i) (filter_subset _ _) fun x hx y hy _ h0 => ?_
    have hx' := mem_filter.1 hx
    have hy' := mem_filter.1 hy
    have h1 := diam_le hx'.1 hy'.1 h0
    have h2 := Metric.dist_le_diam_of_mem ((bounded_X o).subset (hsub i)) hx'.2 hy'.2
    exact absurd (hd i) (not_lt.2 (h1.trans h2))
  have hV : signs o ⊆ univ.biUnion Q := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov ⟨x, hx, rfl⟩)
    exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hx, hi⟩⟩
  calc 2 ^ (4 * p - 2) = (signs o).card := h11.1.symm
    _ ≤ (univ.biUnion Q).card := card_le_card hV
    _ ≤ ∑ i, (Q i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, ∑ j ∈ range p, (4 * p - 1).choose j := sum_le_sum fun i _ => hQ i
    _ = _ := by simp

lemma injOn_X (o : Fin n) : Set.InjOn (fun x => coord (tensor x)) (signs o : Set (Fin n → ℤ)) := by
  intro x hx y hy h
  refine tensor_inj hx hy (dist_eq_zero.1 ?_)
  rw [← dist_coord (tensor_mem hx) (tensor_mem hy)]
  exact dist_eq_zero.2 h

lemma ncard_X (o : Fin n) : (X o).ncard = (signs o).card := by
  rw [X, (injOn_X o).ncard_image, Set.ncard_coe_finset]

/-- The numbers for `p = 11`. -/
lemma numbers {m : ℕ} (h : 2 ^ (4 * 11 - 2) ≤ m * ∑ j ∈ range 11, (4 * 11 - 1).choose j) :
    1649 < m := by
  have h2 : 1649 * ∑ j ∈ range 11, (4 * 11 - 1).choose j < 2 ^ (4 * 11 - 2) := by decide +kernel
  exact lt_of_mul_lt_mul_right (h2.trans_le h) (Nat.zero_le _)

/-- The claim `geo.discrete.false-borsuk` in dimension `d`: each bounded set with at least two
points is a union of `d + 1` disjoint sets of smaller diameter. -/
def Claim (d : ℕ) : Prop :=
  ∀ X : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded X → X.Nontrivial →
    ∃ Y : Fin (d + 1) → Set (EuclideanSpace ℝ (Fin d)), X = ⋃ i, Y i ∧
      Pairwise (fun i j => Disjoint (Y i) (Y j)) ∧ ∀ i, Metric.diam (Y i) < Metric.diam X

/-- `geo.discrete.false-borsuk.witness`: in `ℝ ^ 946` there is a bounded set with at least two
points such that each covering by sets of smaller diameter has more than `1649` pieces, so
Borsuk's question has the answer no in this dimension. -/
theorem falseBorsuk :
    (∃ X : Set (EuclideanSpace ℝ (Fin 946)), X.Finite ∧ X.ncard = 2 ^ 42 ∧ X.Nontrivial ∧
      ∀ (m : ℕ) (Y : Fin m → Set (EuclideanSpace ℝ (Fin 946))), X = ⋃ i, Y i →
        (∀ i, Metric.diam (Y i) < Metric.diam X) → 1649 < m) ∧
    ¬ ∀ d : ℕ, 1 ≤ d → Claim d := by
  have main : ∃ X : Set (EuclideanSpace ℝ (Fin 946)), X.Finite ∧ X.ncard = 2 ^ 42 ∧
      X.Nontrivial ∧
      ∀ (m : ℕ) (Y : Fin m → Set (EuclideanSpace ℝ (Fin 946))), X = ⋃ i, Y i →
        (∀ i, Metric.diam (Y i) < Metric.diam X) → 1649 < m := by
    let e : EuclideanSpace ℝ (Pairs (4 * 11)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 946) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq card_pairs)
    let o : Fin (4 * 11) := ⟨0, by norm_num⟩
    have hcard : (X o).ncard = 2 ^ 42 :=
      (ncard_X o).trans (noRightAngles 11 (by norm_num) (by norm_num) (by norm_num)).1
    have hfin : (X o).Finite := (signs o).finite_toSet.image _
    have hnt : (X o).Nontrivial := by
      rw [← Set.one_lt_ncard_iff_nontrivial, hcard]
      norm_num
    refine ⟨e '' X o, hfin.image _, ?_, hnt.image e.injective, fun m Y hY hd => ?_⟩
    · rw [Set.ncard_image_of_injective _ e.injective, hcard]
    · have hd' : ∀ S : Set (EuclideanSpace ℝ (Fin 946)), Metric.diam (e ⁻¹' S) = Metric.diam S := by
        intro S
        rw [← e.isometry.diam_image, Set.image_preimage_eq _ e.surjective]
      have hX : X o = ⋃ i, e ⁻¹' Y i := by
        rw [← Set.preimage_iUnion, ← hY, Set.preimage_image_eq _ e.injective]
      refine numbers (count_pieces 11 (by norm_num) (by norm_num) (by norm_num) m
        (fun i => e ⁻¹' Y i) hX.le (fun i => ?_) fun i => ?_)
      · change e ⁻¹' Y i ⊆ X o
        rw [hX]; exact Set.subset_iUnion (fun i => e ⁻¹' Y i) i
      · change _ < Metric.diam (X o)
        rw [hd', ← e.isometry.diam_image (X o)]
        exact hd i
  refine ⟨main, fun h => ?_⟩
  obtain ⟨X, hf, -, hn, hX⟩ := main
  obtain ⟨Y, hY, -, hd⟩ := h 946 (by norm_num) X hf.isBounded hn
  have := hX _ Y hY hd
  omega

end Arche.Lessons.DiscreteGeometry.FalseBorsuk

