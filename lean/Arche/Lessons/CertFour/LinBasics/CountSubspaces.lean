import Arche.Lessons.CertFour.LinBasics.OrderByOrbit
import Arche.Lessons.CertFour.LinBasics.OrderByBases

namespace Arche.Lessons.CertFour.LinBasics.CountSubspaces

open Matrix Module MulAction Shared

variable {F : Type*} [Field F] {n k m : ℕ}

/-- What the theorem on counting subspaces says, as an equality of rational numbers: with
`q = |F|`, the number of `k`-dimensional subspaces of `F^n` is `∏_{i<k} (q^(n-i) - 1)/(q^(i+1) - 1)`,
is `N_q(n, k)/N_q(k, k)`, and is `|GL_n|/(|GL_k| |GL_{n-k}| q^(k(n-k)))`; for `k = 1` it is
`(q^n - 1)/(q - 1)`. -/
def Counting (F : Type*) [Field F] (n k : ℕ) : Prop :=
  (Nat.card (Subspaces F n k) : ℚ) =
      ∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (n - i) - 1) / ((Nat.card F : ℚ) ^ (i + 1) - 1) ∧
  (Nat.card (Subspaces F n k) : ℚ) = (N (Nat.card F) n k : ℚ) / N (Nat.card F) k k ∧
  (Nat.card (Subspaces F n k) : ℚ) = (Nat.card (GL (Fin n) F) : ℚ) /
      (Nat.card (GL (Fin k) F) * Nat.card (GL (Fin (n - k)) F) * (Nat.card F : ℚ) ^ (k * (n - k))) ∧
  (k = 1 → (Nat.card (Subspaces F n k) : ℚ) = ((Nat.card F : ℚ) ^ n - 1) / ((Nat.card F : ℚ) - 1))

theorem pow_sub_ne {q : ℕ} (hq : 1 < q) {i : ℕ} (hi : i ≠ 0) : (q : ℚ) ^ i - 1 ≠ 0 :=
  sub_ne_zero.mpr (one_lt_pow₀ (by exact_mod_cast hq) hi).ne'

theorem N_cast {q : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    (N q n k : ℚ) = ∏ i ∈ Finset.range k, (q : ℚ) ^ i * ((q : ℚ) ^ (n - i) - 1) := by
  rw [N, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi : i < k := Finset.mem_range.mp hi
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)), mul_sub, ← pow_add,
    Nat.add_sub_cancel' (by omega), mul_one]
  push_cast
  rfl

theorem N_ne {q : ℕ} (hq : 1 < q) : (N q k k : ℚ) ≠ 0 := by
  rw [N_cast hq le_rfl]
  refine Finset.prod_ne_zero_iff.mpr fun i hi => mul_ne_zero (pow_ne_zero _ ?_) (pow_sub_ne hq ?_)
  · exact_mod_cast (by omega : q ≠ 0)
  · have := Finset.mem_range.mp hi; omega

/-- Cancel `q^i` in the `i`-th factor, and read the denominators in the other order. -/
theorem quotient_of_counts {q : ℕ} (hq : 1 < q) (hk : k ≤ n) :
    (N q n k : ℚ) / N q k k =
      ∏ i ∈ Finset.range k, ((q : ℚ) ^ (n - i) - 1) / ((q : ℚ) ^ (i + 1) - 1) := by
  have reversed : ∏ i ∈ Finset.range k, ((q : ℚ) ^ (k - i) - 1) =
      ∏ i ∈ Finset.range k, ((q : ℚ) ^ (i + 1) - 1) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show k - (k - 1 - i) = i + 1 by omega]
  have hq0 : ∏ i ∈ Finset.range k, (q : ℚ) ^ i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0))
  rw [N_cast hq hk, N_cast hq le_rfl, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    mul_div_mul_left _ _ hq0, reversed, Finset.prod_div_distrib]

theorem one_factor {q : ℕ} : ∏ i ∈ Finset.range 1, ((q : ℚ) ^ (n - i) - 1) / ((q : ℚ) ^ (i + 1) - 1) =
    ((q : ℚ) ^ n - 1) / ((q : ℚ) - 1) := by simp

/-! ### Proof A: independent tuples, counted twice -/

/-- The pairs `(W, (w₁, …, w_k))` with `W` of dimension `k` and `(w_j)` an ordered basis of `W`. -/
abbrev Pairs (F : Type*) [Field F] (n k : ℕ) :=
  Σ W : Subspaces F n k, {w : Fin k → W.1 // LinearIndependent F w ∧
    Submodule.span F (Set.range w) = ⊤}

/-- The tuple of a pair. -/
def tupleOf (p : Pairs F n k) : Tuples F n k :=
  ⟨fun j => (p.2.1 j).1, p.2.2.1.map' p.1.1.subtype p.1.1.ker_subtype⟩

/-- `W` is the span of the tuple. -/
theorem span_tupleOf (p : Pairs F n k) : Submodule.span F (Set.range (tupleOf p).1) = p.1.1 := by
  have : Set.range (tupleOf p).1 = p.1.1.subtype '' Set.range p.2.1 := by
    rw [← Set.range_comp]; rfl
  rw [this, Submodule.span_image, p.2.2.2, Submodule.map_top, Submodule.range_subtype]

theorem tupleOf_injective : Function.Injective (tupleOf : Pairs F n k → Tuples F n k) := by
  intro p p' h
  have eq : p.1 = p'.1 := Subtype.ext (by rw [← span_tupleOf p, ← span_tupleOf p', h])
  obtain ⟨W, w⟩ := p
  obtain ⟨W', w'⟩ := p'
  obtain rfl : W = W' := eq
  have : w = w' := Subtype.ext (funext fun j =>
    Subtype.ext (congrFun (congrArg Subtype.val h) j))
  rw [this]

/-- First count: a pair is the same as its tuple. -/
def pairsEquiv : Pairs F n k ≃ Tuples F n k where
  toFun := tupleOf
  invFun v := ⟨⟨Submodule.span F (Set.range v.1), (finrank_span_eq_card v.2).trans (Fintype.card_fin k)⟩,
    fun j => ⟨v.1 j, Submodule.subset_span (Set.mem_range_self j)⟩, linearIndependent_span v.2,
    (linearIndependent_span v.2).span_eq_top_of_card_eq_finrank' (finrank_span_eq_card v.2).symm⟩
  left_inv _ := tupleOf_injective rfl
  right_inv _ := rfl

/-- Second count: a `k`-dimensional subspace has as many ordered bases as `F^k`. -/
theorem bases_of_subspace [Finite F] (W : Subspaces F n k) :
    Nat.card {w : Fin k → W.1 // LinearIndependent F w ∧ Submodule.span F (Set.range w) = ⊤} =
      N (Nat.card F) k k := by
  let e : W.1 ≃ₗ[F] (Fin k → F) := (finBasisOfFinrankEq F W.1 W.2).equivFun
  have same : {w : Fin k → W.1 // LinearIndependent F w ∧ Submodule.span F (Set.range w) = ⊤} ≃
      Tuples F k k :=
    (Equiv.piCongrRight fun _ => e.toEquiv).subtypeEquiv fun w => by
      have ind : LinearIndependent F (fun j => e (w j)) ↔ LinearIndependent F w :=
        LinearMap.linearIndependent_iff e.toLinearMap e.ker
      refine ⟨fun h => ind.mpr h.1, fun h => ⟨ind.mp h, ?_⟩⟩
      exact (ind.mp h).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, W.2])
  rw [Nat.card_congr same]
  exact CountTuples.count F k k le_rfl

theorem two_counts [Finite F] (hk : k ≤ n) :
    Nat.card (Subspaces F n k) * N (Nat.card F) k k = N (Nat.card F) n k := by
  have := Fintype.ofFinite (Subspaces F n k)
  have first : Nat.card (Pairs F n k) = N (Nat.card F) n k :=
    (Nat.card_congr pairsEquiv).trans (CountTuples.count F n k hk)
  rw [← first, Nat.card_sigma, Finset.sum_congr rfl fun W _ => bases_of_subspace W,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

/-- The first `k` factors of `|GL_n|` are `N_q(n, k)`; the others are `q^k (q^(n-k) - q^j)`. -/
theorem split (q k m : ℕ) : N q (k + m) (k + m) = N q (k + m) k * (q ^ (k * m) * N q m m) := by
  rw [N, Finset.prod_range_add]
  congr 1
  rw [Finset.prod_congr rfl fun j _ =>
    show q ^ (k + m) - q ^ (k + j) = q ^ k * (q ^ m - q ^ j) by rw [Nat.mul_sub, pow_add, pow_add],
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  rfl

/-- grp.linear.counting-subspaces.proof-count-independent-tuples-two-ways.

The statement `Counting F n k` for every finite field and `0 ≤ k ≤ n`. -/
theorem byTuples (F : Type*) [Field F] [Finite F] (n k : ℕ) (hk : k ≤ n) : Counting F n k := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have second : (Nat.card (Subspaces F n k) : ℚ) = (N (Nat.card F) n k : ℚ) / N (Nat.card F) k k := by
    rw [eq_div_iff (N_ne hq)]
    exact_mod_cast two_counts hk
  have product := second.trans (quotient_of_counts hq hk)
  refine ⟨product, second, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have gl (j : ℕ) : Nat.card (GL (Fin j) F) = N (Nat.card F) j j := (OrderByBases.order F j).1
    have q0 : ((Nat.card F : ℚ) ^ (k * m)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega))
    rw [second, Nat.add_sub_cancel_left, gl, gl, gl, split]
    push_cast
    have h1 := N_ne (k := k) hq
    have h2 := N_ne (k := m) hq
    field_simp
  · rintro rfl
    exact product.trans one_factor

/-! ### Proof B: one orbit, and a block triangular stabiliser -/

/-- `V_k = ⟨e₁, …, e_k⟩`. -/
def corner (F : Type*) [Field F] (hk : k ≤ n) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun j : Fin k => (Pi.single (Fin.castLE hk j) 1 : Fin n → F))

/-- `V_k` consists of the vectors whose entries after the `k`-th are zero. -/
theorem mem_corner (hk : k ≤ n) (x : Fin n → F) :
    x ∈ corner F hk ↔ ∀ i : Fin n, ¬ i.val < k → x i = 0 := by
  constructor
  · intro h i hi
    let coord : (Fin n → F) →ₗ[F] F := LinearMap.proj i
    have le : corner F hk ≤ LinearMap.ker coord := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have : i ≠ Fin.castLE hk j := fun e => hi (e ▸ j.2)
      exact Pi.single_eq_of_ne this 1
    exact le h
  · intro h
    have sum : x = ∑ i, x i • (Pi.single i 1 : Fin n → F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [sum]
    refine sum_mem fun i _ => ?_
    by_cases hi : i.val < k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩)
    · rw [h i hi, zero_smul]
      exact zero_mem _

theorem finrank_corner (hk : k ≤ n) : finrank F (corner F hk) = k := by
  have h : LinearIndependent F (fun j : Fin k => (Pi.single (Fin.castLE hk j) 1 : Fin n → F)) :=
    (RegularAction.standard F n).2.1.comp _ (Fin.castLE_injective hk)
  exact (finrank_span_eq_card h).trans (Fintype.card_fin k)

/-- `g V_k = V_k` exactly when the lower left block of `g` is zero. -/
theorem mem_stabilizer (hk : k ≤ n) (g : GL (Fin n) F) :
    g ∈ stabilizer (GL (Fin n) F) (⟨corner F hk, finrank_corner hk⟩ : Subspaces F n k) ↔
      ∀ i : Fin n, ¬ i.val < k → ∀ j : Fin n, j.val < k → g.val i j = 0 := by
  -- since `g` is injective, `g V_k = V_k` exactly when `g V_k ⊆ V_k`
  have le_iff : g ∈ stabilizer (GL (Fin n) F) (⟨corner F hk, finrank_corner hk⟩ : Subspaces F n k) ↔
      (corner F hk).map g.val.mulVecLin ≤ corner F hk := by
    rw [mem_stabilizer_iff]
    constructor
    · intro h
      exact (congrArg Subtype.val h).le
    · intro h
      refine Subtype.ext (Submodule.eq_of_le_of_finrank_eq h ?_)
      exact (g • (⟨corner F hk, finrank_corner hk⟩ : Subspaces F n k)).2.trans (finrank_corner hk).symm
  -- column `j` of `g` is `g e_j`
  have col (j : Fin n) : g.val *ᵥ Pi.single j 1 = g.val.col j := RegularAction.mulVec_e _ _
  rw [le_iff, corner, Submodule.map_span, Submodule.span_le]
  constructor
  · intro h i hi j hj
    have := (mem_corner hk _).mp (h ⟨_, ⟨⟨j.val, hj⟩, rfl⟩, rfl⟩) i hi
    exact (congrFun (col j) i).symm.trans this
  · rintro h _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine (mem_corner hk _).mpr fun i hi => ?_
    exact (congrFun (col _) i).trans (h i hi _ j.2)

/-- The block matrix with rows `(A, B)` and `(0, D)`. -/
def block (p : Fin n → Prop) [DecidablePred p] (A : Matrix {i // p i} {i // p i} F)
    (B : Matrix {i // p i} {i // ¬ p i} F) (C : Matrix {i // ¬ p i} {i // ¬ p i} F) :
    Matrix (Fin n) (Fin n) F :=
  of fun i j => if hi : p i then if hj : p j then A ⟨i, hi⟩ ⟨j, hj⟩ else B ⟨i, hi⟩ ⟨j, hj⟩
    else if hj : p j then 0 else C ⟨i, hi⟩ ⟨j, hj⟩

theorem det_block (p : Fin n → Prop) [DecidablePred p] (A : Matrix {i // p i} {i // p i} F)
    (B : Matrix {i // p i} {i // ¬ p i} F) (C : Matrix {i // ¬ p i} {i // ¬ p i} F) :
    (block p A B C).det = A.det * C.det := by
  rw [twoBlockTriangular_det _ p fun i hi j hj => by simp [block, hi, hj]]
  congr 2
  · ext i j
    simp [block, i.2, j.2]
  · ext i j
    simp [block, i.2, j.2]

/-- The stabiliser: `A` and `D` invertible, `B` arbitrary. -/
noncomputable def stab (p : Fin n → Prop) [DecidablePred p] :
    {g : GL (Fin n) F // ∀ i, ¬ p i → ∀ j, p j → g.val i j = 0} ≃
      GL {i // p i} F × GL {i // ¬ p i} F × Matrix {i // p i} {i // ¬ p i} F where
  toFun g :=
    have h : (g.1.val.toBlock p p).det * (g.1.val.toBlock (fun i => ¬ p i) fun i => ¬ p i).det ≠ 0 :=
      twoBlockTriangular_det g.1.val p g.2 ▸ g.1.det_ne_zero
    ⟨GeneralLinearGroup.mkOfDetNeZero _ (left_ne_zero_of_mul h),
      GeneralLinearGroup.mkOfDetNeZero _ (right_ne_zero_of_mul h), of fun i j => g.1.val i.1 j.1⟩
  invFun t := ⟨GeneralLinearGroup.mkOfDetNeZero (block p t.1.val t.2.2 t.2.1.val) (by
      rw [det_block]; exact mul_ne_zero t.1.det_ne_zero t.2.1.det_ne_zero), fun i hi j hj => by
      change block p _ _ _ i j = 0
      simp [block, hi, hj]⟩
  left_inv g := Subtype.ext (Units.ext (by
    ext i j
    change block p _ _ _ i j = g.1.val i j
    by_cases hi : p i <;> by_cases hj : p j <;> simp only [block, of_apply, hi, hj, dite_true, dite_false]
    all_goals first | rfl | exact (g.2 i hi j hj).symm))
  right_inv t := by
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) ?_)
    · ext i j
      change block p _ _ _ i.1 j.1 = _
      simp [block, i.2, j.2]
    · ext i j
      change block p _ _ _ i.1 j.1 = _
      simp [block, i.2, j.2]
    · ext i j
      change block p _ _ _ i.1 j.1 = _
      simp [block, i.2, j.2]

/-- The first `k` indices. -/
def firstIndices (k m : ℕ) : {i : Fin (k + m) // i.val < k} ≃ Fin k where
  toFun i := ⟨i.1.val, i.2⟩
  invFun j := ⟨Fin.castAdd m j, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The last `m` indices. -/
def lastIndices (k m : ℕ) : {i : Fin (k + m) // ¬ i.val < k} ≃ Fin m where
  toFun i := ⟨i.1.val - k, by have := i.1.2; have := i.2; omega⟩
  invFun j := ⟨Fin.natAdd k j, by simp⟩
  left_inv i := Subtype.ext (Fin.ext (by have := i.2; simp only [Fin.natAdd_mk]; omega))
  right_inv j := Fin.ext (by simp)

/-- Orbit and stabiliser: `|GL_n| = (number of subspaces) |GL_k| |GL_{n-k}| q^(k(n-k))`. -/
theorem orbit_count (F : Type*) [Field F] [Finite F] (k m : ℕ) :
    Nat.card (GL (Fin (k + m)) F) = Nat.card (Subspaces F (k + m) k) *
      (Nat.card (GL (Fin k) F) * Nat.card (GL (Fin m) F) * Nat.card F ^ (k * m)) := by
  have hk : k ≤ k + m := Nat.le_add_right k m
  let V : Subspaces F (k + m) k := ⟨corner F hk, finrank_corner hk⟩
  have orbit : orbit (GL (Fin (k + m)) F) V = Set.univ :=
    Set.eq_univ_of_forall fun W => RegularAction.subspaces_transitive hk V W
  have size : Nat.card (stabilizer (GL (Fin (k + m)) F) V) =
      Nat.card (GL (Fin k) F) * Nat.card (GL (Fin m) F) * Nat.card F ^ (k * m) := by
    have e := (Equiv.subtypeEquivRight (mem_stabilizer (F := F) hk)).trans
      (stab (F := F) fun i : Fin (k + m) => i.val < k)
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod,
      Nat.card_congr (GeneralLinearGroup.reindex F (firstIndices k m)).toEquiv,
      Nat.card_congr (GeneralLinearGroup.reindex F (lastIndices k m)).toEquiv, card_matrix,
      Nat.card_congr (firstIndices k m), Nat.card_congr (lastIndices k m), Nat.card_fin, Nat.card_fin,
      mul_comm m k, mul_assoc]
  rw [← Subgroup.card_mul_index (stabilizer (GL (Fin (k + m)) F) V), index_stabilizer, orbit,
    Set.ncard_univ, size, mul_comm]

/-- `P_j = (q - 1)(q^2 - 1) ⋯ (q^j - 1)`. -/
def P (q j : ℕ) : ℚ := ∏ i ∈ Finset.range j, ((q : ℚ) ^ (i + 1) - 1)

theorem P_ne {q : ℕ} (hq : 1 < q) (j : ℕ) : P q j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_sub_ne hq (Nat.succ_ne_zero i)

/-- The second form of the order of `GL_j`, for `j ≥ 0`. -/
theorem second (F : Type*) [Field F] [Finite F] (j : ℕ) :
    (Nat.card (GL (Fin j) F) : ℚ) = (Nat.card F : ℚ) ^ (j * (j - 1) / 2) * P (Nat.card F) j := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [P]
  rw [(OrderByOrbit.order F j hj).2.1, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, P,
    Finset.range_eq_Ico, Finset.prod_Ico_add' (fun i => (Nat.card F : ℚ) ^ i - 1) 0 j 1]
  congr 1
  refine Finset.prod_congr (by ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega) fun i _ => ?_
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  rfl

/-- `k(k-1)/2 + (n-k)(n-k-1)/2 + k(n-k) = n(n-1)/2`. -/
theorem exponents (k m : ℕ) :
    k * (k - 1) / 2 + m * (m - 1) / 2 + k * m = (k + m) * (k + m - 1) / 2 := by
  rw [← Finset.sum_range_id, ← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- grp.linear.counting-subspaces.proof-orbit-stabiliser-with-a-block-triangular-stabiliser.

The same statement `Counting F n k`, by the orbit and the stabiliser of `⟨e₁, …, e_k⟩`. -/
theorem byOrbit (F : Type*) [Field F] [Finite F] (n k : ℕ) (hk : k ≤ n) : Counting F n k := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have q0 : (Nat.card F : ℚ) ≠ 0 := by exact_mod_cast (by omega : Nat.card F ≠ 0)
  have ne (j : ℕ) : (Nat.card (GL (Fin j) F) : ℚ) ≠ 0 := by
    rw [second]
    exact mul_ne_zero (pow_ne_zero _ q0) (P_ne hq j)
  have last : (Nat.card (Subspaces F (k + m) k) : ℚ) = (Nat.card (GL (Fin (k + m)) F) : ℚ) /
      (Nat.card (GL (Fin k) F) * Nat.card (GL (Fin m) F) * (Nat.card F : ℚ) ^ (k * m)) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (ne k) (ne m)) (pow_ne_zero _ q0))]
    exact_mod_cast (orbit_count F k m).symm
  -- the powers of `q` cancel
  have cancelled : (Nat.card (Subspaces F (k + m) k) : ℚ) =
      P (Nat.card F) (k + m) / (P (Nat.card F) k * P (Nat.card F) m) := by
    rw [last, second, second, second, ← exponents k m, pow_add, pow_add]
    have := P_ne hq k
    have := P_ne hq m
    field_simp
  -- and so do the first `m` factors
  have product : (Nat.card (Subspaces F (k + m) k) : ℚ) = ∏ i ∈ Finset.range k,
      ((Nat.card F : ℚ) ^ (k + m - i) - 1) / ((Nat.card F : ℚ) ^ (i + 1) - 1) := by
    have top : P (Nat.card F) (k + m) = P (Nat.card F) m *
        ∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (k + m - i) - 1) := by
      rw [add_comm k m, P, Finset.prod_range_add, ← Finset.prod_range_reflect _ k]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show m + (k - 1 - i) + 1 = m + k - i by omega]
    rw [cancelled, top, mul_comm (P _ k), mul_div_mul_left _ _ (P_ne hq m), Finset.prod_div_distrib]
    rfl
  refine ⟨product, product.trans (quotient_of_counts hq hk).symm, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    exact last
  · rintro rfl
    exact product.trans one_factor

end Arche.Lessons.CertFour.LinBasics.CountSubspaces
