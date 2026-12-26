import Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# The subgroups of `C_p^n`, counted three times

The number of subgroups of order `p^k` is a Gaussian binomial coefficient, and it is `1` modulo `p`.
Proof A counts independent tuples, Proof B uses the action of the general linear group, and Proof C
gets the congruence alone, by a recursion over a hyperplane.
-/

namespace Arche.Lessons.PGroups.CountingSubspaces

open Module Finset ElementaryAbelianClassification ElementaryAbelianAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Common to the proofs -/

/-- The subspaces of dimension `k`. -/
abbrev Sub (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Fact p.Prime] (k : ℕ) :
    Type _ := {U : Submodule (ZMod p) V // finrank (ZMod p) U = k}

/-- The number of subspaces of dimension `k` in the space of rows of length `n`. -/
noncomputable def N (p : ℕ) [Fact p.Prime] (n k : ℕ) : ℕ := Nat.card (Sub p (Vec p n) k)

theorem card_space {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ finrank (ZMod p) V := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

/-- The number of subspaces depends only on the dimension. -/
theorem card_sub {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] {n : ℕ}
    (hV : finrank (ZMod p) V = n) (k : ℕ) : Nat.card (Sub p V k) = N p n k := by
  let e : V ≃ₗ[ZMod p] Vec p n := LinearEquiv.ofFinrankEq _ _ (by simp [hV])
  refine Nat.card_congr ((Submodule.orderIsoMapComap e).toEquiv.subtypeEquiv fun U => ?_)
  have : finrank (ZMod p) (U.map (e : V →ₗ[ZMod p] Vec p n)) = finrank (ZMod p) U :=
    LinearEquiv.finrank_map_eq e U
  exact ⟨fun h => this.trans h, fun h => this.symm.trans h⟩

theorem card_subspace {n : ℕ} (W : Subgroup (Power p n)) :
    Nat.card W = p ^ finrank (ZMod p) (subspace W) := by
  rw [← card_space]
  exact (Nat.card_congr ((Multiplicative.ofAdd.trans vec.symm.toEquiv).subtypeEquiv
    fun v => mem_subspace)).symm

theorem subspace_bijective {n : ℕ} :
    Function.Bijective (subspace : Subgroup (Power p n) → Submodule (ZMod p) (Vec p n)) := by
  constructor
  · intro W W' h
    ext a
    exact SetLike.ext_iff.1 h (vec a).toAdd
  · intro S
    exact ⟨{ carrier := {a | (vec a).toAdd ∈ S}
             one_mem' := S.zero_mem
             mul_mem' := fun ha hb => S.add_mem ha hb
             inv_mem' := fun ha => S.neg_mem ha }, rfl⟩

/-- The subgroups of order `p^k` are the subspaces of dimension `k`. -/
theorem card_subgroups (n k : ℕ) :
    Nat.card {W : Subgroup (Power p n) // Nat.card W = p ^ k} = N p n k := by
  refine Nat.card_congr ((Equiv.ofBijective _ subspace_bijective).subtypeEquiv fun W => ?_)
  rw [card_subspace]
  exact (Nat.pow_right_injective hp.out.two_le).eq_iff

/-- The whole theorem: orders, the two forms of the formula, the congruence, and the case of order
`p`. -/
def Claim (p : ℕ) (n : ℕ) : Prop :=
  (∀ W : Subgroup (Power p n), ∃ k ≤ n, Nat.card W = p ^ k) ∧
  (∀ k ≤ n,
    (Nat.card {W : Subgroup (Power p n) // Nat.card W = p ^ k} : ℚ) =
      ∏ i ∈ range k, ((p : ℚ) ^ (n - i) - 1) / ((p : ℚ) ^ (k - i) - 1) ∧
    (Nat.card {W : Subgroup (Power p n) // Nat.card W = p ^ k} : ℚ) =
      (∏ i ∈ range k, ((p : ℚ) ^ (n - i) - 1)) / ∏ i ∈ range k, ((p : ℚ) ^ (k - i) - 1) ∧
    Nat.card {W : Subgroup (Power p n) // Nat.card W = p ^ k} ≡ 1 [MOD p]) ∧
  (Nat.card {W : Subgroup (Power p n) // Nat.card W = p} : ℚ) = ((p : ℚ) ^ n - 1) / (p - 1)

theorem cast_factor (a : ℕ) : ((p ^ a - 1 : ℕ) : ℚ) = (p : ℚ) ^ a - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]; simp

theorem factor_ne {a : ℕ} (ha : a ≠ 0) : (p : ℚ) ^ a - 1 ≠ 0 := by
  have : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  exact (sub_pos.2 (one_lt_pow₀ this ha)).ne'

/-- Modulo `p` each factor `p^a - 1` is `-1`. -/
theorem prod_factor_mod {m k : ℕ} (h : k ≤ m) :
    ((∏ i ∈ range k, (p ^ (m - i) - 1) : ℕ) : ZMod p) = (-1) ^ k := by
  rw [Nat.cast_prod, prod_congr rfl (g := fun _ => (-1 : ZMod p)), prod_const, card_range]
  intro i hi
  have : m - i ≠ 0 := by have := mem_range.1 hi; omega
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos)]
  simp [this]

/-- The theorem from the formula, written without fractions. -/
theorem claim_of_formula {n : ℕ} (h : ∀ k ≤ n, N p n k * ∏ i ∈ range k, (p ^ (k - i) - 1) =
    ∏ i ∈ range k, (p ^ (n - i) - 1)) : Claim p n := by
  have quot (k : ℕ) (hk : k ≤ n) : (N p n k : ℚ) =
      (∏ i ∈ range k, ((p : ℚ) ^ (n - i) - 1)) / ∏ i ∈ range k, ((p : ℚ) ^ (k - i) - 1) := by
    rw [eq_div_iff (prod_ne_zero_iff.2 fun i hi => factor_ne (by have := mem_range.1 hi; omega))]
    have := congrArg (Nat.cast : ℕ → ℚ) (h k hk)
    simpa only [Nat.cast_mul, Nat.cast_prod, cast_factor] using this
  refine ⟨fun W => ⟨_, ?_, card_subspace W⟩, fun k hk => ?_, ?_⟩
  · simpa using (subspace W).finrank_le
  · rw [card_subgroups]
    refine ⟨by rw [prod_div_distrib, quot k hk], quot k hk, ?_⟩
    have := congrArg (Nat.cast : ℕ → ZMod p) (h k hk)
    rw [Nat.cast_mul, prod_factor_mod le_rfl, prod_factor_mod hk] at this
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
    exact mul_right_cancel₀ (pow_ne_zero k (neg_ne_zero.2 one_ne_zero))
      (this.trans (one_mul _).symm)
  · have e := card_subgroups (p := p) n 1
    rw [pow_one] at e
    rw [e]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : IsEmpty (Sub p (Vec p 0) 1) := ⟨fun U => by
        have := U.1.finrank_le; rw [U.2] at this; simp at this⟩
      simp [N]
    · simpa using quot 1 hn

/-- A map whose fibres all have `c` elements. -/
theorem card_of_fibres {X Y : Type*} [Finite X] [Finite Y] (f : X → Y) (c : ℕ)
    (h : ∀ y, Nat.card {x // f x = y} = c) : Nat.card X = Nat.card Y * c := by
  have := Fintype.ofFinite Y
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma, sum_congr rfl fun y _ => h y,
    sum_const, card_univ, Nat.card_eq_fintype_card, smul_eq_mul]

omit hp in
theorem sub_pow {m i : ℕ} (h : i ≤ m) : p ^ m - p ^ i = p ^ i * (p ^ (m - i) - 1) := by
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]

/-! ### Proof A -/

/-- The ordered bases of `U` are the independent tuples of `V` that span `U`. -/
def basesOf {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V] {k : ℕ} (U : Sub p V k) :
    {s : {s : Fin k → V // LinearIndependent (ZMod p) s} //
      (⟨Submodule.span (ZMod p) (Set.range s.1), by simpa using finrank_span_eq_card s.2⟩ :
        Sub p V k) = U} ≃
    {t : Fin k → U.1 // LinearIndependent (ZMod p) t} where
  toFun s := ⟨fun i => ⟨s.1.1 i, by
      have := congrArg Subtype.val s.2
      exact this ▸ Submodule.subset_span ⟨i, rfl⟩⟩,
    LinearIndependent.of_comp U.1.subtype s.1.2⟩
  invFun t := ⟨⟨fun i => t.1 i, t.2.map' U.1.subtype (Submodule.ker_subtype _)⟩, by
    apply Subtype.ext
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (t.1 i).2
    · rw [U.2]
      exact (finrank_span_eq_card (t.2.map' U.1.subtype (Submodule.ker_subtype _))).trans
        (Fintype.card_fin k)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- grp.pgroups.elementary-abelian-subgroup-count.proof-count-independent-tuples. The independent
`k`-tuples of the space are counted by the subspace that they span. -/
theorem count_independent_tuples (p : ℕ) [Fact p.Prime] (n : ℕ) : Claim p n := by
  refine claim_of_formula fun k hk => ?_
  have total := card_linearIndependent (K := ZMod p) (V := Vec p n) (k := k) (by simpa using hk)
  rw [card_of_fibres _ (∏ i : Fin k, (p ^ k - p ^ (i : ℕ))) fun U => by
    rw [Nat.card_congr (basesOf U), card_linearIndependent U.2.ge, U.2, ZMod.card]] at total
  rw [finrank_fin_fun, ZMod.card, ← prod_range fun i => p ^ k - p ^ i,
    ← prod_range fun i => p ^ n - p ^ i] at total
  rw [prod_congr rfl fun i hi => sub_pow (p := p) (mem_range.1 hi).le,
    prod_congr rfl fun i hi => sub_pow (p := p) ((mem_range.1 hi).le.trans hk),
    prod_mul_distrib, prod_mul_distrib, mul_left_comm] at total
  exact Nat.eq_of_mul_eq_mul_left
    (prod_pos fun i _ => pow_pos (Fact.out : p.Prime).pos i) total

/-! ### Proof B -/

section Blocks

/-- The columns of length `k + m`, in two blocks. -/
abbrev Two (p k m : ℕ) : Type := Fin k ⊕ Fin m → ZMod p

/-- The span of the first `k` unit vectors: the last `m` coordinates vanish. -/
def first (p k m : ℕ) : Submodule (ZMod p) (Two p k m) where
  carrier := {v | ∀ j, v (Sum.inr j) = 0}
  zero_mem' _ := rfl
  add_mem' ha hb j := by simp [ha j, hb j]
  smul_mem' c a ha j := by simp [ha j]

theorem finrank_first (k m : ℕ) : finrank (ZMod p) (first p k m) = k := by
  let e : first p k m ≃ₗ[ZMod p] Vec p k :=
    { toFun := fun v i => v.1 (Sum.inl i)
      invFun := fun v => ⟨Sum.elim v 0, fun _ => rfl⟩
      left_inv := fun v => by
        apply Subtype.ext; funext i
        rcases i with i | j
        · rfl
        · exact (v.2 j).symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_fin_fun]

/-- Invertible matrices with zero block below on the left are a triple: two invertible matrices and
any matrix. -/
def blocks (k m : ℕ) :
    {M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod p) // IsUnit M ∧ M.toBlocks₂₁ = 0} ≃
    ({A : Matrix (Fin k) (Fin k) (ZMod p) // IsUnit A} ×
      {D : Matrix (Fin m) (Fin m) (ZMod p) // IsUnit D}) × Matrix (Fin k) (Fin m) (ZMod p) where
  toFun M :=
    have h : IsUnit M.1.toBlocks₁₁.det ∧ IsUnit M.1.toBlocks₂₂.det := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 M.2.1
      rw [← Matrix.fromBlocks_toBlocks M.1, M.2.2, Matrix.det_fromBlocks_zero₂₁] at this
      exact IsUnit.mul_iff.1 this
    ((⟨M.1.toBlocks₁₁, (Matrix.isUnit_iff_isUnit_det _).2 h.1⟩,
      ⟨M.1.toBlocks₂₂, (Matrix.isUnit_iff_isUnit_det _).2 h.2⟩), M.1.toBlocks₁₂)
  invFun x := ⟨Matrix.fromBlocks x.1.1.1 x.2 0 x.1.2.1, by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 x.1.1.2).mul
      ((Matrix.isUnit_iff_isUnit_det _).1 x.1.2.2), Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  left_inv M := by
    apply Subtype.ext
    conv_rhs => rw [← Matrix.fromBlocks_toBlocks M.1, M.2.2]
  right_inv x := rfl

/-- Units and invertible elements. -/
noncomputable def unitsEquiv {M : Type*} [Monoid M] : Mˣ ≃ {a : M // IsUnit a} :=
  Equiv.ofBijective (fun u => ⟨u, u.isUnit⟩)
    ⟨fun _ _ h => Units.ext (congrArg Subtype.val h), fun ⟨_, u, h⟩ => ⟨u, Subtype.ext h⟩⟩

/-- `GL` as the set of invertible matrices. -/
theorem card_isUnit (m : ℕ) : Nat.card {A : Matrix (Fin m) (Fin m) (ZMod p) // IsUnit A} =
    ∏ i ∈ range m, (p ^ m - p ^ i) := by
  rw [← Nat.card_congr (unitsEquiv (M := Matrix (Fin m) (Fin m) (ZMod p))),
    prod_range]
  have := Matrix.card_GL_field (𝔽 := ZMod p) m
  rwa [ZMod.card] at this

/-- The general linear group acts on the subspaces. -/
instance action {V : Type*} [AddCommGroup V] [Module (ZMod p) V] :
    MulAction (V ≃ₗ[ZMod p] V) (Submodule (ZMod p) V) where
  smul g U := U.map (g : V →ₗ[ZMod p] V)
  one_smul U := Submodule.map_id U
  mul_smul g h U := Submodule.map_comp (h : V →ₗ[ZMod p] V) (g : V →ₗ[ZMod p] V) U

theorem smul_def {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (g : V ≃ₗ[ZMod p] V)
    (U : Submodule (ZMod p) V) : g • U = U.map (g : V →ₗ[ZMod p] V) := rfl

/-- The action is transitive on the subspaces of dimension `k`: match two bases. -/
theorem exists_smul_eq {n k : ℕ} {U U' : Submodule (ZMod p) (Vec p n)}
    (hU : finrank (ZMod p) U = k) (hU' : finrank (ZMod p) U' = k) :
    ∃ g : Vec p n ≃ₗ[ZMod p] Vec p n, g • U = U' := by
  have card {U : Submodule (ZMod p) (Vec p n)} (hU : finrank (ZMod p) U = k) :
      ∃ W, subspace W = U ∧ Nat.card W = p ^ k := by
    obtain ⟨W, hW⟩ := subspace_bijective.2 U
    exact ⟨W, hW, by rw [card_subspace, hW, hU]⟩
  obtain ⟨W, rfl, hW⟩ := card hU
  obtain ⟨W', rfl, hW'⟩ := card hU'
  obtain ⟨α, hα⟩ := (columns_form_a_basis p n).2.2.2.2 k W W' hW hW'
  refine ⟨linear α, ?_⟩
  rw [smul_def, ← hα]
  ext v
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ha, rfl⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨(vec a).toAdd, ha, congrArg (fun b => (vec b).toAdd) e⟩

/-- The same in the space of columns in two blocks. -/
theorem exists_smul_first {k m : ℕ} {U : Submodule (ZMod p) (Two p k m)}
    (hU : finrank (ZMod p) U = k) :
    ∃ g : Two p k m ≃ₗ[ZMod p] Two p k m, g • first p k m = U := by
  let e : Two p k m ≃ₗ[ZMod p] Vec p (k + m) := LinearEquiv.ofFinrankEq _ _ (by simp)
  have r (S : Submodule (ZMod p) (Two p k m)) :
      finrank (ZMod p) (S.map (e : Two p k m →ₗ[ZMod p] Vec p (k + m))) = finrank (ZMod p) S :=
    LinearEquiv.finrank_map_eq e S
  obtain ⟨g, hg⟩ := exists_smul_eq ((r _).trans (finrank_first k m)) ((r _).trans hU)
  refine ⟨(e.trans g).trans e.symm, ?_⟩
  apply Submodule.map_injective_of_injective (f := (e : Two p k m →ₗ[ZMod p] Vec p (k + m)))
    e.injective
  rw [← hg, smul_def, smul_def, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun v => e.apply_symm_apply _

/-- The stabiliser of the span of the first `k` unit vectors: matrices with zero block below on the
left. -/
theorem mem_stabilizer_iff {k m : ℕ} (g : Two p k m ≃ₗ[ZMod p] Two p k m) :
    g ∈ MulAction.stabilizer (Two p k m ≃ₗ[ZMod p] Two p k m) (first p k m) ↔
      (LinearMap.toMatrix' (g : Two p k m →ₗ[ZMod p] Two p k m)).toBlocks₂₁ = 0 := by
  rw [MulAction.mem_stabilizer_iff, smul_def]
  constructor
  · intro h
    ext i j
    have m1 : (Pi.single (Sum.inl j) 1 : Two p k m) ∈ first p k m := fun i => by simp
    have := h ▸ Submodule.mem_map_of_mem (f := (g : Two p k m →ₗ[ZMod p] Two p k m)) m1
    simpa [Matrix.toBlocks₂₁, LinearMap.toMatrix'_apply] using this i
  · intro h
    refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq g _)
    rintro _ ⟨v, hv, rfl⟩ i
    rw [← LinearMap.toMatrix'_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have h1 (j) : LinearMap.toMatrix' (g : Two p k m →ₗ[ZMod p] Two p k m) (Sum.inr i) (Sum.inl j)
        = 0 := congrFun (congrFun h i) j
    simp [h1, hv _]

/-- Invertible linear maps as invertible matrices. -/
noncomputable def toUnits (k m : ℕ) : (Two p k m ≃ₗ[ZMod p] Two p k m) ≃
    {M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod p) // IsUnit M} :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Two p k m)).symm.trans
    Matrix.GeneralLinearGroup.toLin.symm).toEquiv.trans unitsEquiv

theorem toUnits_apply {k m : ℕ} (g : Two p k m ≃ₗ[ZMod p] Two p k m) :
    (toUnits k m g).1 = LinearMap.toMatrix' (g : Two p k m →ₗ[ZMod p] Two p k m) := rfl

theorem card_stabilizer (k m : ℕ) :
    Nat.card (MulAction.stabilizer (Two p k m ≃ₗ[ZMod p] Two p k m) (first p k m)) =
      (∏ i ∈ range k, (p ^ k - p ^ i)) * (∏ i ∈ range m, (p ^ m - p ^ i)) * p ^ (k * m) := by
  rw [Nat.card_congr (((toUnits k m).subtypeEquiv fun g =>
      (mem_stabilizer_iff g).trans (by rw [← toUnits_apply])).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter _ (fun M => M.toBlocks₂₁ = 0)).trans (blocks k m))),
    Nat.card_prod, Nat.card_prod, card_isUnit, card_isUnit, Matrix.card_matrix]
  simp [mul_comm m k]

theorem card_group (k m : ℕ) : Nat.card (Two p k m ≃ₗ[ZMod p] Two p k m) =
    ∏ i ∈ range (k + m), (p ^ (k + m) - p ^ i) := by
  rw [Nat.card_congr (toUnits k m), ← card_isUnit]
  exact Nat.card_congr ((Matrix.reindexAlgEquiv (ZMod p) (ZMod p)
    finSumFinEquiv).toEquiv.subtypeEquiv fun M =>
      (MulEquiv.isUnit_map (Matrix.reindexAlgEquiv (ZMod p) (ZMod p) finSumFinEquiv)).symm)

/-- The orbit–stabiliser theorem for the subspaces of dimension `k`. -/
theorem orbit_stabiliser (k m : ℕ) : N p (k + m) k *
    ((∏ i ∈ range k, (p ^ k - p ^ i)) * (∏ i ∈ range m, (p ^ m - p ^ i)) * p ^ (k * m)) =
      ∏ i ∈ range (k + m), (p ^ (k + m) - p ^ i) := by
  have orbit : Nat.card (MulAction.orbit (Two p k m ≃ₗ[ZMod p] Two p k m) (first p k m)) =
      N p (k + m) k := by
    rw [← card_sub (V := Two p k m) (by simp)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun U => ⟨?_, exists_smul_first⟩)
    rintro ⟨g, rfl⟩
    exact (LinearEquiv.finrank_map_eq g _).trans (finrank_first k m)
  rw [← card_stabilizer, ← card_group, ← orbit,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer _ _), mul_comm]
  exact Subgroup.card_mul_index _

omit hp in
/-- The order of `GL_m`, with the powers of `p` taken out. -/
theorem order_eq (m : ℕ) : ∏ i ∈ range m, (p ^ m - p ^ i) =
    p ^ (∑ i ∈ range m, i) * ∏ j ∈ range m, (p ^ (j + 1) - 1) := by
  rw [prod_congr rfl fun i hi => sub_pow (p := p) (mem_range.1 hi).le, prod_mul_distrib,
    prod_pow_eq_pow_sum, ← prod_range_reflect (fun j => p ^ (j + 1) - 1)]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  rw [show m - 1 - i + 1 = m - i by omega]

end Blocks

/-- grp.pgroups.elementary-abelian-subgroup-count.proof-orbit-stabiliser-on-subspaces. The general
linear group permutes the subspaces of dimension `k` transitively, and the stabiliser of one of them
is the group of invertible block triangular matrices. -/
theorem orbit_stabiliser_on_subspaces (p : ℕ) [Fact p.Prime] (n : ℕ) : Claim p n := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  refine claim_of_formula fun k hk => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := orbit_stabiliser (p := p) k m
  rw [order_eq, order_eq, order_eq] at h
  -- the powers of `p` cancel
  have exps : ∑ i ∈ range (k + m), i = ∑ i ∈ range k, i + ∑ i ∈ range m, i + k * m := by
    rw [sum_range_add, sum_add_distrib, sum_const, card_range, smul_eq_mul]; ring
  have h2 : N p (k + m) k * ((∏ j ∈ range k, (p ^ (j + 1) - 1)) *
      ∏ j ∈ range m, (p ^ (j + 1) - 1)) = ∏ j ∈ range (k + m), (p ^ (j + 1) - 1) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos pos (∑ i ∈ range (k + m), i)) ?_
    rw [← h, exps, pow_add, pow_add]; ring
  -- and so do the first `m` factors
  rw [add_comm k m, prod_range_add, add_comm m k, mul_comm (∏ j ∈ range k, _), mul_left_comm] at h2
  have h3 := Nat.eq_of_mul_eq_mul_left (prod_pos fun j _ => Nat.sub_pos_of_lt
    (Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt)) h2
  rw [← prod_range_reflect (fun j => p ^ (j + 1) - 1),
    ← prod_range_reflect (fun j => p ^ (m + j + 1) - 1)] at h3
  refine Eq.trans ?_ (h3.trans ?_)
  · congr 1
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show k - 1 - i + 1 = k - i by omega]
  · refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show m + (k - 1 - i) + 1 = k + m - i by omega]

/-! ### Proof C -/

section Hyperplane

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

/-- A subspace that is not inside the hyperplane loses one dimension: the linear form maps it onto
the field, and the intersection is the kernel. -/
theorem finrank_inter (φ : V →ₗ[ZMod p] ZMod p) {W : Submodule (ZMod p) V}
    (hW : ¬ W ≤ LinearMap.ker φ) :
    finrank (ZMod p) W = finrank (ZMod p) ↥(W ⊓ LinearMap.ker φ) + 1 := by
  have rn := (φ.domRestrict W).finrank_range_add_finrank_ker
  have onto : LinearMap.range (φ.domRestrict W) = ⊤ := by
    refine LinearMap.range_eq_top.2 (LinearMap.surjective fun e => hW fun v hv => ?_)
    exact congrArg (fun f => f ⟨v, hv⟩) e
  have ker : finrank (ZMod p) (LinearMap.ker (φ.domRestrict W)) =
      finrank (ZMod p) ↥(W ⊓ LinearMap.ker φ) := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
    rfl
  rw [onto, finrank_top, finrank_self, ker] at rn
  omega

/-- The vectors of `W` outside the hyperplane. -/
theorem card_outside (W P : Submodule (ZMod p) V) :
    Nat.card {v : V // v ∈ W ∧ v ∉ P} =
      p ^ finrank (ZMod p) W - p ^ finrank (ZMod p) ↥(W ⊓ P) := by
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (W : Set V) (P : Set V) (Set.toFinite _)
  have e : Nat.card ↥(W ⊓ P) = ((W : Set V) ∩ P).ncard := rfl
  have f : Nat.card W = (W : Set V).ncard := rfl
  have g : Nat.card {v : V // v ∈ W ∧ v ∉ P} = ((W : Set V) \ P).ncard := rfl
  rw [← card_space, ← card_space, e, f, g]
  omega

/-- The batch of `U`: there are `p ^ (n - k)` subspaces of dimension `k + 1` outside the hyperplane
that meet it in the given subspace `U` of dimension `k`. -/
theorem card_batch (φ : V →ₗ[ZMod p] ZMod p) (hφ : φ ≠ 0) {n k : ℕ}
    (hV : finrank (ZMod p) V = n + 1) (hk : k ≤ n) {U : Submodule (ZMod p) V}
    (hU : U ≤ LinearMap.ker φ) (hUk : finrank (ZMod p) U = k) :
    Nat.card {W : {W : Sub p V (k + 1) // ¬ W.1 ≤ LinearMap.ker φ} //
      W.1.1 ⊓ LinearMap.ker φ = U} = p ^ (n - k) := by
  set P := LinearMap.ker φ with hP
  -- `U + ⟨v⟩` for `v` outside `P`
  have dim (v : V) (hv : v ∉ P) : finrank (ZMod p) ↥(U ⊔ Submodule.span (ZMod p) {v}) = k + 1 := by
    have v0 : v ≠ 0 := fun e => hv (e ▸ P.zero_mem)
    have meet : U ⊓ Submodule.span (ZMod p) {v} = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
      by_contra ne
      have a0 : a ≠ 0 := fun e => ne (by rw [e, zero_smul])
      exact hv ((P.smul_mem_iff a0).1 (hU hx.1))
    have := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod p) {v})
    rwa [meet, finrank_bot, add_zero, hUk, finrank_span_singleton v0] at this
  have out (v : V) (hv : v ∉ P) : ¬ U ⊔ Submodule.span (ZMod p) {v} ≤ P := fun h =>
    hv (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  have inter (v : V) (hv : v ∉ P) : (U ⊔ Submodule.span (ZMod p) {v}) ⊓ P = U := by
    refine (Submodule.eq_of_le_of_finrank_eq (le_inf le_sup_left hU) ?_).symm
    have := finrank_inter φ (out v hv)
    rw [dim v hv] at this
    rw [hUk]
    exact Nat.succ_injective this
  let f (v : {v : V // v ∉ P}) :
      {W : {W : Sub p V (k + 1) // ¬ W.1 ≤ P} // W.1.1 ⊓ P = U} :=
    ⟨⟨⟨_, dim v v.2⟩, out v v.2⟩, inter v v.2⟩
  -- each `W` contains `p ^ (k + 1) - p ^ k` vectors outside `P`
  have count := card_of_fibres f (p ^ (k + 1) - p ^ k) fun W => by
    have e : Nat.card {v : V // v ∈ W.1.1.1 ∧ v ∉ P} = p ^ (k + 1) - p ^ k := by
      rw [card_outside, W.2, W.1.1.2, hUk]
    rw [← e]
    refine Nat.card_congr ⟨fun v => ⟨v.1.1, ?_, v.1.2⟩, fun v => ⟨⟨v.1, v.2.2⟩, ?_⟩,
      fun _ => rfl, fun _ => rfl⟩
    · have := congrArg (fun W => W.1.1.1) v.2
      exact this ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v.1.1)
    · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      refine Submodule.eq_of_le_of_finrank_eq (sup_le ?_ ?_) ((dim v.1 v.2.2).trans W.1.1.2.symm)
      · exact W.2.ge.trans inf_le_left
      · exact (Submodule.span_singleton_le_iff_mem _ _).2 v.2.1
  have total : Nat.card {v : V // v ∉ P} = p ^ (n + 1) - p ^ n := by
    have top : ¬ (⊤ : Submodule (ZMod p) V) ≤ P := fun h =>
      hφ (LinearMap.ext fun v => h (Submodule.mem_top : v ∈ ⊤))
    have r := finrank_inter φ top
    have := card_outside (⊤ : Submodule (ZMod p) V) P
    rw [finrank_top, hV] at r this
    rw [← Nat.succ_injective r] at this
    simpa using this
  rw [total, sub_pow n.le_succ, sub_pow k.le_succ, Nat.succ_sub (le_refl n),
    Nat.succ_sub (le_refl k), Nat.sub_self, Nat.sub_self, ← mul_assoc] at count
  have := Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt
    (Nat.one_lt_pow one_ne_zero hp.out.one_lt)) count
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos k) (this.symm.trans ?_)
  rw [← pow_add, Nat.sub_add_cancel hk]

/-- The subspaces inside a subspace of dimension `n`. -/
theorem card_inside {P : Submodule (ZMod p) V} {n : ℕ} (hP : finrank (ZMod p) P = n) (k : ℕ) :
    Nat.card {U : Submodule (ZMod p) V // U ≤ P ∧ finrank (ZMod p) U = k} = N p n k := by
  rw [← card_sub hP k]
  refine (Nat.card_congr (((Submodule.MapSubtype.orderIso P).toEquiv.subtypeEquiv
    (q := fun U : {U : Submodule (ZMod p) V // U ≤ P} => finrank (ZMod p) U.1 = k)
      fun U => ?_).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _
        (fun U : Submodule (ZMod p) V => finrank (ZMod p) U = k)))).symm
  have : finrank (ZMod p) (U.map P.subtype) = finrank (ZMod p) U :=
    Submodule.finrank_map_subtype_eq P U
  exact ⟨fun h => this.trans h, fun h => this.symm.trans h⟩

end Hyperplane

/-- The recursion over the hyperplane `v_n = 0`. -/
theorem recursion {n k : ℕ} (hk : k ≤ n) :
    N p (n + 1) (k + 1) = N p n (k + 1) + p ^ (n - k) * N p n k := by
  classical
  let φ : Vec p (n + 1) →ₗ[ZMod p] ZMod p := LinearMap.proj (Fin.last n)
  have hφ : φ ≠ 0 := fun e => by
    have := congrArg (fun f => f (fun _ => 1)) e
    simp [φ] at this
  have hV : finrank (ZMod p) (Vec p (n + 1)) = n + 1 := by simp
  have hP : finrank (ZMod p) (LinearMap.ker φ) = n := by
    have r := finrank_inter φ (W := ⊤) fun h =>
      hφ (LinearMap.ext fun v => h (Submodule.mem_top : v ∈ ⊤))
    rw [finrank_top, hV, top_inf_eq] at r
    exact (Nat.succ_injective r).symm
  let g (W : {W : Sub p (Vec p (n + 1)) (k + 1) // ¬ W.1 ≤ LinearMap.ker φ}) :
      {U : Submodule (ZMod p) (Vec p (n + 1)) // U ≤ LinearMap.ker φ ∧ finrank (ZMod p) U = k} :=
    ⟨W.1.1 ⊓ LinearMap.ker φ, inf_le_right, by
      have := finrank_inter φ W.2
      rw [W.1.2] at this
      exact (Nat.succ_injective this).symm⟩
  have outside := card_of_fibres g (p ^ (n - k)) fun U => by
    rw [← card_batch φ hφ hV hk U.2.1 U.2.2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun W => Subtype.ext_iff)
  rw [card_inside hP] at outside
  have inside : Nat.card {W : Sub p (Vec p (n + 1)) (k + 1) // W.1 ≤ LinearMap.ker φ} =
      N p n (k + 1) := by
    rw [← card_inside hP]
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter _
      (fun U => U ≤ LinearMap.ker φ)).trans (Equiv.subtypeEquivRight fun U => and_comm))
  rw [N, ← Nat.card_congr (Equiv.sumCompl fun W : Sub p (Vec p (n + 1)) (k + 1) =>
    W.1 ≤ LinearMap.ker φ), Nat.card_sum, inside, outside, mul_comm]

theorem N_zero (n : ℕ) : N p n 0 = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun U U' => Subtype.ext ?_⟩, ⟨⟨⊥, finrank_bot _ _⟩⟩⟩
  rw [Submodule.finrank_eq_zero.1 U.2, Submodule.finrank_eq_zero.1 U'.2]

theorem N_self (n : ℕ) : N p n n = 1 := by
  have h (U : Sub p (Vec p n) n) : U.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by simp [U.2])
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun U U' => Subtype.ext ((h U).trans (h U').symm)⟩, ⟨⟨⊤, by simp⟩⟩⟩

/-- grp.pgroups.elementary-abelian-subgroup-count.proof-split-by-a-hyperplane. For `k ≤ n` the
number of subgroups of order `p^k` of `C_p^n` is `1` modulo `p`: modulo `p` only the subspaces
inside a hyperplane count. -/
theorem split_by_a_hyperplane (p : ℕ) [Fact p.Prime] {n k : ℕ} (hk : k ≤ n) :
    Nat.card {W : Subgroup (Power p n) // Nat.card W = p ^ k} ≡ 1 [MOD p] := by
  rw [card_subgroups]
  rcases k with _ | k
  · rw [N_zero]
  induction n, hk using Nat.le_induction with
  | base => rw [N_self]
  | succ n hn ih =>
    rw [recursion (by omega)]
    have : p ^ (n - k) * N p n k ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd.2 ((dvd_pow_self p (by omega)).mul_right _))
    simpa using ih.add this

end Arche.Lessons.PGroups.CountingSubspaces
