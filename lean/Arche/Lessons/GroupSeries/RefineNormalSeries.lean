import Arche.Lessons.GroupSeries.SchreierRefinement
import Mathlib.Order.ModularLattice
import Mathlib.Order.Sublattice

/-!
Two normal series of a group have equivalent normal refinements with projective matched factors: by
the butterfly grid with elements, and by a computation in the modular lattice of normal subgroups.
-/

namespace Arche.Lessons.GroupSeries.RefineNormalSeries

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.GroupSeries.SchreierRefinement
open scoped Pointwise

universe u

section Projective

variable {G : Type u} [Group G]

/-- grp.series.perspective-factors: a quotient of subgroups `A / B` of `G`, that is `B ⊴ A`. -/
def IsQuotient (x : Subgroup G × Subgroup G) : Prop :=
  x.2 ≤ x.1 ∧ (x.2.subgroupOf x.1).Normal

/-- Case 1 of grp.series.perspective-factors, for `x = A / B` and `y = C / D`: here `C ≤ A`, `A = BC`
and `D = B ∩ C`. -/
def PerspectiveDown (x y : Subgroup G × Subgroup G) : Prop :=
  IsQuotient x ∧ IsQuotient y ∧ y.1 ≤ x.1 ∧ (x.1 : Set G) = (x.2 : Set G) * (y.1 : Set G) ∧
    y.2 = x.2 ⊓ y.1

/-- grp.series.perspective-factors: perspective quotients. -/
def Perspective (x y : Subgroup G × Subgroup G) : Prop :=
  PerspectiveDown x y ∨ PerspectiveDown y x

/-- grp.series.perspective-factors: projective quotients. -/
def Projective (x y : Subgroup G × Subgroup G) : Prop :=
  IsQuotient x ∧ Relation.ReflTransGen Perspective x y

/-- Perspective quotients are isomorphic, by the second isomorphism theorem. -/
theorem PerspectiveDown.factorIso {x y : Subgroup G × Subgroup G} (h : PerspectiveDown x y) :
    FactorIso x.1 x.2 y.1 y.2 := by
  obtain ⟨⟨hle, hn⟩, _, hyx, hm, he⟩ := h
  have := factorIso_second hn hle hyx fun g hg => by
    obtain ⟨b, hb, c, hc, rfl⟩ : g ∈ (x.2 : Set G) * (y.1 : Set G) := hm ▸ hg
    exact mul_mem (Subgroup.mem_sup_left hb) (Subgroup.mem_sup_right hc)
  exact factorIso_symm (factorIso_congr this rfl (by rw [he, inf_comm]) rfl rfl)

/-- Projective quotients are isomorphic. -/
theorem Projective.factorIso {x y : Subgroup G × Subgroup G} (h : Projective x y) :
    FactorIso x.1 x.2 y.1 y.2 := by
  obtain ⟨hx, h⟩ := h
  induction h with
  | refl => exact factorIso_refl hx.2
  | tail _ h ih =>
    exact factorIso_trans ih (h.elim (fun h => h.factorIso) fun h => factorIso_symm h.factorIso)

/-- Two quotients that are perspective to a common one below them are projective. -/
theorem projective_of_common {x y z : Subgroup G × Subgroup G} (h : PerspectiveDown x z)
    (h' : PerspectiveDown y z) : Projective x y :=
  have a : Perspective x z := Or.inl h
  have b : Perspective z y := Or.inr h'
  ⟨h.1, (Relation.ReflTransGen.single a).tail b⟩

end Projective

section Common

variable {G : Type u} [Group G]

/-- Equivalent series, with a bijection under which matched factors are not only isomorphic but
projective. -/
def ProjectivelyEquivalent (S T : Series G) : Prop :=
  ∃ σ : Fin S.length ≃ Fin T.length, ∀ i,
    FactorIso (S.term i.castSucc) (S.term i.succ) (T.term (σ i).castSucc) (T.term (σ i).succ) ∧
    Projective (S.term i.castSucc, S.term i.succ) (T.term (σ i).castSucc, T.term (σ i).succ)

theorem ProjectivelyEquivalent.equivalent {S T : Series G} (h : ProjectivelyEquivalent S T) :
    S.Equivalent T := let ⟨σ, h⟩ := h; ⟨σ, fun i => (h i).1⟩

theorem projectivelyEquivalent_of_param {ι : Type*} {S T : Series G} (e : ι ≃ Fin S.length)
    (e' : ι ≃ Fin T.length)
    (h : ∀ x, Projective (tm S (e x), tm S (e x + 1)) (tm T (e' x), tm T (e' x + 1))) :
    ProjectivelyEquivalent S T :=
  ⟨e.symm.trans e', fun i => by
    have := h (e.symm i)
    simp only [Equiv.apply_symm_apply] at this
    simp only [term_succ, term_castSucc, Equiv.trans_apply]
    exact ⟨this.factorIso, this⟩⟩

/-- Without their repeated terms the series are still matched, by the same bijection: it sends the
trivial factors to the trivial factors. -/
theorem reduced_projectivelyEquivalent {S T : Series G} (h : ProjectivelyEquivalent S T) :
    ProjectivelyEquivalent (reduced S) (reduced T) := by
  obtain ⟨σ, h⟩ := h
  simp only [term_succ, term_castSucc] at h
  obtain ⟨e, he⟩ := exists_reduced_pos S
  obtain ⟨e', he'⟩ := exists_reduced_pos T
  let τ : {i : Fin S.length // tm S (i + 1) ≠ tm S i} ≃
      {i : Fin T.length // tm T (i + 1) ≠ tm T i} := σ.subtypeEquiv fun i => by
    rw [← not_iff_not, not_not, not_not]
    have a := factorIso_le_iff (h i).1
    exact ⟨fun hh => le_antisymm (tm_antitone T (Nat.le_succ _)) (a.1 hh.ge),
      fun hh => le_antisymm (tm_antitone S (Nat.le_succ _)) (a.2 hh.ge)⟩
  refine projectivelyEquivalent_of_param (Equiv.refl _)
    ((e.toEquiv.trans τ).trans e'.symm.toEquiv) fun k => ?_
  have h1 := he k
  have h2 := he' (e'.symm (τ (e k)))
  rw [OrderIso.apply_symm_apply] at h2
  have h3 := (h (e k).1).2
  rw [← h1.1, ← h1.2] at h3
  exact h2.1 ▸ h2.2 ▸ h3

/-- grp.series.refinement-of-normal-series: the claim of the theorem, for two normal series `S` with
terms `Hᵢ` and `T` with terms `Kⱼ`. Here `cell S T i j` is `Hᵢ,ⱼ = Hᵢ₊₁(Hᵢ ∩ Kⱼ)`, `cell T S j i` is
`Kⱼ,ᵢ`, and `grid S T _` is the series `ℋ*` with the term `Hᵢ,ⱼ` at the position `in + j`. -/
structure Claim (S T : Series G) (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : Prop where
  normal_left : ∀ i < S.length, ∀ j ≤ T.length, (cell S T i j).Normal ∧
    (cell S T i j : Set G) = (tm S (i + 1) : Set G) * ((tm S i ⊓ tm T j : Subgroup G) : Set G)
  normal_right : ∀ j < T.length, ∀ i ≤ S.length, (cell T S j i).Normal ∧
    (cell T S j i : Set G) = (tm T (j + 1) : Set G) * ((tm T j ⊓ tm S i : Subgroup G) : Set G)
  isNormal : (grid S T h').IsNormal ∧ (grid T S h).IsNormal
  refines : (grid S T h').Refines S ∧ (grid T S h).Refines T
  equivalent : ProjectivelyEquivalent (grid S T h') (grid T S h)
  strict : S.Strict → T.Strict → ∃ S' T' : Series G, S'.IsNormal ∧ T'.IsNormal ∧ S'.Refines S ∧
    T'.Refines T ∧ ProjectivelyEquivalent S' T' ∧ S'.Strict ∧ T'.Strict

/-- `Xᵢⱼ / Yᵢⱼ` with `Xᵢⱼ = Hᵢ ∩ Kⱼ` and `Yᵢⱼ = (Hᵢ₊₁ ∩ Kⱼ)(Hᵢ ∩ Kⱼ₊₁)`. -/
def body (S T : Series G) (i j : ℕ) : Subgroup G × Subgroup G :=
  (tm S i ⊓ tm T j, tm S (i + 1) ⊓ tm T j ⊔ tm S i ⊓ tm T (j + 1))

theorem body_comm (S T : Series G) (i j : ℕ) : body T S j i = body S T i j := by
  rw [body, body, inf_comm, inf_comm (tm T (j + 1)), inf_comm (tm T j), sup_comm]

/-- The bookkeeping of positions: the theorem follows from the normality of the `Hᵢ,ⱼ` and from the
perspectivity in each cell. -/
theorem claim_of_cells {S T : Series G} (h : 1 ≤ S.length) (h' : 1 ≤ T.length)
    (n1 : ∀ i j, (cell S T i j).Normal ∧
      (cell S T i j : Set G) = (tm S (i + 1) : Set G) * ((tm S i ⊓ tm T j : Subgroup G) : Set G))
    (n2 : ∀ j i, (cell T S j i).Normal ∧
      (cell T S j i : Set G) = (tm T (j + 1) : Set G) * ((tm T j ⊓ tm S i : Subgroup G) : Set G))
    (p1 : ∀ i j, PerspectiveDown (cell S T i j, cell S T i (j + 1)) (body S T i j))
    (p2 : ∀ j i, PerspectiveDown (cell T S j i, cell T S j (i + 1)) (body T S j i)) :
    Claim S T h h' := by
  have hn : (grid S T h').IsNormal ∧ (grid T S h).IsNormal :=
    ⟨fun _ => (n1 _ _).1, fun _ => (n2 _ _).1⟩
  have he : ProjectivelyEquivalent (grid S T h') (grid T S h) := by
    refine projectivelyEquivalent_of_param (S := grid S T h') (T := grid T S h)
      (finProdFinEquiv (m := S.length) (n := T.length))
      ((Equiv.prodComm _ _).trans (finProdFinEquiv (m := T.length) (n := S.length))) ?_
    rintro ⟨i, j⟩
    change Projective (tm _ (j + T.length * i), tm _ (j + T.length * i + 1))
      (tm _ (i + S.length * j), tm _ (i + S.length * j + 1))
    rw [add_right_comm, add_right_comm (i : ℕ), tm_grid S T h' i.2 j.2.le,
      tm_grid S T h' i.2 j.2, tm_grid T S h j.2 i.2.le, tm_grid T S h j.2 i.2]
    exact projective_of_common (p1 i j) (body_comm S T i j ▸ p2 j i)
  exact ⟨fun i _ j _ => n1 i j, fun j _ i _ => n2 j i, hn, ⟨grid_refines h', grid_refines h⟩, he,
    fun hS hT => ⟨_, _, reduced_isNormal hn.1, reduced_isNormal hn.2,
      reduced_refines hS (grid_refines h'), reduced_refines hT (grid_refines h),
      reduced_projectivelyEquivalent he, reduced_strict _, reduced_strict _⟩⟩

end Common

section ProofA

variable {G : Type u} [Group G]

/-- The product of two normal subgroups is a normal subgroup. -/
theorem product_normal {P Q : Subgroup G} (hP : P.Normal) (hQ : Q.Normal) :
    (P ⊔ Q).Normal ∧ ((P ⊔ Q : Subgroup G) : Set G) = (P : Set G) * (Q : Set G) := by
  have e := Subgroup.normal_mul P Q
  refine ⟨⟨fun x hx g => ?_⟩, e⟩
  obtain ⟨p, hp, q, hq, rfl⟩ : x ∈ (P : Set G) * (Q : Set G) := e ▸ hx
  have : g * (p * q) * g⁻¹ = (g * p * g⁻¹) * (g * q * g⁻¹) := by group
  rw [this]
  exact mul_mem (Subgroup.mem_sup_left (hP.conj_mem p hp g))
    (Subgroup.mem_sup_right (hQ.conj_mem q hq g))

theorem inter_normal {P Q : Subgroup G} (hP : P.Normal) (hQ : Q.Normal) : (P ⊓ Q).Normal :=
  ⟨fun x hx g => ⟨hP.conj_mem x hx.1 g, hQ.conj_mem x hx.2 g⟩⟩

theorem cell_normal {S T : Series G} (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) :
    (cell S T i j).Normal ∧
      (cell S T i j : Set G) = (tm S (i + 1) : Set G) * ((tm S i ⊓ tm T j : Subgroup G) : Set G) :=
  product_normal (isNormal_iff.1 hS _) (inter_normal (isNormal_iff.1 hS i) (isNormal_iff.1 hT j))

/-- Part 3 of the grid theorem, with elements: the `(i, j)` factor of `ℋ*` is perspective to
`Xᵢⱼ / Yᵢⱼ`. -/
theorem cell_perspective {S T : Series G} (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) :
    PerspectiveDown (cell S T i j, cell S T i (j + 1)) (body S T i j) := by
  have hSi := tm_antitone S i.le_succ
  have hTj := tm_antitone T j.le_succ
  have hY : (body S T i j).2.Normal := (product_normal
    (inter_normal (isNormal_iff.1 hS (i + 1)) (isNormal_iff.1 hT j))
    (inter_normal (isNormal_iff.1 hS i) (isNormal_iff.1 hT (j + 1)))).1
  have hle : cell S T i (j + 1) ≤ cell S T i j := cell_antitone S T i j.le_succ
  refine ⟨⟨hle, normal_of_normal (cell_normal hS hT i (j + 1)).1⟩,
    ⟨sup_le (inf_le_inf_right _ hSi) (inf_le_inf_left _ hTj), normal_of_normal hY⟩,
    le_sup_right, Set.Subset.antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ : x ∈ (tm S (i + 1) : Set G) * ((tm S i ⊓ tm T j : Subgroup G) : Set G) :=
      (cell_normal hS hT i j).2 ▸ hx
    exact ⟨a, Subgroup.mem_sup_left ha, b, hb, rfl⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem (hle ha) (Subgroup.mem_sup_right hb)
  · refine sup_le (fun x hx => ⟨Subgroup.mem_sup_left hx.1, hSi hx.1, hx.2⟩)
      fun x hx => ⟨Subgroup.mem_sup_right hx, hx.1, hTj hx.2⟩
  · rintro x ⟨hx, hx'⟩
    obtain ⟨a, ha, b, hb, rfl⟩ :
        x ∈ (tm S (i + 1) : Set G) * ((tm S i ⊓ tm T (j + 1) : Subgroup G) : Set G) :=
      (cell_normal hS hT i (j + 1)).2 ▸ hx
    exact mul_mem (Subgroup.mem_sup_left
      ⟨ha, (mul_mem_cancel_right (show b ∈ tm T j from hTj hb.2)).1 hx'.2⟩)
      (Subgroup.mem_sup_right hb)

/-- grp.series.refinement-of-normal-series.proof-butterfly-with-normal-terms -/
theorem by_normal_grid (S T : Series G) (hS : S.IsNormal) (hT : T.IsNormal) (h : 1 ≤ S.length)
    (h' : 1 ≤ T.length) : Claim S T h h' :=
  claim_of_cells h h' (cell_normal hS hT) (cell_normal hT hS) (cell_perspective hS hT)
    (cell_perspective hT hS)

end ProofA

section ProofB

section Lattice

variable {α : Type*} [Lattice α] {a b : ℕ → α}

/-- `aᵢ,ⱼ = aᵢ₊₁ ∨ (aᵢ ∧ bⱼ)`, for two chains in a lattice. -/
def latticeCell (a b : ℕ → α) (i j : ℕ) : α := a (i + 1) ⊔ a i ⊓ b j

/-- The first equality of the cell: `u ∨ w = aᵢ,ⱼ`. -/
theorem lattice_sup (hb : Antitone b) (i j : ℕ) :
    a i ⊓ b j ⊔ latticeCell a b i (j + 1) = latticeCell a b i j := by
  have hle : a i ⊓ b (j + 1) ≤ a i ⊓ b j := inf_le_inf_left _ (hb j.le_succ)
  rw [latticeCell, latticeCell, sup_left_comm, sup_eq_left.2 hle]

/-- The second equality of the cell: `u ∧ w = d`, by the modular law. -/
theorem lattice_inf [IsModularLattice α] (ha : Antitone a) (hb : Antitone b) (i j : ℕ) :
    a i ⊓ b j ⊓ latticeCell a b i (j + 1) = a (i + 1) ⊓ b j ⊔ a i ⊓ b (j + 1) := by
  have hp : a i ⊓ b (j + 1) ≤ a i ⊓ b j := inf_le_inf_left _ (hb j.le_succ)
  have key : (a i ⊓ b (j + 1) ⊔ a (i + 1)) ⊓ (a i ⊓ b j) =
      a i ⊓ b (j + 1) ⊔ a (i + 1) ⊓ (a i ⊓ b j) := sup_inf_assoc_of_le _ hp
  rw [← inf_assoc (a (i + 1)), inf_eq_left.2 (ha i.le_succ)] at key
  rw [latticeCell, inf_comm, sup_comm (a (i + 1)), key, sup_comm]

end Lattice

/-- The normal subgroups of `G`, with intersection and product, form a lattice. -/
def normalSubgroups (G : Type u) [Group G] : Sublattice (Subgroup G) where
  carrier := {N | N.Normal}
  supClosed' _ hP _ hQ := (product_normal hP hQ).1
  infClosed' _ hP _ hQ := inter_normal hP hQ

/-- The lattice of normal subgroups is modular, by Dedekind's law. -/
instance (G : Type u) [Group G] : IsModularLattice (normalSubgroups G) where
  sup_inf_le_assoc_of_le {P} Q R hPR := by
    rintro x ⟨hx, hxR⟩
    obtain ⟨p, hp, q, hq, rfl⟩ : x ∈ (P.1 : Set G) * (Q.1 : Set G) :=
      (product_normal P.2 Q.2).2 ▸ hx
    exact mul_mem (Subgroup.mem_sup_left hp)
      (Subgroup.mem_sup_right ⟨hq, (mul_mem_cancel_left (hPR hp)).1 hxR⟩)

variable {G : Type u} [Group G]

/-- The terms of a normal series as a chain in the lattice of normal subgroups. -/
def chain {S : Series G} (hS : S.IsNormal) (i : ℕ) : normalSubgroups G :=
  ⟨tm S i, isNormal_iff.1 hS i⟩

theorem chain_antitone {S : Series G} (hS : S.IsNormal) : Antitone (chain hS) :=
  fun _ _ h => tm_antitone S h

/-- For normal subgroups `P` and `Q` the quotients `PQ / Q` and `P / (P ∩ Q)` are perspective. -/
theorem perspective_of_normal (P Q : normalSubgroups G) :
    PerspectiveDown (((P ⊔ Q : normalSubgroups G) : Subgroup G), (Q : Subgroup G))
      ((P : Subgroup G), ((P ⊓ Q : normalSubgroups G) : Subgroup G)) :=
  ⟨⟨show Q ≤ P ⊔ Q from le_sup_right, normal_of_normal Q.2⟩,
    ⟨show P ⊓ Q ≤ P from inf_le_left, normal_of_normal (P ⊓ Q).2⟩,
    show P ≤ P ⊔ Q from le_sup_left, by
      rw [sup_comm]; exact (product_normal Q.2 P.2).2, congrArg Subtype.val (inf_comm P Q)⟩

/-- The two equalities of the cell, read in the group. -/
theorem lattice_perspective {S T : Series G} (hS : S.IsNormal) (hT : T.IsNormal) (i j : ℕ) :
    PerspectiveDown (cell S T i j, cell S T i (j + 1)) (body S T i j) := by
  have h := perspective_of_normal (chain hS i ⊓ chain hT j)
    (latticeCell (chain hS) (chain hT) i (j + 1))
  rw [lattice_sup (chain_antitone hT), lattice_inf (chain_antitone hS) (chain_antitone hT)] at h
  exact h

/-- grp.series.refinement-of-normal-series.proof-modular-lattice-perspectivity -/
theorem by_modular_lattice (S T : Series G) (hS : S.IsNormal) (hT : T.IsNormal)
    (h : 1 ≤ S.length) (h' : 1 ≤ T.length) : Claim S T h h' :=
  claim_of_cells h h'
    (fun i j => ⟨(latticeCell (chain hS) (chain hT) i j).2,
      (product_normal (chain hS (i + 1)).2 (chain hS i ⊓ chain hT j).2).2⟩)
    (fun j i => ⟨(latticeCell (chain hT) (chain hS) j i).2,
      (product_normal (chain hT (j + 1)).2 (chain hT j ⊓ chain hS i).2).2⟩)
    (lattice_perspective hS hT) (lattice_perspective hT hS)

end ProofB

end Arche.Lessons.GroupSeries.RefineNormalSeries
