import Arche.Lessons.Amenable.Means
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Instances.AddCircle.Defs

namespace Arche.Lessons.Amenable.Solvable

open Geometric.FreeNotAmenable (Amen loss)
open Geometric.Amenable (loss_eq Z)
open Equidecomposable (Equi Paradoxical)
open scoped Classical Pointwise

noncomputable section

variable {G : Type*} [Group G]

/-! Step 1: only finitely many elements are tested. -/

/-- A Følner set in a subgroup is a Følner set in the group. -/
lemma loss_map (H : Subgroup G) (F : Finset H) (k : H) :
    loss (F.map (Function.Embedding.subtype _)) (k : G) = loss F k := by
  unfold loss
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff, Finset.mem_map]
  intro _
  rw [not_iff_not]
  constructor
  · rintro ⟨y, hy, e⟩
    rwa [← show y = k * x from Subtype.ext e]
  · exact fun h => ⟨_, h, rfl⟩

/-- It is enough that every finite set lies in an amenable subgroup. -/
lemma of_finite_sets (h : ∀ K : Finset G, ∃ H : Subgroup G, (K : Set G) ⊆ H ∧ Amen H) :
    Amen G := by
  intro K ε hε
  obtain ⟨H, hK, am⟩ := h K
  obtain ⟨F, hF, hl⟩ := am (K.subtype (· ∈ H)) ε hε
  refine ⟨F.map (Function.Embedding.subtype _), hF.map, fun k hk => ?_⟩
  have := hl ⟨k, hK hk⟩ (by simpa using hk)
  rw [← loss_map] at this
  simpa using this

/-- Part (a). -/
lemma iff_finitely_generated : Amen G ↔ ∀ K : Finset G, Amen (Subgroup.closure (K : Set G)) :=
  ⟨fun am _ => Geometric.FreeNotAmenable.subgroup am (Subgroup.subtype _) (Subgroup.subtype_injective _),
    fun h => of_finite_sets fun K => ⟨Subgroup.closure K, Subgroup.subset_closure, h K⟩⟩

/-- Part (a), unions. -/
lemma union {I : Type*} (H : I → Subgroup G) (dir : ∀ i j, ∃ k, H i ≤ H k ∧ H j ≤ H k)
    (U : Subgroup G) (hU : (U : Set G) = ⋃ i, (H i : Set G)) (am : ∀ i, Amen (H i)) : Amen U := by
  have mem (x : U) : ∃ i, (x : G) ∈ H i := by
    have : (x : G) ∈ (U : Set G) := x.2
    rw [hU] at this
    exact Set.mem_iUnion.mp this
  have one : Nonempty I := ⟨(mem 1).choose⟩
  apply of_finite_sets
  intro K
  obtain ⟨i, hi⟩ : ∃ i, ∀ x ∈ K, (x : G) ∈ H i := by
    induction K using Finset.induction_on with
    | empty => exact ⟨one.some, by simp⟩
    | insert x K _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨j, hj⟩ := mem x
      obtain ⟨k, h1, h2⟩ := dir i j
      refine ⟨k, fun y hy => ?_⟩
      obtain rfl | hy := Finset.mem_insert.mp hy
      exacts [h2 hj, h1 (hi y hy)]
  refine ⟨(H i).subgroupOf U, fun x hx => hi x hx, ?_⟩
  let f : (H i).subgroupOf U →* H i :=
    { toFun x := ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' _ _ := rfl }
  exact Geometric.FreeNotAmenable.subgroup (am i) f fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : H i => (z : G)) h))

/-! Step 2: abelian and solvable groups. -/

/-- An abelian group with `k` generators is a quotient of `ℤ^k`. -/
lemma finitely_generated_abelian (A : Type*) [CommGroup A] (K : Finset A)
    (hK : Subgroup.closure (K : Set A) = ⊤) : Amen A := by
  let g : Fin K.card → A := fun i => (K.equivFin.symm i : A)
  let φ : (Fin K.card → Z) →* A :=
    { toFun x := ∏ i, g i ^ (x i).toAdd
      map_one' := by simp
      map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib] }
  apply Geometric.Amenable.quotient (Geometric.Amenable.lattice K.card) φ
  rw [← MonoidHom.range_eq_top]
  apply top_unique
  rw [← hK, Subgroup.closure_le]
  intro a ha
  refine ⟨Pi.mulSingle (K.equivFin ⟨a, ha⟩) (Multiplicative.ofAdd 1), ?_⟩
  show ∏ i : Fin K.card, _ = a
  rw [Finset.prod_eq_single (K.equivFin ⟨a, ha⟩)]
  · simp [g]
  · intro i _ hi; simp [Pi.mulSingle_eq_of_ne hi]
  · simp

lemma abelian (h : ∀ a b : G, a * b = b * a) : Amen G := by
  rw [iff_finitely_generated]
  intro K
  let H := Subgroup.closure (K : Set G)
  let _ : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun a b => Subtype.ext (h a b) }
  refine finitely_generated_abelian H (K.subtype (· ∈ H)) ?_
  rw [← Subgroup.closure_closure_coe_preimage (k := (K : Set G))]
  congr 1
  ext x
  simp

/-- A solvable group arises by finitely many extensions with abelian quotients. -/
lemma solvable (hG : Group.IsSolvable G) : Amen G := by
  obtain ⟨n, hn⟩ := hG
  have step (i : ℕ) : i ≤ n → Amen (Subgroup.derivedSeries G (n - i)) := by
    induction i with
    | zero =>
      intro _
      rw [Nat.sub_zero, hn]
      exact Geometric.Amenable.finiteGroup
    | succ i ih =>
      intro hi
      have e : n - i = n - (i + 1) + 1 := by omega
      have ih := ih (by omega)
      rw [e] at ih
      set j := n - (i + 1)
      let N := (Subgroup.derivedSeries G (j + 1)).subgroupOf (Subgroup.derivedSeries G j)
      have am : Amen N := by
        let f : N →* Subgroup.derivedSeries G (j + 1) :=
          { toFun x := ⟨x.1.1, x.2⟩, map_one' := rfl, map_mul' _ _ := rfl }
        exact Geometric.FreeNotAmenable.subgroup ih f fun x y h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : Subgroup.derivedSeries G (j + 1) => (z : G)) h))
      have : N.Normal := (Subgroup.derivedSeries_normal G (j + 1)).comap _
      refine Geometric.Amenable.extension N am (abelian ?_)
      intro a b
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have := Subgroup.commutator_mem_commutator (inv_mem y.2) (inv_mem x.2)
      rw [← Subgroup.derivedSeries_succ] at this
      rw [Subgroup.mem_subgroupOf]
      simpa [commutatorElement_def, mul_assoc] using this
  have top := step n le_rfl
  rw [Nat.sub_self, Subgroup.derivedSeries_zero] at top
  exact Geometric.Amenable.quotient top (⊤ : Subgroup G).subtype fun x => ⟨⟨x, trivial⟩, rfl⟩

/-! Step 3: the line and the circle. -/

/-- For an additive commutative group: the group of all maps `x ↦ x + c` and `x ↦ -x + c`. -/
def motions (A : Type*) [AddCommGroup A] : Subgroup (Equiv.Perm A) where
  carrier := {g | ∃ c, (∀ x, g x = x + c) ∨ ∀ x, g x = -x + c}
  one_mem' := ⟨0, .inl fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hg | hg⟩ ⟨d, hh | hh⟩
    · exact ⟨d + c, .inl fun x => by simp [hg, hh, add_assoc]⟩
    · exact ⟨d + c, .inr fun x => by simp [hg, hh, add_assoc]⟩
    · exact ⟨-d + c, .inr fun x => by simp [hg, hh]; abel⟩
    · exact ⟨-d + c, .inl fun x => by simp [hg, hh]; abel⟩
  inv_mem' := by
    rintro g ⟨c, hg | hg⟩
    · exact ⟨-c, .inl fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hg]; abel⟩
    · exact ⟨c, .inr fun x => by rw [Equiv.Perm.inv_eq_iff_eq, hg]; abel⟩

/-- The translations. -/
def translations (A : Type*) [AddCommGroup A] : Subgroup (motions A) where
  carrier := {g | ∃ c, ∀ x, g.1 x = x + c}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hg⟩ ⟨d, hh⟩
    exact ⟨d + c, fun x => by simp [hg, hh, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨c, hg⟩
    exact ⟨-c, fun x => by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, hg]; abel⟩

/-- The product of two motions that are not translations is a translation. -/
lemma two_flips {A : Type*} [AddCommGroup A] {g h : motions A} (hg : g ∉ translations A)
    (hh : h ∉ translations A) : g⁻¹ * h ∈ translations A := by
  obtain ⟨c, hc | hc⟩ := g.2
  · exact absurd ⟨c, hc⟩ hg
  obtain ⟨d, hd | hd⟩ := h.2
  · exact absurd ⟨d, hd⟩ hh
  refine ⟨c - d, fun x => ?_⟩
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, hc, hd]
  abel

instance (A : Type*) [AddCommGroup A] : (translations A).Normal where
  conj_mem := by
    rintro n ⟨c, hn⟩ g
    obtain ⟨d, hd | hd⟩ := g.2
    · refine ⟨c, fun x => ?_⟩
      have : g.1⁻¹ x = x - d := by rw [Equiv.Perm.inv_eq_iff_eq, hd]; abel
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, this, hn, hd]
      abel
    · refine ⟨-c, fun x => ?_⟩
      have : g.1⁻¹ x = -x + d := by rw [Equiv.Perm.inv_eq_iff_eq, hd]; abel
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, this, hn, hd]
      abel

/-- The group of the maps `x ↦ ±x + c` is amenable: the translations form an abelian subgroup
and the quotient has at most two elements. -/
lemma motions_amenable (A : Type*) [AddCommGroup A] : Amen (motions A) := by
  apply Geometric.Amenable.extension (translations A)
  · apply abelian
    rintro ⟨g, c, hg⟩ ⟨h, d, hh⟩
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext
    intro x
    simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply, hg, hh]
    abel
  · have : Finite (motions A ⧸ translations A) := by
      refine Finite.of_injective (fun q => q = 1) fun p q h => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [eq_iff_iff, QuotientGroup.eq_one_iff] at h
      rw [QuotientGroup.eq]
      by_cases hg : g ∈ translations A
      · exact mul_mem (inv_mem hg) (h.mp hg)
      · exact two_flips hg (mt h.mpr hg)
    exact Geometric.Amenable.finiteGroup

/-- The circle `ℝ/ℤ`. -/
abbrev Circ := AddCircle (1 : ℝ)

def wrap (x : ℝ) : Circ := (x : AddCircle (1 : ℝ))

lemma wrap_inj : Set.InjOn wrap (Set.Ico 0 1) := by
  intro x hx y hy h
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (by simpa using hx) (by simpa using hy)).mp h

lemma wrap_image : wrap '' Set.Ico 0 1 = Set.univ := by
  have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  rwa [zero_add] at this

/-- Each map `x ↦ ±x + c` of the line has a corresponding map of the circle. -/
lemma corresponding (g : motions ℝ) : ∃ h : motions Circ, ∀ x, wrap (g • x) = h • wrap x := by
  obtain ⟨g, c, hg | hg⟩ := g
  · refine ⟨⟨Equiv.addRight (wrap c), wrap c, .inl fun x => rfl⟩, fun x => ?_⟩
    show wrap (g x) = wrap x + wrap c
    rw [hg]; rfl
  · refine ⟨⟨(Equiv.neg _).trans (Equiv.addRight (wrap c)), wrap c, .inr fun x => rfl⟩,
      fun x => ?_⟩
    show wrap (g x) = -wrap x + wrap c
    rw [hg]; rfl

/-- The pieces of a decomposition in `[0,1)` give pieces in the circle. -/
lemma wrap_equi {A B : Set ℝ} (hA : A ⊆ Set.Ico 0 1) (hB : B ⊆ Set.Ico 0 1)
    (h : Equi (motions ℝ) A B) : Equi (motions Circ) (wrap '' A) (wrap '' B) := by
  obtain ⟨n, P, g, hP, rfl, hQ, rfl⟩ := h
  choose k hk using corresponding
  have move (i) : k (g i) • wrap '' P i = wrap '' (g i • P i) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, Set.smul_mem_smul_set hx, hk _ _⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (hk _ _).symm⟩
  have disj {Q : Fin n → Set ℝ} (hd : Pairwise (Function.onFun Disjoint Q))
      (hQ : ⋃ i, Q i ⊆ Set.Ico 0 1) :
      Pairwise (Function.onFun Disjoint fun i => wrap '' Q i) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := wrap_inj (hQ (Set.mem_iUnion.mpr ⟨j, hy⟩)) (hQ (Set.mem_iUnion.mpr ⟨i, hx⟩)) e
    exact Set.disjoint_left.mp (hd hij) hx (this ▸ hy)
  refine ⟨n, fun i => wrap '' P i, fun i => k (g i), disj hP hA, (Set.image_iUnion).symm, ?_, ?_⟩
  · simp only [move]; exact disj hQ hB
  · simp only [move]; exact (Set.image_iUnion).symm

/-- Part (c). -/
lemma line : ¬ Paradoxical (motions ℝ) (Set.Ico (0 : ℝ) 1) := by
  rintro ⟨-, B, C, hBC, e, hB, hC⟩
  have sB : B ⊆ Set.Ico 0 1 := e ▸ Set.subset_union_left
  have sC : C ⊆ Set.Ico 0 1 := e ▸ Set.subset_union_right
  apply (Means.means (motions Circ)).2 (motions_amenable Circ) Circ
  refine ⟨Set.univ_nonempty, wrap '' B, wrap '' C, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    exact Set.disjoint_left.mp hBC hx (wrap_inj (sC hy) (sB hx) h ▸ hy)
  · rw [← Set.image_union, e, wrap_image]
  · rw [← wrap_image]; exact wrap_equi sB subset_rfl hB
  · rw [← wrap_image]; exact wrap_equi sC subset_rfl hC

/-- grp.amenable.solvable.proof, parts (a), (b) and (c). -/
theorem solvable_groups :
    ((∀ (G : Type*) [Group G], Amen G ↔ ∀ K : Finset G,
        Amen (Subgroup.closure (K : Set G))) ∧
      ∀ (G I : Type*) [Group G] (H : I → Subgroup G), (∀ i j, ∃ k, H i ≤ H k ∧ H j ≤ H k) →
        ∀ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G) → (∀ i, Amen (H i)) → Amen U) ∧
    ((∀ (G : Type*) [Group G], (∀ a b : G, a * b = b * a) → Amen G) ∧
      ∀ (G : Type*) [Group G], Group.IsSolvable G → Amen G) ∧
    ((∀ g : Equiv.Perm ℝ, g ∈ motions ℝ ↔ ∃ c, (∀ x, g x = x + c) ∨ ∀ x, g x = -x + c) ∧
      ¬ Paradoxical (motions ℝ) (Set.Ico (0 : ℝ) 1)) :=
  ⟨⟨fun _ _ => iff_finitely_generated, fun _ _ _ H d U hU am => union H d U hU am⟩,
    ⟨fun _ _ => abelian, fun _ _ => solvable⟩, fun _ => Iff.rfl, line⟩

end

end Arche.Lessons.Amenable.Solvable
