import Mathlib

namespace Arche.Lessons.Cosets.Poincare

open Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.intersection-of-cosets.proof-translate-a-common-point
theorem commonRepresentativeIntersection (H K : Subgroup G) (a : G) :
    a • (↑(H ⊓ K) : Set G) = (a • (H : Set G)) ∩ (a • (K : Set G)) := by
  ext x
  simp only [Set.mem_inter_iff, mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_inf]

theorem sameCosetOfIntersection (H K : Subgroup G) (x y : G) :
    ((x : G ⧸ (H ⊓ K)) = (y : G ⧸ (H ⊓ K))) ↔
      (x : G ⧸ H) = (y : G ⧸ H) ∧ (x : G ⧸ K) = (y : G ⧸ K) := by
  simp only [QuotientGroup.eq, Subgroup.mem_inf]

theorem intersectionCosetRenamed (H K : Subgroup G) {a b c : G}
    (hc : c ∈ (a • (H : Set G)) ∩ (b • (K : Set G))) :
    (a • (H : Set G)) ∩ (b • (K : Set G)) = c • (↑(H ⊓ K) : Set G) := by
  have ha := (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp hc.1)
  have hb := (leftCoset_eq_iff K).mpr ((mem_leftCoset_iff b).mp hc.2)
  rw [ha, hb, commonRepresentativeIntersection]

theorem cosetsMeetIffDifferenceInProduct (H K : Subgroup G) (a b : G) :
    ((a • (H : Set G)) ∩ (b • (K : Set G))).Nonempty ↔ a⁻¹ * b ∈ (H : Set G) * K := by
  constructor
  · rintro ⟨x, hx⟩
    have hh := (mem_leftCoset_iff a).mp hx.1
    have hk := (mem_leftCoset_iff b).mp hx.2
    exact Set.mem_mul.mpr ⟨a⁻¹ * x, hh, (b⁻¹ * x)⁻¹, K.inv_mem hk, by group⟩
  · intro hx
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp hx
    have e : a * h = b * k⁻¹ := by
      calc
        a * h = (a * (h * k)) * k⁻¹ := by simp [mul_assoc]
        _ = b * k⁻¹ := by rw [eq, mul_inv_cancel_left]
    refine ⟨a * h, (mem_leftCoset_iff a).mpr ?_, (mem_leftCoset_iff b).mpr ?_⟩
    · simpa only [inv_mul_cancel_left] using hh
    · rw [e, inv_mul_cancel_left]
      exact K.inv_mem hk

-- grp.cosets.index-of-intersection.proof-inject-cosets
def cosetsInsideFirstSubgroup (H K : Subgroup G) : (H ⧸ (H ⊓ K).subgroupOf H) ↪ G ⧸ K where
  toFun := Quotient.map' (fun h : H => h.val) (by
    intro x y h
    exact QuotientGroup.leftRel_apply.mpr ((QuotientGroup.leftRel_apply.mp h).2))
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro h k eq
    exact QuotientGroup.eq.mpr ⟨H.mul_mem (H.inv_mem h.property) k.property, QuotientGroup.eq.mp eq⟩

theorem cosetsInsideFirstSubgroupRange (H K : Subgroup G) (g : G) :
    (g : G ⧸ K) ∈ Set.range (cosetsInsideFirstSubgroup H K) ↔
      g • (K : Set G) ⊆ (H : Set G) * (K : Set G) := by
  constructor
  · rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn' x ?_
    intro h eq
    have e : (h.val : G ⧸ K) = (g : G ⧸ K) := eq
    rw [← (leftCoset_eq_iff K).mpr (QuotientGroup.eq.mp e)]
    intro x hx
    exact Set.mem_mul.mpr ⟨h.val, h.property, h.val⁻¹ * x, (mem_leftCoset_iff _).mp hx,
      by rw [mul_inv_cancel_left]⟩
  · intro included
    have gmem : g ∈ g • (K : Set G) := (mem_leftCoset_iff _).mpr (by simp)
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp (included gmem)
    refine ⟨QuotientGroup.mk (⟨h, hh⟩ : H), QuotientGroup.eq.mpr ?_⟩
    change k ∈ K at hk
    simpa only [inv_mul_cancel_left] using hk

theorem cosetsInsideFirstSubgroupOntoIff (H K : Subgroup G) :
    Function.Surjective (cosetsInsideFirstSubgroup H K) ↔
      (H : Set G) * (K : Set G) = Set.univ := by
  constructor
  · intro onto
    apply Set.eq_univ_of_forall
    intro g
    apply (cosetsInsideFirstSubgroupRange H K g).mp (onto (QuotientGroup.mk g))
    exact (mem_leftCoset_iff _).mpr (by simp)
  · intro e y
    refine Quotient.inductionOn' y ?_
    intro g
    exact (cosetsInsideFirstSubgroupRange H K g).mpr (by rw [e]; exact Set.subset_univ _)

private theorem finiteEmbeddingCard {A B : Type*} [Finite B] (f : A ↪ B) :
    Nat.card A ≤ Nat.card B ∧ (Nat.card A = Nat.card B ↔ Function.Surjective f) := by
  let : Finite A := Finite.of_injective _ f.injective
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine ⟨Fintype.card_le_of_injective _ f.injective, ?_⟩
  constructor
  · exact fun eq => (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, eq⟩ |>.2
  · exact fun onto => Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, onto⟩)

theorem indexInsideFirstSubgroup (H K : Subgroup G) (fk : K.index ≠ 0) :
    (H ⊓ K).relIndex H ≠ 0 ∧ (H ⊓ K).relIndex H ≤ K.index ∧
      ((H ⊓ K).relIndex H = K.index ↔ (H : Set G) * (K : Set G) = Set.univ) := by
  let : Finite (G ⧸ K) := index_ne_zero_iff_finite.mp fk
  let f := cosetsInsideFirstSubgroup H K
  let : Finite (H ⧸ (H ⊓ K).subgroupOf H) := Finite.of_injective _ f.injective
  refine ⟨Nat.card_pos.ne', (finiteEmbeddingCard f).1, ?_⟩
  exact (finiteEmbeddingCard f).2.trans (cosetsInsideFirstSubgroupOntoIff H K)

-- grp.cosets.poincare.proof-tower-then-inject
theorem poincareByTower (H K : Subgroup G) (fh : H.index ≠ 0) (fk : K.index ≠ 0) :
    (H ⊓ K).index ≠ 0 ∧ (H ⊓ K).index ≤ H.index * K.index := by
  have inner := indexInsideFirstSubgroup H K fk
  rw [← relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)]
  exact ⟨mul_ne_zero inner.1 fh, by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right H.index inner.2.1⟩

-- grp.cosets.poincare.proof-inject-into-pairs-of-cosets
def cosetPairEmbedding (H K : Subgroup G) : (G ⧸ H ⊓ K) ↪ (G ⧸ H) × (G ⧸ K) where
  toFun := Quotient.lift (fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) (by
    intro x y h
    exact Prod.ext_iff.mpr ((sameCosetOfIntersection H K x y).mp (Quotient.sound h)))
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y eq
    exact (sameCosetOfIntersection H K x y).mpr (Prod.ext_iff.mp eq)

theorem poincareByPairs (H K : Subgroup G) (fh : H.index ≠ 0) (fk : K.index ≠ 0) :
    (H ⊓ K).index ≠ 0 ∧ (H ⊓ K).index ≤ H.index * K.index := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp fh
  let : Finite (G ⧸ K) := index_ne_zero_iff_finite.mp fk
  let f := cosetPairEmbedding H K
  let : Finite (G ⧸ H ⊓ K) := Finite.of_injective _ f.injective
  refine ⟨Nat.card_pos.ne', ?_⟩
  simpa only [Subgroup.index, Nat.card_prod] using (finiteEmbeddingCard f).1

-- grp.cosets.index-of-intersection-equality.proof-tower
theorem poincareEqualityByTower (H K : Subgroup G) (fh : H.index ≠ 0) (fk : K.index ≠ 0) :
    ((H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ) ∧
      ((H : Set G) * (K : Set G) = Set.univ ↔ (K : Set G) * (H : Set G) = Set.univ) := by
  constructor
  · rw [← relIndex_mul_index (inf_le_left : H ⊓ K ≤ H), Nat.mul_comm H.index,
      Nat.mul_left_inj fh]
    exact (indexInsideFirstSubgroup H K fk).2.2
  · have invert (A B : Subgroup G) (h : (A : Set G) * (B : Set G) = Set.univ) :
        (B : Set G) * (A : Set G) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      have m : g⁻¹ ∈ (A : Set G) * (B : Set G) := by rw [h]; trivial
      obtain ⟨a, ha, b, hb, eq⟩ := Set.mem_mul.mp m
      exact Set.mem_mul.mpr ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha,
        by simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv eq⟩
    exact ⟨invert H K, invert K H⟩

-- grp.cosets.index-of-intersection-equality.proof-onto-pairs
theorem cosetPairInImageIffMeet (H K : Subgroup G) (a b : G) :
    ((a : G ⧸ H), (b : G ⧸ K)) ∈ Set.range (cosetPairEmbedding H K) ↔
      ((a • (H : Set G)) ∩ (b • (K : Set G))).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn' x ?_
    intro g hx
    have gp : ((g : G ⧸ H), (g : G ⧸ K)) = ((a : G ⧸ H), (b : G ⧸ K)) := hx
    obtain ⟨left, right⟩ := Prod.ext_iff.mp gp
    exact ⟨g, (mem_leftCoset_iff a).mpr (QuotientGroup.eq.mp left.symm),
      (mem_leftCoset_iff b).mpr (QuotientGroup.eq.mp right.symm)⟩
  · rintro ⟨g, hg, hk⟩
    exact ⟨QuotientGroup.mk g, Prod.ext
      (QuotientGroup.eq.mpr ((mem_leftCoset_iff a).mp hg)).symm
      (QuotientGroup.eq.mpr ((mem_leftCoset_iff b).mp hk)).symm⟩

theorem poincareEqualityByPairs (H K : Subgroup G) (fh : H.index ≠ 0) (fk : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  let : Finite (G ⧸ H) := index_ne_zero_iff_finite.mp fh
  let : Finite (G ⧸ K) := index_ne_zero_iff_finite.mp fk
  change Nat.card (G ⧸ H ⊓ K) = Nat.card (G ⧸ H) * Nat.card (G ⧸ K) ↔ _
  rw [← Nat.card_prod, (finiteEmbeddingCard (cosetPairEmbedding H K)).2]
  constructor
  · intro onto
    apply Set.eq_univ_of_forall
    intro b
    have meets := (cosetPairInImageIffMeet H K 1 b).mp (onto _)
    simpa using (cosetsMeetIffDifferenceInProduct H K 1 b).mp meets
  · rintro eq ⟨a, b⟩
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    apply (cosetPairInImageIffMeet H K x y).mpr
    apply (cosetsMeetIffDifferenceInProduct H K x y).mpr
    rw [eq]
    trivial

section

open Subgroup
open scoped BigOperators Pointwise

variable {G : Type*} [Group G]

-- grp.cosets.index-of-intersection-divides.proof-two-towers
theorem poincareDivisibilityByTwoTowers (H K L : Subgroup G)
    (_fk : K.index ≠ 0) (prod : (L : Set G) = (H : Set G) * (K : Set G)) :
    (H ⊓ K).index * L.index = H.index * K.index ∧
      (H ⊓ K).index ∣ H.index * K.index := by
  have HL : H ≤ L := fun x hx => by
    change x ∈ (L : Set G)
    rw [prod]
    exact Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  have KL : K ≤ L := fun x hx => by
    change x ∈ (L : Set G)
    rw [prod]
    exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩
  have towerK := relIndex_mul_index KL
  let A := H.subgroupOf L
  let B := K.subgroupOf L
  have inside : (A : Set L) * (B : Set L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have xm : x.val ∈ (H : Set G) * (K : Set G) := prod ▸ x.property
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp xm
    exact Set.mem_mul.mpr ⟨⟨h, HL hh⟩, hh, ⟨k, KL hk⟩, hk, Subtype.ext eq⟩
  -- Each B-coset has a representative in A, with no counting hypothesis.
  let f := cosetsInsideFirstSubgroup A B
  have onto := (cosetsInsideFirstSubgroupOntoIff A B).mpr inside
  have size : (A ⊓ B).relIndex A = B.index :=
    Nat.card_congr (Equiv.ofBijective f ⟨f.injective, onto⟩)
  have infInside : A ⊓ B = (H ⊓ K).subgroupOf L := by
    ext x
    rfl
  change (A ⊓ B).relIndex A = K.relIndex L at size
  rw [infInside, Subgroup.relIndex_subgroupOf HL] at size
  have equation : (H ⊓ K).index * L.index = H.index * K.index := by
    rw [← relIndex_mul_index (inf_le_left : H ⊓ K ≤ H), size, mul_comm (K.relIndex L) H.index,
      mul_assoc, towerK]
  exact ⟨equation, ⟨L.index, equation.symm⟩⟩

/-- The positive factors of the finite product also give both finiteness conclusions. -/
theorem finiteProductByTwoTowers (H K L : Subgroup G) (fh : H.index ≠ 0)
    (fk : K.index ≠ 0) (prod : (L : Set G) = (H : Set G) * (K : Set G)) :
    L.index ≠ 0 ∧ (H ⊓ K).index ≠ 0 ∧
    H.index * K.index = (H ⊓ K).index * L.index ∧
    (H ⊓ K).index ∣ H.index * K.index := by
  obtain ⟨eq, dvd⟩ := poincareDivisibilityByTwoTowers H K L fk prod
  have pos : (H ⊓ K).index * L.index ≠ 0 := by rw [eq]; exact mul_ne_zero fh fk
  exact ⟨right_ne_zero_of_mul pos, left_ne_zero_of_mul pos, eq.symm, dvd⟩

-- grp.cosets.coprime-indices.proof-both-indices-divide
theorem poincareCoprimeByBothTowers (H K : Subgroup G)
    (fh : H.index ≠ 0) (fk : K.index ≠ 0) (coprime : H.index.Coprime K.index) :
    (H ⊓ K).index = H.index * K.index ∧
      (H : Set G) * (K : Set G) = Set.univ ∧ (K : Set G) * (H : Set G) = Set.univ := by
  have bound := poincareByTower H K fh fk
  have towerH := relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  have towerK := relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have ndvd : K.index ∣ H.index * (H ⊓ K).relIndex H := by
    rw [mul_comm H.index, towerH, ← towerK]
    exact dvd_mul_left _ _
  obtain ⟨d, eqd⟩ := coprime.symm.dvd_of_dvd_mul_left ndvd
  have dv : H.index * K.index ∣ (H ⊓ K).index := ⟨d, by rw [← towerH, eqd]; ac_rfl⟩
  have idx := le_antisymm bound.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero bound.1) dv)
  have e := (poincareEqualityByTower H K fh fk).1.mp idx
  exact ⟨idx, e, (poincareEqualityByTower H K fh fk).2.mp e⟩

-- The variant of the same proof which first gets the equality inside H.
theorem poincareCoprimeByRelativeIndex (H K : Subgroup G)
    (fh : H.index ≠ 0) (fk : K.index ≠ 0) (coprime : H.index.Coprime K.index) :
    (H ⊓ K).relIndex H = K.index ∧ (H : Set G) * (K : Set G) = Set.univ := by
  have inside := indexInsideFirstSubgroup H K fk
  have tH := relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  have tK := relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have ndvd : K.index ∣ H.index * (H ⊓ K).relIndex H := by
    rw [mul_comm H.index, tH, ← tK]
    exact dvd_mul_left _ _
  have ge := Nat.le_of_dvd (Nat.pos_of_ne_zero inside.1) (coprime.symm.dvd_of_dvd_mul_left ndvd)
  have eq := le_antisymm inside.2.1 ge
  have _positive := Nat.pos_of_ne_zero fh
  exact ⟨eq, inside.2.2.mp eq⟩

-- grp.cosets.poincare-several-subgroups.proof-inject-into-tuples
def cosetTupleEmbedding {n : ℕ} (H : Fin n → Subgroup G) :
    (G ⧸ ⨅ i, H i) ↪ (∀ i, G ⧸ H i) where
  toFun := Quotient.lift (fun g i => QuotientGroup.mk g) (by
    intro x y h
    funext i
    exact QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (QuotientGroup.leftRel_apply.mp h) i))
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y eq
    exact QuotientGroup.eq.mpr (Subgroup.mem_iInf.mpr fun i => QuotientGroup.eq.mp (congrFun eq i))

theorem cosetTupleInImageIffMeet {n : ℕ} (H : Fin n → Subgroup G) (a : Fin n → G) :
    (fun i => (a i : G ⧸ H i)) ∈ Set.range (cosetTupleEmbedding H) ↔
      ∃ g, ∀ i, g ∈ a i • (H i : Set G) := by
  constructor
  · rintro ⟨x, hx⟩
    revert hx
    refine Quotient.inductionOn' x ?_
    intro g eq
    refine ⟨g, fun i => (mem_leftCoset_iff (a i)).mpr ?_⟩
    have hi : (g : G ⧸ H i) = (a i : G ⧸ H i) := congrFun eq i
    exact QuotientGroup.eq.mp hi.symm
  · rintro ⟨g, yes⟩
    refine ⟨QuotientGroup.mk g, funext fun i => ?_⟩
    exact (QuotientGroup.eq.mpr ((mem_leftCoset_iff (a i)).mp (yes i))).symm

theorem poincareSeveralByTuples {n : ℕ} (H : Fin n → Subgroup G) (finite : ∀ i, (H i).index ≠ 0) :
    (⨅ i, H i).index ≠ 0 ∧
      (⨅ i, H i).index ≤ ∏ i, (H i).index ∧
      ((⨅ i, H i).index = ∏ i, (H i).index ↔ ∀ a : Fin n → G, ∃ g, ∀ i, g ∈ a i • (H i : Set G)) := by
  classical
  let : ∀ i, Finite (G ⧸ H i) := fun i => index_ne_zero_iff_finite.mp (finite i)
  let f := cosetTupleEmbedding H
  let : Finite (G ⧸ ⨅ i, H i) := Finite.of_injective _ f.injective
  change Nat.card (G ⧸ ⨅ i, H i) ≠ 0 ∧ _ ∧ _
  refine ⟨Nat.card_pos.ne', ?_⟩
  have count : Nat.card (∀ i, G ⧸ H i) = ∏ i, (H i).index := by
    rw [Nat.card_pi]
    rfl
  have bounds := finiteEmbeddingCard f
  change Nat.card (G ⧸ ⨅ i, H i) ≤ _ ∧ (Nat.card (G ⧸ ⨅ i, H i) = _ ↔ _)
  rw [← count, bounds.2]
  refine ⟨bounds.1, ?_⟩
  constructor
  · exact fun onto a => (cosetTupleInImageIffMeet H a).mp (onto _)
  · intro meet tuple
    have repr (i : Fin n) : ∃ a : G, (a : G ⧸ H i) = tuple i :=
      Quotient.exists_rep (tuple i)
    choose a ha using repr
    have got := (cosetTupleInImageIffMeet H a).mpr (meet a)
    rwa [show (fun i => (a i : G ⧸ H i)) = tuple from funext ha] at got

-- grp.cosets.poincare-several-subgroups.proof-induct-on-the-number
theorem poincareSeveralByInduction : ∀ {n : ℕ} (H : Fin n → Subgroup G), (∀ i, (H i).index ≠ 0) →
    (⨅ i, H i).index ≠ 0 ∧ (⨅ i, H i).index ≤ ∏ i, (H i).index := by
  intro n
  induction n with
  | zero =>
    intro H _
    simp
  | succ n ih =>
    intro H h
    let smaller := fun i : Fin n => H i.castSucc
    have prev := ih smaller (fun i => h i.castSucc)
    have last := poincareByTower (⨅ i, smaller i) (H (Fin.last n)) prev.1 (h (Fin.last n))
    have intersection : (⨅ i, H i) = (⨅ i, smaller i) ⊓ H (Fin.last n) := by
      ext g
      simp only [Subgroup.mem_iInf, Subgroup.mem_inf]
      constructor
      · exact fun all => ⟨fun i => all i.castSucc, all _⟩
      · rintro ⟨early, tail⟩ i
        exact Fin.lastCases tail early i
    rw [intersection, Fin.prod_univ_castSucc]
    exact ⟨last.1, last.2.trans (Nat.mul_le_mul_right _ prev.2)⟩

end

section

open AddSubgroup
open scoped Cardinal

-- grp.cosets.eg-lcm-and-gcd-in-z. The subgroup calculations are the earlier lattice facts.
theorem integerIntersectionAndSumIndices (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let H := zmultiples (m : ℤ)
    let K := zmultiples (n : ℤ)
    (H ⊓ K).index = m.lcm n ∧ (H ⊔ K).index = m.gcd n ∧
    (H ⊓ K).index ≤ H.index * K.index ∧
    ((H ⊓ K).index = H.index * K.index ↔ m.gcd n = 1) ∧
    ((H ⊓ K).index = H.index * K.index ↔ H ⊔ K = ⊤) ∧
    H.index * K.index = (H ⊓ K).index * (H ⊔ K).index := by
  intro H K
  have hi : (H ⊓ K).index = m.lcm n := by simp [H, K, Int.zmultiples_inf, Int.lcm]
  have hs : (H ⊔ K).index = m.gcd n := by simp [H, K, Int.zmultiples_sup, Int.gcd]
  have mindex : H.index = m := by simp [H]
  have nindex : K.index = n := by simp [K]
  have arith := (Nat.gcd_mul_lcm m n).symm.trans (mul_comm _ _)
  have plcm : 0 < m.lcm n := Nat.lcm_pos hm hn
  have pgcd : 0 < m.gcd n := Nat.gcd_pos_of_pos_left _ hm
  have count : (m.lcm n = m * n) ↔ m.gcd n = 1 := by
    constructor
    · intro e
      apply mul_left_cancel₀ plcm.ne'
      rw [mul_one, ← arith, e]
    · intro e
      simpa [e] using arith.symm
  have top : H ⊔ K = ⊤ ↔ m.gcd n = 1 := by
    rw [← AddSubgroup.index_eq_one, hs]
  refine ⟨hi, hs, ?_, ?_, ?_, ?_⟩
  · rw [hi, mindex, nindex, arith]
    exact Nat.le_mul_of_pos_right _ pgcd
  · simpa only [hi, mindex, nindex] using count
  · simpa only [hi, mindex, nindex, top] using count
  · simpa only [hi, hs, mindex, nindex] using arith

private def openingModFourSix (r : Fin 12) : Fin 4 × Fin 6 :=
  (⟨r.val % 4, Nat.mod_lt _ (by decide)⟩, ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)

private def openingModThreeFour (r : Fin 12) : Fin 3 × Fin 4 :=
  (⟨r.val % 3, Nat.mod_lt _ (by decide)⟩, ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩)

-- grp.cosets.pair-4z-6z-and-3z-4z. Check the two tables and identify the missed pairs.
theorem openingTwelveResidueTables :
    (List.ofFn openingModFourSix) =
      [(0, 0), (1, 1), (2, 2), (3, 3), (0, 4), (1, 5),
        (2, 0), (3, 1), (0, 2), (1, 3), (2, 4), (3, 5)] ∧
    (List.ofFn openingModThreeFour) =
      [(0, 0), (1, 1), (2, 2), (0, 3), (1, 0), (2, 1),
        (0, 2), (1, 3), (2, 0), (0, 1), (1, 2), (2, 3)] ∧
    Function.Injective openingModFourSix ∧ Function.Injective openingModThreeFour ∧
    (∀ p : Fin 4 × Fin 6, (∃ r, openingModFourSix r = p) ↔ p.1.val % 2 = p.2.val % 2) ∧
    (¬ ∃ r, openingModFourSix r = (0, 1)) ∧ Function.Surjective openingModThreeFour := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, ?_⟩
  · exact (by decide : ∀ a b, openingModFourSix a = openingModFourSix b → a = b)
  · exact (by decide : ∀ a b, openingModThreeFour a = openingModThreeFour b → a = b)
  · exact (by decide : ∀ p : Fin 3 × Fin 4, ∃ r, openingModThreeFour r = p)

theorem openingIntegerSubgroupData :
    let H4 := zmultiples (4 : ℤ)
    let H6 := zmultiples (6 : ℤ)
    let H3 := zmultiples (3 : ℤ)
    H4 ⊓ H6 = zmultiples 12 ∧ H3 ⊓ H4 = zmultiples 12 ∧
    H4 ⊔ H6 = zmultiples 2 ∧ H3 ⊔ H4 = ⊤ ∧
    (H4 ⊓ H6).index = 12 ∧ H4.index * H6.index = 24 ∧
    (H3 ⊓ H4).index = 12 ∧ H3.index * H4.index = 12 := by
  have full : zmultiples (1 : ℤ) = ⊤ := by simp
  have l46 : Int.lcm 4 6 = 12 := by decide
  have l34 : Int.lcm 3 4 = 12 := by decide
  have g46 : Int.gcd 4 6 = 2 := by decide
  have g34 : Int.gcd 3 4 = 1 := by decide
  dsimp only
  rw [Int.zmultiples_inf, Int.zmultiples_inf, Int.zmultiples_sup, Int.zmultiples_sup,
    l46, l34, g46, g34]
  norm_num [full, Int.index_zmultiples]

-- grp.cosets.eg-simultaneous-congruences. Translate by the exhibited solution.
theorem simultaneousCongruencesByTranslation (x : ℤ) :
    (((4 : ℤ) ∣ x - 1) ∧ ((6 : ℤ) ∣ x - 3) ↔ (12 : ℤ) ∣ x - 9) ∧
    ¬ ((4 : ℤ) ∣ x - 1 ∧ (6 : ℤ) ∣ x - 2) := by
  have translation (a d : ℤ) (h : d ∣ 9 - a) : d ∣ x - a ↔ d ∣ x - 9 := by
    constructor <;> intro hx
    · have h' := dvd_sub hx h
      rwa [show x - a - (9 - a) = x - 9 by ring] at h'
    · have h' := dvd_add hx h
      rwa [show x - 9 + (9 - a) = x - a by ring] at h'
  rw [translation 1 4 (by decide), translation 3 6 (by decide)]
  constructor
  · exact (Int.coe_lcm_dvd_iff (a := 4) (b := 6) (c := x - 9)).symm
  · rintro ⟨d4, d6⟩
    omega

-- grp.cosets.false-index-of-intersection-is-product
theorem repeatedEvenSubgroupStrictProduct :
    let H := zmultiples (2 : ℤ)
    (H ⊓ H).index = 2 ∧ H.index * H.index = 4 ∧ H ⊔ H ≠ ⊤ := by
  dsimp only
  rw [inf_idem, sup_idem, Int.index_zmultiples]
  refine ⟨by decide, by decide, ?_⟩
  intro eq
  have one := AddSubgroup.index_eq_one.mpr eq
  rw [Int.index_zmultiples] at one
  exact (by decide : (2 : ℕ) ≠ 1) one

-- grp.cosets.false-infinite-intersection-finite-index
theorem positiveMultiplesHaveTrivialInfiniteIntersection :
    let H := fun n : ℕ => zmultiples ((n + 1 : ℕ) : ℤ)
    (∀ n, (H n).index = n + 1) ∧ (⨅ n, H n) = ⊥ ∧ Infinite (ℤ ⧸ (⨅ n, H n)) := by
  intro H
  have hbot : (⨅ n, H n) = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    have d := Int.mem_zmultiples_iff.mp ((AddSubgroup.mem_iInf.mp hx) x.natAbs)
    change ((x.natAbs + 1 : ℕ) : ℤ) ∣ x at d
    have abs : x.natAbs < (((x.natAbs + 1 : ℕ) : ℤ)).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d abs
  refine ⟨?_, hbot, ?_⟩
  · intro n
    change (zmultiples ((n + 1 : ℕ) : ℤ)).index = n + 1
    rw [Int.index_zmultiples, Int.natAbs_natCast]
  · rw [hbot]
    exact Infinite.of_injective _ (QuotientAddGroup.quotientBot (G := ℤ)).symm.injective

-- grp.cosets.false-equality-criterion-infinite-index
theorem countablyInfiniteEqualCosetCountsWithoutSurjectivity :
    let H : AddSubgroup ℤ := ⊥
    Cardinal.mk (ℤ ⧸ (H ⊓ H)) = ℵ₀ ∧
    Cardinal.mk (ℤ ⧸ H) * Cardinal.mk (ℤ ⧸ H) = ℵ₀ ∧ H ⊔ H ≠ ⊤ ∧
    Function.Injective (fun n : ℤ => (n, n)) ∧
    ¬ Function.Surjective (fun n : ℤ => (n, n)) := by
  dsimp only
  have b : Cardinal.mk (ℤ ⧸ (⊥ : AddSubgroup ℤ)) = ℵ₀ :=
    (Cardinal.mk_congr (QuotientAddGroup.quotientBot (G := ℤ)).toEquiv).trans Cardinal.mk_int
  rw [inf_idem, sup_idem, b, Cardinal.aleph0_mul_aleph0]
  refine ⟨rfl, rfl, ?_, fun _ _ h => congrArg Prod.fst h, ?_⟩
  · intro h
    have mem : (1 : ℤ) ∈ (⊥ : AddSubgroup ℤ) := h ▸ (AddSubgroup.mem_top 1)
    exact (by decide : (1 : ℤ) ≠ 0) mem
  · intro onto
    obtain ⟨n, e⟩ := onto (0, 1)
    exact (by decide : (0 : ℤ) ≠ 1) ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))

end

section

open Finset Subgroup
open scoped Pointwise

private def poincareCarrierSubgroup {G : Type*} [Group G] [DecidableEq G] (S : Finset G)
    (one : 1 ∈ S) (step : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) : Subgroup G :=
  Subgroup.ofDiv S ⟨1, one⟩ (fun x hx y hy => step x hx y hy)

private theorem poincareCarrierIndex {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) (S : Finset G) (carrier : (H : Set G) = S) :
    S.card * H.index = Fintype.card G := by
  have hc : Nat.card H = S.card := by
    change Nat.card ↥(H : Set G) = S.card
    rw [carrier]
    change Nat.card S = S.card
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hc, Subgroup.card_mul_index, Nat.card_eq_fintype_card]

private theorem poincareIndexIntersection {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H K : Subgroup G) (S T : Finset G) (s : (H : Set G) = S) (t : (K : Set G) = T) :
    (S ∩ T).card * (H ⊓ K).index = Fintype.card G := by
  apply poincareCarrierIndex
  rw [Subgroup.coe_inf, Finset.coe_inter, s, t]

private abbrev PoincareS3 := Equiv.Perm (Fin 3)
private def poincareSwap12 : PoincareS3 := Equiv.swap 0 1
private def poincareSwap13 : PoincareS3 := Equiv.swap 0 2
private def poincareS3H : Finset PoincareS3 := {1, poincareSwap12}
private def poincareS3K : Finset PoincareS3 := {1, poincareSwap13}

-- grp.cosets.false-index-of-intersection-is-lcm and grp.cosets.false-index-of-intersection-divides-product
theorem symmetricThreeLcmAndDivisibilityWitness :
    ∃ H K : Subgroup PoincareS3, (H : Set PoincareS3) = poincareS3H ∧
      (K : Set PoincareS3) = poincareS3K ∧ H ⊓ K = ⊥ ∧
      H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6 ∧
      (H ⊓ K).index ≠ H.index.lcm K.index ∧ ¬ (H ⊓ K).index ∣ H.index * K.index ∧
      ((H : Set PoincareS3) * (K : Set PoincareS3)).ncard = 4 := by
  let H := poincareCarrierSubgroup poincareS3H (by decide) (by decide)
  let K := poincareCarrierSubgroup poincareS3K (by decide) (by decide)
  have size : Fintype.card PoincareS3 = 6 := by decide
  have h := poincareCarrierIndex H poincareS3H rfl
  have k := poincareCarrierIndex K poincareS3K rfl
  have i := poincareIndexIntersection H K poincareS3H poincareS3K rfl rfl
  have hs : poincareS3H.card = 2 := by decide
  have ks : poincareS3K.card = 2 := by decide
  have meet : poincareS3H ∩ poincareS3K = {1} := by decide
  rw [hs, size] at h
  rw [ks, size] at k
  rw [meet, Finset.card_singleton, one_mul, size] at i
  have ip : H ⊓ K = ⊥ := by
    ext x
    change (x ∈ poincareS3H ∧ x ∈ poincareS3K) ↔ x = 1
    rw [← Finset.mem_inter, meet, Finset.mem_singleton]
  have h3 : H.index = 3 := by omega
  have k3 : K.index = 3 := by omega
  refine ⟨H, K, rfl, rfl, ip, h3, k3, i, ?_, ?_, ?_⟩
  · rw [i, h3, k3]; decide
  · rw [i, h3, k3]; decide
  · change ((poincareS3H : Set PoincareS3) * (poincareS3K : Set PoincareS3)).ncard = 4
    rw [← Finset.coe_mul, Set.ncard_coe_finset]
    decide

private abbrev PoincareKlein := Multiplicative (ZMod 2 × ZMod 2)
private def poincareKleinH : Finset PoincareKlein := {1, Multiplicative.ofAdd (1, 0)}
private def poincareKleinK : Finset PoincareKlein := {1, Multiplicative.ofAdd (0, 1)}

-- grp.cosets.false-converse-of-coprime-indices plus the abelian lcm witness.
theorem kleinFourFactorisationHasNoncoprimeIndices :
    ∃ H K : Subgroup PoincareKlein, (H : Set PoincareKlein) = poincareKleinH ∧
      (K : Set PoincareKlein) = poincareKleinK ∧ H ⊓ K = ⊥ ∧
      H.index = 2 ∧ K.index = 2 ∧ (H ⊓ K).index = 4 ∧
      (H ⊓ K).index ≠ H.index.lcm K.index ∧ ¬ H.index.Coprime K.index ∧
      (H : Set PoincareKlein) * (K : Set PoincareKlein) = Set.univ := by
  let H := poincareCarrierSubgroup poincareKleinH (by decide) (by decide)
  let K := poincareCarrierSubgroup poincareKleinK (by decide) (by decide)
  have size : Fintype.card PoincareKlein = 4 := by decide
  have h := poincareCarrierIndex H poincareKleinH rfl
  have k := poincareCarrierIndex K poincareKleinK rfl
  have i := poincareIndexIntersection H K poincareKleinH poincareKleinK rfl rfl
  have hs : poincareKleinH.card = 2 := by decide
  have ks : poincareKleinK.card = 2 := by decide
  have meet : poincareKleinH ∩ poincareKleinK = {1} := by decide
  rw [hs, size] at h
  rw [ks, size] at k
  rw [meet, Finset.card_singleton, one_mul, size] at i
  have ip : H ⊓ K = ⊥ := by
    ext x
    change (x ∈ poincareKleinH ∧ x ∈ poincareKleinK) ↔ x = 1
    rw [← Finset.mem_inter, meet, Finset.mem_singleton]
  have h2 : H.index = 2 := by omega
  have k2 : K.index = 2 := by omega
  refine ⟨H, K, rfl, rfl, ip, h2, k2, i, ?_, ?_, ?_⟩
  · rw [i, h2, k2]; decide
  · rw [h2, k2]; decide
  · change (poincareKleinH : Set PoincareKlein) * (poincareKleinK : Set PoincareKlein) = Set.univ
    rw [← Finset.coe_mul, show poincareKleinH * poincareKleinK = univ by decide, Finset.coe_univ]

private abbrev PoincareS4 := Equiv.Perm (Fin 4)
private def poincareSquareRotation : PoincareS4 :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def poincareSquareReflection : PoincareS4 := Equiv.swap 0 2
private def poincareSquareCarrier : Finset PoincareS4 := (univ : Finset (Fin 4 × Bool)).image
  (fun t => poincareSquareRotation ^ t.1.val * (if t.2 then poincareSquareReflection else 1))
private def poincareEvenCarrier : Finset PoincareS4 := univ.filter (fun p => p.sign = 1)
private def poincareStabilizerCarrier : Finset PoincareS4 := univ.filter (fun p => p 3 = 3)
private def poincareKleinCarrier : Finset PoincareS4 :=
  {1, Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private theorem poincareSquareCarrierClosed :
    ∀ x ∈ poincareSquareCarrier, ∀ y ∈ poincareSquareCarrier, x * y⁻¹ ∈ poincareSquareCarrier :=
  by decide

private def poincareSquareSubgroup : Subgroup PoincareS4 :=
  poincareCarrierSubgroup poincareSquareCarrier (by decide) poincareSquareCarrierClosed

private theorem poincareSquareGenerated :
    Subgroup.closure ({poincareSquareRotation, poincareSquareReflection} : Set PoincareS4) =
      poincareSquareSubgroup := by
  apply le_antisymm
  · apply (Subgroup.closure_le poincareSquareSubgroup).2
    intro x hx
    rcases (show x = poincareSquareRotation ∨ x = poincareSquareReflection by simpa using hx) with rfl | rfl
    · change poincareSquareRotation ∈ poincareSquareCarrier
      decide
    · change poincareSquareReflection ∈ poincareSquareCarrier
      decide
  · intro x hx
    change x ∈ poincareSquareCarrier at hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
    have r : poincareSquareRotation ∈ Subgroup.closure
        ({poincareSquareRotation, poincareSquareReflection} : Set PoincareS4) :=
      Subgroup.subset_closure (by simp)
    have s : poincareSquareReflection ∈ Subgroup.closure
        ({poincareSquareRotation, poincareSquareReflection} : Set PoincareS4) :=
      Subgroup.subset_closure (by simp)
    apply mul_mem (pow_mem r _)
    cases b
    · exact one_mem _
    · exact s

-- grp.cosets.eg-s4-dihedral-meets-others
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem squareSubgroupIntersectionsAndExactIndexBounds :
    let D := Subgroup.closure ({poincareSquareRotation, poincareSquareReflection} : Set PoincareS4)
    let A := alternatingGroup (Fin 4)
    let T := MulAction.stabilizer PoincareS4 (3 : Fin 4)
    (D : Set PoincareS4) = poincareSquareCarrier ∧
    (↑(D ⊓ A) : Set PoincareS4) = poincareKleinCarrier ∧
    (↑(D ⊓ T) : Set PoincareS4) = (↑({1, poincareSquareReflection} : Finset PoincareS4) : Set PoincareS4) ∧
    D.index = 3 ∧ A.index = 2 ∧ T.index = 4 ∧
    (D ⊓ A).index = D.index * A.index ∧ (D ⊓ T).index = D.index * T.index ∧
    (D : Set PoincareS4) * (A : Set PoincareS4) = Set.univ ∧
    (D : Set PoincareS4) * (T : Set PoincareS4) = Set.univ := by
  dsimp only
  rw [poincareSquareGenerated]
  let D := poincareSquareSubgroup
  let A := alternatingGroup (Fin 4)
  let T := MulAction.stabilizer PoincareS4 (3 : Fin 4)
  have d : (D : Set PoincareS4) = poincareSquareCarrier := rfl
  have a : (A : Set PoincareS4) = poincareEvenCarrier := by
    ext p
    simp [A, poincareEvenCarrier, Equiv.Perm.mem_alternatingGroup]
  have t : (T : Set PoincareS4) = poincareStabilizerCarrier := by
    ext p
    change p 3 = 3 ↔ p ∈ poincareStabilizerCarrier
    simp [poincareStabilizerCarrier]
  have gi : Fintype.card PoincareS4 = 24 := by decide
  have hd := poincareCarrierIndex D _ d
  have ha := poincareCarrierIndex A _ a
  have ht := poincareCarrierIndex T _ t
  have hda := poincareIndexIntersection D A _ _ d a
  have hdt := poincareIndexIntersection D T _ _ d t
  have sd : poincareSquareCarrier.card = 8 := by decide
  have sa : poincareEvenCarrier.card = 12 := by decide
  have st : poincareStabilizerCarrier.card = 6 := by decide
  have da : poincareSquareCarrier ∩ poincareEvenCarrier = poincareKleinCarrier := by decide
  have dt : poincareSquareCarrier ∩ poincareStabilizerCarrier = {1, poincareSquareReflection} := by decide
  have i1 : poincareKleinCarrier.card = 4 := by decide
  have i2 : ({1, poincareSquareReflection} : Finset PoincareS4).card = 2 := by decide
  rw [sd, gi] at hd
  rw [sa, gi] at ha
  rw [st, gi] at ht
  rw [da, i1, gi] at hda
  rw [dt, i2, gi] at hdt
  have d3 : D.index = 3 := by omega
  have a2 : A.index = 2 := by omega
  have t4 : T.index = 4 := by omega
  have eqDA : (D ⊓ A).index = D.index * A.index := by
    rw [d3, a2]
    omega
  have eqDT : (D ⊓ T).index = D.index * T.index := by
    rw [d3, t4]
    omega
  refine ⟨d, ?_, ?_, d3, a2, t4, eqDA, eqDT, ?_, ?_⟩
  · rw [Subgroup.coe_inf, d, a, ← Finset.coe_inter, da]
  · rw [Subgroup.coe_inf, d, t, ← Finset.coe_inter, dt]
  · rw [d, a, ← Finset.coe_mul, show poincareSquareCarrier * poincareEvenCarrier = univ by decide,
      Finset.coe_univ]
  · rw [d, t, ← Finset.coe_mul, show poincareSquareCarrier * poincareStabilizerCarrier = univ by decide,
      Finset.coe_univ]

private abbrev PoincareS3Pair := PoincareS3 × PoincareS3

private def poincareWitnessA : Finset PoincareS3Pair :=
  univ ×ˢ poincareS3H

private def poincareWitnessB : Finset PoincareS3Pair :=
  (univ : Finset PoincareS3).image (fun x => (x, x))

private def poincareWitnessC : Finset PoincareS3Pair :=
  poincareS3K ×ˢ univ

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 15000 in
private theorem poincareProductWitnessClosed :
    (∀ x ∈ poincareWitnessA, ∀ y ∈ poincareWitnessA, x * y⁻¹ ∈ poincareWitnessA) ∧
    (∀ x ∈ poincareWitnessB, ∀ y ∈ poincareWitnessB, x * y⁻¹ ∈ poincareWitnessB) ∧
    (∀ x ∈ poincareWitnessC, ∀ y ∈ poincareWitnessC, x * y⁻¹ ∈ poincareWitnessC) := by
  exact ⟨by decide, by decide, by decide⟩

private def poincareWitnessSubgroupA : Subgroup PoincareS3Pair :=
  poincareCarrierSubgroup poincareWitnessA (by decide) poincareProductWitnessClosed.1
private def poincareWitnessSubgroupB : Subgroup PoincareS3Pair :=
  poincareCarrierSubgroup poincareWitnessB (by decide) poincareProductWitnessClosed.2.1
private def poincareWitnessSubgroupC : Subgroup PoincareS3Pair :=
  poincareCarrierSubgroup poincareWitnessC (by decide) poincareProductWitnessClosed.2.2

-- grp.cosets.false-pairwise-products-give-three-subgroup-divisibility
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 15000 in
theorem symmetricThreeProductWitnessData :
    poincareWitnessA.card = 12 ∧ poincareWitnessB.card = 6 ∧ poincareWitnessC.card = 12 ∧
    poincareWitnessA ∩ poincareWitnessB = {1, (poincareSwap12, poincareSwap12)} ∧
    poincareWitnessB ∩ poincareWitnessC = {1, (poincareSwap13, poincareSwap13)} ∧
    poincareWitnessA ∩ poincareWitnessC = poincareS3K ×ˢ poincareS3H ∧
    (poincareWitnessA ∩ poincareWitnessB).card = 2 ∧
    (poincareWitnessB ∩ poincareWitnessC).card = 2 ∧
    (poincareWitnessA ∩ poincareWitnessC).card = 4 ∧
    (poincareSwap12, poincareSwap12) ∉ poincareWitnessC ∧
    poincareWitnessA ∩ poincareWitnessB ∩ poincareWitnessC = {1} ∧
    poincareWitnessA * poincareWitnessB = univ ∧
    poincareWitnessB * poincareWitnessC = univ ∧
    poincareWitnessC * poincareWitnessA = univ ∧
    ((poincareWitnessA ∩ poincareWitnessB) * poincareWitnessC).card = 24 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem symmetricThreeProductWitnessIndices :
    let A := poincareWitnessSubgroupA
    let B := poincareWitnessSubgroupB
    let C := poincareWitnessSubgroupC
    A.index = 3 ∧ B.index = 6 ∧ C.index = 3 ∧
    A ⊓ B ⊓ C = ⊥ ∧ (A ⊓ B ⊓ C).index = 36 ∧
    (A : Set PoincareS3Pair) * (B : Set PoincareS3Pair) = Set.univ ∧
    (B : Set PoincareS3Pair) * (C : Set PoincareS3Pair) = Set.univ ∧
    (C : Set PoincareS3Pair) * (A : Set PoincareS3Pair) = Set.univ ∧
    ¬ (A ⊓ B ⊓ C).index ∣ A.index * B.index * C.index ∧
    ¬ ∃ X : Subgroup PoincareS3Pair,
      (X : Set PoincareS3Pair) = (↑(A ⊓ B) : Set PoincareS3Pair) * (C : Set PoincareS3Pair) := by
  intro A B C
  have ha := poincareCarrierIndex A poincareWitnessA rfl
  have hb := poincareCarrierIndex B poincareWitnessB rfl
  have hc := poincareCarrierIndex C poincareWitnessC rfl
  have size : Fintype.card PoincareS3Pair = 36 := by decide
  obtain ⟨sa, sb, sc, _, _, _, _, _, _, _, triple, fullAB, fullBC, fullCA, fin⟩ :=
    symmetricThreeProductWitnessData
  rw [sa, size] at ha
  rw [sb, size] at hb
  rw [sc, size] at hc
  have ai : A.index = 3 := by omega
  have bi : B.index = 6 := by omega
  have ci : C.index = 3 := by omega
  have trivial : A ⊓ B ⊓ C = ⊥ := by
    ext x
    change ((x ∈ poincareWitnessA ∧ x ∈ poincareWitnessB) ∧ x ∈ poincareWitnessC) ↔ x = 1
    rw [← Finset.mem_inter, ← Finset.mem_inter, triple, Finset.mem_singleton]
  have ti : (A ⊓ B ⊓ C).index = 36 := by
    rw [trivial, Subgroup.index_bot, Nat.card_eq_fintype_card, size]
  refine ⟨ai, bi, ci, trivial, ti, ?_, ?_, ?_, ?_, ?_⟩
  · change (poincareWitnessA : Set PoincareS3Pair) * (poincareWitnessB : Set PoincareS3Pair) = Set.univ
    rw [← Finset.coe_mul, fullAB, Finset.coe_univ]
  · change (poincareWitnessB : Set PoincareS3Pair) * (poincareWitnessC : Set PoincareS3Pair) = Set.univ
    rw [← Finset.coe_mul, fullBC, Finset.coe_univ]
  · change (poincareWitnessC : Set PoincareS3Pair) * (poincareWitnessA : Set PoincareS3Pair) = Set.univ
    rw [← Finset.coe_mul, fullCA, Finset.coe_univ]
  · rw [ti, ai, bi, ci]
    decide
  · rintro ⟨X, e⟩
    have e' : (X : Set PoincareS3Pair) = (((poincareWitnessA ∩ poincareWitnessB) * poincareWitnessC :
        Finset PoincareS3Pair) : Set PoincareS3Pair) := by
      rw [e, Finset.coe_mul, Finset.coe_inter]
      rfl
    have index := poincareCarrierIndex X _ e'
    rw [fin, size] at index
    omega

end

section

variable {G : Type*} [Group G]

theorem exercise08MeetingCosets (H K : Subgroup G)
    (whole : (H : Set G) * K = (Set.univ : Set G)) (a b : G) :
    (a • (H : Set G) ∩ b • (K : Set G)).Nonempty := by
  have membership : a⁻¹ * b ∈ (H : Set G) * K := by rw [whole]; exact Set.mem_univ _
  obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp membership
  have solved : a * h = b * k⁻¹ := by
    calc
      _ = a * (h * k * k⁻¹) := by simp
      _ = _ := by rw [eq]; simp [mul_assoc]
  refine ⟨a * h, mem_leftCoset a hh, ?_⟩
  rw [solved]
  exact mem_leftCoset b (K.inv_mem hk)

private def exerciseCosetPair (H K : Subgroup G) :
    (G ⧸ (H ⊓ K : Subgroup G)) → (G ⧸ H) × (G ⧸ K) :=
  Quotient.lift (fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) (fun a b relation => by
    have mem : a⁻¹ * b ∈ (H ⊓ K : Subgroup G) := QuotientGroup.leftRel_apply.mp relation
    exact Prod.ext (QuotientGroup.eq.mpr mem.1) (QuotientGroup.eq.mpr mem.2))

private theorem exerciseCosetPairInjective (H K : Subgroup G) :
    Function.Injective (exerciseCosetPair H K) := by
  intro u v eq
  induction u using Quotient.inductionOn' with
  | _ u =>
    induction v using Quotient.inductionOn' with
    | _ v =>
      have h : (u : G ⧸ H) = (v : G ⧸ H) := congrArg Prod.fst eq
      have k : (u : G ⧸ K) = (v : G ⧸ K) := congrArg Prod.snd eq
      exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h, QuotientGroup.eq.mp k⟩

private theorem exercise08SurjectiveIffProduct (H K : Subgroup G) :
    Function.Surjective (exerciseCosetPair H K) ↔ (H : Set G) * K = (Set.univ : Set G) := by
  constructor
  · intro surj
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨y, eq⟩ := surj ((↑(1 : G)), (↑g))
    induction y using Quotient.inductionOn' with
    | _ x =>
      have hp : (1 : G)⁻¹ * x ∈ H := QuotientGroup.eq.mp ((congrArg Prod.fst eq).symm)
      have kp : x⁻¹ * g ∈ K := QuotientGroup.eq.mp (congrArg Prod.snd eq)
      have hx : x ∈ H := by simpa using hp
      exact Set.mem_mul.mpr ⟨x, hx, x⁻¹ * g, kp, mul_inv_cancel_left x g⟩
  · intro whole
    rintro ⟨u, v⟩
    induction u using Quotient.inductionOn' with
    | _ a =>
      induction v using Quotient.inductionOn' with
      | _ b =>
        obtain ⟨x, hx, hy⟩ := exercise08MeetingCosets H K whole a b
        exact ⟨(x : G ⧸ (H ⊓ K : Subgroup G)), Prod.ext
          ((QuotientGroup.eq.mpr ((mem_leftCoset_iff a).mp hx)).symm)
          ((QuotientGroup.eq.mpr ((mem_leftCoset_iff b).mp hy)).symm)⟩

theorem exerciseIndexEqualityIffProduct (H K : Subgroup G) (hp : H.index ≠ 0) (kp : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * K = (Set.univ : Set G) := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hp
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero kp
  have size : Nat.card ((G ⧸ H) × (G ⧸ K)) = H.index * K.index := Nat.card_prod _ _
  rw [← exercise08SurjectiveIffProduct H K]
  constructor
  · intro eq
    exact ((exerciseCosetPairInjective H K).bijective_of_nat_card_le
      (size.trans eq.symm).le).2
  · intro surj
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨exerciseCosetPairInjective H K, surj⟩)).trans size

theorem exercise04LcmDivides (H K : Subgroup G) :
    Nat.lcm H.index K.index ∣ (H ⊓ K).index :=
  Nat.lcm_dvd (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)

theorem exercise06CoprimeIndex (H K : Subgroup G) (hp : H.index ≠ 0) (kp : K.index ≠ 0)
    (coprime : H.index.Coprime K.index) :
    (H ⊓ K).index = H.index * K.index ∧ (H : Set G) * K = (Set.univ : Set G) := by
  have pos := Nat.pos_of_ne_zero (Subgroup.index_inf_ne_zero hp kp)
  have dvdH : H.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_left
  have dvdK : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
  have divided := coprime.mul_dvd_of_dvd_of_dvd dvdH dvdK
  have exactIndex := (Subgroup.index_inf_le (H := H) (K := K)).antisymm (Nat.le_of_dvd pos divided)
  exact ⟨exactIndex, (exerciseIndexEqualityIffProduct H K hp kp).1 exactIndex⟩

theorem exercise04FiniteIntersection (H K : Subgroup G) (hp : H.index ≠ 0) (ki : Infinite K) :
    Infinite (H ⊓ K : Subgroup G) := by
  by_contra hn
  have : Finite (H ⊓ K : Subgroup G) := not_infinite_iff_finite.mp hn
  have restricted : Finite (H.subgroupOf K) := Finite.of_injective
    (fun x : H.subgroupOf K => (⟨x.val.val, x.property, x.val.property⟩ : ↥(H ⊓ K)))
    (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun z : ↥(H ⊓ K) => z.val) eq)))
  have nonzero : H.relIndex K ≠ 0 := fun h => hp (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero nonzero
  have e : K ≃ (K ⧸ H.subgroupOf K) × (H.subgroupOf K) :=
    Subgroup.groupEquivQuotientProdSubgroup
  have finiteK : Finite K := Finite.of_equiv _ e.symm
  exact not_finite K

theorem exercise04IndexFourAndSix (H K : Subgroup G) (hh : H.index = 4) (hk : K.index = 6) :
    (H ⊓ K).index = 12 ∨ (H ⊓ K).index = 24 := by
  have dvd := exercise04LcmDivides H K
  rw [hh, hk] at dvd
  have upper := Subgroup.index_inf_le (H := H) (K := K)
  rw [hh, hk] at upper
  have pos : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero
    (Subgroup.index_inf_ne_zero (by rw [hh]; decide) (by rw [hk]; decide))
  change 12 ∣ (H ⊓ K).index at dvd
  omega

private abbrev exercise01Z (d : ℤ) := AddSubgroup.zmultiples d

theorem exercise01IntegerIndices :
    (exercise01Z 6 ⊓ exercise01Z 10).index = 30 ∧
    (exercise01Z 6 ⊓ exercise01Z 35).index = 210 ∧
    (exercise01Z 6 ⊓ exercise01Z 10).index < (exercise01Z 6).index * (exercise01Z 10).index ∧
    (exercise01Z 6 ⊓ exercise01Z 35).index = (exercise01Z 6).index * (exercise01Z 35).index := by
  simp only [Int.zmultiples_inf, Int.index_zmultiples]
  decide

theorem exercise01IntegerSums :
    (exercise01Z 6 : Set ℤ) + (exercise01Z 10 : Set ℤ) = exercise01Z 2 ∧
    (exercise01Z 6 : Set ℤ) + (exercise01Z 35 : Set ℤ) = Set.univ := by
  rw [← AddSubgroup.add_normal, ← AddSubgroup.add_normal, Int.zmultiples_sup, Int.zmultiples_sup]
  constructor
  · rfl
  · ext x
    change x ∈ AddSubgroup.zmultiples ((Int.gcd 6 35 : ℕ) : ℤ) ↔ x ∈ (Set.univ : Set ℤ)
    rw [show Int.gcd 6 35 = 1 by decide, Int.mem_zmultiples_iff]
    simp

theorem exercise01OrderThirty [Finite G] (H K : Subgroup G)
    (whole : Nat.card G = 30) (hh : Nat.card H = 10) (hk : Nat.card K = 6) :
    Nat.card (H ⊓ K : Subgroup G) = 2 ∧
      (H : Set G) * K = (Set.univ : Set G) ∧ ((H : Set G) * K : Set G).ncard = 30 := by
  have ih : H.index = 3 := by
    have product := H.index_mul_card
    rw [whole, hh] at product
    omega
  have ik : K.index = 5 := by
    have product := K.index_mul_card
    rw [whole, hk] at product
    omega
  have cp : H.index.Coprime K.index := by rw [ih, ik]; decide
  obtain ⟨index, complete⟩ := exercise06CoprimeIndex H K (by rw [ih]; decide) (by rw [ik]; decide) cp
  have eq := (H ⊓ K).index_mul_card
  rw [index, ih, ik, whole] at eq
  exact ⟨by omega, complete, by rw [complete, Set.ncard_univ, whole]⟩

private def exerciseFiniteSubgroup {M : Type*} [Group M] (S : Finset M) (one : 1 ∈ S)
    (mul : ∀ a b, a ∈ S → b ∈ S → a * b ∈ S) (inv : ∀ a, a ∈ S → a⁻¹ ∈ S) : Subgroup M where
  carrier := S
  one_mem' := one
  mul_mem' := mul _ _
  inv_mem' := inv _

omit [Group G] in
private theorem exerciseCardOfFinset (S : Finset G) :
    Nat.card (S : Set G) = S.card := Set.ncard_coe_finset _

private abbrev Exercise01D15 := DihedralGroup 15
private abbrev exercise01Rotation (i : ZMod 15) : Exercise01D15 := DihedralGroup.r i
private abbrev exercise01Reflection : Exercise01D15 := DihedralGroup.sr 0

private def exercise01D15List (d k : ℕ) : Finset Exercise01D15 :=
  ((Finset.range k).image fun j => exercise01Rotation (d * j : ℕ)) ∪
    ((Finset.range k).image fun j => exercise01Reflection * exercise01Rotation (d * j : ℕ))

private def exercise01D15H : Subgroup Exercise01D15 :=
  exerciseFiniteSubgroup (exercise01D15List 3 5) (by decide) (by decide) (by decide)
private def exercise01D15K : Subgroup Exercise01D15 :=
  exerciseFiniteSubgroup (exercise01D15List 5 3) (by decide) (by decide) (by decide)

private theorem exercise01GeneratedD15 (d k : ℕ) (H : Subgroup Exercise01D15)
    (carrier : (H : Set Exercise01D15) = exercise01D15List d k) (pos : 0 < k) (extra : 1 < k) :
    H = Subgroup.closure {exercise01Rotation d, exercise01Reflection} := by
  apply le_antisymm
  · intro x hx
    have member : x ∈ (exercise01D15List d k) := Finset.mem_coe.mp (carrier ▸ hx)
    have gen1 : exercise01Rotation d ∈ Subgroup.closure
        ({exercise01Rotation (d : ZMod 15), exercise01Reflection} : Set Exercise01D15) :=
      Subgroup.subset_closure (by simp)
    have gen2 : exercise01Reflection ∈ Subgroup.closure
        ({exercise01Rotation (d : ZMod 15), exercise01Reflection} : Set Exercise01D15) :=
      Subgroup.subset_closure (by simp)
    have power (j : ℕ) : (exercise01Rotation d) ^ j = exercise01Rotation (d * j : ℕ) := by
      rw [DihedralGroup.r_pow, Nat.cast_mul]
    rcases Finset.mem_union.mp member with mem | mem
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
      rw [← power]
      exact Subgroup.pow_mem _ gen1 _
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp mem
      rw [← power]
      exact Subgroup.mul_mem _ gen2 (Subgroup.pow_mem _ gen1 _)
  · apply (Subgroup.closure_le _).mpr
    intro x h
    rw [carrier]
    change x ∈ exercise01D15List d k
    rcases h with rfl | (rfl : x = exercise01Reflection)
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr extra, by simp⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr pos, by simp⟩

theorem exercise01D15Witness :
    Nat.card Exercise01D15 = 30 ∧ orderOf (exercise01Rotation 1) = 15 ∧
    ∃ H K : Subgroup Exercise01D15,
      H = Subgroup.closure {exercise01Rotation 3, exercise01Reflection} ∧
      K = Subgroup.closure {exercise01Rotation 5, exercise01Reflection} ∧
      Nat.card H = 10 ∧ Nat.card K = 6 ∧
      (↑(H ⊓ K) : Set Exercise01D15) = {1, exercise01Reflection} := by
  refine ⟨DihedralGroup.nat_card, DihedralGroup.orderOf_r_one, exercise01D15H, exercise01D15K,
    exercise01GeneratedD15 3 5 _ rfl (by decide) (by decide),
    exercise01GeneratedD15 5 3 _ rfl (by decide) (by decide), ?_, ?_, ?_⟩
  · change Nat.card (exercise01D15List 3 5 : Set Exercise01D15) = 10
    rw [exerciseCardOfFinset]
    decide
  · change Nat.card (exercise01D15List 5 3 : Set Exercise01D15) = 6
    rw [exerciseCardOfFinset]
    decide
  · ext x
    change x ∈ exercise01D15List 3 5 ∧ x ∈ exercise01D15List 5 3 ↔ x = 1 ∨ x = exercise01Reflection
    exact (by decide : ∀ a : Exercise01D15, a ∈ exercise01D15List 3 5 ∧ a ∈ exercise01D15List 5 3 ↔
      a = 1 ∨ a = exercise01Reflection) x


private abbrev Exercise02S4 := Equiv.Perm (Fin 4)
private abbrev exercise02C : Exercise02S4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private abbrev exercise02C' : Exercise02S4 := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
private abbrev exercise02Swap : Exercise02S4 := Equiv.swap 0 2
private abbrev exercise02Swap' : Exercise02S4 := Equiv.swap 0 3
private abbrev exercise02ThreeCycle : Exercise02S4 := Equiv.swap 0 1 * Equiv.swap 1 2

private def exercise02RotationList (c : Exercise02S4) : Finset Exercise02S4 :=
  (Finset.range 4).image fun j => c ^ j

private def exercise02DihedralList (c s : Exercise02S4) : Finset Exercise02S4 :=
  exercise02RotationList c ∪ ((Finset.range 4).image fun j => s * c ^ j)

private def exercise02R : Subgroup Exercise02S4 :=
  exerciseFiniteSubgroup (exercise02RotationList exercise02C) (by decide) (by decide) (by decide)
private def exercise02D : Subgroup Exercise02S4 :=
  exerciseFiniteSubgroup (exercise02DihedralList exercise02C exercise02Swap) (by decide) (by decide) (by decide)
private def exercise02D' : Subgroup Exercise02S4 :=
  exerciseFiniteSubgroup (exercise02DihedralList exercise02C' exercise02Swap') (by decide) (by decide) (by decide)
private abbrev exercise02A : Subgroup Exercise02S4 := alternatingGroup (Fin 4)
private abbrev exercise02T : Subgroup Exercise02S4 := MulAction.stabilizer Exercise02S4 (3 : Fin 4)


private theorem exercise02DihedralGenerated (c s : Exercise02S4) (D : Subgroup Exercise02S4)
    (carrier : (D : Set Exercise02S4) = exercise02DihedralList c s) :
    D = Subgroup.closure {c, s} := by
  apply le_antisymm
  · intro x hx
    have mem : x ∈ exercise02DihedralList c s := Finset.mem_coe.mp (carrier ▸ hx)
    have hc : c ∈ Subgroup.closure ({c, s} : Set Exercise02S4) := Subgroup.subset_closure (by simp)
    have hs : s ∈ Subgroup.closure ({c, s} : Set Exercise02S4) := Subgroup.subset_closure (by simp)
    rcases Finset.mem_union.mp mem with rot | refl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp rot
      exact Subgroup.pow_mem _ hc _
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp refl
      exact Subgroup.mul_mem _ hs (Subgroup.pow_mem _ hc _)
  · apply (Subgroup.closure_le _).mpr
    intro x h
    rw [carrier]
    change x ∈ exercise02DihedralList c s
    rcases h with rfl | (rfl : x = s)
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨1, by decide, pow_one _⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨0, by decide, by simp⟩

theorem exercise02Generated :
    exercise02R = Subgroup.zpowers exercise02C ∧
    exercise02D = Subgroup.closure {exercise02C, exercise02Swap} ∧
    exercise02D' = Subgroup.closure {exercise02C', exercise02Swap'} := by
  refine ⟨?_, exercise02DihedralGenerated _ _ _ rfl, exercise02DihedralGenerated _ _ _ rfl⟩
  apply le_antisymm
  · intro x hx
    change x ∈ exercise02RotationList exercise02C at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · rw [Subgroup.zpowers_le]
    change exercise02C ∈ exercise02RotationList exercise02C
    decide

private def exercise02AList : Finset Exercise02S4 :=
  Finset.univ.filter fun p => Equiv.Perm.sign p = 1
private def exercise02TList : Finset Exercise02S4 :=
  Finset.univ.filter fun p => p 3 = 3

private theorem exercise02ACoe : (exercise02A : Set Exercise02S4) = exercise02AList := by
  ext x
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup, Finset.mem_coe, exercise02AList, Finset.mem_filter]
  simp
private theorem exercise02TCoe : (exercise02T : Set Exercise02S4) = exercise02TList := by
  ext x
  simp [exercise02TList, MulAction.mem_stabilizer_iff]

private theorem exercise02IndexOf (H : Subgroup Exercise02S4) (S : Finset Exercise02S4)
    (carrier : (H : Set Exercise02S4) = S) (n i : ℕ) (hcard : S.card = n) (pos : 0 < n) (eq : i * n = 24) :
    H.index = i := by
  have whole : Nat.card Exercise02S4 = 24 := by
    norm_num [Exercise02S4, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have h : Nat.card H = n := by
    change Nat.card (H : Set Exercise02S4) = _
    rw [carrier, exerciseCardOfFinset, hcard]
  have tower := H.index_mul_card
  rw [h, whole, ← eq] at tower
  exact Nat.eq_of_mul_eq_mul_right pos tower

private def exercise02V : Finset Exercise02S4 :=
  {1, Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2}

private def exercise02AT : Finset Exercise02S4 := {1, exercise02ThreeCycle, exercise02ThreeCycle⁻¹}
private def exercise02RA : Finset Exercise02S4 := {1, Equiv.swap 0 2 * Equiv.swap 1 3}
private def exercise02RT : Finset Exercise02S4 := {1}

private theorem exercise02InfCoe (H K : Subgroup Exercise02S4) (S T : Finset Exercise02S4)
    (hH : (H : Set Exercise02S4) = S) (hK : (K : Set Exercise02S4) = T) :
    ((H ⊓ K : Subgroup Exercise02S4) : Set Exercise02S4) = (S ∩ T : Finset Exercise02S4) := by
  rw [Subgroup.coe_inf, hH, hK, Finset.coe_inter]

theorem exercise02IntersectionLists :
    ((exercise02A ⊓ exercise02T : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02AT ∧
    ((exercise02R ⊓ exercise02T : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02RT ∧
    ((exercise02D ⊓ exercise02D' : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02V ∧
    ((exercise02R ⊓ exercise02A : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02RA := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exercise02InfCoe _ _ _ _ exercise02ACoe exercise02TCoe,
      show exercise02AList ∩ exercise02TList = exercise02AT by decide]
  · rw [exercise02InfCoe _ _ _ _ rfl exercise02TCoe,
      show exercise02RotationList exercise02C ∩ exercise02TList = exercise02RT by decide]
  · rw [exercise02InfCoe _ _ _ _ rfl rfl,
      show exercise02DihedralList exercise02C exercise02Swap ∩
        exercise02DihedralList exercise02C' exercise02Swap' = exercise02V by decide]
  · rw [exercise02InfCoe _ _ _ _ rfl exercise02ACoe,
      show exercise02RotationList exercise02C ∩ exercise02AList = exercise02RA by decide]

theorem exercise02Indices :
    exercise02A.index = 2 ∧ exercise02T.index = 4 ∧ exercise02R.index = 6 ∧
    exercise02D.index = 3 ∧ exercise02D'.index = 3 ∧
    (exercise02A ⊓ exercise02T).index = 8 ∧ (exercise02R ⊓ exercise02T).index = 24 ∧
    (exercise02D ⊓ exercise02D').index = 6 ∧ (exercise02R ⊓ exercise02A).index = 12 := by
  obtain ⟨at', rt, dd, ra⟩ := exercise02IntersectionLists
  exact ⟨exercise02IndexOf _ _ exercise02ACoe 12 2 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ exercise02TCoe 6 4 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ rfl 4 6 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ rfl 8 3 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ rfl 8 3 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ at' 3 8 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ rt 1 24 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ dd 4 6 (by decide) (by decide) (by decide),
    exercise02IndexOf _ _ ra 2 12 (by decide) (by decide) (by decide)⟩

theorem exercise02ProductDecisions :
    (exercise02A : Set Exercise02S4) * exercise02T = (Set.univ : Set Exercise02S4) ∧
    (exercise02R : Set Exercise02S4) * exercise02T = (Set.univ : Set Exercise02S4) ∧
    (exercise02D : Set Exercise02S4) * exercise02D' ≠ (Set.univ : Set Exercise02S4) ∧
    (exercise02R : Set Exercise02S4) * exercise02A = (Set.univ : Set Exercise02S4) := by
  obtain ⟨a, t, r, d, d', at', rt, dd, ra⟩ := exercise02Indices
  have criterion (H K : Subgroup Exercise02S4) :=
    exerciseIndexEqualityIffProduct H K (Subgroup.index_ne_zero_of_finite (H := H)) (Subgroup.index_ne_zero_of_finite (H := K))
  refine ⟨(criterion _ _).1 ?_, (criterion _ _).1 ?_, ?_, (criterion _ _).1 ?_⟩
  · rw [a, t, at']
  · rw [r, t, rt]
  · intro eq
    have same := (criterion _ _).2 eq
    rw [d, d', dd] at same
    exact (by decide : ¬ 6 = 3 * 3) same
  · rw [r, a, ra]

private def exercise03First : ℤ × ℤ →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)

private def exercise03Second : ℤ × ℤ →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd ℤ ℤ)

private abbrev exercise03H := exercise03First.ker
private abbrev exercise03K := exercise03Second.ker
private abbrev exercise03L := (exercise03First + exercise03Second).ker
private abbrev exercise03E := (exercise03First.prod exercise03Second).ker

private theorem exercise03FirstVal (x y : ℤ) : exercise03First (x, y) = (x : ZMod 2) := rfl
private theorem exercise03SecondVal (x y : ℤ) : exercise03Second (x, y) = (y : ZMod 2) := rfl

private theorem exercise03AddIndex {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B)
    (surj : Function.Surjective f) : f.ker.index = Nat.card B := by
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr surj, AddSubgroup.card_top]

theorem exercise03ParityIndices :
    exercise03H.index = 2 ∧ exercise03K.index = 2 ∧ exercise03L.index = 2 ∧ exercise03E.index = 4 := by
  have two : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have first : Function.Surjective exercise03First := fun r => ⟨(r.val, 0), by
    change ((r.val : ℕ) : ZMod 2) = r
    exact ZMod.natCast_zmod_val r⟩
  have second : Function.Surjective exercise03Second := fun r => ⟨(0, r.val), by
    change ((r.val : ℕ) : ZMod 2) = r
    exact ZMod.natCast_zmod_val r⟩
  have third : Function.Surjective (exercise03First + exercise03Second) := fun r => ⟨(r.val, 0), by
    rw [AddMonoidHom.add_apply, exercise03FirstVal, exercise03SecondVal]
    simp⟩
  have pair : Function.Surjective (exercise03First.prod exercise03Second) := by
    rintro ⟨u, v⟩
    exact ⟨(u.val, v.val), Prod.ext (ZMod.natCast_zmod_val u) (ZMod.natCast_zmod_val v)⟩
  exact ⟨(exercise03AddIndex _ first).trans two, (exercise03AddIndex _ second).trans two,
    (exercise03AddIndex _ third).trans two, (exercise03AddIndex _ pair).trans (by rw [Nat.card_prod, two])⟩

private theorem exercise03MemE (x : ℤ × ℤ) :
    x ∈ exercise03E ↔ exercise03First x = 0 ∧ exercise03Second x = 0 := by
  change (exercise03First x, exercise03Second x) = (0, 0) ↔ _
  exact Prod.ext_iff

theorem exercise03Intersections :
    exercise03H ⊓ exercise03K = exercise03E ∧ exercise03H ⊓ exercise03L = exercise03E ∧
    exercise03K ⊓ exercise03L = exercise03E ∧
    exercise03H ⊓ exercise03K ⊓ exercise03L = exercise03E := by
  have hk : exercise03H ⊓ exercise03K = exercise03E := by
    ext x
    exact (exercise03MemE x).symm
  have hl : exercise03H ⊓ exercise03L = exercise03E := by
    ext x
    rw [exercise03MemE]
    change exercise03First x = 0 ∧ exercise03First x + exercise03Second x = 0 ↔ _
    exact and_congr_right (fun h => by rw [h, zero_add])
  have kl : exercise03K ⊓ exercise03L = exercise03E := by
    ext x
    rw [exercise03MemE, and_comm]
    change exercise03Second x = 0 ∧ exercise03First x + exercise03Second x = 0 ↔ _
    exact and_congr_right (fun h => by rw [h, add_zero])
  have le : exercise03E ≤ exercise03L := by
    intro x h
    obtain ⟨hx, hy⟩ := (exercise03MemE x).1 h
    change exercise03First x + exercise03Second x = 0
    rw [hx, hy, zero_add]
  exact ⟨hk, hl, kl, by rw [hk, inf_eq_left.mpr le]⟩

theorem exercise03SumOfTriple :
    (↑(exercise03H ⊓ exercise03K) : Set (ℤ × ℤ)) + (exercise03L : Set (ℤ × ℤ)) = exercise03L ∧
    (1, 0) ∉ exercise03L := by
  obtain ⟨hk, hl, _⟩ := exercise03Intersections
  have le : exercise03E ≤ exercise03L := by rw [← hl]; exact inf_le_right
  constructor
  · rw [hk, ← AddSubgroup.add_normal, sup_eq_right.mpr le]
  · change ¬ (1 : ZMod 2) + 0 = 0
    decide

theorem exercise03PairwiseSums :
    (exercise03H : Set (ℤ × ℤ)) + (exercise03K : Set (ℤ × ℤ)) = Set.univ ∧
    (exercise03H : Set (ℤ × ℤ)) + (exercise03L : Set (ℤ × ℤ)) = Set.univ ∧
    (exercise03K : Set (ℤ × ℤ)) + (exercise03L : Set (ℤ × ℤ)) = Set.univ := by
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    exact Set.mem_add.mpr ⟨(0, y), rfl, (x, 0), rfl, by simp⟩
  · apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    exact Set.mem_add.mpr ⟨(0, y - x), rfl, (x, x), twice _, by simp⟩
  · apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    exact Set.mem_add.mpr ⟨(x - y, 0), rfl, (y, y), twice _, by simp⟩

theorem exercise04OrderEquivalent [Finite G] (H K : Subgroup G) :
    (H ⊓ K).index ≤ H.index * K.index ↔
      Nat.card H * Nat.card K ≤ Nat.card G * Nat.card (H ⊓ K : Subgroup G) := by
  let I := H ⊓ K
  let factor := Nat.card H * Nat.card K * Nat.card I
  have pos : 0 < factor := by
    exact Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have whole : 0 < Nat.card G := Nat.card_pos
  have left : I.index * factor = Nat.card G * (Nat.card H * Nat.card K) := by
    calc
      _ = (I.index * Nat.card I) * (Nat.card H * Nat.card K) := by dsimp [factor]; ac_rfl
      _ = _ := by rw [I.index_mul_card]
  have right : (H.index * K.index) * factor = Nat.card G * (Nat.card G * Nat.card I) := by
    calc
      _ = (H.index * Nat.card H) * ((K.index * Nat.card K) * Nat.card I) := by dsimp [factor]; ac_rfl
      _ = _ := by rw [H.index_mul_card, K.index_mul_card]
  change I.index ≤ _ ↔ _
  constructor
  · intro order
    have multiplied := Nat.mul_le_mul_right factor order
    rw [left, right] at multiplied
    exact Nat.le_of_mul_le_mul_left multiplied whole
  · intro order
    have multiplied := Nat.mul_le_mul_left (Nat.card G) order
    rw [← left, ← right] at multiplied
    exact Nat.le_of_mul_le_mul_right multiplied pos

theorem exercise04IndexExamples :
    (exercise01Z 4).index = 4 ∧ (exercise01Z 6).index = 6 ∧
    (exercise01Z 4 ⊓ exercise01Z 6).index = 12 ∧
    ((exercise01Z 4).prod (⊤ : AddSubgroup ℤ)).index = 4 ∧
    ((⊤ : AddSubgroup ℤ).prod (exercise01Z 6)).index = 6 ∧
    ((exercise01Z 4).prod (⊤ : AddSubgroup ℤ) ⊓ (⊤ : AddSubgroup ℤ).prod (exercise01Z 6)).index = 24 := by
  have intersection :
      (exercise01Z 4).prod (⊤ : AddSubgroup ℤ) ⊓ (⊤ : AddSubgroup ℤ).prod (exercise01Z 6) =
      (exercise01Z 4).prod (exercise01Z 6) := by
    ext a
    simp [AddSubgroup.mem_prod]
  rw [intersection]
  simp only [Int.zmultiples_inf, AddSubgroup.index_prod, Int.index_zmultiples, AddSubgroup.index_top]
  decide

theorem exercise05CoordinateAxes (n : ℕ) :
    let H := (⊤ : AddSubgroup (ZMod n)).prod (⊥ : AddSubgroup (ZMod n))
    let K := (⊥ : AddSubgroup (ZMod n)).prod (⊤ : AddSubgroup (ZMod n))
    H.index = n ∧ K.index = n ∧ (H ⊓ K).index = n * n := by
  dsimp only
  have int : (⊤ : AddSubgroup (ZMod n)).prod (⊥ : AddSubgroup (ZMod n)) ⊓ (⊥ : AddSubgroup (ZMod n)).prod (⊤ : AddSubgroup (ZMod n)) = ⊥ := by
    ext x
    simp [AddSubgroup.mem_prod, Prod.ext_iff, and_comm]
  rw [int]
  simp [AddSubgroup.index_prod, Nat.card_prod, Nat.card_zmod]

theorem exercise05IndexTwoAndThree (H K : Subgroup G) (hh : H.index = 2) (hk : K.index = 3) :
    (H ⊓ K).index = 6 := by
  have cp : H.index.Coprime K.index := by rw [hh, hk]; decide
  have raw := (exercise06CoprimeIndex H K (by rw [hh]; decide) (by rw [hk]; decide) cp).1
  rwa [hh, hk] at raw

theorem exercise05IndexTwoAndFour (H K : Subgroup G) (hk : K.index = 4) :
    (H ⊓ K).index ≠ 6 := by
  intro hi
  have div : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
  rw [hk, hi] at div
  exact (by decide : ¬4 ∣ 6) div

theorem exercise05SameIntersectionIndex (H K : Subgroup G) (hh : H.index = 3) (hk : K.index = 3)
    (hi : (H ⊓ K).index = 3) : H = K := by
  have inH : (H ⊓ K).relIndex H * H.index = (H ⊓ K).index := Subgroup.relIndex_mul_index inf_le_left
  rw [hh, hi] at inH
  have inH1 : (H ⊓ K).relIndex H = 1 := by omega
  have contain : H ≤ K := (Subgroup.relIndex_eq_one.mp inH1).trans inf_le_right
  have inK := Subgroup.relIndex_mul_index contain
  rw [hh, hk] at inK
  have inK1 : H.relIndex K = 1 := by omega
  exact contain.antisymm (Subgroup.relIndex_eq_one.mp inK1)

private abbrev Exercise05S3 := Equiv.Perm (Fin 3)
private abbrev exercise05SwapA : Exercise05S3 := Equiv.swap 0 1
private abbrev exercise05SwapB : Exercise05S3 := Equiv.swap 0 2

private def exercise05HList : Finset Exercise05S3 := {1, exercise05SwapA}
private def exercise05KList : Finset Exercise05S3 := {1, exercise05SwapB}
private def exercise05H : Subgroup Exercise05S3 :=
  exerciseFiniteSubgroup exercise05HList (by decide) (by decide) (by decide)
private def exercise05K : Subgroup Exercise05S3 :=
  exerciseFiniteSubgroup exercise05KList (by decide) (by decide) (by decide)

private theorem exercise05S3Size : Nat.card Exercise05S3 = 6 := by
  norm_num [Exercise05S3, Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

theorem exercise05S3Indices :
    exercise05H.index = 3 ∧ exercise05K.index = 3 ∧ (exercise05H ⊓ exercise05K).index = 6 := by
  have hc : Nat.card exercise05H = 2 := by
    change Nat.card (exercise05HList : Set Exercise05S3) = 2
    rw [exerciseCardOfFinset]
    decide
  have kc : Nat.card exercise05K = 2 := by
    change Nat.card (exercise05KList : Set Exercise05S3) = 2
    rw [exerciseCardOfFinset]
    decide
  have ic : exercise05H ⊓ exercise05K = ⊥ := by
    ext x
    change x ∈ exercise05HList ∧ x ∈ exercise05KList ↔ x = (1 : Exercise05S3)
    exact (by decide : ∀ a : Exercise05S3, a ∈ exercise05HList ∧ a ∈ exercise05KList ↔ a = 1) x
  have hh := exercise05H.index_mul_card
  have hk := exercise05K.index_mul_card
  rw [hc, exercise05S3Size] at hh
  rw [kc, exercise05S3Size] at hk
  exact ⟨by omega, by omega, by rw [ic, Subgroup.index_bot, exercise05S3Size]⟩

theorem exercise07FalseDivisibility :
    ¬ (exercise05H ⊓ exercise05K).index ∣ exercise05H.index * exercise05K.index := by
  obtain ⟨h, k, hk⟩ := exercise05S3Indices
  rw [h, k, hk]
  decide

theorem exercise07NotSubgroup :
    (((exercise05H : Set Exercise05S3) * exercise05K) : Set Exercise05S3).ncard = 4 ∧
    ¬∃ L : Subgroup Exercise05S3, (L : Set Exercise05S3) = (exercise05H : Set Exercise05S3) * exercise05K := by
  have four : (((exercise05H : Set Exercise05S3) * exercise05K) : Set Exercise05S3).ncard = 4 := by
    change ((exercise05HList : Set Exercise05S3) * (exercise05KList : Set Exercise05S3)).ncard = 4
    rw [← Finset.coe_mul, Set.ncard_coe_finset]
    decide
  exact ⟨four, fun ⟨L, eq⟩ => by
    have div := Subgroup.card_subgroup_dvd_card L
    change (L : Set Exercise05S3).ncard ∣ _ at div
    rw [eq, four, exercise05S3Size] at div
    exact (by decide : ¬ 4 ∣ 6) div⟩

private noncomputable def exercise07CosetInjection (H K L : Subgroup G)
    (hLe : H ≤ L) : (H ⧸ K.subgroupOf H) → (L ⧸ K.subgroupOf L) :=
  Quotient.lift (fun h : H => (Subgroup.inclusion hLe h : L ⧸ K.subgroupOf L)) (fun a b rel => by
    have mem : a⁻¹ * b ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp rel
    exact QuotientGroup.eq.mpr mem)

private theorem exercise07RelativeIndices (H K L : Subgroup G) (carrier : (L : Set G) = (H : Set G) * K) :
    K.relIndex H = K.relIndex L := by
  have le : H ≤ L := by
    intro x hx
    change x ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  let f := exercise07CosetInjection H K L le
  have inj : Function.Injective f := by
    intro a b eq
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        have translated : (Subgroup.inclusion le a : L ⧸ K.subgroupOf L) =
            (Subgroup.inclusion le b : L ⧸ K.subgroupOf L) := eq
        have mem := QuotientGroup.eq.mp translated
        exact QuotientGroup.eq.mpr mem
  have surj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ x =>
      have mem : x.val ∈ (H : Set G) * K := by rw [← carrier]; exact x.property
      obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp mem
      refine ⟨((⟨h, hh⟩ : H) : H ⧸ K.subgroupOf H), QuotientGroup.eq.mpr ?_⟩
      change h⁻¹ * x.val ∈ K
      rw [← eq, inv_mul_cancel_left]
      exact hk
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩)

theorem exercise07DivisibilityIfProductSubgroup (H K L : Subgroup G)
    (carrier : (L : Set G) = (H : Set G) * K) :
    (H ⊓ K).index ∣ H.index * K.index := by
  have kle : K ≤ L := by
    intro x hx
    change x ∈ (L : Set G)
    rw [carrier]
    exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩
  have d : K.relIndex L ∣ K.index := Subgroup.relIndex_dvd_index_of_le kle
  rw [inf_comm, Subgroup.index_inf, exercise07RelativeIndices H K L carrier, mul_comm (K.relIndex L)]
  exact Nat.mul_dvd_mul_left H.index d

set_option maxRecDepth 8192 in
theorem exercise02TwoDihedralProductSize :
    ((exercise02D : Set Exercise02S4) * exercise02D' : Set Exercise02S4).ncard = 16 := by
  change ((↑(exercise02DihedralList exercise02C exercise02Swap) : Set Exercise02S4) *
    (↑(exercise02DihedralList exercise02C' exercise02Swap') : Set Exercise02S4)).ncard = 16
  rw [← Finset.coe_mul, Set.ncard_coe_finset]
  decide

theorem exercise02NumericComparisons :
    ¬ (exercise02D ⊓ exercise02D').index ∣ exercise02D.index * exercise02D'.index ∧
    ¬ exercise02R.index.Coprime exercise02A.index := by
  obtain ⟨a, _, r, d, d', _, _, dd, _⟩ := exercise02Indices
  rw [a, r, d, d', dd]
  decide

theorem exercise03IndexComparisons :
    (exercise03H ⊓ exercise03K).index = exercise03H.index * exercise03K.index ∧
    (exercise03H ⊓ exercise03L).index = exercise03H.index * exercise03L.index ∧
    (exercise03K ⊓ exercise03L).index = exercise03K.index * exercise03L.index ∧
    (exercise03H ⊓ exercise03K ⊓ exercise03L).index < exercise03H.index * exercise03K.index * exercise03L.index := by
  obtain ⟨h, k, l, e⟩ := exercise03ParityIndices
  obtain ⟨hk, hl, kl, hkl⟩ := exercise03Intersections
  rw [hkl, hk, hl, kl, h, k, l, e]
  decide

theorem exercise06CoprimeIndexNontrivialIntersection :
    exercise02D.index.Coprime exercise02A.index ∧
    ((exercise02D ⊓ exercise02A : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02V ∧
    exercise02D ⊓ exercise02A ≠ ⊥ := by
  obtain ⟨a, _, _, d, _⟩ := exercise02Indices
  have int : ((exercise02D ⊓ exercise02A : Subgroup Exercise02S4) : Set Exercise02S4) = exercise02V := by
    rw [exercise02InfCoe _ _ _ _ rfl exercise02ACoe,
      show exercise02DihedralList exercise02C exercise02Swap ∩ exercise02AList = exercise02V by decide]
  refine ⟨by rw [a, d]; decide, int, ?_⟩
  intro eq
  have card : Nat.card (exercise02D ⊓ exercise02A : Subgroup Exercise02S4) = 4 := by
    change Nat.card (((exercise02D ⊓ exercise02A : Subgroup Exercise02S4) : Set Exercise02S4)) = 4
    rw [int, exerciseCardOfFinset]
    decide
  rw [eq, Subgroup.card_bot] at card
  omega

theorem exercise08ReversedConstructionFails :
    let H := exercise05H
    let K := alternatingGroup (Fin 3)
    let k : Exercise05S3 := Equiv.swap 0 1 * Equiv.swap 1 2
    let h : Exercise05S3 := exercise05SwapA
    (H : Set Exercise05S3) * K = (Set.univ : Set Exercise05S3) ∧
    k ∈ K ∧ h ∈ H ∧
    k ∉ (1 : Exercise05S3) • (H : Set Exercise05S3) ∧
    k ∉ (k * h) • (K : Set Exercise05S3) := by
  dsimp only
  have hidx := exercise05S3Indices.1
  have kidx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have coprime : exercise05H.index.Coprime (alternatingGroup (Fin 3)).index := by
    rw [hidx, kidx]
    decide
  refine ⟨(exercise06CoprimeIndex _ _ (by rw [hidx]; decide) (by rw [kidx]; decide) coprime).2,
    Equiv.Perm.mem_alternatingGroup.mpr (by decide), ?_, ?_, ?_⟩
  · change exercise05SwapA ∈ exercise05HList
    decide
  · rw [mem_leftCoset_iff]
    change (1 : Exercise05S3)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) ∉ exercise05HList
    decide
  · rw [mem_leftCoset_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    decide

theorem exercise02SecondDihedralList :
    exercise02DihedralList exercise02C' exercise02Swap' =
      {1, exercise02C', Equiv.swap 0 3 * Equiv.swap 1 2, exercise02C'⁻¹,
        Equiv.swap 0 3, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3} := by decide

theorem exercise07TwoLeftCosets :
    (exercise05H : Set Exercise05S3) * exercise05K =
      (exercise05K : Set Exercise05S3) ∪ (exercise05SwapA • (exercise05K : Set Exercise05S3)) ∧
    Disjoint (exercise05K : Set Exercise05S3) (exercise05SwapA • (exercise05K : Set Exercise05S3)) := by
  constructor
  · ext x
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      change h ∈ exercise05HList at hh
      simp only [exercise05HList, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact Or.inl (one_mul k ▸ hk)
      · exact Or.inr (mem_leftCoset exercise05SwapA hk)
    · rintro (hk | hcoset)
      · exact Set.mem_mul.mpr ⟨1, exercise05H.one_mem, x, hk, one_mul x⟩
      · obtain ⟨k, hk, rfl⟩ := hcoset
        exact Set.mem_mul.mpr ⟨exercise05SwapA,
          (by decide : exercise05SwapA ∈ exercise05HList), k, hk, rfl⟩
  · apply Set.disjoint_left.mpr
    intro x hk hc
    have swapIn : exercise05SwapA⁻¹ ∈ exercise05K := by
      have h := (mem_leftCoset_iff exercise05SwapA).mp hc
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using exercise05K.mul_mem h (exercise05K.inv_mem hk)
    exact (by decide : exercise05SwapA⁻¹ ∉ exercise05KList) swapIn

end

section

-- x.grp.cosets.poincare.09, compute the sum 9ℤ + 12ℤ = 3ℤ.
theorem exerciseNineTwelveSum (t : ℤ) :
    (∃ i j : ℤ, t = 9*i + 12*j) ↔ 3 ∣ t := by
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨3*i + 4*j, by ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨-k, k, by ring⟩

-- x.grp.cosets.poincare.09, compute the intersection 9ℤ ∩ 12ℤ = 36ℤ.
theorem exerciseNineTwelveIntersection (t : ℤ) :
    (9 ∣ t) ∧ (12 ∣ t) ↔ 36 ∣ t := by omega

-- x.grp.cosets.poincare.09, subtract the two representatives to test intersection.
theorem exerciseNineTwelveCompatibility (a b : ℤ) :
    (∃ x : ℤ, 9 ∣ x-a ∧ 12 ∣ x-b) ↔ 3 ∣ b-a := by
  rw [← exerciseNineTwelveSum]
  constructor
  · rintro ⟨x, ⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, -j, by linarith⟩
  · rintro ⟨i, j, h⟩
    exact ⟨a + 9*i, ⟨i, by ring⟩, ⟨-j, by linarith⟩⟩

-- x.grp.cosets.poincare.09(a), the candidates 5,17,29 give remainders 5,8,2.
theorem exerciseNineTwelveCandidates : (5 : ℤ) % 9 = 5 ∧ 17 % 9 = (8 : ℤ) ∧
    29 % 9 = (2 : ℤ) ∧ (12 : ℤ) ∣ 29-5 := by decide

theorem exerciseNineTwelveSolutionClass (x : ℤ) :
    (9 ∣ x-2) ∧ (12 ∣ x-5) ↔ 36 ∣ x-29 := by
  rw [← exerciseNineTwelveIntersection]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨ha, hb⟩
    exact ⟨by omega, by omega⟩

-- x.grp.cosets.poincare.09(b), the difference 5 − 1 is outside 3ℤ.
theorem exerciseNineTwelveNoSolution : ¬ ∃ x : ℤ, 9 ∣ x-1 ∧ 12 ∣ x-5 := by
  rw [exerciseNineTwelveCompatibility]
  decide

-- x.grp.cosets.poincare.09(c), the four compatible classes and the count of compatible pairs.
theorem exerciseNineTwelveCompatibleResidues :
    {b : Fin 12 | (3 : ℤ) ∣ (b.val : ℤ)-2} = {2, 5, 8, 11} := by
  ext b
  fin_cases b <;> decide

theorem exerciseNineTwelveCompatiblePairCount :
    ((Finset.univ : Finset (Fin 9 × Fin 12)).filter
      (fun p => (3 : ℤ) ∣ (p.2.val : ℤ)-(p.1.val : ℤ))).card = 36 ∧
    Fintype.card (Fin 9 × Fin 12) = 108 ∧ (36 : ℚ) / 108 = 1 / 3 := by
  exact ⟨by decide, by decide, by norm_num⟩

end

section

open scoped Pointwise

variable {G : Type*} [Group G]

-- x.grp.cosets.poincare.10(a), the two distinct cosets K and hK exhaust G/K.
theorem exerciseIndexTwoPairCovers (H K : Subgroup G) (hH : H.index = 2)
    (hK : K.index = 2) (different : H ≠ K) : (H : Set G) * (K : Set G) = Set.univ := by
  classical
  have notLe : ¬ H ≤ K := by
    intro inc
    have eq := Subgroup.relIndex_mul_index inc
    rw [hH, hK] at eq
    exact different (le_antisymm inc (Subgroup.relIndex_eq_one.mp (by omega)))
  obtain ⟨h, hh, hn⟩ := (not_le_iff_exists_mem_notMem).mp notLe
  let : Finite (G ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp (by simp [hK])
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let q₀ : G ⧸ K := QuotientGroup.mk 1
  let qₕ : G ⧸ K := QuotientGroup.mk h
  have distinct : q₀ ≠ qₕ := by
    intro eq
    exact hn (by simpa [q₀, qₕ] using QuotientGroup.eq.mp eq)
  have size : Fintype.card (G ⧸ K) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hK]
  have covers : ({q₀, qₕ} : Finset (G ⧸ K)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [distinct, size]
  apply Set.eq_univ_of_forall
  intro g
  have mem : QuotientGroup.mk g ∈ ({q₀, qₕ} : Finset (G ⧸ K)) :=
    covers.symm ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp mem with eq | eq
  · have gK : g ∈ K := by
      simpa [q₀] using QuotientGroup.eq.mp eq.symm
    exact ⟨1, H.one_mem, g, gK, one_mul g⟩
  · have gK : h⁻¹ * g ∈ K := QuotientGroup.eq.mp (Finset.mem_singleton.mp eq).symm
    exact ⟨h, hh, h⁻¹ * g, gK, mul_inv_cancel_left h g⟩

theorem exerciseIndexTwoPairFour (H K : Subgroup G) (hH : H.index = 2)
    (hK : K.index = 2) (different : H ≠ K) : (H ⊓ K).index = 4 := by
  have indexEquality := (poincareEqualityByTower H K (by simp [hH]) (by simp [hK])).1.mpr
  rw [indexEquality (exerciseIndexTwoPairCovers H K hH hK different), hH, hK]

-- x.grp.cosets.poincare.10(b), conjugation preserves both subgroups and squares lie in both.
theorem exerciseIndexTwoPairNormal (H K : Subgroup G) (hH : H.index = 2) (hK : K.index = 2) :
    (H ⊓ K).Normal where
  conj_mem g hg x :=
    ⟨(Subgroup.normal_of_index_eq_two hH).conj_mem g hg.1 x,
      (Subgroup.normal_of_index_eq_two hK).conj_mem g hg.2 x⟩

theorem exerciseIndexTwoPairQuotientSquares (H K : Subgroup G)
    (hH : H.index = 2) (hK : K.index = 2) :
    letI := exerciseIndexTwoPairNormal H K hH hK
    ∀ q : G ⧸ (H ⊓ K), q ^ 2 = 1 := by
  let := exerciseIndexTwoPairNormal H K hH hK
  intro q
  induction q using QuotientGroup.induction_on with
  | _ g =>
    change (QuotientGroup.mk' (H ⊓ K) g) ^ 2 = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (g ^ 2)).mpr ⟨H.sq_mem_of_index_two hH g, K.sq_mem_of_index_two hK g⟩

-- x.grp.cosets.poincare.11(a), the tower through D = A ∩ B and the second relative bound.
theorem exerciseThreeIndexBound (A B C : Subgroup G) (hC : C.index ≠ 0) :
    ((A ⊓ B) ⊓ C).index ≤ A.index * B.index * C.index := by
  let D := A ⊓ B
  have tower : (D ⊓ C).index = D.index * C.relIndex D := by
    rw [inf_comm D C, Subgroup.index_inf, Nat.mul_comm]
  have first : D.index ≤ A.index * B.index := Subgroup.index_inf_le
  have second : C.relIndex D ≤ C.index := by
    rw [← C.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by rwa [C.relIndex_top_right])
  exact tower.le.trans (Nat.mul_le_mul first second)

-- x.grp.cosets.poincare.11(b), strictness in either positive factor forces strictness in the product.
theorem exerciseThreeIndexEquality (A B C : Subgroup G)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (hC : C.index ≠ 0) :
    ((A ⊓ B) ⊓ C).index = A.index * B.index * C.index ↔
      (A : Set G) * (B : Set G) = Set.univ ∧
        ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ := by
  let D := A ⊓ B
  have tower : (D ⊓ C).index = D.index * C.relIndex D := by
    rw [inf_comm D C, Subgroup.index_inf, Nat.mul_comm]
  have first : D.index ≤ A.index * B.index := Subgroup.index_inf_le
  have second : C.relIndex D ≤ C.index := by
    rw [← C.relIndex_top_right]
    exact Subgroup.relIndex_le_of_le_right le_top (by rwa [C.relIndex_top_right])
  have xpos : 0 < D.index := Nat.pos_of_ne_zero (Subgroup.index_inf_ne_zero hA hB)
  have ypos : 0 < C.relIndex D := Nat.pos_of_ne_zero (fun eq => hC (Subgroup.index_eq_zero_of_relIndex_eq_zero eq))
  have pairEq := (poincareEqualityByTower A B hA hB).1
  have relativeEq := (indexInsideFirstSubgroup D C hC).2.2
  rw [Subgroup.inf_relIndex_left] at relativeEq
  rw [tower, ← pairEq, ← relativeEq]
  constructor
  · intro equality
    refine ⟨le_antisymm first (le_of_not_gt fun lt => ?_),
      le_antisymm second (le_of_not_gt fun lt => ?_)⟩
    · exact (Nat.ne_of_lt ((Nat.mul_lt_mul_of_pos_right lt ypos).trans_le
        (Nat.mul_le_mul_left _ second))) equality
    · exact (Nat.ne_of_lt ((Nat.mul_lt_mul_of_pos_left lt xpos).trans_le
        (Nat.mul_le_mul_right _ first))) equality
  · rintro ⟨eqX, eqY⟩
    rw [eqX, eqY]

-- x.grp.cosets.poincare.12(a), multiply the first two-subgroup identity and substitute the second.
theorem exerciseThreeIndexDivides (A B C P Q : Subgroup G)
    (hB : B.index ≠ 0) (hC : C.index ≠ 0)
    (productAB : (P : Set G) = (A : Set G) * (B : Set G))
    (productDC : (Q : Set G) = ((A ⊓ B : Subgroup G) : Set G) * (C : Set G)) :
    A.index * B.index * C.index = ((A ⊓ B) ⊓ C).index * P.index * Q.index ∧
      ((A ⊓ B) ⊓ C).index ∣ A.index * B.index * C.index := by
  have first := (poincareDivisibilityByTwoTowers A B P hB productAB).1.symm
  have second := (poincareDivisibilityByTwoTowers (A ⊓ B) C Q hC productDC).1.symm
  have total : A.index * B.index * C.index = ((A ⊓ B) ⊓ C).index * P.index * Q.index := by
    calc
      _ = ((A ⊓ B).index * C.index) * P.index := by rw [first]; ac_rfl
      _ = _ := by rw [second]; ac_rfl
  exact ⟨total, ⟨P.index * Q.index, total.trans (Nat.mul_assoc _ _ _)⟩⟩

private theorem exerciseCommutingProductClosure {G : Type*} [Group G] (X Y : Subgroup G)
    (commute : (X : Set G) * (Y : Set G) = (Y : Set G) * (X : Set G)) :
    ∃ XY : Subgroup G, (XY : Set G) = (X : Set G) * (Y : Set G) := by
  let S := (X : Set G) * (Y : Set G)
  refine ⟨Subgroup.ofDiv S ⟨1, Set.mem_mul.mpr ⟨1, X.one_mem, 1, Y.one_mem, one_mul _⟩⟩ ?_, rfl⟩
  intro a ha b hb
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ha
  obtain ⟨x', hx', y', hy', rfl⟩ := Set.mem_mul.mp hb
  have middle : y * (y')⁻¹ * (x')⁻¹ ∈ (X : Set G) * (Y : Set G) := by
    rw [commute]
    exact Set.mem_mul.mpr ⟨y * (y')⁻¹, Y.mul_mem hy (Y.inv_mem hy'), (x')⁻¹, X.inv_mem hx', rfl⟩
  obtain ⟨u, hu, v, hv, eq⟩ := Set.mem_mul.mp middle
  exact Set.mem_mul.mpr ⟨x * u, X.mul_mem hx hu, v, hv, by rw [mul_inv_rev, mul_assoc, eq]; group⟩

-- x.grp.cosets.poincare.12(b), the two product sets are subgroup carriers.
theorem exerciseThreeIndexDividesOfCommuteNormal (A B C : Subgroup G) [C.Normal]
    (hB : B.index ≠ 0) (hC : C.index ≠ 0)
    (commute : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    ((A ⊓ B) ⊓ C).index ∣ A.index * B.index * C.index := by
  obtain ⟨P, productAB⟩ := exerciseCommutingProductClosure A B commute
  exact (exerciseThreeIndexDivides A B C P ((A ⊓ B) ⊔ C) hB hC productAB
    (Subgroup.mul_normal _ _)).2

end

section

variable {G : Type*} [Group G]

private theorem exercisePairCosetsMeetCriterion (A B : Subgroup G) (x y : G) :
    (∃ g : G, x⁻¹*g ∈ A ∧ y⁻¹*g ∈ B) ↔ x⁻¹*y ∈ (A : Set G) * (B : Set G) := by
  constructor
  · rintro ⟨g, ha, hb⟩
    exact ⟨x⁻¹*g, ha, (y⁻¹*g)⁻¹, B.inv_mem hb, by group⟩
  · rintro ⟨a, ha, b, hb, eq⟩
    change a * b = x⁻¹*y at eq
    refine ⟨x*a, by simpa using ha, ?_⟩
    have e : y⁻¹*(x*a) = b⁻¹ := by
      calc
        _ = (x⁻¹*y)⁻¹ * a := by group
        _ = (a*b)⁻¹ * a := by rw [eq]
        _ = _ := by group
    rw [e]
    exact B.inv_mem hb

private def exerciseEveryThreeCosetsMeet (A B C : Subgroup G) : Prop :=
  ∀ x y z : G, ∃ g : G, x⁻¹*g ∈ A ∧ y⁻¹*g ∈ B ∧ z⁻¹*g ∈ C

-- x.grp.cosets.poincare.13(a), the direct route reduces meeting three cosets to meeting two twice.
theorem exerciseThreeCosetsDirectCriterion (A B C : Subgroup G) :
    exerciseEveryThreeCosetsMeet A B C ↔
      (A : Set G) * (B : Set G) = Set.univ ∧
        ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ := by
  constructor
  · intro h
    constructor
    · apply Set.eq_univ_of_forall
      intro y
      obtain ⟨g, ha, hb, _⟩ := h 1 y 1
      simpa using (exercisePairCosetsMeetCriterion A B 1 y).mp ⟨g, ha, hb⟩
    · apply Set.eq_univ_of_forall
      intro z
      obtain ⟨g, ha, hb, hc⟩ := h 1 1 z
      simpa using (exercisePairCosetsMeetCriterion (A ⊓ B) C 1 z).mp ⟨g, ⟨ha, hb⟩, hc⟩
  · rintro ⟨ab, abc⟩ x y z
    obtain ⟨g, ha, hb⟩ := (exercisePairCosetsMeetCriterion A B x y).mpr (ab.symm ▸ Set.mem_univ _)
    obtain ⟨w, hw, hc⟩ := (exercisePairCosetsMeetCriterion (A ⊓ B) C g z).mpr (abc.symm ▸ Set.mem_univ _)
    refine ⟨w, ?_, ?_, hc⟩
    · simpa [mul_assoc] using A.mul_mem ha hw.1
    · simpa [mul_assoc] using B.mul_mem hb hw.2

-- x.grp.cosets.poincare.13(a), the tuple map turns the symmetric criterion into the counting equality.
private def exerciseThreeCosetsTuple (A B C : Subgroup G) :
    (G ⧸ ((A ⊓ B) ⊓ C)) ↪ (G ⧸ A) × (G ⧸ B) × (G ⧸ C) where
  toFun := Quotient.lift (fun g : G => (QuotientGroup.mk g, QuotientGroup.mk g, QuotientGroup.mk g))
    (fun x y eq => by
      have m : x⁻¹*y ∈ (A ⊓ B) ⊓ C := QuotientGroup.eq.mp (Quotient.sound eq)
      exact Prod.ext (QuotientGroup.eq.mpr m.1.1)
        (Prod.ext (QuotientGroup.eq.mpr m.1.2) (QuotientGroup.eq.mpr m.2)))
  inj' := by
    intro x y
    refine Quotient.inductionOn₂ x y fun u v eq => ?_
    have qA : (QuotientGroup.mk u : G ⧸ A) = QuotientGroup.mk v := congrArg Prod.fst eq
    have qB : (QuotientGroup.mk u : G ⧸ B) = QuotientGroup.mk v := congrArg (fun p => p.2.1) eq
    have qC : (QuotientGroup.mk u : G ⧸ C) = QuotientGroup.mk v := congrArg (fun p => p.2.2) eq
    exact QuotientGroup.eq.mpr ⟨⟨QuotientGroup.eq.mp qA, QuotientGroup.eq.mp qB⟩, QuotientGroup.eq.mp qC⟩

theorem exerciseThreeCosetsTupleEquality (A B C : Subgroup G)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (hC : C.index ≠ 0) :
    ((A ⊓ B) ⊓ C).index = A.index * B.index * C.index ↔ exerciseEveryThreeCosetsMeet A B C := by
  let : Finite (G ⧸ A) := Subgroup.index_ne_zero_iff_finite.mp hA
  let : Finite (G ⧸ B) := Subgroup.index_ne_zero_iff_finite.mp hB
  let : Finite (G ⧸ C) := Subgroup.index_ne_zero_iff_finite.mp hC
  let : Finite (G ⧸ ((A ⊓ B) ⊓ C)) := Subgroup.index_ne_zero_iff_finite.mp
    (Subgroup.index_inf_ne_zero (Subgroup.index_inf_ne_zero hA hB) hC)
  let : Fintype (G ⧸ ((A ⊓ B) ⊓ C)) := Fintype.ofFinite _
  let : Fintype ((G ⧸ A) × (G ⧸ B) × (G ⧸ C)) := Fintype.ofFinite _
  let f := exerciseThreeCosetsTuple A B C
  have count : ((A ⊓ B) ⊓ C).index = A.index * B.index * C.index ↔ Function.Surjective f := by
    have cardIFF := Fintype.bijective_iff_injective_and_card f
    have symm : Function.Surjective f ↔ Fintype.card (G ⧸ ((A ⊓ B) ⊓ C)) =
        Fintype.card ((G ⧸ A) × (G ⧸ B) × (G ⧸ C)) :=
      ⟨fun surj => (cardIFF.mp ⟨f.injective,surj⟩).2,
        fun cardEq => (cardIFF.mpr ⟨f.injective,cardEq⟩).2⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod,
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
      ← Subgroup.index_eq_card, ← mul_assoc] at symm
    exact symm.symm
  rw [count]
  constructor
  · intro surj x y z
    obtain ⟨q, hq⟩ := surj (QuotientGroup.mk x, QuotientGroup.mk y, QuotientGroup.mk z)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have e : ((QuotientGroup.mk g : G ⧸ A), (QuotientGroup.mk g : G ⧸ B),
      (QuotientGroup.mk g : G ⧸ C)) = _ := hq
    exact ⟨g, QuotientGroup.eq.mp (congrArg Prod.fst e.symm),
      QuotientGroup.eq.mp (congrArg (fun p => p.2.1) e.symm),
      QuotientGroup.eq.mp (congrArg (fun p => p.2.2) e.symm)⟩
  · rintro meet ⟨qa, qb, qc⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective qa
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective qb
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective qc
    obtain ⟨g, ha, hb, hc⟩ := meet x y z
    exact ⟨QuotientGroup.mk g, Prod.ext (QuotientGroup.eq.mpr ha).symm
      (Prod.ext (QuotientGroup.eq.mpr hb).symm (QuotientGroup.eq.mpr hc).symm)⟩

theorem exerciseThreeCosetsSwapLast (A B C : Subgroup G) :
    exerciseEveryThreeCosetsMeet A B C ↔ exerciseEveryThreeCosetsMeet A C B := by
  constructor
  · intro meet x z y
    obtain ⟨g, ha, hb, hc⟩ := meet x y z
    exact ⟨g, ha, hc, hb⟩
  · intro meet x y z
    obtain ⟨g, ha, hc, hb⟩ := meet x z y
    exact ⟨g, ha, hb, hc⟩

theorem exerciseThreeCosetsSwapFirst (A B C : Subgroup G) :
    exerciseEveryThreeCosetsMeet A B C ↔ exerciseEveryThreeCosetsMeet B A C := by
  constructor
  · intro meet y x z
    obtain ⟨g, ha, hb, hc⟩ := meet x y z
    exact ⟨g, hb, ha, hc⟩
  · intro meet x y z
    obtain ⟨g, hb, ha, hc⟩ := meet y x z
    exact ⟨g, ha, hb, hc⟩

end

section

private abbrev ExercisePoincareV4 := ZMod 2 × ZMod 2
private def exerciseV4a : ExercisePoincareV4 := (1, 0)
private def exerciseV4b : ExercisePoincareV4 := (0, 1)
private def exerciseV4A : Finset ExercisePoincareV4 := {0, exerciseV4a}
private def exerciseV4B : Finset ExercisePoincareV4 := {0, exerciseV4b}
private def exerciseV4C : Finset ExercisePoincareV4 := {0, exerciseV4a + exerciseV4b}

-- x.grp.cosets.poincare.13(b), every pair of named lines sums to V₄, but the stated cosets miss.
theorem exerciseThreeCosetsV4Counterexample :
    exerciseV4A.card = 2 ∧ exerciseV4B.card = 2 ∧ exerciseV4C.card = 2 ∧
    exerciseV4A + exerciseV4B = Finset.univ ∧
    exerciseV4B + exerciseV4C = Finset.univ ∧
    exerciseV4C + exerciseV4A = Finset.univ ∧
    (exerciseV4A ∩ exerciseV4B) = {0} ∧
    (exerciseV4A ∩ exerciseV4B ∩ exerciseV4C) = {0} ∧
    (exerciseV4A ∩ exerciseV4B) + exerciseV4C = exerciseV4C ∧
    ({exerciseV4a} : Finset ExercisePoincareV4) + exerciseV4C = {exerciseV4a, exerciseV4b} ∧
    (exerciseV4A ∩ exerciseV4B ∩ (({exerciseV4a} : Finset ExercisePoincareV4) + exerciseV4C)) = ∅ ∧
    Fintype.card ExercisePoincareV4 / (exerciseV4A ∩ exerciseV4B ∩ exerciseV4C).card = 4 := by
  decide

private abbrev ExercisePoincareQ8 := QuaternionGroup 2
private def exerciseQ8i : ExercisePoincareQ8 := QuaternionGroup.a 1
private def exerciseQ8j : ExercisePoincareQ8 := QuaternionGroup.xa 0
private def exerciseQ8k : ExercisePoincareQ8 := exerciseQ8i * exerciseQ8j

private def exerciseQ8Powers (g : ExercisePoincareQ8) : Finset ExercisePoincareQ8 :=
  (Finset.range 4).image (g ^ ·)

-- x.grp.cosets.poincare.13(b), the three named quaternion subgroups generated by i, j and k.
theorem exerciseThreeCosetsQ8Counterexample :
    let A := exerciseQ8Powers exerciseQ8i
    let B := exerciseQ8Powers exerciseQ8j
    let C := exerciseQ8Powers exerciseQ8k
    exerciseQ8i ^ 4 = 1 ∧ exerciseQ8j ^ 4 = 1 ∧ exerciseQ8k ^ 4 = 1 ∧
    A.card = 4 ∧ B.card = 4 ∧ C.card = 4 ∧
    A * B = Finset.univ ∧ B * C = Finset.univ ∧ C * A = Finset.univ ∧
    (A ∩ B ∩ C) = {1, QuaternionGroup.a 2} ∧
    (A ∩ B ∩ C).card = 2 ∧
    Fintype.card ExercisePoincareQ8 / (A ∩ B ∩ C).card = 4 := by
  decide

end

section

variable {G : Type*} [Group G]

private theorem poincareMapConjugateMul (H : Subgroup G) (a b : G) :
    H.map (↑(MulAut.conj (a*b)) : G →* G) = (H.map (↑(MulAut.conj b) : G →* G)).map (↑(MulAut.conj a) : G →* G) := by
  rw [map_mul, Subgroup.map_map]
  rfl

-- x.grp.cosets.poincare.14, the conjugate depends only on the left coset.
def exerciseConjugateOfCoset (H : Subgroup G) : (G ⧸ H) → Subgroup G :=
  Quotient.lift (fun g : G => H.map (↑(MulAut.conj g) : G →* G)) (fun g g' rel => by
    have mem : g⁻¹ * g' ∈ H := QuotientGroup.eq.mp (Quotient.sound rel)
    have fixed : H.map (↑(MulAut.conj (g⁻¹*g')) : G →* G) = H :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer mem)
    calc
      _ = (H.map (↑(MulAut.conj (g⁻¹*g')) : G →* G)).map (↑(MulAut.conj g) : G →* G) := by rw [fixed]
      _ = H.map (MulAut.conj (g * (g⁻¹*g'))) := (poincareMapConjugateMul _ _ _).symm
      _ = _ := by rw [mul_inv_cancel_left])

-- x.grp.cosets.poincare.14, bound the number of distinct conjugates and multiply their indices.
theorem exerciseConjugateIntersectionBound (H : Subgroup G) (hH : H.index ≠ 0) :
    let N := ⨅ g : G, H.map (↑(MulAut.conj g) : G →* G)
    N.Normal ∧ N ≤ H ∧ N.index ≤ H.index ^ H.index := by
  classical
  let N := ⨅ g : G, H.map (↑(MulAut.conj g) : G →* G)
  let f := exerciseConjugateOfCoset H
  let R := Set.range f
  have qFinite : Finite (G ⧸ H) := Subgroup.index_ne_zero_iff_finite.mp hH
  let : Finite R := Finite.Set.finite_range f
  let : Fintype R := Fintype.ofFinite _
  have small : Fintype.card R ≤ H.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  have every (K : R) : (K : Subgroup G).index = H.index := by
    obtain ⟨q, hq⟩ := K.property
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← hq]
    exact H.index_map_equiv (MulAut.conj g)
  have intersection : N = ⨅ K : R, (K : Subgroup G) := by
    ext x
    simp only [N, Subgroup.mem_iInf]
    constructor
    · intro hx K
      obtain ⟨q, hq⟩ := K.property
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← hq]
      exact hx g
    · intro hx g
      exact hx ⟨f (QuotientGroup.mk g), ⟨QuotientGroup.mk g, rfl⟩⟩
  have lead : N ≤ H := by
    simpa [MulAut.one_def] using (iInf_le (fun g : G => H.map (↑(MulAut.conj g) : G →* G)) 1)
  have normal : N.Normal := by
    apply Subgroup.normal_iff_map_conj_eq.mpr
    intro x
    change (⨅ g : G, H.map (↑(MulAut.conj g) : G →* G)).map (↑(MulAut.conj x) : G →* G) = ⨅ g : G, H.map (↑(MulAut.conj g) : G →* G)
    conv_rhs => rw [← Equiv.iInf_comp (Equiv.mulLeft x)]
    rw [Subgroup.map_iInf _ (MulAut.conj x).injective]
    simp only [← poincareMapConjugateMul]
    rfl
  refine ⟨normal, lead, ?_⟩
  change N.index ≤ H.index ^ H.index
  rw [intersection]
  calc
    _ ≤ ∏ K : R, (K : Subgroup G).index := Subgroup.index_iInf_le _
    _ = H.index ^ Fintype.card R := by simp [every]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hH) small

end

section

private def exerciseAddResidual (A : Type*) [AddGroup A] : AddSubgroup A :=
  ⨅ H : {H : AddSubgroup A // H.index ≠ 0}, (H : AddSubgroup A)

private theorem exerciseIntegerMultipleEscape (x : ℤ) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ x ∉ AddSubgroup.zmultiples (n : ℤ) := by
  refine ⟨x.natAbs + 1, by omega, ?_⟩
  rintro ⟨k, hk⟩
  change k * (↑(x.natAbs + 1) : ℤ) = x at hk
  have absEq := congrArg Int.natAbs hk
  rw [Int.natAbs_mul, Int.natAbs_natCast] at absEq
  by_cases zero : k.natAbs = 0
  · rw [zero, zero_mul] at absEq
    exact hx (Int.natAbs_eq_zero.mp absEq.symm)
  · have lower : x.natAbs + 1 ≤ k.natAbs * (x.natAbs+1) :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero zero)
    omega

-- x.grp.cosets.poincare.15, positive multiples give finite-index subgroups separating integers.
theorem exerciseIntegerResidual : exerciseAddResidual ℤ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  by_contra hn
  obtain ⟨n, pos, escape⟩ := exerciseIntegerMultipleEscape x (by simpa using hn)
  have nx : (AddSubgroup.zmultiples (n : ℤ)).index ≠ 0 := by simpa [Int.index_zmultiples] using pos.ne'
  exact escape ((AddSubgroup.mem_iInf.mp hx) ⟨_, nx⟩)

private theorem exerciseAdditivePigeonhole {A : Type*} [AddGroup A] (H : AddSubgroup A)
    (hH : H.index ≠ 0) (y : A) : ∃ k : ℕ, 0 < k ∧ k ≤ H.index ∧ k • y ∈ H := by
  let : Finite (A ⧸ H) := AddSubgroup.index_ne_zero_iff_finite.mp hH
  let f (i : Fin (H.index+1)) : A ⧸ H := QuotientAddGroup.mk (i.val • y)
  have collide : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra! h
    have inj : Function.Injective f := fun i j eq => by
      by_contra ne
      exact h i j ne eq
    have size := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin, ← AddSubgroup.index_eq_card] at size
    omega
  have ordered (i j : Fin (H.index+1)) (lt : i < j) (eq : f i = f j) :
      ∃ k : ℕ, 0 < k ∧ k ≤ H.index ∧ k • y ∈ H := by
    have step : i.val < j.val := lt
    have lim := j.isLt
    have hm : -(i.val • y) + j.val • y ∈ H := QuotientAddGroup.eq.mp eq
    have diff : i.val + (j.val-i.val) = j.val := by omega
    rw [← diff, add_nsmul, neg_add_cancel_left] at hm
    exact ⟨j.val-i.val, by omega, by omega, hm⟩
  obtain ⟨i, j, ne, eq⟩ := collide
  exact (lt_or_gt_of_ne ne).elim (fun h => ordered i j h eq) (fun h => ordered j i h eq.symm)

-- x.grp.cosets.poincare.15, apply the return-multiple bound to x/n!.
theorem exerciseRationalFiniteIndexTop (H : AddSubgroup ℚ) (hH : H.index ≠ 0) : H = ⊤ := by
  apply top_le_iff.mp
  intro x _
  let y := x / H.index.factorial
  obtain ⟨k, pos, le, ky⟩ := exerciseAdditivePigeonhole H hH y
  obtain ⟨m, hm⟩ := Nat.dvd_factorial pos le
  have root : H.index.factorial • y = x := by
    have nonzero : (H.index.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero H.index)
    rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ nonzero]
  rw [← root, hm, mul_nsmul]
  exact H.nsmul_mem ky m

theorem exerciseRationalResidual : exerciseAddResidual ℚ = ⊤ := by
  apply top_le_iff.mp
  intro x _
  refine AddSubgroup.mem_iInf.mpr fun H => ?_
  rw [exerciseRationalFiniteIndexTop H.val H.property]
  exact AddSubgroup.mem_top x

-- x.grp.cosets.poincare.15, restrict any finite-index subgroup to {0} × ℚ,
-- then separate every nonzero first coordinate using nℤ × ℚ.
theorem exerciseIntegerRationalResidual :
    exerciseAddResidual (ℤ × ℚ) = (⊥ : AddSubgroup ℤ).prod (⊤ : AddSubgroup ℚ) := by
  let Q₀ := (⊥ : AddSubgroup ℤ).prod (⊤ : AddSubgroup ℚ)
  let f : ℚ →+ ℤ × ℚ := AddMonoidHom.inr ℤ ℚ
  have image : f.range = Q₀ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨rfl, AddSubgroup.mem_top y⟩
    · intro hx
      refine ⟨x.2, Prod.ext ?_ rfl⟩
      exact (AddSubgroup.mem_bot.mp hx.1).symm
  apply le_antisymm
  · intro x hx
    by_contra hn
    obtain ⟨n, pos, escape⟩ := exerciseIntegerMultipleEscape x.1 (fun eq => hn ⟨AddSubgroup.mem_bot.mpr eq, AddSubgroup.mem_top x.2⟩)
    let K := (AddSubgroup.zmultiples (n : ℤ)).prod (⊤ : AddSubgroup ℚ)
    have hK : K.index ≠ 0 := by simpa [K, Int.index_zmultiples] using pos.ne'
    exact escape ((AddSubgroup.mem_iInf.mp hx) ⟨K, hK⟩).1
  · intro x hx
    refine AddSubgroup.mem_iInf.mpr fun H => ?_
    have rel : (H.val.comap f).index = H.val.relIndex Q₀ := by rw [H.val.index_comap, image]
    have finite : (H.val.comap f).index ≠ 0 := by
      rw [rel]
      exact fun zero => H.property (AddSubgroup.index_eq_zero_of_relIndex_eq_zero zero)
    have all := exerciseRationalFiniteIndexTop (H.val.comap f) finite
    obtain ⟨y, rfl⟩ := (show x ∈ f.range from image.symm ▸ hx)
    exact (show y ∈ H.val.comap f from all.symm ▸ AddSubgroup.mem_top y)

end

section

variable {G : Type*} [Group G]

private noncomputable def exercisePointedCosetNumbering {n : ℕ} (hn : 0 < n)
    (H : {H : Subgroup G // H.index = n}) : (G ⧸ H.val) ≃ Fin n := by
  classical
  have hc : Nat.card (G ⧸ H.val) = n := H.property
  let : Finite (G ⧸ H.val) := Subgroup.index_ne_zero_iff_finite.mp (hc.symm ▸ hn.ne' : Nat.card (G ⧸ H.val) ≠ 0)
  let e := Finite.equivFinOfCardEq hc
  let zero : Fin n := ⟨0, hn⟩
  exact e.trans (Equiv.swap (e (QuotientGroup.mk 1)) zero)

private theorem exercisePointedCosetNumbering_base {n : ℕ} (hn : 0 < n)
    (H : {H : Subgroup G // H.index = n}) :
    exercisePointedCosetNumbering hn H (QuotientGroup.mk 1) = ⟨0, hn⟩ := by
  classical
  exact Equiv.swap_apply_left _ _

private noncomputable def exerciseNumberedCosetAction {n : ℕ} (hn : 0 < n)
    (H : {H : Subgroup G // H.index = n}) : G →* Equiv.Perm (Fin n) :=
  (exercisePointedCosetNumbering hn H).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom G (G ⧸ H.val))

-- x.grp.cosets.poincare.16(a), the subgroup is the stabilizer of the first label.
private theorem exerciseNumberedCosetActionStabilizer {n : ℕ} (hn : 0 < n)
    (H : {H : Subgroup G // H.index = n}) (g : G) :
    exerciseNumberedCosetAction hn H g ⟨0, hn⟩ = ⟨0, hn⟩ ↔ g ∈ H.val := by
  let e := exercisePointedCosetNumbering hn H
  let q : G ⧸ H.val := QuotientGroup.mk 1
  have eq : e q = ⟨0, hn⟩ := exercisePointedCosetNumbering_base hn H
  rw [← eq]
  change e (g • e.symm (e q)) = e q ↔ _
  rw [e.symm_apply_apply, e.apply_eq_iff_eq]
  change (QuotientGroup.mk (g * 1) : G ⧸ H.val) = QuotientGroup.mk 1 ↔ g ∈ H.val
  rw [mul_one, QuotientGroup.eq]
  simp

private theorem exerciseIndexNGeneratorsInjective {n r : ℕ} (hn : 0 < n)
    (generators : Fin r → G) (generates : Subgroup.closure (Set.range generators) = ⊤) :
    Function.Injective (fun H : {H : Subgroup G // H.index = n} =>
      fun i : Fin r => exerciseNumberedCosetAction hn H (generators i)) := by
  intro H K eq
  have hom : exerciseNumberedCosetAction hn H = exerciseNumberedCosetAction hn K := by
    apply MonoidHom.eq_of_eqOn_dense generates
    rintro g ⟨i, rfl⟩
    exact congrFun eq i
  apply Subtype.ext
  ext g
  rw [← exerciseNumberedCosetActionStabilizer hn H g,
    ← exerciseNumberedCosetActionStabilizer hn K g, hom]

-- x.grp.cosets.poincare.16(a), count the tuples of generator permutations.
theorem exerciseIndexNCount {n r : ℕ} (hn : 0 < n) (generators : Fin r → G)
    (generates : Subgroup.closure (Set.range generators) = ⊤) :
    Finite {H : Subgroup G // H.index = n} ∧
      Nat.card {H : Subgroup G // H.index = n} ≤ n.factorial ^ r := by
  let f (H : {H : Subgroup G // H.index = n}) : Fin r → Equiv.Perm (Fin n) :=
    fun i => exerciseNumberedCosetAction hn H (generators i)
  have inj : Function.Injective f := exerciseIndexNGeneratorsInjective hn generators generates
  refine ⟨Finite.of_injective _ inj, (Nat.card_le_card_of_injective f inj).trans_eq ?_⟩
  simp [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

private abbrev ExerciseBoundedIndex (G : Type*) [Group G] (n : ℕ) :=
  {H : Subgroup G // 0 < H.index ∧ H.index ≤ n}

-- x.grp.cosets.poincare.16(b), the family is a finite union over possible positive indices.
theorem exerciseBoundedIndexFamilyFinite {n r : ℕ} (generators : Fin r → G)
    (generates : Subgroup.closure (Set.range generators) = ⊤) :
    Finite (ExerciseBoundedIndex G n) := by
  let : ∀ k : Fin n, Finite {H : Subgroup G // H.index = k.val + 1} :=
    fun k => (exerciseIndexNCount (Nat.succ_pos k.val) generators generates).1
  let f (H : ExerciseBoundedIndex G n) :
      Σ k : Fin n, {H : Subgroup G // H.index = k.val + 1} :=
    ⟨⟨H.val.index-1, by have := H.property; omega⟩, ⟨H.val, by change H.val.index = H.val.index-1+1; have := H.property; omega⟩⟩
  apply Finite.of_injective f
  intro H K eq
  exact Subtype.ext (congrArg (fun x => x.2.val) eq)

-- x.grp.cosets.poincare.16(b), conjugation preserves the indexing condition and the intersection.
theorem exerciseBoundedIndexIntersection {n r : ℕ} (generators : Fin r → G)
    (generates : Subgroup.closure (Set.range generators) = ⊤) :
    let M := ⨅ H : ExerciseBoundedIndex G n, (H : Subgroup G)
    M.Normal ∧ M.index ≠ 0 := by
  let : Finite (ExerciseBoundedIndex G n) := exerciseBoundedIndexFamilyFinite generators generates
  refine ⟨⟨?_⟩, Subgroup.index_iInf_ne_zero (fun H => H.property.1.ne')⟩
  intro y hy x
  apply Subgroup.mem_iInf.mpr
  intro H
  let K := H.val.map ((MulAut.conj x⁻¹).toMonoidHom)
  have idx : K.index = H.val.index := H.val.index_map_equiv (MulAut.conj x⁻¹)
  have mem := (Subgroup.mem_iInf.mp hy) ⟨K, idx.symm ▸ H.property⟩
  obtain ⟨z, hz, eq⟩ := mem
  have back : (MulAut.conj x) ((MulAut.conj x⁻¹) z) = z := by simp [MulAut.conj_apply, mul_assoc]
  have transported := congrArg (MulAut.conj x) eq
  change (MulAut.conj x) y ∈ H.val
  exact (back.symm.trans transported) ▸ hz

end

section

private abbrev BinarySequences := ℕ → ZMod 2

private def binaryCoordinate (i : ℕ) : BinarySequences →+ ZMod 2 where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl

private def binaryUnitSequence (i : ℕ) : BinarySequences := fun j => if i = j then 1 else 0

private theorem binaryCoordinateIndex (i : ℕ) : (binaryCoordinate i).ker.index = 2 := by
  have onto : Function.Surjective (binaryCoordinate i) := fun y => ⟨fun _ => y, rfl⟩
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto, AddSubgroup.card_top,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem binaryCoordinateKernelInjective : Function.Injective (fun i => (binaryCoordinate i).ker) := by
  intro i j e
  by_contra ne
  have zeros : binaryUnitSequence i ∈ (binaryCoordinate j).ker := by
    change (if i = j then 1 else 0 : ZMod 2) = 0
    simp [ne]
  change (binaryCoordinate i).ker = (binaryCoordinate j).ker at e
  rw [← e] at zeros
  change (if i = i then 1 else 0 : ZMod 2) = 0 at zeros
  simp at zeros

-- Exercise 16, infinitely many distinct index-two coordinate kernels and
-- the intersection of all subgroups of finite index at most two.
theorem exerciseBinarySequencesCounterexample :
    Infinite {H : AddSubgroup BinarySequences // H.index = 2} ∧
      (⨅ H : {H : AddSubgroup BinarySequences // 0 < H.index ∧ H.index ≤ 2}, H.val) = ⊥ ∧
      (⊥ : AddSubgroup BinarySequences).index = 0 := by
  have sequenceInjective : Function.Injective binaryUnitSequence := by
    intro i j eq
    by_contra ne
    have e := congrFun eq i
    have nj : j ≠ i := fun h => ne h.symm
    simp [binaryUnitSequence, nj] at e
  let : Infinite BinarySequences := Infinite.of_injective _ sequenceInjective
  let kernels : ℕ → {H : AddSubgroup BinarySequences // H.index = 2} :=
    fun i => ⟨(binaryCoordinate i).ker, binaryCoordinateIndex i⟩
  refine ⟨Infinite.of_injective kernels
    (fun a b eq => binaryCoordinateKernelInjective (congrArg Subtype.val eq)), ?_, ?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    apply AddSubgroup.mem_bot.mpr
    funext i
    exact (AddSubgroup.mem_iInf.mp hx)
      ⟨(binaryCoordinate i).ker, by rw [binaryCoordinateIndex]; decide⟩
  · rw [AddSubgroup.index_bot, Nat.card_eq_zero_of_infinite]

end

section

private theorem exerciseIntegerMultiplesTop (d : ℕ) :
    AddSubgroup.zmultiples (d : ℤ) = ⊤ ↔ d = 1 := by
  rw [← AddSubgroup.index_eq_one]
  simp [Int.index_zmultiples]

-- x.grp.cosets.poincare.13(c), the first two spans sum to ℤ iff their gcd is 1.
private theorem exerciseIntegerPairSumTop (a b : ℕ) :
    AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (b : ℤ) = ⊤ ↔ a.Coprime b := by
  rw [Int.zmultiples_sup, Int.gcd_natCast_natCast, exerciseIntegerMultiplesTop, Nat.coprime_iff_gcd_eq_one]

-- x.grp.cosets.poincare.13(c), their intersection is lcm(a,b)ℤ.
theorem exerciseIntegerThreeCoprimeCriterion (a b c : ℕ) :
    (AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (b : ℤ) = ⊤ ∧
      (AddSubgroup.zmultiples (a : ℤ) ⊓ AddSubgroup.zmultiples (b : ℤ)) ⊔
        AddSubgroup.zmultiples (c : ℤ) = ⊤) ↔
      a.Coprime b ∧ a.Coprime c ∧ b.Coprime c := by
  rw [exerciseIntegerPairSumTop, Int.zmultiples_inf, Int.lcm_natCast_natCast, exerciseIntegerPairSumTop]
  constructor
  · rintro ⟨ab, lc⟩
    exact ⟨ab, lc.of_dvd_left (Nat.dvd_lcm_left a b), lc.of_dvd_left (Nat.dvd_lcm_right a b)⟩
  · rintro ⟨ab, ac, bc⟩
    exact ⟨ab, by rw [ab.lcm_eq_mul, Nat.coprime_mul_iff_left]; exact ⟨ac, bc⟩⟩

end

end Arche.Lessons.Cosets.Poincare
