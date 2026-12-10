import Mathlib

namespace Arche.Lessons.Cosets.Index

open Subgroup
open scoped BigOperators Pointwise

universe u

variable {G : Type u} [Group G]

private def translateFineCoset (H K : Subgroup G) (s : G) : (H ⧸ K.subgroupOf H) → G ⧸ K :=
  Quotient.map' (fun h : H => s * h.val) (by
    intro h h' related
    have memH := QuotientGroup.leftRel_apply.mp related
    have mem : h.val⁻¹ * h'.val ∈ K := memH
    apply QuotientGroup.leftRel_apply.mpr
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact mem)

private theorem translatesLieInCoarseCoset (H : Subgroup G) (D : G ⧸ H) (h : H) :
    (QuotientGroup.mk (D.out * h.val) : G ⧸ H) = D := by
  calc (QuotientGroup.mk (D.out * h.val) : G ⧸ H) = QuotientGroup.mk D.out :=
        QuotientGroup.eq.mpr (by simp [mul_inv_rev, mul_assoc])
    _ = D := Quotient.out_eq' D

-- grp.cosets.index-multiplicative.proof-refine-the-partition
noncomputable def towerRefinementEquivalence (H K : Subgroup G) (contained : K ≤ H) :
    (G ⧸ H) × (H ⧸ K.subgroupOf H) ≃ G ⧸ K := by
  let f (p : (G ⧸ H) × (H ⧸ K.subgroupOf H)) := translateFineCoset H K p.1.out p.2
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨C, c⟩ ⟨D, d⟩
    refine Quotient.inductionOn₂' c d ?_
    intro h j equality
    have memK : (C.out * h.val)⁻¹ * (D.out * j.val) ∈ K := QuotientGroup.eq.mp equality
    have coarse := QuotientGroup.eq.mpr (contained memK)
    have same : C = D := (translatesLieInCoarseCoset H C h).symm.trans
      (coarse.trans (translatesLieInCoarseCoset H D j))
    subst D
    refine Prod.ext (show C = C from rfl) ?_
    apply QuotientGroup.eq.mpr
    change h.val⁻¹ * j.val ∈ K
    simpa [mul_inv_rev, mul_assoc] using memK
  · intro target
    refine Quotient.inductionOn' target ?_
    intro g
    let C : G ⧸ H := QuotientGroup.mk g
    have hmem : C.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' C)
    let h : H := ⟨C.out⁻¹ * g, hmem⟩
    refine ⟨(C, QuotientGroup.mk h), ?_⟩
    change (QuotientGroup.mk (C.out * (C.out⁻¹ * g)) : G ⧸ K) = QuotientGroup.mk g
    rw [mul_inv_cancel_left]

theorem towerByRefiningPartitions (H K : Subgroup G) (contained : K ≤ H) :
    Cardinal.mk (G ⧸ K) = Cardinal.mk (G ⧸ H) * Cardinal.mk (H ⧸ K.subgroupOf H) := by
  simpa only [Cardinal.mk_prod, Cardinal.lift_id] using
    Cardinal.mk_congr (towerRefinementEquivalence H K contained).symm

theorem towerFiniteIffBothFactorsFinite (H K : Subgroup G) (contained : K ≤ H) :
    Finite (G ⧸ K) ↔ Finite (G ⧸ H) ∧ Finite (H ⧸ K.subgroupOf H) := by
  let e := towerRefinementEquivalence H K contained
  constructor
  · intro h
    let : Finite (G ⧸ K) := h
    have : Finite ((G ⧸ H) × (H ⧸ K.subgroupOf H)) := Finite.of_injective e e.injective
    refine ⟨Finite.of_injective (fun c : G ⧸ H => (c, (QuotientGroup.mk (1 : H) : H ⧸ K.subgroupOf H))) ?_,
      Finite.of_injective (fun d : H ⧸ K.subgroupOf H => ((QuotientGroup.mk (1 : G) : G ⧸ H), d)) ?_⟩
    · exact fun _ _ he => congrArg Prod.fst he
    · exact fun _ _ he => congrArg Prod.snd he
  · rintro ⟨fH, fK⟩
    let : Finite (G ⧸ H) := fH
    let : Finite (H ⧸ K.subgroupOf H) := fK
    exact Finite.of_injective e.symm e.symm.injective

theorem towerIndexViaRefinement (H K : Subgroup G) (contained : K ≤ H) :
    K.index = H.index * K.relIndex H := by
  change Nat.card (G ⧸ K) = Nat.card (G ⧸ H) * Nat.card (H ⧸ K.subgroupOf H)
  rw [← Nat.card_prod]
  exact Nat.card_congr (towerRefinementEquivalence H K contained).symm

theorem cardinalGroupOrderFromTower (H : Subgroup G) :
    Cardinal.mk G = Cardinal.mk (G ⧸ H) * Cardinal.mk H := by
  have tower := towerByRefiningPartitions H ⊥ bot_le
  have eq : (⊥ : Subgroup G).subgroupOf H = ⊥ := by
    ext x
    change x.val ∈ (⊥ : Subgroup G) ↔ x ∈ (⊥ : Subgroup H)
    rw [Subgroup.mem_bot, Subgroup.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [eq, Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv,
    Cardinal.mk_congr QuotientGroup.quotientBot.toEquiv] at tower
  exact tower

-- grp.cosets.index-multiplicative.proof-divide-orders
theorem towerByDividingFiniteOrders [Finite G] (H K : Subgroup G) (contained : K ≤ H) :
    K.index = H.index * K.relIndex H := by
  let C := K.subgroupOf H
  have equicard : Nat.card C = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe contained).toEquiv
  have divideK : Nat.card K ∣ Nat.card G := Subgroup.card_subgroup_dvd_card K
  have divideH : Nat.card H ∣ Nat.card G := Subgroup.card_subgroup_dvd_card H
  have divideInside : Nat.card K ∣ Nat.card H := equicard ▸ Subgroup.card_subgroup_dvd_card C
  change K.index = H.index * C.index
  rw [K.index_eq_card_div, H.index_eq_card_div, C.index_eq_card_div, equicard]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
  calc Nat.card G / Nat.card K * Nat.card K = Nat.card G := Nat.div_mul_cancel divideK
    _ = Nat.card G / Nat.card H * Nat.card H := (Nat.div_mul_cancel divideH).symm
    _ = Nat.card G / Nat.card H * (Nat.card H / Nat.card K * Nat.card K) := by
      rw [Nat.div_mul_cancel divideInside]
    _ = (Nat.card G / Nat.card H * (Nat.card H / Nat.card K)) * Nat.card K := by rw [mul_assoc]

-- grp.cosets.prime-index-maximal.proof-tower-law-forces-a-trivial-factor
theorem primeIndexMaximalByTower {H : Subgroup G} {p : ℕ} (prime : p.Prime) (index : H.index = p) :
    H ≠ ⊤ ∧ ∀ M : Subgroup G, H ≤ M → M = H ∨ M = ⊤ := by
  refine ⟨fun h => prime.ne_one (index.symm.trans (index_eq_one.mpr h)), ?_⟩
  intro M contained
  have equal := (index.symm.trans (towerIndexViaRefinement M H contained))
  have divides : M.index ∣ p := ⟨_, equal⟩
  rcases (Nat.dvd_prime prime).mp divides with one | full
  · exact Or.inr (index_eq_one.mp one)
  · rw [full] at equal
    have one : H.relIndex M = 1 :=
      Nat.eq_of_mul_eq_mul_left prime.pos (equal.symm.trans (Nat.mul_one p).symm)
    exact Or.inl (le_antisymm (relIndex_eq_one.mp one) contained)

theorem primeGroupSubgroupsViaTower {p : ℕ} (prime : p.Prime) (order : Nat.card G = p) :
    ∀ M : Subgroup G, M = ⊥ ∨ M = ⊤ :=
  fun M => (primeIndexMaximalByTower (H := (⊥ : Subgroup G)) prime (Subgroup.index_bot.trans order)).2 M bot_le

def IndexLeftTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : G, t ∈ T ∧ (QuotientGroup.mk t : G ⧸ H) = QuotientGroup.mk g

private theorem factorByIndexTransversal (H : Subgroup G) {T : Set G}
    (transversal : IndexLeftTransversal H T) (g : G) :
    ∃! p : T × H, p.1.val * p.2.val = g := by
  obtain ⟨t, ⟨ht, ht'⟩, unique⟩ := transversal g
  let h : H := ⟨t⁻¹ * g, QuotientGroup.eq.mp ht'⟩
  have product : t * h.val = g := by change t * (t⁻¹ * g) = g; simp
  refine ⟨(⟨t, ht⟩, h), product, ?_⟩
  rintro ⟨s, j⟩ eq
  have sameCoset : (QuotientGroup.mk s.val : G ⧸ H) = QuotientGroup.mk g := by
    apply QuotientGroup.eq.mpr
    change s.val * j.val = g at eq
    rw [← eq, inv_mul_cancel_left]
    exact j.property
  have ss := unique s.val ⟨s.property, sameCoset⟩
  refine Prod.ext (Subtype.ext ss) (Subtype.ext ?_)
  change s.val * j.val = g at eq
  rw [ss] at eq
  exact mul_left_cancel (eq.trans product.symm)

-- grp.cosets.transversal-product.proof-unique-factorisation
theorem transversalProductByTwoFactorisations (H K : Subgroup G) (contained : K ≤ H)
    (S : Set G) (T : Set H) (hS : IndexLeftTransversal H S)
    (hT : IndexLeftTransversal (K.subgroupOf H) T) :
    let product (st : S × T) : G := st.1.val * st.2.val.val
    Function.Injective product ∧ IndexLeftTransversal K (Set.range product) := by
  let C := K.subgroupOf H
  have factor (g : G) : ∃! p : S × T × C, p.1.val * (p.2.1.val * p.2.2.val).val = g := by
    obtain ⟨⟨s, h⟩, hs, uniqueS⟩ := factorByIndexTransversal H hS g
    obtain ⟨⟨t, k⟩, ht, uniqueT⟩ := factorByIndexTransversal C hT h
    change s.val * h.val = g at hs
    change t.val * k.val = h at ht
    refine ⟨(s, t, k), ?_, ?_⟩
    · change s.val * (t.val * k.val).val = g
      rw [ht]
      exact hs
    · rintro ⟨s', t', k'⟩ eq
      have e : (s', t'.val * k'.val) = (s, h) := uniqueS _ eq
      have tt : (t', k') = (t, k) := uniqueT _ (congrArg Prod.snd e)
      exact Prod.ext (congrArg (fun q : S × H => q.1) e) tt
  let product (p : S × T) : G := p.1.val * p.2.val.val
  have injective : Function.Injective product := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    obtain ⟨p, _, unique⟩ := factor (product (s, t))
    have first := unique (s, t, (1 : C)) (by simp [product])
    have second := unique (s', t', (1 : C)) (by simp [product] at he ⊢; exact he.symm)
    exact congrArg (fun q : S × T × C => (q.1, q.2.1)) (first.trans second.symm)
  refine ⟨injective, ?_⟩
  intro g
  obtain ⟨⟨s, t, k⟩, h, _⟩ := factor g
  change s.val * (t.val * k.val).val = g at h
  have equation : product (s, t) * (k.val : G) = g := by simpa [product, mul_assoc] using h
  have kK : (k.val : G) ∈ K := k.property
  have coset : (QuotientGroup.mk (product (s, t)) : G ⧸ K) = QuotientGroup.mk g := by
    apply QuotientGroup.eq.mpr
    rw [← equation, inv_mul_cancel_left]
    exact kK
  refine ⟨product (s, t), ⟨⟨(s, t), rfl⟩, coset⟩, ?_⟩
  rintro x ⟨⟨⟨s', t'⟩, rfl⟩, hc⟩
  let u : H := ⟨(product (s, t))⁻¹ * product (s', t'), contained
    (QuotientGroup.eq.mp (coset.trans hc.symm))⟩
  let k'' : C := ⟨u, QuotientGroup.eq.mp (coset.trans hc.symm)⟩
  obtain ⟨p, _, unique⟩ := factor (product (s', t'))
  have first := unique (s', t', (1 : C)) (by simp [product])
  have second := unique (s, t, k'') (by
    change s.val * (t.val.val * u.val) = product (s', t')
    rw [← mul_assoc]
    change product (s, t) * ((product (s, t))⁻¹ * product (s', t')) = _
    rw [mul_inv_cancel_left])
  exact congrArg (fun q : S × T × C => product (q.1, q.2.1)) (first.trans second.symm)

private def relativeIndexInsideLargerSubgroup (A B C : Subgroup G) (hBC : B ≤ C) :
    (B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C)) ≃ (B ⧸ A.subgroupOf B) where
  toFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC) (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  invFun := Quotient.map' (Subgroup.subgroupOfEquivOfLe hBC).symm (by
    intro x y he
    have mem := QuotientGroup.leftRel_apply.mp he
    exact QuotientGroup.leftRel_apply.mpr mem)
  left_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk ((Subgroup.subgroupOfEquivOfLe hBC).symm
      (Subgroup.subgroupOfEquivOfLe hBC x)) = QuotientGroup.mk x
    rw [MulEquiv.symm_apply_apply]
  right_inv := fun coset => Quotient.inductionOn' coset fun x => by
    change QuotientGroup.mk (Subgroup.subgroupOfEquivOfLe hBC
      ((Subgroup.subgroupOfEquivOfLe hBC).symm x)) = QuotientGroup.mk x
    rw [MulEquiv.apply_symm_apply]

private theorem relativeTowerByRefinement (A B C : Subgroup G) (hAB : A ≤ B) (hBC : B ≤ C) :
    Cardinal.mk (C ⧸ A.subgroupOf C) =
      Cardinal.mk (C ⧸ B.subgroupOf C) * Cardinal.mk (B ⧸ A.subgroupOf B) := by
  rw [towerByRefiningPartitions (B.subgroupOf C) (A.subgroupOf C) (Subgroup.subgroupOf_mono C hAB)]
  rw [Cardinal.mk_congr (relativeIndexInsideLargerSubgroup A B C hBC)]

theorem cardinalChainIndexByInduction (chain : ℕ → Subgroup G) (descending : Antitone chain) (n : ℕ) :
    Cardinal.mk (chain 0 ⧸ (chain n).subgroupOf (chain 0)) =
      ∏ i ∈ Finset.range n, Cardinal.mk (chain i ⧸ (chain (i + 1)).subgroupOf (chain i)) := by
  induction n with
  | zero =>
    rw [Subgroup.subgroupOf_self, Finset.range_zero, Finset.prod_empty]
    let : Subsingleton (chain 0 ⧸ (⊤ : Subgroup (chain 0))) :=
      ⟨fun x y => Quotient.inductionOn₂' x y (fun _ _ => QuotientGroup.eq.mpr (mem_top _))⟩
    exact Cardinal.mk_eq_one _
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    exact relativeTowerByRefinement _ _ _ (descending (Nat.le_succ n)) (descending (Nat.zero_le n))

-- grp.cosets.eg-familiar-indices
theorem integerMultiplesIndexByResidues (n : ℕ) [NeZero n] :
    (AddSubgroup.zmultiples (n : ℤ)).index = n := by
  let classify := Int.quotientZMultiplesNatEquivZMod n
  change Nat.card (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)) = n
  rw [Nat.card_congr classify.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem integerResidueRepresentativesByDivision (n : ℕ) (hn : 0 < n) (x : ℤ) :
    ∃! r : ℤ, 0 ≤ r ∧ r < (n : ℤ) ∧ (n : ℤ) ∣ x - r := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  refine ⟨x % n, ⟨Int.emod_nonneg _ hn'.ne', Int.emod_lt_of_pos _ hn', ?_⟩, ?_⟩
  · exact ⟨x / n, by have := Int.emod_add_mul_ediv x (n : ℤ); linarith⟩
  · rintro r ⟨r0, rn, d⟩
    have same : r ≡ x [ZMOD (n : ℤ)] := Int.modEq_iff_dvd.mpr d
    change r % n = x % n at same
    rwa [Int.emod_eq_of_lt r0 rn] at same

-- grp.cosets.false-proper-subgroup-infinite-index
theorem properSubgroupWithIndexTwoInIntegers :
    (AddSubgroup.zmultiples (2 : ℤ)) ≠ ⊤ ∧ (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := by
  refine ⟨?_, integerMultiplesIndexByResidues 2⟩
  intro full
  have mem : (1 : ℤ) ∈ AddSubgroup.zmultiples (2 : ℤ) := full.symm ▸ AddSubgroup.mem_top _
  have bad : (2 : ℤ) ∣ 1 := Int.mem_zmultiples_iff.mp mem
  exact (by decide : ¬ (2 : ℤ) ∣ 1) bad

theorem determinantIndexByDeterminantValues {I F : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field F] [Finite F] :
    let S := (Matrix.SpecialLinearGroup.toGL :
      Matrix.SpecialLinearGroup I F →* Matrix.GeneralLinearGroup I F).range
    S.index = Nat.card F - 1 := by
  intro S
  let det : Matrix.GeneralLinearGroup I F →* Fˣ := Matrix.GeneralLinearGroup.det
  have ker : S = det.ker := Matrix.SpecialLinearGroup.range_toGL_eq_ker_det
  let classify := QuotientGroup.quotientKerEquivOfSurjective
    (φ := det) Matrix.GeneralLinearGroup.det_surjective
  change Nat.card (Matrix.GeneralLinearGroup I F ⧸ S) = _
  rw [ker, Nat.card_congr classify.toEquiv, Nat.card_units]

private def realPositiveUnits : Subgroup ℝˣ where
  carrier := {u | 0 < (u : ℝ)}
  one_mem' := by change (0 : ℝ) < 1; exact zero_lt_one
  mul_mem' := fun {a b} hx hy => show (0 : ℝ) < Units.val (a * b) from mul_pos hx hy
  inv_mem' := fun {u} hx => by
    change (0 : ℝ) < ((u⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hx

theorem realPositiveIndexBySign : realPositiveUnits.index = 2 := by
  let signCoset (b : Bool) : ℝˣ ⧸ realPositiveUnits :=
    QuotientGroup.mk (if b then (-1 : ℝˣ) else 1)
  have different : signCoset false ≠ signCoset true := by
    intro eq
    have h := QuotientGroup.eq.mp eq
    change (0 : ℝ) < Units.val ((1 : ℝˣ)⁻¹ * (-1 : ℝˣ)) at h
    have lt : (1 : ℝ) < 0 := by simpa using h
    exact (not_lt_of_ge zero_le_one) lt
  have bij : Function.Bijective signCoset := by
    constructor
    · intro a b eq
      cases a <;> cases b
      · rfl
      · exact (different eq).elim
      · exact (different eq.symm).elim
      · rfl
    · intro c
      refine Quotient.inductionOn' c ?_
      intro u
      rcases lt_or_gt_of_ne u.ne_zero with neg | pos
      · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
        change (0 : ℝ) < Units.val ((-1 : ℝˣ)⁻¹ * u)
        simpa [Units.val_inv_eq_inv_val] using neg
      · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
        change (0 : ℝ) < Units.val ((1 : ℝˣ)⁻¹ * u)
        simpa using pos
  change Nat.card (ℝˣ ⧸ realPositiveUnits) = 2
  rw [Nat.card_congr (Equiv.ofBijective signCoset bij).symm, Nat.card_eq_fintype_card]
  decide

private def latticeIndexDifference : (ℤ × ℤ) →+ ZMod 5 where
  toFun p := (p.2 : ZMod 5) - 3 * (p.1 : ZMod 5)
  map_zero' := by simp
  map_add' p q := by
    change ((p.2 + q.2 : ℤ) : ZMod 5) - 3 * ((p.1 + q.1 : ℤ) : ZMod 5) =
      ((p.2 : ZMod 5) - 3 * (p.1 : ZMod 5)) + ((q.2 : ZMod 5) - 3 * (q.1 : ZMod 5))
    push_cast
    ring

-- grp.cosets.eg-lattice-index
theorem latticeCombinationIffCongruence (x y : ℤ) :
    (∃ a b : ℤ, x = 2 * a + b ∧ y = a + 3 * b) ↔ (5 : ℤ) ∣ y - 3 * x := by
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨-a, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨-c, x + 2 * c, by ring, by linarith⟩

private theorem eqLatticeKernel (x y : ℤ) :
    (x, y) ∈ latticeIndexDifference.ker ↔ (∃ a b : ℤ, x = 2 * a + b ∧ y = a + 3 * b) := by
  rw [latticeCombinationIffCongruence]
  change ((y : ZMod 5) - 3 * (x : ZMod 5) = 0) ↔ (5 : ℤ) ∣ y - 3 * x
  simpa [Int.cast_sub, Int.cast_mul] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (y - 3 * x) 5)

theorem latticeIndexFiveByResidueFibre : latticeIndexDifference.ker.index = 5 := by
  have onto : Function.Surjective latticeIndexDifference := by
    intro y
    refine ⟨(0, y.val), ?_⟩
    change ((y.val : ℤ) : ZMod 5) - 3 * ((0 : ℤ) : ZMod 5) = y
    simp
  change Nat.card ((ℤ × ℤ) ⧸ latticeIndexDifference.ker) = 5
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective latticeIndexDifference onto).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

theorem latticeIndexTransversalResidues :
    ([0, 1, 2, 3, 4] : List ℤ).map (fun x => latticeIndexDifference (x, 0)) = [0, 2, 4, 1, 3] := by
  decide

private abbrev IndexSFour := Equiv.Perm (Fin 4)

-- grp.cosets.eg-transversals-v4-a4-s4
theorem alternatingFourTransversalProductTable :
    let a : IndexSFour := Equiv.swap 0 1
    let b : IndexSFour := Equiv.swap 0 2
    let c : IndexSFour := Equiv.swap 1 2
    let p : IndexSFour := b * a
    let q : IndexSFour := a * b
    let S : Finset IndexSFour := {1, a}
    let T : Finset IndexSFour := {1, p, q}
    let A : Finset IndexSFour := Finset.univ.filter (fun g => Equiv.Perm.sign g = 1)
    let V : Finset IndexSFour :=
      {1, a * Equiv.swap 2 3, b * Equiv.swap 1 3, c * Equiv.swap 0 3}
    (∀ g : IndexSFour, (S ∩ A.image (fun h => g * h)).card = 1) ∧
    (∀ g : IndexSFour, g ∈ A → (T ∩ V.image (fun h => g * h)).card = 1) ∧
    Finset.image₂ (· * ·) S T = {1, p, q, a, b, c} ∧
    Finset.image₂ (· * ·) S T = Finset.univ.filter (fun g => g 3 = 3) := by
  decide

-- grp.cosets.eg-infinite-index
theorem rationalIntegerSubgroupHasInfiniteIndex :
    Infinite (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  let a (n : ℕ) : ℚ := 1 / ((n : ℚ) + 2)
  let f (n : ℕ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk (a n)
  have different (n m : ℕ) (lt : n < m) : f m ≠ f n := by
    intro same
    have d : -(a m) + a n ∈ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.eq.mp same
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp d
    rw [zsmul_eq_mul, mul_one] at hk
    have nn : (0 : ℚ) < n + 2 := by positivity
    have positive : a m < a n := one_div_lt_one_div_of_lt nn (by exact_mod_cast Nat.add_lt_add_right lt 2)
    have less : a n < 1 := (div_lt_one nn).mpr (by have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _; linarith)
    have mm : 0 < a m := by dsimp [a]; positivity
    have kp : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℚ) < (k : ℚ) by linarith)
    have kl : k < (1 : ℤ) := by exact_mod_cast (show (k : ℚ) < 1 by linarith)
    omega
  apply Infinite.of_injective f
  intro n m eq
  rcases Nat.lt_trichotomy n m with lt | he | lt
  · exact (different n m lt eq.symm).elim
  · exact he
  · exact (different m n lt eq).elim

private def subgroupFromFiniteList {A : Type*} [Group A] (carrier : Finset A)
    (hasOne : (1 : A) ∈ carrier) (closed : ∀ a ∈ carrier, ∀ b ∈ carrier, a * b⁻¹ ∈ carrier) :
    Subgroup A :=
  Subgroup.ofDiv (carrier : Set A) ⟨1, hasOne⟩ closed

private theorem subgroupFromFiniteListCard {A : Type*} [Group A] (carrier : Finset A)
    (hasOne : (1 : A) ∈ carrier) (closed : ∀ a ∈ carrier, ∀ b ∈ carrier, a * b⁻¹ ∈ carrier) :
    Nat.card (subgroupFromFiniteList carrier hasOne closed) = carrier.card := by
  classical
  change Nat.card carrier = carrier.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private abbrev IndexS3 := Equiv.Perm (Fin 3)
private def indexS3A : IndexS3 := Equiv.swap 0 1
private def indexS3B : IndexS3 := Equiv.swap 0 2

private def indexS3H : Subgroup IndexS3 :=
  subgroupFromFiniteList {1, indexS3A} (by decide) (by decide)

private def indexS3K : Subgroup IndexS3 :=
  subgroupFromFiniteList {1, indexS3B} (by decide) (by decide)

-- grp.cosets.false-tower-without-containment
theorem symmetricThreeTowerCounterexample :
    indexS3K.index = 3 ∧ indexS3H.index = 3 ∧ (indexS3H ⊓ indexS3K : Subgroup IndexS3) = ⊥ ∧
      indexS3H.index * (indexS3H ⊓ indexS3K : Subgroup IndexS3).relIndex indexS3H = 6 := by
  have sizeH : Nat.card indexS3H = 2 := by
    change Nat.card (subgroupFromFiniteList _ _ _) = 2
    rw [subgroupFromFiniteListCard]
    decide
  have sizeK : Nat.card indexS3K = 2 := by
    change Nat.card (subgroupFromFiniteList _ _ _) = 2
    rw [subgroupFromFiniteListCard]
    decide
  have full : Nat.card IndexS3 = 6 := by rw [Nat.card_eq_fintype_card, Fintype.card_perm]; decide
  have hH : indexS3H.index = 3 := by rw [Subgroup.index_eq_card_div, full, sizeH]
  have hK : indexS3K.index = 3 := by rw [Subgroup.index_eq_card_div, full, sizeK]
  have meet : indexS3H ⊓ indexS3K = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro x hx
    apply Subgroup.mem_bot.mpr
    change x ∈ ({1, indexS3A} : Finset IndexS3) ∧ x ∈ ({1, indexS3B} : Finset IndexS3) at hx
    revert x
    decide
  have inside : (⊥ : Subgroup IndexS3).relIndex indexS3H = 2 := by
    rw [Subgroup.relIndex_bot_left, sizeH]
  exact ⟨hK, hH, meet, by rw [meet, inside, hH]⟩

-- grp.cosets.false-index-power-lands
theorem symmetricThreeIndexPowerCounterexample :
    indexS3H.index = 3 ∧ indexS3B ^ indexS3H.index ∉ indexS3H ∧ indexS3B ^ 2 ∈ indexS3H := by
  have h := symmetricThreeTowerCounterexample.2.1
  refine ⟨h, ?_, ?_⟩
  · rw [h]
    change indexS3B ^ 3 ∉ ({1, indexS3A} : Finset IndexS3)
    decide
  · change indexS3B ^ 2 ∈ ({1, indexS3A} : Finset IndexS3)
    decide

private def indexD4r : DihedralGroup 4 := DihedralGroup.r 1
private def indexD4s : DihedralGroup 4 := DihedralGroup.sr 0
private def indexD4Rotations : Subgroup (DihedralGroup 4) :=
  subgroupFromFiniteList {1, indexD4r, indexD4r ^ 2, indexD4r ^ 3} (by decide) (by decide)
private def indexD4OrderTwoGroup : Subgroup (DihedralGroup 4) :=
  subgroupFromFiniteList {1, indexD4r ^ 2, indexD4s, indexD4r ^ 2 * indexD4s} (by decide) (by decide)

-- grp.cosets.false-same-index-isomorphic
theorem dihedralSameIndexDifferentOrders :
    indexD4Rotations.index = 2 ∧ indexD4OrderTwoGroup.index = 2 ∧
      IsEmpty (indexD4Rotations ≃* indexD4OrderTwoGroup) := by
  have sizeR : Nat.card indexD4Rotations = 4 := by
    change Nat.card (subgroupFromFiniteList _ _ _) = 4
    rw [subgroupFromFiniteListCard]; decide
  have sizeV : Nat.card indexD4OrderTwoGroup = 4 := by
    change Nat.card (subgroupFromFiniteList _ _ _) = 4
    rw [subgroupFromFiniteListCard]; decide
  have full : Nat.card (DihedralGroup 4) = 8 := by rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  refine ⟨by rw [Subgroup.index_eq_card_div, full, sizeR], by rw [Subgroup.index_eq_card_div, full, sizeV], ⟨?_⟩⟩
  intro e
  let r : indexD4Rotations := ⟨indexD4r, by
    change indexD4r ∈ ({1, indexD4r, indexD4r ^ 2, indexD4r ^ 3} : Finset (DihedralGroup 4))
    decide⟩
  have square (v : indexD4OrderTwoGroup) : v ^ 2 = 1 := by
    apply Subtype.ext
    have claim : ∀ x : DihedralGroup 4,
        x ∈ ({1, indexD4r ^ 2, indexD4s, indexD4r ^ 2 * indexD4s} : Finset (DihedralGroup 4)) → x ^ 2 = 1 := by decide
    exact claim v.val v.property
  have he : e (r ^ 2) = e 1 := by rw [map_pow, square, map_one]
  have contrad : (indexD4r : DihedralGroup 4) ^ 2 = 1 := congrArg Subtype.val (e.injective he)
  exact (by decide : (indexD4r : DihedralGroup 4) ^ 2 ≠ 1) contrad

private abbrev IndexA4 := alternatingGroup (Fin 4)

private def indexA4Cycle : IndexA4 :=
  ⟨Equiv.swap 0 2 * Equiv.swap 0 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
private theorem indexA4NoOrderSix (H : Subgroup IndexA4) (six : Nat.card H = 6) : False := by
  have check : ∀ S ∈ (Finset.univ : Finset IndexA4).powersetCard 6,
      ¬ ((1 : IndexA4) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S) := by
    decide
  classical
  let S := (Finset.univ : Finset IndexA4).filter (fun x => x ∈ H)
  have size : S.card = 6 := by
    change (Finset.univ.filter (fun x : IndexA4 => x ∈ H)).card = 6
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact six
  apply check S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size⟩)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.one_mem⟩, ?_⟩
  intro x hx y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    H.mul_mem (Finset.mem_filter.mp hx).2 (H.inv_mem (Finset.mem_filter.mp hy).2)⟩

-- grp.cosets.false-maximal-has-prime-index
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 10000 in
theorem alternatingFourMaximalCompositeIndex :
    let P := zpowers indexA4Cycle
    P.index = 4 ∧ P ≠ ⊤ ∧ (∀ M : Subgroup IndexA4, P < M → M = ⊤) := by
  intro P
  have Pcard : Nat.card P = 3 := by
    rw [Nat.card_zpowers]
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have ambient : Nat.card IndexA4 = 12 := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup]
    decide
  have index : P.index = 4 := by rw [Subgroup.index_eq_card_div, ambient, Pcard]
  refine ⟨index, fun h => (by decide : (4 : ℕ) ≠ 1) (index.symm.trans (index_eq_one.mpr h)), ?_⟩
  intro M lt
  have lower : Nat.card P < Nat.card M := Subgroup.card_lt_of_lt lt
  have d : 3 ∣ Nat.card M := Pcard ▸ Subgroup.card_dvd_of_le lt.le
  have d' : Nat.card M ∣ 12 := ambient ▸ Subgroup.card_subgroup_dvd_card M
  have upper : Nat.card M ≤ 12 := Nat.le_of_dvd (by decide) d'
  rw [Pcard] at lower
  have size : Nat.card M = 6 ∨ Nat.card M = 12 := by
    interval_cases hn : Nat.card M <;> first | contradiction | decide
  rcases size with h | h
  · exact (indexA4NoOrderSix M h).elim
  · exact (Subgroup.card_eq_iff_eq_top (H := M)).mp (h.trans ambient.symm)

private def normOneComplexUnits : Subgroup ℂˣ where
  carrier := {u | ‖Units.val u‖ = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change ‖Units.val (a * b)‖ = 1
    change ‖Units.val a‖ = 1 at ha
    change ‖Units.val b‖ = 1 at hb
    rw [Units.val_mul, norm_mul, ha, hb, mul_one]
  inv_mem' := fun {a} ha => by
    change ‖Units.val a⁻¹‖ = 1
    change ‖Units.val a‖ = 1 at ha
    rw [Units.val_inv_eq_inv_val, norm_inv, ha, inv_one]

-- grp.cosets.eg-infinite-index
noncomputable def complexCircleClassesByRadius : (ℂˣ ⧸ normOneComplexUnits) ≃ {r : ℝ // 0 < r} := by
  have same (u v : ℂˣ) : u⁻¹ * v ∈ normOneComplexUnits ↔ ‖Units.val u‖ = ‖Units.val v‖ := by
    change ‖Units.val (u⁻¹ * v)‖ = 1 ↔ _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, ← div_eq_inv_mul]
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr u.ne_zero)).trans eq_comm
  let radius (u : ℂˣ) : {r : ℝ // 0 < r} := ⟨‖u.val‖, norm_pos_iff.mpr u.ne_zero⟩
  let f : (ℂˣ ⧸ normOneComplexUnits) → {r : ℝ // 0 < r} :=
    Quotient.lift radius (fun u v h => Subtype.ext ((same u v).mp (QuotientGroup.leftRel_apply.mp h)))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    refine Quotient.inductionOn₂' a b ?_
    intro u v eq
    exact QuotientGroup.eq.mpr ((same u v).mpr (congrArg Subtype.val eq))
  · intro r
    let u : ℂˣ := Units.mk0 (r.val : ℂ) (by exact_mod_cast r.property.ne')
    refine ⟨QuotientGroup.mk u, Subtype.ext ?_⟩
    change ‖(r.val : ℂ)‖ = r.val
    exact Complex.norm_of_nonneg r.property.le

theorem complexCircleIndexHasRealCardinal :
    Cardinal.mk (ℂˣ ⧸ normOneComplexUnits) = Cardinal.mk ℝ := by
  let exp : ℝ ≃ {r : ℝ // 0 < r} :=
    { toFun := fun x => ⟨Real.exp x, Real.exp_pos x⟩
      invFun := fun x => Real.log x.val
      left_inv := Real.log_exp
      right_inv := fun x => Subtype.ext (Real.exp_log x.property) }
  exact Cardinal.mk_congr (complexCircleClassesByRadius.trans exp.symm)

theorem complexPositiveRayHasOneUnitDirection (z : ℂ) (nz : z ≠ 0) :
    ∃! u : {u : ℂ // ‖u‖ = 1}, ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * u.val := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr nz
  have nc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let u : {u : ℂ // ‖u‖ = 1} := ⟨z / (‖z‖ : ℂ), by
    rw [norm_div, Complex.norm_of_nonneg hp.le, div_self hp.ne']⟩
  refine ⟨u, ⟨‖z‖, hp, ?_⟩, ?_⟩
  · change z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ))
    rw [mul_comm, div_mul_cancel₀ _ nc]
  · rintro w ⟨r, hr, e⟩
    have normE := congrArg norm e
    rw [norm_mul, Complex.norm_of_nonneg hr.le, w.property, mul_one] at normE
    apply Subtype.ext
    change w.val = z / (‖z‖ : ℂ)
    apply (eq_div_iff nc).mpr
    rw [normE, mul_comm, ← e]

theorem determinantExampleCardinalities :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have size : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  constructor
  · rw [Matrix.card_GL_field, size, Fin.prod_univ_two]
    decide
  · rw [Matrix.card_SL_field, size, Fin.prod_univ_two]
    decide

-- grp.cosets.pair-two-towers-of-index-six
theorem integerSixTwoTowerIndices :
    let A := AddSubgroup.zmultiples (6 : ℤ)
    let B := AddSubgroup.zmultiples (2 : ℤ)
    A ≤ B ∧ A.index = 6 ∧ B.index = 2 ∧ A.relIndex B = 3 := by
  intro A B
  have ab : A ≤ B := by
    intro x hx
    obtain ⟨k, hk⟩ := Int.mem_zmultiples_iff.mp hx
    exact Int.mem_zmultiples_iff.mpr ⟨3 * k, by rw [hk]; ring⟩
  have six : A.index = 6 := integerMultiplesIndexByResidues 6
  have two : B.index = 2 := integerMultiplesIndexByResidues 2
  have h := AddSubgroup.relIndex_mul_index ab
  rw [two, six] at h
  exact ⟨ab, six, two, by omega⟩

section

open Subgroup

variable {G : Type*} [Group G]

-- grp.cosets.index.proof-inversion-bijection
def cosetInversionEquivalence (H : Subgroup G) :
    (G ⧸ H) ≃ Quotient (QuotientGroup.rightRel H) where
  toFun := Quotient.map' (fun g : G => g⁻¹) (by
    intro x y rel
    have mem := (QuotientGroup.leftRel_apply.mp rel)
    apply QuotientGroup.rightRel_apply.mpr
    simpa using H.inv_mem mem)
  invFun := Quotient.map' (fun g : G => g⁻¹) (by
    intro x y rel
    have mem := (QuotientGroup.rightRel_apply.mp rel)
    apply QuotientGroup.leftRel_apply.mpr
    simpa using H.inv_mem mem)
  left_inv := fun c => Quotient.inductionOn' c (fun g => by
    change (↑(g⁻¹⁻¹) : G ⧸ H) = ↑g
    simp)
  right_inv := fun c => Quotient.inductionOn' c (fun g => by
    change @Quotient.mk' G (QuotientGroup.rightRel H) g⁻¹⁻¹ =
      @Quotient.mk' G (QuotientGroup.rightRel H) g
    simp)

theorem indexByInvertingCosets (H : Subgroup G) :
    Cardinal.mk (G ⧸ H) = Cardinal.mk (Quotient (QuotientGroup.rightRel H)) :=
  Cardinal.mk_congr (cosetInversionEquivalence H)

theorem finiteIndexFromOrders [Finite G] (H : Subgroup G) :
    H.index = Nat.card G / Nat.card H := H.index_eq_card_div

private theorem indexFactorialPowerFromWitness (H : Subgroup G) (g : G) {k : ℕ}
    (pos : 0 < k) (le : k ≤ H.index) (mem : g ^ k ∈ H) : g ^ H.index.factorial ∈ H := by
  obtain ⟨j, eq⟩ := Nat.dvd_factorial pos le
  rw [eq, pow_mul]
  exact H.pow_mem mem _

-- grp.cosets.power-lands-in-finite-index.proof-pigeonhole-on-cosets
theorem powerLandsByPigeonhole (H : Subgroup G) [Finite (G ⧸ H)] (g : G) :
    (∃ k : ℕ, 0 < k ∧ k ≤ H.index ∧ g ^ k ∈ H) ∧ g ^ H.index.factorial ∈ H := by
  classical
  let f (i : Fin (H.index + 1)) : G ⧸ H := QuotientGroup.mk (g ^ (i : ℕ))
  have collide : ∃ i j, i ≠ j ∧ f i = f j := by
    by_contra! h
    have inj : Function.Injective f := fun i j eq => by
      by_contra ne
      exact h i j ne eq
    have sz := Nat.card_le_card_of_injective f inj
    rw [Nat.card_fin, ← Subgroup.index_eq_card] at sz
    omega
  have fromOrdered (i j : Fin (H.index + 1)) (lt : i < j) (eq : f i = f j) :
      ∃ k : ℕ, 0 < k ∧ k ≤ H.index ∧ g ^ k ∈ H := by
    have step : (i : ℕ) < (j : ℕ) := lt
    have lim := j.isLt
    have h : (g ^ (i : ℕ))⁻¹ * g ^ (j : ℕ) ∈ H := QuotientGroup.eq.mp eq
    have diff : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := by omega
    rw [← diff, pow_add, inv_mul_cancel_left] at h
    exact ⟨(j : ℕ) - (i : ℕ), by omega, by omega, h⟩
  obtain ⟨i, j, ne, eq⟩ := collide
  have witness := (lt_or_gt_of_ne ne).elim (fun h => fromOrdered i j h eq)
    (fun h => fromOrdered j i h eq.symm)
  obtain ⟨k, kp, kl, km⟩ := witness
  exact ⟨⟨k, kp, kl, km⟩, indexFactorialPowerFromWitness H g kp kl km⟩

private def exponentsLeadingInto (H : Subgroup G) (g : G) : AddSubgroup ℤ where
  carrier := {k | g ^ k ∈ H}
  zero_mem' := by change g ^ (0 : ℤ) ∈ H; rw [zpow_zero]; exact H.one_mem
  add_mem' := fun {a b} ha hb => by
    change g ^ (a + b) ∈ H
    rw [zpow_add]
    exact H.mul_mem ha hb
  neg_mem' := fun {a} ha => by
    change g ^ (-a) ∈ H
    rw [zpow_neg]
    exact H.inv_mem ha

private theorem cosetOfPowerEquality (H : Subgroup G) (g : G) (a b : ℤ) :
    (QuotientGroup.mk (g ^ a) : G ⧸ H) = QuotientGroup.mk (g ^ b) ↔
      b - a ∈ exponentsLeadingInto H g := by
  rw [QuotientGroup.eq]
  change (g ^ a)⁻¹ * g ^ b ∈ H ↔ g ^ (b - a) ∈ H
  rw [← zpow_neg, ← zpow_add, show -a + b = b - a by omega]

-- grp.cosets.power-lands-in-finite-index.proof-exponents-form-a-subgroup-of-z
theorem powerLandsByExponentSubgroup (H : Subgroup G) [Finite (G ⧸ H)] (g : G) :
    ∃ d : ℕ, 0 < d ∧ d ≤ H.index ∧
      (∀ k : ℤ, g ^ k ∈ H ↔ (d : ℤ) ∣ k) ∧
      (∀ a : ℤ, ∃ r : Fin d, (QuotientGroup.mk (g ^ (r.val : ℤ)) : G ⧸ H) =
        QuotientGroup.mk (g ^ a)) ∧
      g ^ H.index.factorial ∈ H := by
  classical
  let E := exponentsLeadingInto H g
  have nonzero : ∃ k : ℤ, k ≠ 0 ∧ k ∈ E := by
    by_contra notExists
    let f (k : ℤ) : G ⧸ H := QuotientGroup.mk (g ^ k)
    have inj : Function.Injective f := by
      intro a b eq
      have sub : b - a ∈ E := (cosetOfPowerEquality H g a b).mp eq
      have zero : b - a = 0 := by
        by_contra ne
        exact notExists ⟨_, ne, sub⟩
      omega
    let : Finite ℤ := Finite.of_injective f inj
    exact not_finite ℤ
  have ex : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ E := by
    obtain ⟨k, kn, hk⟩ := nonzero
    by_cases nonneg : 0 ≤ k
    · exact ⟨k.toNat, by omega, (Int.toNat_of_nonneg nonneg).symm ▸ hk⟩
    · have hpos : 0 ≤ -k := by omega
      exact ⟨(-k).toNat, by omega, (Int.toNat_of_nonneg hpos).symm ▸ E.neg_mem hk⟩
  let d := Nat.find ex
  have dp : 0 < d := (Nat.find_spec ex).1
  have de : (d : ℤ) ∈ E := (Nat.find_spec ex).2
  have di : 0 < (d : ℤ) := by exact_mod_cast dp
  have criterion (k : ℤ) : k ∈ E ↔ (d : ℤ) ∣ k := by
    constructor
    · intro he
      have eq := Int.emod_add_mul_ediv k (d : ℤ)
      have tq : (k / (d : ℤ)) * (d : ℤ) ∈ E := E.zsmul_mem de _
      have rem : k % (d : ℤ) ∈ E := by
        have h := E.sub_mem he tq
        change k - k / (d : ℤ) * (d : ℤ) ∈ E at h
        have rEq : k - k / (d : ℤ) * (d : ℤ) = k % (d : ℤ) := by linarith
        rwa [rEq] at h
      by_contra nd
      have modNe : k % (d : ℤ) ≠ 0 := fun h => nd (Int.dvd_iff_emod_eq_zero.mpr h)
      have r0 := Int.emod_nonneg k di.ne'
      have lt := Int.emod_lt_of_pos k di
      have remPos : 0 < (k % (d : ℤ)).toNat := by omega
      have remMem : ((k % (d : ℤ)).toNat : ℤ) ∈ E :=
        (Int.toNat_of_nonneg r0).symm ▸ rem
      have minimal := Nat.find_min' ex ⟨remPos, remMem⟩
      change d ≤ (k % (d : ℤ)).toNat at minimal
      omega
    · rintro ⟨q, rfl⟩
      rw [mul_comm]
      exact E.zsmul_mem de _
  let f (i : Fin d) : G ⧸ H := QuotientGroup.mk (g ^ (i.val : ℤ))
  have inj : Function.Injective f := by
    intro i j eq
    have mem := (cosetOfPowerEquality H g (i.val : ℤ) (j.val : ℤ)).mp eq
    have hmod := Int.modEq_iff_dvd.mpr ((criterion _).mp mem)
    have ilt : (i.val : ℤ) < (d : ℤ) := by exact_mod_cast i.isLt
    have jlt : (j.val : ℤ) < (d : ℤ) := by exact_mod_cast j.isLt
    simp only [Int.ModEq, Int.emod_eq_of_lt (by positivity : 0 ≤ (i.val : ℤ)) ilt,
      Int.emod_eq_of_lt (by positivity : 0 ≤ (j.val : ℤ)) jlt] at hmod
    exact Fin.ext (by exact_mod_cast hmod)
  have dle := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin, ← Subgroup.index_eq_card] at dle
  have gmem : g ^ d ∈ H := by
    change g ^ (d : ℤ) ∈ H at de
    simpa using de
  refine ⟨d, dp, dle, criterion, ?_, indexFactorialPowerFromWitness H g dp dle gmem⟩
  intro a
  let r := a % (d : ℤ)
  have r0 := Int.emod_nonneg a di.ne'
  have rlt := Int.emod_lt_of_pos a di
  refine ⟨⟨r.toNat, by omega⟩, (cosetOfPowerEquality H g _ _).mpr ?_⟩
  apply (criterion _).mpr
  change (d : ℤ) ∣ a - (r.toNat : ℤ)
  rw [Int.toNat_of_nonneg r0]
  exact ⟨a / (d : ℤ), by have h := Int.emod_add_mul_ediv a (d : ℤ); linarith⟩

section RootExercises

open Finset Subgroup

-- x.grp.cosets.index.07(a), take a positive power inside the subgroup, then its order.
theorem exerciseTorsionFromFiniteIndex {G : Type*} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] (torsion : ∀ x ∈ H, IsOfFinOrder x) (g : G) : IsOfFinOrder g := by
  obtain ⟨k, kp, _, km⟩ := (powerLandsByPigeonhole H g).1
  have ki := torsion (g ^ k) km
  have mp := orderOf_pos_iff.mpr ki
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨k * orderOf (g ^ k), Nat.mul_pos kp mp, ?_⟩
  rw [pow_mul, pow_orderOf_eq_one]

-- x.grp.cosets.index.07(b), the trivial subgroup of the infinite cyclic group.
theorem exerciseTrivialIntegerSubgroupCounterexample :
    let G := Multiplicative ℤ
    (∀ x ∈ (⊥ : Subgroup G), IsOfFinOrder x) ∧
    ¬ IsOfFinOrder (Multiplicative.ofAdd (1 : ℤ)) ∧ Infinite (G ⧸ (⊥ : Subgroup G)) := by
  dsimp only
  refine ⟨?_, ?_, Infinite.of_injective _ (QuotientGroup.quotientEquivSelf _).symm.injective⟩
  · intro x hx
    rw [Subgroup.mem_bot.mp hx]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by decide, by simp⟩
  · intro finite
    obtain ⟨n, pos, pow⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
    change (n : ℤ) * 1 = 0 at pow
    omega

private def exerciseFourthPointStabilizer : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | g 3 = 3}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change (a * b) 3 = 3
    rw [Equiv.Perm.mul_apply, show b 3 = 3 from hb]
    exact ha
  inv_mem' := by
    intro a ha
    change a⁻¹ 3 = 3
    apply a.injective
    simp [show a 3 = 3 from ha]

private theorem exerciseSameImageSameCoset (a b : Equiv.Perm (Fin 4)) :
    (QuotientGroup.mk a : (Equiv.Perm (Fin 4)) ⧸ exerciseFourthPointStabilizer) =
      QuotientGroup.mk b ↔ a 3 = b 3 := by
  rw [QuotientGroup.eq]
  change (a⁻¹ * b) 3 = 3 ↔ a 3 = b 3
  rw [Equiv.Perm.mul_apply]
  constructor
  · intro eq
    simpa using (congrArg a eq).symm
  · intro eq
    rw [← eq]
    simp

-- x.grp.cosets.index.08(a), move the image of 4 using an element that fixes 4.
theorem exerciseFourthPointStabilizerMaximal (M : Subgroup (Equiv.Perm (Fin 4)))
    (incl : exerciseFourthPointStabilizer ≤ M) (strict : exerciseFourthPointStabilizer ≠ M) :
    M = ⊤ := by
  have notLe : ¬ M ≤ exerciseFourthPointStabilizer := fun h => strict (le_antisymm incl h)
  obtain ⟨a, aM, aMissing⟩ := (not_le_iff_exists_mem_notMem).mp notLe
  change ¬ a 3 = 3 at aMissing
  have hits (i : Fin 4) : ∃ b ∈ M, b 3 = i := by
    by_cases atFour : i = 3
    · exact ⟨1, M.one_mem, atFour.symm⟩
    · let τ := Equiv.swap (a 3) i
      have fix : τ ∈ exerciseFourthPointStabilizer := by
        change Equiv.swap (a 3) i 3 = 3
        exact Equiv.swap_apply_of_ne_of_ne (Ne.symm aMissing) (Ne.symm atFour)
      exact ⟨τ * a, M.mul_mem (incl fix) aM, by change Equiv.swap (a 3) i (a 3) = i; simp⟩
  apply top_le_iff.mp
  intro g _
  obtain ⟨b, bM, image⟩ := hits (g 3)
  have same := (exerciseSameImageSameCoset b g).mpr image
  have diff : b⁻¹ * g ∈ exerciseFourthPointStabilizer := QuotientGroup.eq.mp same
  have mem := M.mul_mem bM (incl diff)
  simpa only [mul_inv_cancel_left] using mem

theorem exerciseFourthPointStabilizerIndex : exerciseFourthPointStabilizer.index = 4 := by
  classical
  let f : (Equiv.Perm (Fin 4) ⧸ exerciseFourthPointStabilizer) → Fin 4 :=
    Quotient.lift (fun g : Equiv.Perm (Fin 4) => g 3) (fun a b h =>
      (exerciseSameImageSameCoset a b).mp (Quotient.sound h))
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b (fun x y eq => ?_)
      exact (exerciseSameImageSameCoset x y).mpr eq
    · intro i
      exact ⟨QuotientGroup.mk (Equiv.swap 3 i), by change Equiv.swap 3 i 3 = i; simp⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fin]

-- x.grp.cosets.index.09, compute the transversals from the dihedral normal forms.
theorem exerciseDihedralSixTransversals :
    let r : DihedralGroup 6 := DihedralGroup.r 1
    let s : DihedralGroup 6 := DihedralGroup.sr 0
    let H : Finset (DihedralGroup 6) := {1, r ^ 2, r ^ 4, s, r ^ 2 * s, r ^ 4 * s}
    let K : Finset (DihedralGroup 6) := {1, s}
    let S : List (DihedralGroup 6) := [1, r * s]
    let T : List (DihedralGroup 6) := [1, r ^ 2 * s, r ^ 4]
    let ST := S.flatMap (fun x => T.map (x * ·))
    ST = [1, r ^ 2 * s, r ^ 4, r * s, r ^ 5, r ^ 3 * s] ∧
    (((univ : Finset (DihedralGroup 6)).image (fun a => H.image (a * ·))).image
      (fun C => (C ∩ S.toFinset).card)) = {1} ∧
    ((H.image (fun a => K.image (a * ·))).image (fun C => (C ∩ T.toFinset).card)) = {1} ∧
    (((univ : Finset (DihedralGroup 6)).image (fun a => K.image (a * ·))).image
      (fun C => (C ∩ ST.toFinset).card)) = {1} := by decide

-- x.grp.cosets.index.10(a), apply the factorial-power bound to a root of g.
theorem exerciseDivisibleGroupFiniteIndexIsTop {G : Type*} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] (rootsExist : ∀ (m : ℕ), 0 < m → ∀ g : G, ∃ y : G, y ^ m = g) : H = ⊤ := by
  apply top_le_iff.mp
  intro g _
  obtain ⟨y, eq⟩ := rootsExist H.index.factorial (Nat.factorial_pos _) g
  rw [← eq]
  exact (powerLandsByPigeonhole H y).2

theorem exerciseRationalGroupFiniteIndexIsTop (H : Subgroup (Multiplicative ℚ))
    [Finite ((Multiplicative ℚ) ⧸ H)] : H = ⊤ := by
  apply exerciseDivisibleGroupFiniteIndexIsTop H
  intro n np x
  refine ⟨Multiplicative.ofAdd (x.toAdd / n), ?_⟩
  change (n : ℚ) * (x.toAdd / n) = x.toAdd
  have nonzero : (n : ℚ) ≠ 0 := by exact_mod_cast np.ne'
  field_simp

private theorem exercisePrimeFactorLengthMul {a b : ℕ} (a0 : a ≠ 0) (b0 : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length :=
  (Nat.perm_primeFactorsList_mul a0 b0).length_eq.trans List.length_append

private theorem exercisePositiveFactorCount {m : ℕ} (hm : 2 ≤ m) : 0 < m.primeFactorsList.length := by
  by_contra! h
  have empty : m.primeFactorsList = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have eq := Nat.prod_primeFactorsList (n := m) (by omega)
  rw [empty, List.prod_nil] at eq
  omega

private theorem exercisePrimeProductBound (xs : List ℕ) (large : ∀ a ∈ xs, 2 ≤ a) :
    2 ^ xs.length ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons, pow_succ, List.prod_cons, mul_comm (2 ^ xs.length)]
    exact Nat.mul_le_mul (large _ List.mem_cons_self) (ih (fun x hx => large x (List.mem_cons_of_mem _ hx)))

-- x.grp.cosets.index.11(a), the subgroup indices each contribute at least one prime factor.
theorem exerciseTowerPrimeFactorBound (indices : List ℕ) (large : ∀ a ∈ indices, 2 ≤ a)
    (N : ℕ) (posN : 0 < N) (divides : indices.prod ∣ N) :
    indices.length ≤ N.primeFactorsList.length ∧ 2 ^ N.primeFactorsList.length ≤ N := by
  have factors : ∀ (xs : List ℕ), (∀ a ∈ xs, 2 ≤ a) →
      xs.prod ≠ 0 ∧ xs.length ≤ xs.prod.primeFactorsList.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      intro lowers
      have ha := lowers a List.mem_cons_self
      have h := ih (fun x hx => lowers x (List.mem_cons_of_mem _ hx))
      rw [List.prod_cons, List.length_cons, exercisePrimeFactorLengthMul (by omega) h.1]
      exact ⟨Nat.mul_ne_zero (by omega) h.1, by have := exercisePositiveFactorCount ha; omega⟩
  have h := factors indices large
  obtain ⟨k, hk⟩ := divides
  have k0 : k ≠ 0 := by
    intro eq
    rw [eq, mul_zero] at hk
    omega
  constructor
  · rw [hk, exercisePrimeFactorLengthMul h.1 k0]
    omega
  · have le := exercisePrimeProductBound N.primeFactorsList
      (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
    rwa [Nat.prod_primeFactorsList posN.ne'] at le

-- x.grp.cosets.index.11(b), start with a subgroup and adjoin an element outside it.
theorem exerciseGreedyGeneratorsWithinFactorCount {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ s : Finset G, closure ((H : Set G) ∪ (s : Set G)) = ⊤ ∧
      s.card ≤ H.index.primeFactorsList.length := by
  classical
  suffices general : ∀ m : ℕ, ∀ K : Subgroup G, K.index.primeFactorsList.length = m →
      ∃ s : Finset G, closure ((K : Set G) ∪ (s : Set G)) = ⊤ ∧ s.card ≤ m by
    exact general _ H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K len
    by_cases top : K = ⊤
    · exact ⟨∅, by simp [top], by simp⟩
    · have outside : ∃ g : G, g ∉ K := by
        by_contra! all
        exact top (top_le_iff.mp (by intro x _; exact all x))
      obtain ⟨g, hg⟩ := outside
      let L := closure (insert g (K : Set G))
      have incl : K ≤ L := fun x hx => subset_closure (Set.mem_insert_of_mem _ hx)
      have inL : g ∈ L := subset_closure (Set.mem_insert _ _)
      have notBack : ¬ L ≤ K := fun rel => hg (rel inL)
      have indRel : K.relIndex L ≠ 1 := fun eq => notBack (Subgroup.relIndex_eq_one.mp eq)
      have idxL : L.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have idxRel : K.relIndex L ≠ 0 := Subgroup.index_ne_zero_of_finite
      have geTwo : 2 ≤ K.relIndex L := by omega
      have addition := exercisePrimeFactorLengthMul idxRel idxL
      rw [Subgroup.relIndex_mul_index incl, len] at addition
      have positive := exercisePositiveFactorCount geTwo
      have lt : L.index.primeFactorsList.length < m := by omega
      obtain ⟨s, hs, size⟩ := ih _ lt L rfl
      refine ⟨insert g s, ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
      have eq : (K : Set G) ∪ ((insert g s : Finset G) : Set G) =
          insert g (K : Set G) ∪ (s : Set G) := by
        ext x
        simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff]
        tauto
      rw [eq, Subgroup.closure_union]
      rw [Subgroup.closure_union, Subgroup.closure_eq] at hs
      exact hs

-- x.grp.cosets.index.12, first step common to all three groups.
theorem exerciseIndexTwoContainsSquares {G : Type*} [Group G] (H : Subgroup G)
    [Finite (G ⧸ H)] (index : H.index = 2) (g : G) : g ^ 2 ∈ H := by
  obtain ⟨k, kp, kl, km⟩ := (powerLandsByPigeonhole H g).1
  rw [index] at kl
  interval_cases k
  · rw [pow_one] at km
    exact H.pow_mem km _
  · exact km

-- x.grp.cosets.index.12(a), the doubled integers already have the required index.
theorem exerciseIndexTwoInIntegers (H : AddSubgroup ℤ) (index : H.index = 2) :
    H = AddSubgroup.zmultiples 2 := by
  let K := AddSubgroup.toSubgroup H
  have Kindex : K.index = 2 := index
  let : Finite ((Multiplicative ℤ) ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp (by rw [Kindex]; decide)
  have twoMem : (2 : ℤ) ∈ H :=
    exerciseIndexTwoContainsSquares K Kindex (Multiplicative.ofAdd (1 : ℤ))
  have sub : AddSubgroup.zmultiples 2 ≤ H := AddSubgroup.zmultiples_le.mpr twoMem
  have tower := AddSubgroup.relIndex_mul_index sub
  rw [index, Int.index_zmultiples] at tower
  have rel : (AddSubgroup.zmultiples (2 : ℤ)).relIndex H = 1 := by omega
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp rel) sub

-- x.grp.cosets.index.12(b), the three candidate subsets are the three pairwise distinct unions.
theorem exerciseParityUnionsModuloTwo :
    let a : ZMod 2 × ZMod 2 := (1, 0)
    let b : ZMod 2 × ZMod 2 := (0, 1)
    let c : ZMod 2 × ZMod 2 := (1, 1)
    (∀ x : ZMod 2 × ZMod 2, x.2 = 0 ↔ x = 0 ∨ x = a) ∧
    (∀ x : ZMod 2 × ZMod 2, x.1 = 0 ↔ x = 0 ∨ x = b) ∧
    (∀ x : ZMod 2 × ZMod 2, x.1 + x.2 = 0 ↔ x = 0 ∨ x = c) ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by decide

private abbrev ExerciseQuaternionGroup := QuaternionGroup 2
private def exerciseQuaternionCentralInvolution : ExerciseQuaternionGroup := QuaternionGroup.a 2

-- x.grp.cosets.index.12(c), an index-two subgroup contains −1 and a generator of order four.
theorem exerciseIndexTwoQuaternionSubgroupCyclic (H : Subgroup ExerciseQuaternionGroup)
    (index : H.index = 2) :
    ∃ x ∈ H, orderOf x = 4 ∧ zpowers x = H := by
  classical
  have size := H.card_mul_index
  rw [index, Nat.card_eq_fintype_card (α := ExerciseQuaternionGroup), QuaternionGroup.card] at size
  have card : Nat.card H = 4 := by omega
  let m := exerciseQuaternionCentralInvolution
  have minusOneSquare : (QuaternionGroup.a 1 : ExerciseQuaternionGroup) ^ 2 = m := by decide
  have inH : m ∈ H := minusOneSquare ▸
    exerciseIndexTwoContainsSquares H index (QuaternionGroup.a 1)
  have outside : ∃ x ∈ H, x ≠ 1 ∧ x ≠ m := by
    by_contra! h
    have incl : (H : Set ExerciseQuaternionGroup) ⊆ {1, m} := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases id : x = 1
      · exact Or.inl id
      · exact Or.inr (h x hx id)
    have no := Set.ncard_mono incl
    change Nat.card H ≤ ({1, m} : Set ExerciseQuaternionGroup).ncard at no
    rw [card, Set.ncard_pair (by decide : (1 : ExerciseQuaternionGroup) ≠ m)] at no
    omega
  obtain ⟨x, hx, ne1, nem⟩ := outside
  have property : ∀ y : ExerciseQuaternionGroup, y ≠ 1 → y ≠ m → y ^ 2 = m := by decide
  have square := property x ne1 nem
  have ord : orderOf x = 4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change orderOf x = 2 ^ (1 + 1)
    apply orderOf_eq_prime_pow
    · change x ^ 2 ≠ 1
      rw [square]
      decide
    · change x ^ 4 = 1
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, square]
      decide
  refine ⟨x, hx, ord, ?_⟩
  apply Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx)
  rw [Nat.card_zpowers, card, ord]

open Finset Subgroup

-- x.grp.cosets.index.08(b), the square symmetries sit strictly between the rotations and S4.
theorem exerciseSquareRotationsNotMaximal :
    let r : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let s : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    let R := (range 4).image (r ^ ·)
    let D := R ∪ R.image (· * s)
    R ⊆ D ∧ R.card = 4 ∧ D.card = 8 ∧
    (∀ a ∈ D, ∀ b ∈ D, a * b⁻¹ ∈ D) ∧ Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  decide

-- x.grp.cosets.index.11(b), the greedy construction starting at the trivial subgroup.
theorem exerciseGeneratorsWithinLogarithm {G : Type*} [Group G] [Finite G] :
    ∃ S : Finset G, closure (S : Set G) = ⊤ ∧ S.card ≤ Nat.log 2 (Nat.card G) := by
  obtain ⟨s, hs, size⟩ := exerciseGreedyGeneratorsWithinFactorCount (⊥ : Subgroup G)
  have simple : closure (s : Set G) = ⊤ := by
    rwa [Subgroup.closure_union, Subgroup.closure_eq, bot_sup_eq] at hs
  rw [Subgroup.index_bot] at size
  have pos : 0 < Nat.card G := Nat.card_pos
  have bound := (exerciseTowerPrimeFactorBound [] (by simp) _ pos (by simp)).2
  exact ⟨s, simple, size.trans ((Nat.le_log_iff_pow_le (by decide) pos.ne').mpr bound)⟩

private def exerciseQuaternionFourPowers (x : ExerciseQuaternionGroup) : Finset ExerciseQuaternionGroup :=
  (range 4).image (x ^ ·)

private theorem exerciseQuaternionOrderFourIffSquareNeOne (x : ExerciseQuaternionGroup) :
    orderOf x = 4 ↔ x ^ 2 ≠ 1 := by
  have allPow : ∀ y : ExerciseQuaternionGroup, y ^ 4 = 1 := by decide
  constructor
  · intro order sq
    have d := orderOf_dvd_of_pow_eq_one sq
    rw [order] at d
    exact (by decide : ¬ (4 : ℕ) ∣ 2) d
  · intro sq
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) sq (allPow x)

private theorem exerciseQuaternionCyclicSubgroupAsList (x : ExerciseQuaternionGroup) (order : orderOf x = 4) :
    (zpowers x : Set ExerciseQuaternionGroup) = ↑(exerciseQuaternionFourPowers x) := by
  have finite : IsOfFinOrder x := orderOf_pos_iff.mp (by omega)
  ext a
  have mem := finite.mem_zpowers_iff_mem_range_orderOf (y := a)
  rw [order] at mem
  exact mem

-- x.grp.cosets.index.12(c), name precisely the three index-two subgroups.
theorem exerciseQuaternionThreeIndexTwoSubgroups (H : Subgroup ExerciseQuaternionGroup) :
    H.index = 2 ↔ H = zpowers (QuaternionGroup.a 1) ∨
      H = zpowers (QuaternionGroup.xa 0) ∨ H = zpowers (QuaternionGroup.xa 1) := by
  let i : ExerciseQuaternionGroup := QuaternionGroup.a 1
  let j : ExerciseQuaternionGroup := QuaternionGroup.xa 0
  let k : ExerciseQuaternionGroup := QuaternionGroup.xa 1
  have enumeration : ∀ x : ExerciseQuaternionGroup, x ^ 2 ≠ 1 →
      exerciseQuaternionFourPowers x = exerciseQuaternionFourPowers i ∨
      exerciseQuaternionFourPowers x = exerciseQuaternionFourPowers j ∨
      exerciseQuaternionFourPowers x = exerciseQuaternionFourPowers k := by decide
  have ii : orderOf i = 4 := (exerciseQuaternionOrderFourIffSquareNeOne _).mpr (by decide)
  have ij : orderOf j = 4 := (exerciseQuaternionOrderFourIffSquareNeOne _).mpr (by decide)
  have ik : orderOf k = 4 := (exerciseQuaternionOrderFourIffSquareNeOne _).mpr (by decide)
  constructor
  · intro idx
    obtain ⟨x, _, ord, eq⟩ := exerciseIndexTwoQuaternionSubgroupCyclic H idx
    have equalOfTable {y : ExerciseQuaternionGroup} (size : orderOf y = 4)
        (same : exerciseQuaternionFourPowers x = exerciseQuaternionFourPowers y) : H = zpowers y := by
      apply SetLike.coe_injective
      rw [← eq, exerciseQuaternionCyclicSubgroupAsList x ord, exerciseQuaternionCyclicSubgroupAsList y size, same]
    rcases enumeration x ((exerciseQuaternionOrderFourIffSquareNeOne _).mp ord) with a | b | c
    · exact Or.inl (equalOfTable ii a)
    · exact Or.inr (Or.inl (equalOfTable ij b))
    · exact Or.inr (Or.inr (equalOfTable ik c))
  · intro names
    have card : Nat.card H = 4 := by
      rcases names with a | b | c
      · rw [a, Nat.card_zpowers]; exact ii
      · rw [b, Nat.card_zpowers]; exact ij
      · rw [c, Nat.card_zpowers]; exact ik
    have index := H.card_mul_index
    rw [card, Nat.card_eq_fintype_card (α := ExerciseQuaternionGroup), QuaternionGroup.card] at index
    omega

open Subgroup

private def exerciseIntegerPairParity : ℤ × ℤ →+ ZMod 2 × ZMod 2 where
  toFun x := (x.1, x.2)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

private theorem exercisePairParitySurjective : Function.Surjective exerciseIntegerPairParity := by
  intro x
  refine ⟨((x.1.val : ℤ), (x.2.val : ℤ)), ?_⟩
  apply Prod.ext
  · exact_mod_cast ZMod.natCast_zmod_val x.1
  · exact_mod_cast ZMod.natCast_zmod_val x.2

private def exerciseParityLine (v : ZMod 2 × ZMod 2) : AddSubgroup (ZMod 2 × ZMod 2) where
  carrier := {0, v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    have self : v + v = 0 := (by decide : ∀ a : ZMod 2 × ZMod 2, a + a = 0) v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [self]
  neg_mem' := by
    intro x h
    have self : -v = v := (by decide : ∀ a : ZMod 2 × ZMod 2, -a = a) v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    rcases h with rfl | rfl <;> simp [self]

private theorem exerciseParityLineCard {v : ZMod 2 × ZMod 2} (hv : v ≠ 0) :
    Nat.card (exerciseParityLine v) = 2 := by
  change ({0, v} : Set (ZMod 2 × ZMod 2)).ncard = 2
  exact Set.ncard_pair hv.symm

-- x.grp.cosets.index.12(b), the subgroup contains all doubled pairs and one other parity class.
theorem exerciseIndexTwoIntegerPairs (H : AddSubgroup (ℤ × ℤ)) :
    H.index = 2 ↔ ∃ v : ZMod 2 × ZMod 2, v ≠ 0 ∧ H = (exerciseParityLine v).comap exerciseIntegerPairParity := by
  constructor
  · intro idx
    let K := AddSubgroup.toSubgroup H
    have kIdx : K.index = 2 := idx
    let : Finite ((Multiplicative (ℤ × ℤ)) ⧸ K) :=
      Subgroup.index_ne_zero_iff_finite.mp (by rw [kIdx]; decide)
    have doubles (u : ℤ × ℤ) : u + u ∈ H := by
      have h := exerciseIndexTwoContainsSquares K kIdx (Multiplicative.ofAdd u)
      rw [pow_two] at h
      exact h
    have kernel : exerciseIntegerPairParity.ker ≤ H := by
      rintro ⟨x, y⟩ hm
      change ((x : ZMod 2), (y : ZMod 2)) = (0, 0) at hm
      have cx : (x : ZMod 2) = 0 := congrArg Prod.fst hm
      have cy : (y : ZMod 2) = 0 := congrArg Prod.snd hm
      have dx : (2 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp cx
      have dy : (2 : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mp cy
      obtain ⟨a, rfl⟩ := dx
      obtain ⟨b, rfl⟩ := dy
      simpa only [two_mul, Prod.mk_add_mk] using doubles (a, b)
    have rangeTop : exerciseIntegerPairParity.range = ⊤ :=
      AddMonoidHom.range_eq_top.mpr exercisePairParitySurjective
    have kerIndex : exerciseIntegerPairParity.ker.index = 4 := by
      rw [AddSubgroup.index_ker, rangeTop, AddSubgroup.card_top, Nat.card_eq_fintype_card]
      decide
    have tower := AddSubgroup.relIndex_mul_index kernel
    rw [AddSubgroup.relIndex_ker, idx, kerIndex] at tower
    let J := H.map exerciseIntegerPairParity
    have cardJ : Nat.card J = 2 := by change Nat.card J * 2 = 4 at tower; omega
    let : Nontrivial J := Finite.one_lt_card_iff_nontrivial.mp (by rw [cardJ]; decide)
    obtain ⟨v, vn⟩ := exists_ne (0 : J)
    have v0 : v.val ≠ 0 := fun h => vn (Subtype.ext h)
    have sub : exerciseParityLine v.val ≤ J := by
      intro x hx
      change x ∈ ({0, v.val} : Set (ZMod 2 × ZMod 2)) at hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact J.zero_mem
      · exact v.property
    have line : exerciseParityLine v.val = J :=
      AddSubgroup.eq_of_le_of_card_ge sub (by rw [exerciseParityLineCard v0, cardJ])
    exact ⟨v.val, v0, by rw [line, AddSubgroup.comap_map_eq_self kernel]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [AddSubgroup.index_comap_of_surjective (exerciseParityLine v) exercisePairParitySurjective]
    have count := (exerciseParityLine v).card_mul_index
    rw [exerciseParityLineCard hv, Nat.card_eq_fintype_card] at count
    have size : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
    rw [size] at count
    omega

end RootExercises

end

section

open Finset Subgroup
open scoped BigOperators

variable {G : Type*} [Group G]

private theorem indexOfIntegerMultiples (n : ℕ) [NeZero n] :
    (AddSubgroup.zmultiples (n : ℤ)).index = n := by
  rw [AddSubgroup.index_eq_card, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod n).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem integerMultiplesInclusion {m n : ℕ} (d : m ∣ n) :
    AddSubgroup.zmultiples (n : ℤ) ≤ AddSubgroup.zmultiples (m : ℤ) :=
  AddSubgroup.zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr (Int.natCast_dvd_natCast.mpr d))

-- x.grp.cosets.index.01, Part (b), the second argument using the tower law
theorem indexOfTenMultiplesInsideEvenIntegers :
    (AddSubgroup.zmultiples (10 : ℤ)).relIndex (AddSubgroup.zmultiples (2 : ℤ)) = 5 := by
  have tower := AddSubgroup.relIndex_mul_index (integerMultiplesInclusion (by decide : 2 ∣ 10))
  rw [indexOfIntegerMultiples 2, indexOfIntegerMultiples 10] at tower
  norm_num at tower ⊢
  omega

-- x.grp.cosets.index.02, Part (a)
theorem indexFromSixtyAndTwelve {H K : Subgroup G} (h : K ≤ H)
    (sixty : K.index = 60) (twelve : K.relIndex H = 12) : H.index = 5 := by
  have tower := Subgroup.relIndex_mul_index h
  rw [sixty, twelve] at tower
  omega

-- x.grp.cosets.index.02, Part (c), relative index 0 encodes an infinite quotient
theorem infiniteRelativeIndexForcesInfiniteIndex {H K : Subgroup G} (h : K ≤ H)
    (infinite : Infinite (H ⧸ K.subgroupOf H)) : Infinite (G ⧸ K) := by
  have zero : K.relIndex H = 0 := (Subgroup.index_eq_zero_iff_infinite (H := K.subgroupOf H)).mpr infinite
  have tower := Subgroup.relIndex_mul_index h
  rw [zero, zero_mul] at tower
  exact Subgroup.index_eq_zero_iff_infinite.mp tower.symm

-- x.grp.cosets.index.02, Part (d)
theorem possibleIndexDivisorsOfThirtyFive {H K : Subgroup G} (h : K ≤ H)
    (thirtyFive : K.index = 35) : H.index ∈ ({1, 5, 7, 35} : Finset ℕ) := by
  have tower := Subgroup.relIndex_mul_index h
  rw [thirtyFive] at tower
  have dvd : H.index ∣ 35 := ⟨K.relIndex H, tower.symm.trans (Nat.mul_comm _ _)⟩
  have bounded := Nat.le_of_dvd (by decide : 0 < 35) dvd
  have valid : ∀ i : Fin 36, i.val ∣ 35 → i.val ∈ ({1, 5, 7, 35} : Finset ℕ) := by decide
  exact valid ⟨H.index, Nat.lt_succ_of_le bounded⟩ dvd

theorem realizeEachIndexDivisorOfThirtyFive (d : ℕ) (dvd : d ∣ 35) :
    ∃ H : AddSubgroup ℤ, AddSubgroup.zmultiples (35 : ℤ) ≤ H ∧ H.index = d ∧
      (AddSubgroup.zmultiples (35 : ℤ)).index = 35 := by
  have pos := Nat.pos_of_dvd_of_pos dvd (by decide : 0 < 35)
  let : NeZero d := ⟨pos.ne'⟩
  exact ⟨AddSubgroup.zmultiples (d : ℤ), integerMultiplesInclusion dvd,
    indexOfIntegerMultiples d, indexOfIntegerMultiples 35⟩

-- x.grp.cosets.index.03, Part (a)
theorem finiteIndexSubgroupOfInfiniteGroupIsInfinite [Infinite G] (H : Subgroup G)
    (finiteIndex : H.index ≠ 0) : Infinite H := by
  rcases finite_or_infinite H with finite | infinite
  · have eq := H.index_mul_card
    rw [Nat.card_eq_zero_of_infinite (α := G)] at eq
    exact False.elim ((Nat.mul_ne_zero finiteIndex Nat.card_pos.ne') eq)
  · exact infinite

private theorem integerSubgroupsAreMultiples (H : AddSubgroup ℤ) :
    ∃ n : ℕ, H = AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  have gen : H = AddSubgroup.zmultiples g.val := by
    refine le_antisymm ?_ (AddSubgroup.zmultiples_le.mpr g.property)
    intro x hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (hg ⟨x, hx⟩)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  refine ⟨g.val.natAbs, ?_⟩
  rcases Int.natAbs_eq g.val with h | h
  · exact gen.trans (congrArg AddSubgroup.zmultiples h)
  · exact gen.trans ((congrArg AddSubgroup.zmultiples h).trans (AddSubgroup.zmultiples_neg))

-- x.grp.cosets.index.03, Part (b)
theorem nonzeroSubgroupOfIntegersHasFiniteIndex (H : AddSubgroup ℤ) (nonzero : H ≠ ⊥) :
    H.index ≠ 0 := by
  obtain ⟨n, hn⟩ := integerSubgroupsAreMultiples H
  have pos : n ≠ 0 := by
    intro e
    exact nonzero (by simpa [e] using hn)
  let : NeZero n := ⟨pos⟩
  rw [hn, indexOfIntegerMultiples n]
  exact pos

private def exercise03Large : AddSubgroup (ℤ × ℤ) := (⊥ : AddSubgroup ℤ).prod ⊤
private def exercise03Small : AddSubgroup (ℤ × ℤ) :=
  (⊥ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples (2 : ℤ))

private def exercise03First : (ℤ × ℤ) →+ ℤ := AddMonoidHom.fst _ _
private def exercise03FirstAndParity : (ℤ × ℤ) →+ ℤ × ZMod 2 :=
  exercise03First.prod ((Int.castAddHom (ZMod 2)).comp (AddMonoidHom.snd _ _))

private theorem exercise03LargeIsKernel : exercise03Large = exercise03First.ker := by
  ext p
  simp [exercise03Large, exercise03First, AddSubgroup.mem_prod]

private theorem exercise03SmallIsKernel : exercise03Small = exercise03FirstAndParity.ker := by
  ext p
  simp only [exercise03Small, AddSubgroup.mem_prod, AddSubgroup.mem_bot, Int.mem_zmultiples_iff,
    AddMonoidHom.mem_ker, exercise03FirstAndParity, exercise03First, AddMonoidHom.prod_apply,
    AddMonoidHom.comp_apply]
  change p.1 = 0 ∧ 2 ∣ p.2 ↔ (p.1, (p.2 : ZMod 2)) = (0, 0)
  rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rfl

noncomputable def exercise03LargeCosets : ((ℤ × ℤ) ⧸ exercise03Large) ≃+ ℤ := by
  rw [exercise03LargeIsKernel]
  exact QuotientAddGroup.quotientKerEquivOfSurjective
    (φ := exercise03First) (fun a => ⟨(a, 0), rfl⟩)

noncomputable def exercise03SmallCosets : ((ℤ × ℤ) ⧸ exercise03Small) ≃+ ℤ × ZMod 2 := by
  rw [exercise03SmallIsKernel]
  apply QuotientAddGroup.quotientKerEquivOfSurjective (φ := exercise03FirstAndParity)
  rintro ⟨a, b⟩
  exact ⟨(a, b.val), Prod.ext rfl (by simp [exercise03FirstAndParity, ZMod.natCast_val])⟩

-- x.grp.cosets.index.03, Part (c), compare cardinalities of the actual coset types
theorem equalInfiniteIndicesWithDifferentSubgroups :
    exercise03Small < exercise03Large ∧
    Cardinal.mk ((ℤ × ℤ) ⧸ exercise03Small) = Cardinal.mk ((ℤ × ℤ) ⧸ exercise03Large) := by
  constructor
  · refine lt_of_le_of_ne (fun p h => ⟨h.1, AddSubgroup.mem_top p.2⟩) ?_
    intro equality
    have mem : ((0, 1) : ℤ × ℤ) ∈ exercise03Large := ⟨rfl, AddSubgroup.mem_top _⟩
    have bad : ((0, 1) : ℤ × ℤ) ∈ exercise03Small := equality.symm ▸ mem
    exact (by decide : ¬ (2 : ℤ) ∣ 1) (Int.mem_zmultiples_iff.mp bad.2)
  · rw [Cardinal.mk_congr exercise03SmallCosets.toEquiv, Cardinal.mk_congr exercise03LargeCosets.toEquiv]
    rw [Cardinal.mk_eq_aleph0 (ℤ × ZMod 2), Cardinal.mk_eq_aleph0 ℤ]

theorem equalFiniteIndicesForceEqualSubgroups {H K : Subgroup G} (h : K ≤ H)
    (positive : K.index ≠ 0) (equal : K.index = H.index) : K = H := by
  have tower := Subgroup.relIndex_mul_index h
  have hpos : 0 < H.index := Nat.pos_of_ne_zero (equal ▸ positive)
  have one := Nat.eq_of_mul_eq_mul_right hpos
    (tower.trans (equal.trans (Nat.one_mul _).symm))
  exact le_antisymm h (Subgroup.relIndex_eq_one.mp one)

-- x.grp.cosets.index.03, Part (d)
theorem relativeIndexDividesIndexInTower {H K : Subgroup G} (h : K ≤ H) :
    K.relIndex H ∣ K.index :=
  ⟨H.index, (Subgroup.relIndex_mul_index h).symm⟩

-- x.grp.cosets.index.04, list each small coset exactly once using the two representative lists
theorem indexByTwoFiniteCosetLists {K H : Subgroup G} (incl : K ≤ H) {m n : ℕ}
    (r : Fin m → G) (s : Fin n → H)
    (r_bij : Function.Bijective (fun i => (r i : G ⧸ H)))
    (s_bij : Function.Bijective (fun j => (s j : H ⧸ K.subgroupOf H))) :
    K.index = m * n := by
  let f (ij : Fin m × Fin n) : G ⧸ K := (r ij.1 * (s ij.2 : G) : G)
  have inj : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ equal
    have small : (r i * (s j : G))⁻¹ * (r i' * (s j' : G)) ∈ K := QuotientGroup.eq.mp equal
    have inH : (r i)⁻¹ * r i' ∈ H := by
      have hh := H.mul_mem (H.mul_mem (s j).property (incl small)) (H.inv_mem (s j').property)
      convert hh using 1
      group
    have hi : i = i' := r_bij.1 (QuotientGroup.eq.mpr inH)
    subst i'
    have low : (s j)⁻¹ * s j' ∈ K.subgroupOf H := by
      change ((s j : G)⁻¹ * (s j' : G)) ∈ K
      convert small using 1
      group
    exact Prod.ext rfl (s_bij.1 (QuotientGroup.eq.mpr low))
  have surj : Function.Surjective f := by
    intro z
    induction z using Quotient.inductionOn' with
    | _ g =>
      obtain ⟨i, hi⟩ := r_bij.2 (g : G ⧸ H)
      let h : H := ⟨(r i)⁻¹ * g, QuotientGroup.eq.mp hi⟩
      obtain ⟨j, hj⟩ := s_bij.2 (h : H ⧸ K.subgroupOf H)
      refine ⟨(i, j), QuotientGroup.eq.mpr ?_⟩
      have left : (r i * (s j : G))⁻¹ * g = (s j : G)⁻¹ * h.val := by
        dsimp [h]
        group
      rw [left]
      have q : (s j)⁻¹ * h ∈ K.subgroupOf H := QuotientGroup.eq.mp hj
      exact q
  rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩),
    Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem multiplesOfNonzeroIntegerAreInfinite (n : ℤ) (nz : n ≠ 0) :
    Infinite (AddSubgroup.zmultiples n) := by
  let f (i : ℤ) : AddSubgroup.zmultiples n := ⟨i • n, AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) i⟩
  apply Infinite.of_injective f
  intro i j equality
  have eq : i * n = j * n := congrArg Subtype.val equality
  exact mul_right_cancel₀ nz eq

-- x.grp.cosets.index.05, the written integer witness against the finiteness step
theorem finiteIndicesInInfiniteIntegerTower :
    let H := AddSubgroup.zmultiples (2 : ℤ)
    let K := AddSubgroup.zmultiples (6 : ℤ)
    K ≤ H ∧ H.index = 2 ∧ K.relIndex H = 3 ∧ K.index = 6 ∧ Infinite H ∧ Infinite K := by
  have incl := integerMultiplesInclusion (by decide : 2 ∣ 6)
  have tower := AddSubgroup.relIndex_mul_index incl
  rw [indexOfIntegerMultiples 2, indexOfIntegerMultiples 6] at tower
  change (AddSubgroup.zmultiples (6 : ℤ)).relIndex (AddSubgroup.zmultiples (2 : ℤ)) * 2 = 6 at tower
  refine ⟨incl, indexOfIntegerMultiples 2, ?_, indexOfIntegerMultiples 6,
    multiplesOfNonzeroIntegerAreInfinite 2 (by decide), multiplesOfNonzeroIntegerAreInfinite 6 (by decide)⟩
  omega

private def exercise06Horizontal : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ)
private def exercise06Height : (ℤ × ℤ) →+ ℤ := AddMonoidHom.snd _ _

noncomputable def horizontalCosetsByHeight : ((ℤ × ℤ) ⧸ exercise06Horizontal) ≃+ ℤ := by
  have ker : exercise06Horizontal = exercise06Height.ker := by
    ext p
    simp [exercise06Horizontal, exercise06Height, AddSubgroup.mem_prod]
  rw [ker]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (φ := exercise06Height) (fun b => ⟨(0, b), rfl⟩)

-- x.grp.cosets.index.06, Part (a)
theorem horizontalSubgroupIsInfiniteWithInfiniteIndex :
    Infinite exercise06Horizontal ∧ Infinite ((ℤ × ℤ) ⧸ exercise06Horizontal) := by
  constructor
  · exact Infinite.of_injective (fun a : ℤ => (⟨(a, 0), AddSubgroup.mem_top _, rfl⟩ : exercise06Horizontal))
      (fun a b h => congrArg (fun p : exercise06Horizontal => p.val.1) h)
  · exact Infinite.of_injective horizontalCosetsByHeight.symm horizontalCosetsByHeight.symm.injective

-- x.grp.cosets.index.06, Part (b)
theorem subgroupOfIntegersFiniteOrFiniteIndex (H : AddSubgroup ℤ) :
    Finite H ∨ Finite (ℤ ⧸ H) := by
  by_cases zero : H = ⊥
  · subst H; exact Or.inl (inferInstance : Finite (⊥ : AddSubgroup ℤ))
  · exact Or.inr (AddSubgroup.index_ne_zero_iff_finite.mp
      (nonzeroSubgroupOfIntegersHasFiniteIndex H zero))

end

section

open Finset Subgroup
open scoped BigOperators MatrixGroups

noncomputable section

private def exercise01FourCycle : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

-- x.grp.cosets.index.01, Part (a)
theorem fourCycleIndexInS4 :
    (zpowers exercise01FourCycle).index = 6 := by
  have fourth : exercise01FourCycle ^ 4 = 1 := by
    ext x; fin_cases x <;> decide
  have square : exercise01FourCycle ^ 2 ≠ 1 := by
    intro eq
    have e := congrArg (fun p : Equiv.Perm (Fin 4) => p 0) eq
    exact (by decide : (2 : Fin 4) ≠ 0) e
  have div4 := orderOf_dvd_of_pow_eq_one fourth
  have ord : orderOf exercise01FourCycle = 4 := by
    by_contra neq
    have options : ∀ i : Fin 5, i.val ∣ 4 → i.val ≠ 4 → i.val ∣ 2 := by decide
    have bounded := Nat.le_of_dvd (by decide : 0 < 4) div4
    exact square (orderOf_dvd_iff_pow_eq_one.mp
      (options ⟨_, Nat.lt_succ_of_le bounded⟩ div4 neq))
  have card : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  rw [Subgroup.index_eq_card_div, Nat.card_zpowers, card, ord]

private def exercise01RationalSigns : Subgroup ℚˣ where
  carrier := {u | u = 1 ∨ u = -1}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    change x = 1 ∨ x = -1 at hx
    change y = 1 ∨ y = -1 at hy
    change x * y = 1 ∨ x * y = -1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  inv_mem' {x} hx := by
    change x = 1 ∨ x = -1 at hx
    change x⁻¹ = 1 ∨ x⁻¹ = -1
    rcases hx with rfl | rfl <;> simp

private theorem exercise01CosetSignRelation (a b : ℚˣ) :
    a⁻¹ * b ∈ exercise01RationalSigns ↔ b = a ∨ b = -a := by
  constructor
  · intro h
    change a⁻¹ * b = 1 ∨ a⁻¹ * b = -1 at h
    rcases h with one | neg
    · exact Or.inl (inv_mul_eq_one.mp one).symm
    · have eq : a * (a⁻¹ * b) = a * (-1) := congrArg (a * ·) neg
      exact Or.inr (by simpa [← mul_assoc] using eq)
  · rintro (rfl | rfl)
    · exact Or.inl (inv_mul_cancel _)
    · exact Or.inr (by simp)

-- x.grp.cosets.index.01, Part (c), each coset has its own positive representative
noncomputable def rationalSignCosets :
    (ℚˣ ⧸ exercise01RationalSigns) ≃ {q : ℚ // 0 < q} := by
  let f : (ℚˣ ⧸ exercise01RationalSigns) → {q : ℚ // 0 < q} :=
    Quotient.lift (fun u : ℚˣ => ⟨|u.val|, abs_pos.mpr u.ne_zero⟩) (fun a b rel => by
      have signs := (exercise01CosetSignRelation a b).mp
        ((QuotientGroup.leftRel_apply).mp rel)
      rcases signs with rfl | rfl
      · rfl
      · exact Subtype.ext (by simp))
  apply Equiv.ofBijective f
  constructor
  · intro x y heq
    induction x using Quotient.inductionOn' with
    | _ a =>
      induction y using Quotient.inductionOn' with
      | _ b =>
        have absEq : |a.val| = |b.val| := congrArg Subtype.val heq
        have signs : b.val = a.val ∨ b.val = -a.val := abs_eq_abs.mp absEq.symm
        exact QuotientGroup.eq.mpr ((exercise01CosetSignRelation a b).mpr
          (signs.imp (Units.ext ·) (Units.ext ·)))
  · intro q
    refine ⟨((Units.mk0 q.val (ne_of_gt q.property) : ℚˣ) : ℚˣ ⧸ exercise01RationalSigns), ?_⟩
    exact Subtype.ext (abs_of_pos q.property)

theorem rationalSignIndexIsInfinite : Infinite (ℚˣ ⧸ exercise01RationalSigns) := by
  let f (n : ℕ) : {q : ℚ // 0 < q} := ⟨n + 1, by positivity⟩
  have inj : Function.Injective f := by
    intro a b equality
    have eq : (a : ℚ) + 1 = b + 1 := congrArg Subtype.val equality
    exact_mod_cast add_right_cancel eq
  exact Infinite.of_injective (rationalSignCosets.symm ∘ f)
    (rationalSignCosets.symm.injective.comp inj)

private abbrev Exercise01GL (p : ℕ) := Matrix.GeneralLinearGroup (Fin 2) (ZMod p)

-- x.grp.cosets.index.01, Part (d), the determinant identifies the cosets with field units
theorem indexOfSL2InsideGL2OverFive :
    (Matrix.GeneralLinearGroup.det : Exercise01GL 5 →* (ZMod 5)ˣ).ker.index = 4 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let det : Exercise01GL 5 →* (ZMod 5)ˣ := Matrix.GeneralLinearGroup.det
  have surj : Function.Surjective det := Matrix.GeneralLinearGroup.det_surjective
  let e := QuotientGroup.quotientKerEquivOfSurjective (φ := det) surj
  change det.ker.index = 4
  rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_units,
    Nat.card_eq_fintype_card, ZMod.card]

private def exercise01ShearMatrix (b : ZMod 3) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  !![1, b; 0, 1]

private def exercise01ShearUnit (b : ZMod 3) : Exercise01GL 3 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (exercise01ShearMatrix b)
    (by simp [exercise01ShearMatrix, Matrix.det_fin_two_of])

private def exercise01ShearHom : Multiplicative (ZMod 3) →* Exercise01GL 3 where
  toFun b := exercise01ShearUnit (Multiplicative.toAdd b)
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_mul' b c := by
    apply Units.ext
    change exercise01ShearMatrix (Multiplicative.toAdd b + Multiplicative.toAdd c) =
      exercise01ShearMatrix (Multiplicative.toAdd b) * exercise01ShearMatrix (Multiplicative.toAdd c)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [exercise01ShearMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

-- x.grp.cosets.index.01, Part (e), count the two independent columns and the shear parameters
theorem indexOfShearsInGL2OverThree : exercise01ShearHom.range.index = 16 := by
  have inj : Function.Injective exercise01ShearHom := by
    intro a b equality
    exact congrArg (fun u : Exercise01GL 3 => Multiplicative.ofAdd (u.val 0 1)) equality
  let f (b : Multiplicative (ZMod 3)) : exercise01ShearHom.range := ⟨exercise01ShearHom b, ⟨b, rfl⟩⟩
  let e := Equiv.ofBijective f
    ⟨fun _ _ h => inj (congrArg Subtype.val h), fun ⟨_, b, eq⟩ => ⟨b, Subtype.ext eq⟩⟩
  have sizeU : Nat.card exercise01ShearHom.range = 3 := by
    rw [← Nat.card_congr e]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  have sizeGL : Nat.card (Exercise01GL 3) = 48 := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    norm_num [Nat.card_eq_fintype_card, ZMod.card]
  rw [Subgroup.index_eq_card_div, sizeGL, sizeU]

private def exercise02S4inS5 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 5) where
  toFun g := g.viaFintypeEmbedding Fin.castSuccEmb
  map_one' := by
    apply Equiv.ext
    intro a
    by_cases h : a ∈ Set.range (Fin.castSuccEmb : Fin 4 → Fin 5)
    · obtain ⟨b, rfl⟩ := h
      exact Equiv.Perm.viaFintypeEmbedding_apply_image 1 Fin.castSuccEmb b
    · simp [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ h]
  map_mul' g h := by
    apply Equiv.ext
    intro a
    by_cases ha : a ∈ Set.range (Fin.castSuccEmb : Fin 4 → Fin 5)
    · obtain ⟨b, rfl⟩ := ha
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_image]
    · simp [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ha]

private theorem exercise02S4inS5Inj : Function.Injective exercise02S4inS5 := by
  intro g h eq
  apply Equiv.ext
  intro a
  apply Fin.castSucc_injective
  have evaluate := congrArg (fun p : Equiv.Perm (Fin 5) => p (Fin.castSuccEmb a)) eq
  change g.viaFintypeEmbedding Fin.castSuccEmb (Fin.castSuccEmb a) =
    h.viaFintypeEmbedding Fin.castSuccEmb (Fin.castSuccEmb a) at evaluate
  rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image] at evaluate
  exact evaluate

theorem exercise02EmbeddingFixesFive (g : Equiv.Perm (Fin 4)) :
    exercise02S4inS5 g 4 = 4 := by
  change g.viaFintypeEmbedding Fin.castSuccEmb 4 = 4
  apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
  decide

private def exercise02RangeS4 := (⊤ : Subgroup (Equiv.Perm (Fin 4))).map exercise02S4inS5
private def exercise02RangeA4 := (alternatingGroup (Fin 4)).map exercise02S4inS5

-- x.grp.cosets.index.02, Part (b), compute through the embedded S4
theorem indexOfEmbeddedA4InS5 :
    exercise02RangeS4.index = 5 ∧ exercise02RangeA4.relIndex exercise02RangeS4 = 2 ∧
      exercise02RangeA4.index = 10 := by
  have sizeS5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have sizeS4 : Nat.card exercise02RangeS4 = 24 := by
    change Nat.card ((⊤ : Subgroup (Equiv.Perm (Fin 4))).map exercise02S4inS5) = 24
    rw [← Nat.card_congr ((⊤ : Subgroup (Equiv.Perm (Fin 4))).equivMapOfInjective
        exercise02S4inS5 exercise02S4inS5Inj).toEquiv, Subgroup.card_top]
    norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]
  have indexS4 : exercise02RangeS4.index = 5 := by
    rw [Subgroup.index_eq_card_div, sizeS5, sizeS4]
  have rel : exercise02RangeA4.relIndex exercise02RangeS4 = 2 := by
    change ((alternatingGroup (Fin 4)).map exercise02S4inS5).relIndex
      ((⊤ : Subgroup (Equiv.Perm (Fin 4))).map exercise02S4inS5) = 2
    rw [Subgroup.relIndex_map_map_of_injective _ _ exercise02S4inS5Inj,
      Subgroup.relIndex_top_right, alternatingGroup.index_eq_two]
  refine ⟨indexS4, rel, ?_⟩
  have sub : exercise02RangeA4 ≤ exercise02RangeS4 := Subgroup.map_mono le_top
  rw [← Subgroup.relIndex_mul_index sub, rel, indexS4]

theorem embeddedS4IsAllPermutationsFixingFive :
    exercise02RangeS4 = MulAction.stabilizer (Equiv.Perm (Fin 5)) (4 : Fin 5) := by
  let H := MulAction.stabilizer (Equiv.Perm (Fin 5)) (4 : Fin 5)
  have sub : exercise02RangeS4 ≤ H := by
    rintro g ⟨p, _, rfl⟩
    exact exercise02EmbeddingFixesFive p
  have index : H.index = 5 := by
    rw [MulAction.index_stabilizer_of_transitive (Equiv.Perm (Fin 5)) (4 : Fin 5), Nat.card_fin]
  apply Subgroup.eq_of_index_dvd_index sub
  rw [indexOfEmbeddedA4InS5.1, index]

theorem embeddedA4IsEvenPermutationsFixingFive :
    exercise02RangeA4 = MulAction.stabilizer (Equiv.Perm (Fin 5)) (4 : Fin 5) ⊓ alternatingGroup (Fin 5) := by
  rw [← embeddedS4IsAllPermutationsFixingFive]
  ext g
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨p, Subgroup.mem_top _, rfl⟩, ?_⟩
    change p.viaFintypeEmbedding Fin.castSuccEmb ∈ alternatingGroup (Fin 5)
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.viaFintypeEmbedding_sign]
    exact Equiv.Perm.mem_alternatingGroup.mp hp
  · rintro ⟨⟨p, _, rfl⟩, hg⟩
    refine ⟨p, ?_, rfl⟩
    change p.viaFintypeEmbedding Fin.castSuccEmb ∈ alternatingGroup (Fin 5) at hg
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.viaFintypeEmbedding_sign] at hg
    exact Equiv.Perm.mem_alternatingGroup.mpr hg

private abbrev Exercise01Even := AddSubgroup.zmultiples (2 : ℤ)
private def exercise01TenInEven : AddSubgroup Exercise01Even :=
  (AddSubgroup.zmultiples (10 : ℤ)).comap Exercise01Even.subtype

private theorem exercise01EvenScale (a : Exercise01Even) : a.val / 2 * 2 = a.val :=
  Int.ediv_mul_cancel (Int.mem_zmultiples_iff.mp a.property)

private theorem exercise01SameEvenResidue (a b : Exercise01Even) :
    (↑(a.val / 2) : ZMod 5) = ↑(b.val / 2) ↔ (-a + b) ∈ exercise01TenInEven := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  change ((5 : ℤ) ∣ b.val / 2 - a.val / 2) ↔ ((-a.val + b.val) : ℤ) ∈ AddSubgroup.zmultiples 10
  rw [Int.mem_zmultiples_iff]
  have rewrite : (-a.val + b.val) = (b.val / 2 - a.val / 2) * 2 := by
    rw [sub_mul, exercise01EvenScale a, exercise01EvenScale b]
    ring
  rw [rewrite]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    ring
  · rintro ⟨k, hk⟩
    refine ⟨k, mul_right_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_⟩
    rw [hk]
    ring

-- x.grp.cosets.index.01, Part (b), the five residues 0, 2, 4, 6, 8 modulo ten
noncomputable def evenCosetsByRemainder : (Exercise01Even ⧸ exercise01TenInEven) ≃ ZMod 5 := by
  let f : (Exercise01Even ⧸ exercise01TenInEven) → ZMod 5 :=
    Quotient.lift (fun x : Exercise01Even => ↑(x.val / 2)) (fun a b rel =>
      (exercise01SameEvenResidue a b).mpr (QuotientAddGroup.leftRel_apply.mp rel))
  apply Equiv.ofBijective f
  constructor
  · intro a b equality
    induction a using Quotient.inductionOn' with
    | _ a =>
      induction b using Quotient.inductionOn' with
      | _ b =>
        exact QuotientAddGroup.eq.mpr ((exercise01SameEvenResidue a b).mp equality)
  · intro r
    let a : Exercise01Even := ⟨(r.val : ℤ) * 2, Int.mem_zmultiples_iff.mpr ⟨r.val, mul_comm _ _⟩⟩
    refine ⟨(a : Exercise01Even ⧸ exercise01TenInEven), ?_⟩
    change (↑(((r.val : ℤ) * 2) / 2) : ZMod 5) = r
    rw [Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem evenCosetCountByRemainders : exercise01TenInEven.index = 5 := by
  rw [AddSubgroup.index_eq_card, Nat.card_congr evenCosetsByRemainder,
    Nat.card_eq_fintype_card, ZMod.card]


end

end

section

open Subgroup

private abbrev AdvancedS4 := Equiv.Perm (Fin 4)
private abbrev fourthCorner : Fin 4 := 3
private abbrev fourthStabilizer : Subgroup AdvancedS4 :=
  MulAction.stabilizer AdvancedS4 fourthCorner

-- x.grp.cosets.index.13, the usual coset equality criterion at a point stabilizer.
theorem leftCosetsOfFourthStabilizerAreFourthImages (s t : AdvancedS4) :
    (↑s : AdvancedS4 ⧸ fourthStabilizer) = ↑t ↔ s fourthCorner = t fourthCorner := by
  rw [QuotientGroup.eq]
  change ((s⁻¹ * t) fourthCorner = fourthCorner) ↔ s fourthCorner = t fourthCorner
  rw [Equiv.Perm.mul_apply]
  constructor
  · intro h
    have := congrArg s h
    simpa using this.symm
  · intro h
    rw [← h]
    exact s.symm_apply_apply _

private def advancedFourthImage : (AdvancedS4 ⧸ fourthStabilizer) → Fin 4 :=
  Quotient.lift (fun s : AdvancedS4 => s fourthCorner)
    (fun s t h => (leftCosetsOfFourthStabilizerAreFourthImages s t).mp (Quotient.sound h))

theorem indexFourthStabilizerIsFour : fourthStabilizer.index = 4 := by
  have inj : Function.Injective advancedFourthImage := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro s t h
    exact (leftCosetsOfFourthStabilizerAreFourthImages s t).mpr h
  have surj : Function.Surjective advancedFourthImage := by
    intro j
    refine ⟨(↑(Equiv.swap fourthCorner j) : AdvancedS4 ⧸ fourthStabilizer), ?_⟩
    exact Equiv.swap_apply_left fourthCorner j
  change Nat.card (AdvancedS4 ⧸ fourthStabilizer) = 4
  rw [Nat.card_congr (Equiv.ofBijective advancedFourthImage ⟨inj, surj⟩), Nat.card_fin]

private def advancedS4Cycle124 : AdvancedS4 := Equiv.swap 0 1 * Equiv.swap 1 3
private def advancedS4Cycle1234 : AdvancedS4 := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
private def advancedS4TwoSwaps : AdvancedS4 := Equiv.swap 0 1 * Equiv.swap 2 3

theorem threeIndexFourFirstReturnComputations :
    (advancedS4Cycle124 ^ 3 ∈ fourthStabilizer ∧
      (∀ j : Fin 3, 0 < j.val → advancedS4Cycle124 ^ j.val ∉ fourthStabilizer) ∧
      advancedS4Cycle124 ^ 4 ∉ fourthStabilizer) ∧
    (advancedS4TwoSwaps ^ 2 ∈ fourthStabilizer ∧
      (∀ j : Fin 2, 0 < j.val → advancedS4TwoSwaps ^ j.val ∉ fourthStabilizer) ∧
      advancedS4TwoSwaps ^ 4 ∈ fourthStabilizer) ∧
    (advancedS4Cycle1234 ^ 4 ∈ fourthStabilizer ∧
      (∀ j : Fin 4, 0 < j.val → advancedS4Cycle1234 ^ j.val ∉ fourthStabilizer)) := by
  decide

-- x.grp.cosets.index.14, the defining equality passes from K to H.
theorem largerCosetRespectsSmallerCosetEquality {G : Type*} [Group G] {K H : Subgroup G}
    (le : K ≤ H) (g g' : G) (eq : (↑g : G ⧸ K) = ↑g') : (↑g : G ⧸ H) = ↑g' :=
  QuotientGroup.eq.mpr (le (QuotientGroup.eq.mp eq))

def choiceFreeCosetMap {G : Type*} [Group G] {K H : Subgroup G} (le : K ≤ H) :
    (G ⧸ K) → (G ⧸ H) :=
  Quotient.lift (fun g : G => (↑g : G ⧸ H))
    (fun g g' h => largerCosetRespectsSmallerCosetEquality le g g' (Quotient.sound h))

theorem choiceFreeCosetMapSurjective {G : Type*} [Group G] {K H : Subgroup G} (le : K ≤ H) :
    Function.Surjective (choiceFreeCosetMap le) := by
  intro coset
  refine Quotient.inductionOn coset fun g => ?_
  exact ⟨(↑g : G ⧸ K), rfl⟩

private def includedSubgroupCosetMap {G : Type*} [Group G] (H K : Subgroup G) :
    (H ⧸ K.subgroupOf H) → (G ⧸ K) :=
  Quotient.lift (fun h : H => (↑(h : G) : G ⧸ K))
    (fun g g' h => (QuotientGroup.eq (s := K)).mpr (show (g : G)⁻¹ * (g' : G) ∈ K from
      (QuotientGroup.eq (s := K.subgroupOf H)).mp (Quotient.sound h)))

theorem includedSubgroupCosetMapInjective {G : Type*} [Group G] (H K : Subgroup G) :
    Function.Injective (includedSubgroupCosetMap H K) := by
  intro coset coset'
  refine Quotient.inductionOn₂ coset coset' ?_
  intro g g' h
  exact (QuotientGroup.eq (s := K.subgroupOf H)).mpr (show g⁻¹ * g' ∈ K.subgroupOf H from
    (QuotientGroup.eq (s := K)).mp h)

-- x.grp.cosets.index.15(a), all three left cosets, then the reversed products.
theorem reversedTransversalProductsS3 :
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let v : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) := t * v
    let s : List (Equiv.Perm (Fin 3)) := [1, u, c ^ 2]
    let h : List (Equiv.Perm (Fin 3)) := [1, t]
    s.map (fun x => h.map (x * ·)) = [[1, t], [u, c], [c ^ 2, v]] ∧
      ([1, t, u, c, c ^ 2, v] : List (Equiv.Perm (Fin 3))).Nodup ∧
      (∀ x : Equiv.Perm (Fin 3), x ∈ ([1, t, u, c, c ^ 2, v] : List _)) ∧
      h.flatMap (fun x => s.map (x * ·)) = [1, u, c ^ 2, t, c ^ 2, u] := by
  decide

-- x.grp.cosets.index.15(b), right cosets have one representative precisely when the reversed names are unique.
theorem reverseTransversalNamesBijectiveExactlyIfRightTransversal {G : Type*} [Group G]
    (H : Subgroup G) (S : Set G) :
    Function.Bijective (fun p : H × S => (p.1 : G) * (p.2 : G)) ↔
      ∀ g : G, ∃! s : S, g * (s : G)⁻¹ ∈ H := by
  constructor
  · intro bij g
    obtain ⟨⟨t, s⟩, eq⟩ := bij.surjective g
    have mem : g * (s : G)⁻¹ ∈ H := by
      rw [← eq, mul_assoc, mul_inv_cancel, mul_one]
      exact t.property
    refine ⟨s, mem, ?_⟩
    intro s' mem'
    have e : (g * (s' : G)⁻¹) * (s' : G) = g := by rw [mul_assoc, inv_mul_cancel, mul_one]
    have same : ((⟨g * (s' : G)⁻¹, mem'⟩, s') : H × S) = (t, s) :=
      bij.injective (e.trans eq.symm)
    exact congrArg Prod.snd same
  · intro right
    refine ⟨?_, ?_⟩
    · rintro ⟨t, s⟩ ⟨t', s'⟩ h
      change (t : G) * (s : G) = (t' : G) * (s' : G) at h
      obtain ⟨u, _, unique⟩ := right ((t : G) * (s : G))
      have sm : (t : G) * (s : G) * (s : G)⁻¹ ∈ H := by simp only [mul_assoc, mul_inv_cancel, mul_one, t.property]
      have sm' : (t : G) * (s : G) * (s' : G)⁻¹ ∈ H := by
        rw [h, mul_assoc, mul_inv_cancel, mul_one]
        exact t'.property
      have equality : s = s' := (unique s sm).trans (unique s' sm').symm
      subst s'
      exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
    · intro g
      obtain ⟨s, yes, _⟩ := right g
      refine ⟨(⟨g * (s : G)⁻¹, yes⟩, s), ?_⟩
      change g * (s : G)⁻¹ * (s : G) = g
      rw [mul_assoc, inv_mul_cancel, mul_one]

end

section

open Finset Subgroup

private theorem indexSignedWords {G : Type*} [Group G] [DecidableEq G] (X : Finset G)
    (generates : closure (X : Set G) = ⊤) (g : G) :
    ∃ word : List G, (∀ y ∈ word, y ∈ X ∪ X.image (fun z => z⁻¹)) ∧ word.prod = g := by
  let Y := X ∪ X.image (fun z : G => z⁻¹)
  have inverse (y : G) (hy : y ∈ Y) : y⁻¹ ∈ Y := by
    rcases mem_union.mp hy with inL | inR
    · exact mem_union_right _ (mem_image_of_mem _ inL)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp inR
      rw [inv_inv]
      exact mem_union_left _ hx
  have hg : g ∈ closure (X : Set G) := by rw [generates]; exact mem_top _
  refine Subgroup.closure_induction (p := fun g _ =>
    ∃ word : List G, (∀ y ∈ word, y ∈ Y) ∧ word.prod = g) ?_ ?_ ?_ ?_ hg
  · intro x hx
    refine ⟨[x], ?_, by simp⟩
    intro y hy
    obtain rfl : y = x := List.mem_singleton.mp hy
    exact mem_union_left _ hx
  · exact ⟨[], by simp, by simp⟩
  · rintro a b _ _ ⟨l, hl, pl⟩ ⟨m, hm, pm⟩
    refine ⟨l ++ m, ?_, by rw [List.prod_append, pl, pm]⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (hl x) (hm x)
  · rintro a _ ⟨l, hl, pl⟩
    refine ⟨(l.map fun x => x⁻¹).reverse, ?_, by rw [← List.prod_inv_reverse, pl]⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact inverse y (hl y hy)

private def indexSchreierCorrection {G : Type*} [Group G] (rep : G → G) (y t : G) : G :=
  (rep (y * t))⁻¹ * (y * t)

private theorem indexSchreierWordRewriting {G : Type*} [Group G] [DecidableEq G] (H : Subgroup G)
    (rep : G → G) (repIn : ∀ g, g ∈ H → rep g = 1)
    (coset : ∀ g, (rep g)⁻¹ * g ∈ H)
    (same : ∀ {g g'}, g⁻¹ * g' ∈ H → rep g = rep g')
    (T Y : Finset G) (repMem : ∀ g, rep g ∈ T)
    (h : G) (hH : h ∈ H) (word : List G) (letters : ∀ y ∈ word, y ∈ Y) (hp : word.prod = h) :
    h ∈ closure (((Y ×ˢ T).image (fun p => indexSchreierCorrection rep p.1 p.2)) : Set G) := by
  let R := (Y ×ˢ T).image (fun p => indexSchreierCorrection rep p.1 p.2)
  have fold (w : List G) (all : ∀ y ∈ w, y ∈ Y) :
      (rep w.prod)⁻¹ * w.prod ∈ closure (R : Set G) := by
    induction w with
    | nil =>
      simp only [List.prod_nil, repIn 1 H.one_mem, inv_one, mul_one]
      exact (closure (R : Set G)).one_mem
    | cons y ys ih =>
      let t := rep ys.prod
      have yc : y ∈ Y := all y List.mem_cons_self
      have first : indexSchreierCorrection rep y t ∈ closure (R : Set G) := by
        apply Subgroup.subset_closure
        exact mem_image.mpr ⟨(y, t), mem_product.mpr ⟨yc, repMem ys.prod⟩, rfl⟩
      have remainder : t⁻¹ * ys.prod ∈ closure (R : Set G) :=
        ih (fun z hz => all z (List.mem_cons_of_mem _ hz))
      have cancel : (y * t)⁻¹ * (y * ys.prod) ∈ H := by
        rw [mul_inv_rev, mul_assoc, ← mul_assoc y⁻¹ y, inv_mul_cancel, one_mul]
        exact coset ys.prod
      have normal := same cancel
      have product := (closure (R : Set G)).mul_mem first remainder
      simp only [indexSchreierCorrection, normal, mul_assoc, mul_inv_cancel_left] at product
      simpa only [List.prod_cons] using product
  have conclusion := fold word letters
  rw [hp, repIn h hH, inv_one, one_mul] at conclusion
  exact conclusion

-- x.grp.cosets.index.16, normalized left representatives, signed words, and both bounds.
theorem indexSchreierGeneratorsFromLeftCosetRepresentatives {G : Type*} [Group G]
    (H : Subgroup G) [Finite (G ⧸ H)] (X : Finset G) (generates : closure (X : Set G) = ⊤) :
    (∃ R : Finset G, closure (R : Set G) = H ∧ R.card ≤ 2 * H.index * X.card) ∧
    (∃ RX : Finset G, closure (RX : Set G) = H ∧ RX.card ≤ H.index * X.card) := by
  classical
  let Q := G ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let identity : Q := ↑(1 : G)
  let pick (q : Q) : G := if q = identity then 1 else q.out
  have projection (q : Q) : (↑(pick q) : Q) = q := by
    by_cases h : q = identity
    · simpa only [pick, ite_eq_left h] using h.symm
    · rw [show pick q = q.out by simp [pick, h]]
      exact Quotient.out_eq q
  let T := (univ : Finset Q).image pick
  have pickInj : Function.Injective pick := by
    intro a b eq
    calc a = ↑(pick a) := (projection a).symm
         _ = ↑(pick b) := congrArg (fun z : G => (↑z : Q)) eq
         _ = b := projection b
  have tCard : T.card = H.index := by
    rw [Finset.card_image_of_injective _ pickInj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  let rep (x : G) : G := pick (↑x : Q)
  have repMem (x : G) : rep x ∈ T := Finset.mem_image_of_mem _ (mem_univ _)
  have coset (x : G) : (rep x)⁻¹ * x ∈ H :=
    (QuotientGroup.eq (s := H)).mp (projection ↑x)
  have same {x y : G} (h : x⁻¹ * y ∈ H) : rep x = rep y :=
    congrArg pick ((QuotientGroup.eq (s := H)).mpr h)
  have repIn (x : G) (hx : x ∈ H) : rep x = 1 := by
    have equality : rep 1 = rep x := same (by simpa only [inv_one, one_mul] using hx)
    rw [← equality]
    simp [rep, pick, identity]
  have repFixed (t : G) (ht : t ∈ T) : rep t = t := by
    obtain ⟨q, _, rfl⟩ := mem_image.mp ht
    dsimp [rep]
    rw [projection q]
  let Y := X ∪ X.image (fun z => z⁻¹)
  let correction (p : G × G) := indexSchreierCorrection rep p.1 p.2
  let R := (Y ×ˢ T).image correction
  let RX := (X ×ˢ T).image correction
  have correctionMem (p : G × G) : correction p ∈ H := coset _
  have subR : (R : Set G) ⊆ H := by
    intro x hx
    obtain ⟨p, _, rfl⟩ := mem_image.mp hx
    exact correctionMem p
  have closureR : closure (R : Set G) = H := by
    apply le_antisymm ((Subgroup.closure_le H).mpr subR)
    intro h hH
    obtain ⟨word, letters, eq⟩ := indexSignedWords X generates h
    exact indexSchreierWordRewriting H rep repIn coset same T Y repMem h hH word letters eq
  have cardY : Y.card ≤ 2 * X.card := by
    change (X ∪ X.image (fun z => z⁻¹)).card ≤ 2 * X.card
    exact (card_union_le _ _).trans (by have bound := card_image_le (s := X) (f := fun z => z⁻¹); omega)
  have cardR : R.card ≤ 2 * H.index * X.card := by
    calc R.card ≤ (Y ×ˢ T).card := card_image_le
         _ = Y.card * H.index := by rw [card_product, tCard]
         _ ≤ (2 * X.card) * H.index := Nat.mul_le_mul_right _ cardY
         _ = 2 * H.index * X.card := by ring
  refine ⟨⟨R, closureR, cardR⟩, ⟨RX, ?_, ?_⟩⟩
  · have subRX : (RX : Set G) ⊆ H := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact correctionMem p
    refine le_antisymm ((Subgroup.closure_le H).mpr subRX) ?_
    rw [← closureR]
    apply (Subgroup.closure_le (closure (RX : Set G))).mpr
    intro r rMem
    obtain ⟨⟨y, t⟩, product, rfl⟩ := mem_image.mp rMem
    obtain ⟨yMem, tMem⟩ := mem_product.mp product
    rcases mem_union.mp yMem with xMem | xInv
    · exact Subgroup.subset_closure (mem_image.mpr ⟨(y, t), mem_product.mpr ⟨xMem, tMem⟩, rfl⟩)
    · obtain ⟨x, xMem, rfl⟩ := mem_image.mp xInv
      let t' := rep (x⁻¹ * t)
      have tPrimeMem : t' ∈ T := repMem _
      have exactRep : rep (x * t') = t := by
        have inH : t⁻¹ * (x * t') ∈ H := by
          have inv := H.inv_mem (coset (x⁻¹ * t))
          simpa only [t', mul_inv_rev, inv_inv, mul_assoc] using inv
        exact (same inH).symm.trans (repFixed t tMem)
      have invIn : (indexSchreierCorrection rep x t')⁻¹ ∈ closure (RX : Set G) :=
        (closure (RX : Set G)).inv_mem (Subgroup.subset_closure
          (mem_image.mpr ⟨(x, t'), mem_product.mpr ⟨xMem, tPrimeMem⟩, rfl⟩))
      change indexSchreierCorrection rep x⁻¹ t ∈ closure (RX : Set G)
      simpa only [indexSchreierCorrection, exactRep, mul_inv_rev, inv_inv, mul_assoc, t'] using invIn
  · exact (card_image_le (s := X ×ˢ T) (f := correction)).trans_eq (by rw [card_product, tCard, mul_comm])

-- The written additive example reduces representatives modulo two.
theorem indexSchreierIntegerEvenExample :
    (List.flatMap (fun x : ℤ => [0, 1].map (fun t => -((x + t) % 2) + x + t)) [1, -1]) =
      [0, 2, -2, 0] ∧
    ([0, 1] : List ℤ).map (fun t => -((1 + t) % 2) + 1 + t) = [0, 2] := by
  decide

end

section

open Finset

private abbrev AdvancedIntegerVectors (n : ℕ) := Fin n → ℤ
private abbrev AdvancedBinaryVectors (n : ℕ) := Fin n → ZMod 2

private def advancedBinaryReduction (n : ℕ) : AdvancedIntegerVectors n →+ AdvancedBinaryVectors n where
  toFun x i := x i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private theorem advancedBinaryReductionSurjective (n : ℕ) :
    Function.Surjective (advancedBinaryReduction n) := by
  intro x
  refine ⟨fun i => (x i).val, ?_⟩
  ext i
  change (((x i).val : ℤ) : ZMod 2) = x i
  simp

private theorem advancedBinaryValues (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private def advancedBinaryAsSubspace {n : ℕ} (H : AddSubgroup (AdvancedBinaryVectors n)) :
    Submodule (ZMod 2) (AdvancedBinaryVectors n) where
  toAddSubmonoid := H.toAddSubmonoid
  smul_mem' c x hx := by
    change c • x ∈ H
    change x ∈ H at hx
    rcases advancedBinaryValues c with rfl | rfl
    · simpa only [zero_smul] using H.zero_mem
    · simpa only [one_smul] using hx

private theorem advancedBinaryReductionKernelIsEven {n : ℕ} (x : AdvancedIntegerVectors n) :
    x ∈ (advancedBinaryReduction n).ker ↔ ∃ z : AdvancedIntegerVectors n, x = 2 • z := by
  constructor
  · intro hx
    refine ⟨fun i => x i / 2, ?_⟩
    ext i
    have d : (2 : ℤ) ∣ x i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).mp
      exact congrFun (AddMonoidHom.mem_ker.mp hx) i
    change x i = 2 • (x i / 2)
    rw [two_nsmul, ← two_mul]
    exact (Int.mul_ediv_cancel' d).symm
  · rintro ⟨z, rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    ext i
    change (((2 : ℕ) • z) i : ZMod 2) = 0
    simp [show (2 : ZMod 2) = 0 by decide]

private def advancedBinaryLinearForm {n : ℕ} (a : AdvancedBinaryVectors n) :
    AdvancedBinaryVectors n →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ i, a i * (c * x i)) = c * (∑ i, a i * x i)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem advancedBinaryLinearFormCoordinate {n : ℕ} (a : AdvancedBinaryVectors n) (i : Fin n) :
    advancedBinaryLinearForm a (Pi.single i 1) = a i := by
  classical
  change (∑ j, a j * (Pi.single i (1 : ZMod 2) : AdvancedBinaryVectors n) j) = a i
  simp [Pi.single_apply, mul_ite, eq_comm]

private theorem advancedBinaryLinearFormSurjective {n : ℕ} (a : AdvancedBinaryVectors n) (ha : a ≠ 0) :
    Function.Surjective (advancedBinaryLinearForm a) := by
  have some : ∃ i : Fin n, a i = 1 := by
    by_contra! none
    apply ha
    funext i
    exact (advancedBinaryValues (a i)).resolve_right (none i)
  obtain ⟨i, hi⟩ := some
  intro x
  rcases advancedBinaryValues x with rfl | rfl
  · exact ⟨0, map_zero _⟩
  · exact ⟨Pi.single i 1, (advancedBinaryLinearFormCoordinate a i).trans hi⟩

private theorem advancedBinaryLinearFormRepresentsAll {n : ℕ}
    (f : AdvancedBinaryVectors n →ₗ[ZMod 2] ZMod 2) : ∃ a : AdvancedBinaryVectors n,
    advancedBinaryLinearForm a = f := by
  classical
  refine ⟨fun i => f (Pi.single i 1), ?_⟩
  apply LinearMap.ext
  intro x
  have write : (∑ i : Fin n, x i • (Pi.single i (1 : ZMod 2))) = x := by
    ext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  change (∑ i, f (Pi.single i 1) * x i) = f x
  calc
    _ = ∑ i, f (x i • (Pi.single i (1 : ZMod 2))) :=
      Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    _ = _ := by rw [← map_sum, write]

private theorem advancedBinaryLinearFormKernelDeterminesRow {n : ℕ} (a b : AdvancedBinaryVectors n)
    (same : (advancedBinaryLinearForm a).ker.toAddSubgroup = (advancedBinaryLinearForm b).ker.toAddSubgroup) :
    a = b := by
  funext i
  have ai : a i = 0 ↔ b i = 0 := by
    rw [← advancedBinaryLinearFormCoordinate a i, ← advancedBinaryLinearFormCoordinate b i]
    change Pi.single i 1 ∈ (advancedBinaryLinearForm a).ker.toAddSubgroup ↔
      Pi.single i 1 ∈ (advancedBinaryLinearForm b).ker.toAddSubgroup
    rw [same]
  rcases advancedBinaryValues (a i) with h | h <;> rcases advancedBinaryValues (b i) with k | k
  · exact h.trans k.symm
  · have := ai.mp h
    rw [k] at this
    exact ((by decide : (1 : ZMod 2) ≠ 0) this).elim
  · have := ai.mpr k
    rw [h] at this
    exact ((by decide : (1 : ZMod 2) ≠ 0) this).elim
  · exact h.trans k.symm

private theorem advancedBinaryHyperplaneIsKernel {n : ℕ}
    (V : Submodule (ZMod 2) (AdvancedBinaryVectors n)) (idx : V.toAddSubgroup.index = 2) :
    ∃ a : AdvancedBinaryVectors n, a ≠ 0 ∧ (advancedBinaryLinearForm a).ker = V := by
  classical
  let : Fintype (AdvancedBinaryVectors n ⧸ V) := Fintype.ofFinite _
  have two : Fintype.card (AdvancedBinaryVectors n ⧸ V) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact idx
  have product := Module.card_eq_pow_finrank (K := ZMod 2) (V := AdvancedBinaryVectors n ⧸ V)
  rw [two, ZMod.card] at product
  have dim : Module.finrank (ZMod 2) (AdvancedBinaryVectors n ⧸ V) = 1 :=
    (Nat.pow_right_injective (by decide : 2 ≤ 2)) (product.symm.trans (pow_one 2).symm)
  let e : (AdvancedBinaryVectors n ⧸ V) ≃ₗ[ZMod 2] (ZMod 2) :=
    LinearEquiv.ofFinrankEq _ _ (dim.trans (Module.finrank_self (ZMod 2)).symm)
  let f := e.toLinearMap.comp V.mkQ
  obtain ⟨a, aForm⟩ := advancedBinaryLinearFormRepresentsAll f
  have fker : f.ker = V := by
    ext x
    change e (V.mkQ x) = 0 ↔ x ∈ V
    rw [← e.map_zero, e.injective.eq_iff, ← LinearMap.mem_ker, V.ker_mkQ]
  have noZero : a ≠ 0 := by
    rintro rfl
    have fZero : f = 0 := by rw [← aForm]; ext x; simp [advancedBinaryLinearForm]
    have Vtop : V = ⊤ := by rw [← fker, fZero, LinearMap.ker_zero]
    rw [Vtop] at idx
    simp at idx
  exact ⟨a, noZero, by rw [aForm, fker]⟩

-- x.grp.cosets.index.17, classify by the nonzero binary rows through reduction modulo 2.
theorem indexTwoIntegerVectorSubgroupsCount (n : ℕ)
    (land : ∀ H : AddSubgroup (AdvancedIntegerVectors n), H.index = 2 →
      ∀ x : AdvancedIntegerVectors n, ∃ k : ℕ, 0 < k ∧ k ≤ 2 ∧ k • x ∈ H) :
    Nat.card {H : AddSubgroup (AdvancedIntegerVectors n) // H.index = 2} = 2 ^ n - 1 := by
  classical
  let ρ := advancedBinaryReduction n
  have onto := advancedBinaryReductionSurjective n
  have kernel (H : AddSubgroup (AdvancedIntegerVectors n)) (idx : H.index = 2) : ρ.ker ≤ H := by
    intro x hx
    obtain ⟨z, hz⟩ := (advancedBinaryReductionKernelIsEven x).mp hx
    obtain ⟨k, kPos, kBnd, hk⟩ := land H idx z
    have cases : k = 1 ∨ k = 2 := by omega
    rw [hz]
    rcases cases with rfl | rfl
    · have h : z ∈ H := by simpa only [one_nsmul] using hk
      exact H.nsmul_mem h 2
    · exact hk
  let signature (a : AdvancedBinaryVectors n) := (advancedBinaryLinearForm a).ker.toAddSubgroup
  have indexed (a : AdvancedBinaryVectors n) (h : a ≠ 0) : (signature a).index = 2 := by
    change (advancedBinaryLinearForm a).toAddMonoidHom.ker.index = 2
    rw [AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr (advancedBinaryLinearFormSurjective a h),
      AddSubgroup.card_top, Nat.card_zmod]
  let encode : {a : AdvancedBinaryVectors n // a ≠ 0} →
      {H : AddSubgroup (AdvancedIntegerVectors n) // H.index = 2} :=
    fun a => ⟨(signature a.val).comap ρ, (AddSubgroup.index_comap_of_surjective _ onto).trans
      (indexed a.val a.property)⟩
  have bij : Function.Bijective encode := by
    constructor
    · intro a b eq
      have comparison : (signature a.val).comap ρ = (signature b.val).comap ρ := congrArg Subtype.val eq
      have forward := congrArg (fun H => AddSubgroup.map ρ H) comparison
      rw [AddSubgroup.map_comap_eq_self_of_surjective onto,
        AddSubgroup.map_comap_eq_self_of_surjective onto] at forward
      exact Subtype.ext (advancedBinaryLinearFormKernelDeterminesRow _ _ forward)
    · rintro ⟨H, idx⟩
      let V := advancedBinaryAsSubspace (H.map ρ)
      have Vidx : V.toAddSubgroup.index = 2 := (AddSubgroup.index_map_eq H onto (kernel H idx)).trans idx
      obtain ⟨a, ha, kerEq⟩ := advancedBinaryHyperplaneIsKernel V Vidx
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      change ((advancedBinaryLinearForm a).ker.toAddSubgroup).comap ρ = H
      rw [kerEq]
      exact AddSubgroup.comap_map_eq_self (kernel H idx)
  rw [← Nat.card_congr (Equiv.ofBijective encode bij), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  have zeroCount : Fintype.card {a : AdvancedBinaryVectors n // a = 0} = 1 := by
    let : Unique {a : AdvancedBinaryVectors n // a = 0} :=
      ⟨⟨0, rfl⟩, fun a => Subtype.ext a.property⟩
    exact Fintype.card_unique
  rw [zeroCount]
  congr 1
  change Fintype.card (Fin n → ZMod 2) = 2 ^ n
  simp [Fintype.card_pi, ZMod.card]

theorem indexTwoIntegerVectorSubgroupsSmallEntries :
    (2 ^ 1 - 1 : ℕ) = 1 ∧ (2 ^ 2 - 1 : ℕ) = 3 ∧ (2 ^ 3 - 1 : ℕ) = 7 := by decide

end

section

private def advancedRowLattice (a b c d : ℤ) : AddSubgroup (ℤ × ℤ) where
  carrier := {z | ∃ m n : ℤ, z = (m * a + n * c, m * b + n * d)}
  zero_mem' := ⟨0, 0, by apply Prod.ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨m, n, rfl⟩ ⟨r, s, rfl⟩
    exact ⟨m + r, n + s, Prod.ext (by change _ + _ = _; ring) (by change _ + _ = _; ring)⟩
  neg_mem' := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨-m, -n, Prod.ext (by change -_ = _; ring) (by change -_ = _; ring)⟩

-- x.grp.cosets.index.18, each row operation preserves the integer span.
theorem latticePreservedBySwappingRows (a b c d : ℤ) :
    advancedRowLattice c d a b = advancedRowLattice a b c d := by
  ext z
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨n, m, Prod.ext (by simp [add_comm]) (by simp [add_comm])⟩

theorem latticePreservedByNegatingFirstRow (a b c d : ℤ) :
    advancedRowLattice (-a) (-b) c d = advancedRowLattice a b c d := by
  ext z
  constructor <;> rintro ⟨m, n, rfl⟩ <;> exact ⟨-m, n, Prod.ext (by simp) (by simp)⟩

private theorem latticePreservedByNegatingSecondRow (a b c d : ℤ) :
    advancedRowLattice a b (-c) (-d) = advancedRowLattice a b c d := by
  rw [← latticePreservedBySwappingRows a b (-c) (-d), latticePreservedByNegatingFirstRow,
    latticePreservedBySwappingRows]

theorem latticePreservedBySubtractingSecondRow (a b c d q : ℤ) :
    advancedRowLattice (a - q * c) (b - q * d) c d = advancedRowLattice a b c d := by
  ext z
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n - m * q, Prod.ext (by change _ + _ = _; ring) (by change _ + _ = _; ring)⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n + m * q, Prod.ext (by change _ + _ = _; ring) (by change _ + _ = _; ring)⟩

-- x.grp.cosets.index.18, Euclidean descent on the second first-coordinate's absolute value.
theorem latticeTriangularizationByEuclideanRows (a b c d : ℤ) (nonzero : a * d - b * c ≠ 0) :
    ∃ g β δ : ℤ, 0 < g ∧ 0 < δ ∧
      advancedRowLattice g β 0 δ = advancedRowLattice a b c d ∧ g * δ = |a * d - b * c| := by
  let P (n : ℕ) := ∀ a b c d : ℤ, c.natAbs = n → a * d - b * c ≠ 0 →
    ∃ g β δ : ℤ, 0 < g ∧ 0 < δ ∧
      advancedRowLattice g β 0 δ = advancedRowLattice a b c d ∧ g * δ = |a * d - b * c|
  suffices all : ∀ n : ℕ, P n by
    exact all c.natAbs a b c d rfl nonzero
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b c d size det
    by_cases zero : c = 0
    · subst c
      have prod : a * d ≠ 0 := by simpa using det
      have na : a ≠ 0 := fun h => prod (by simp [h])
      have nd : d ≠ 0 := fun h => prod (by simp [h])
      rcases lt_or_gt_of_ne na with ap | ap <;> rcases lt_or_gt_of_ne nd with dp | dp
      · refine ⟨-a, -b, -d, by omega, by omega, ?_, ?_⟩
        · rw [latticePreservedByNegatingFirstRow]
          simpa only [neg_zero] using latticePreservedByNegatingSecondRow a b 0 d
        · simp [abs_mul, abs_of_neg ap, abs_of_neg dp]
      · refine ⟨-a, -b, d, by omega, dp, latticePreservedByNegatingFirstRow _ _ _ _, ?_⟩
        simp [abs_mul, abs_of_neg ap, abs_of_pos dp]
      · refine ⟨a, b, -d, ap, by omega, ?_, ?_⟩
        · simpa only [neg_zero] using latticePreservedByNegatingSecondRow a b 0 d
        · simp [abs_mul, abs_of_pos ap, abs_of_neg dp]
      · exact ⟨a, b, d, ap, dp, rfl, by simp [abs_mul, abs_of_pos ap, abs_of_pos dp]⟩
    · let q := a / c
      let r := a % c
      have division : a - q * c = r := by
        have h := Int.emod_add_mul_ediv a c
        dsimp [q, r]
        linear_combination -h
      have rnonneg : 0 ≤ r := Int.emod_nonneg _ zero
      have rBound : r < (c.natAbs : ℤ) := by
        simpa only [Int.natCast_natAbs] using Int.emod_lt_abs a zero
      have small : r.natAbs < n := by
        rw [← size]
        exact_mod_cast (show (r.natAbs : ℤ) < (c.natAbs : ℤ) by
          rwa [Int.natAbs_of_nonneg rnonneg])
      have detChange : c * (b - q * d) - d * r = -(a * d - b * c) := by
        rw [← division]
        ring
      have detNonzero : c * (b - q * d) - d * r ≠ 0 := by rwa [detChange, neg_ne_zero]
      obtain ⟨g, β, δ, hg, hd, eq, determinant⟩ :=
        ih r.natAbs small c d r (b - q * d) rfl detNonzero
      refine ⟨g, β, δ, hg, hd, ?_, ?_⟩
      · rw [eq, latticePreservedBySwappingRows, ← division, latticePreservedBySubtractingSecondRow]
      · rwa [detChange, abs_neg] at determinant

private theorem smallIntervalMultipleIsZero {x y m g : ℤ} (hg : 0 < g)
    (xlo : 0 ≤ x) (ylo : 0 ≤ y) (xhi : x < g) (yhi : y < g)
    (eq : x - y = m * g) : m = 0 := by
  rcases lt_trichotomy m 0 with negative | zero | positive
  · have bound : m * g ≤ (-1 : ℤ) * g := mul_le_mul_of_nonneg_right (by omega) hg.le
    linarith
  · exact zero
  · have bound : (1 : ℤ) * g ≤ m * g := mul_le_mul_of_nonneg_right (by omega) hg.le
    linarith

private def advancedRectangleToCosets (g β δ : ℤ) (pair : Fin g.toNat × Fin δ.toNat) :
    (ℤ × ℤ) ⧸ advancedRowLattice g β 0 δ :=
  QuotientAddGroup.mk ((pair.1.val : ℤ), (pair.2.val : ℤ))

-- x.grp.cosets.index.18, first reduce x modulo g, then y modulo δ.
theorem triangularLatticeHasRectangularTransversal (g β δ : ℤ)
    (hg : 0 < g) (hd : 0 < δ) :
    Function.Bijective (advancedRectangleToCosets g β δ) := by
  have gcast : (g.toNat : ℤ) = g := Int.toNat_of_nonneg hg.le
  have dcast : (δ.toNat : ℤ) = δ := Int.toNat_of_nonneg hd.le
  constructor
  · rintro ⟨i, j⟩ ⟨i', j'⟩ equality
    have mem : ((i.val : ℤ), (j.val : ℤ)) - ((i'.val : ℤ), (j'.val : ℤ)) ∈
        advancedRowLattice g β 0 δ := QuotientAddGroup.eq_iff_sub_mem.mp equality
    obtain ⟨m, n, eq⟩ := mem
    have first : (i.val : ℤ) - i'.val = m * g := by
      have h := congrArg Prod.fst eq
      simpa only [Prod.fst_sub, mul_zero, add_zero] using h
    have ihi : (i.val : ℤ) < g := by simpa only [gcast] using (Int.ofNat_lt.mpr i.isLt)
    have i'hi : (i'.val : ℤ) < g := by simpa only [gcast] using (Int.ofNat_lt.mpr i'.isLt)
    have mzero := smallIntervalMultipleIsZero hg (Int.natCast_nonneg _) (Int.natCast_nonneg _) ihi i'hi first
    rw [mzero, zero_mul] at first
    have second : (j.val : ℤ) - j'.val = n * δ := by
      have h := congrArg Prod.snd eq
      simpa only [Prod.snd_sub, mzero, zero_mul, zero_add] using h
    have jhi : (j.val : ℤ) < δ := by simpa only [dcast] using (Int.ofNat_lt.mpr j.isLt)
    have j'hi : (j'.val : ℤ) < δ := by simpa only [dcast] using (Int.ofNat_lt.mpr j'.isLt)
    have nzero := smallIntervalMultipleIsZero hd (Int.natCast_nonneg _) (Int.natCast_nonneg _) jhi j'hi second
    rw [nzero, zero_mul] at second
    exact Prod.ext (Fin.ext (by exact_mod_cast sub_eq_zero.mp first))
      (Fin.ext (by exact_mod_cast sub_eq_zero.mp second))
  · intro coset
    refine Quotient.inductionOn coset fun pair => ?_
    let q := pair.1 / g
    let i := pair.1 % g
    let y := pair.2 - q * β
    let r := y / δ
    let j := y % δ
    have iPos : 0 ≤ i := Int.emod_nonneg _ hg.ne'
    have iSmall : i < g := Int.emod_lt_of_pos _ hg
    have jPos : 0 ≤ j := Int.emod_nonneg _ hd.ne'
    have jSmall : j < δ := Int.emod_lt_of_pos _ hd
    have iFit : i.toNat < g.toNat := (Int.toNat_lt_toNat hg).mpr iSmall
    have jFit : j.toNat < δ.toNat := (Int.toNat_lt_toNat hd).mpr jSmall
    refine ⟨(⟨i.toNat, iFit⟩, ⟨j.toNat, jFit⟩), ?_⟩
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change ((i.toNat : ℤ), (j.toNat : ℤ)) - pair ∈ advancedRowLattice g β 0 δ
    refine ⟨-q, -r, ?_⟩
    have hex := Int.emod_add_mul_ediv pair.1 g
    have hey := Int.emod_add_mul_ediv y δ
    apply Prod.ext
    · change (i.toNat : ℤ) - pair.1 = -q * g + -r * 0
      rw [Int.toNat_of_nonneg iPos]
      dsimp [i, q]
      linear_combination hex
    · change (j.toNat : ℤ) - pair.2 = -q * β + -r * δ
      rw [Int.toNat_of_nonneg jPos]
      dsimp [j, r, y] at *
      linear_combination hey

theorem indexOfDeterminantLatticeByEuclideanTransversal (a b c d : ℤ)
    (nonzero : a * d - b * c ≠ 0) :
    (advancedRowLattice a b c d).index = (a * d - b * c).natAbs := by
  obtain ⟨g, β, δ, hg, hd, lattice, det⟩ := latticeTriangularizationByEuclideanRows a b c d nonzero
  let equiv := Equiv.ofBijective _ (triangularLatticeHasRectangularTransversal g β δ hg hd)
  rw [← lattice]
  change Nat.card ((ℤ × ℤ) ⧸ advancedRowLattice g β 0 δ) = _
  rw [← Nat.card_congr equiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have absEq := congrArg Int.natAbs det
  have gNat : g.toNat = g.natAbs :=
    Int.ofNat_inj.mp ((Int.toNat_of_nonneg hg.le).trans (Int.natAbs_of_nonneg hg.le).symm)
  have dNat : δ.toNat = δ.natAbs :=
    Int.ofNat_inj.mp ((Int.toNat_of_nonneg hd.le).trans (Int.natAbs_of_nonneg hd.le).symm)
  rw [gNat, dNat]
  simpa only [Int.natAbs_mul, Int.natAbs_abs] using absEq

-- x.grp.cosets.index.18, a nonzero annihilating functional distinguishes infinitely many cosets.
theorem zeroDeterminantLatticeHasInfiniteIndex (a b c d : ℤ)
    (det : a * d - b * c = 0) : Infinite ((ℤ × ℤ) ⧸ advancedRowLattice a b c d) := by
  obtain ⟨lambda, mu, nonzero, first, second⟩ : ∃ lambda mu : ℤ, (lambda ≠ 0 ∨ mu ≠ 0) ∧
      lambda * a + mu * b = 0 ∧ lambda * c + mu * d = 0 := by
    by_cases firstZero : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := firstZero
      by_cases lastZero : c = 0 ∧ d = 0
      · obtain ⟨rfl, rfl⟩ := lastZero
        exact ⟨1, 0, Or.inl (by decide), by ring, by ring⟩
      · refine ⟨d, -c, ?_, by ring, by ring⟩
        by_cases dz : d = 0
        · exact Or.inr (neg_ne_zero.mpr fun cz => lastZero ⟨cz, dz⟩)
        · exact Or.inl dz
    · refine ⟨b, -a, ?_, by ring, ?_⟩
      · by_cases bz : b = 0
        · exact Or.inr (neg_ne_zero.mpr fun az => firstZero ⟨az, bz⟩)
        · exact Or.inl bz
      · linear_combination -det
  have vanish (z : ℤ × ℤ) (hz : z ∈ advancedRowLattice a b c d) : lambda * z.1 + mu * z.2 = 0 := by
    obtain ⟨m, n, rfl⟩ := hz
    dsimp
    linear_combination m * first + n * second
  let f (i : ℕ) : ℤ × ℤ := if lambda = 0 then (0, (i : ℤ)) else ((i : ℤ), 0)
  let e (i : ℕ) : (ℤ × ℤ) ⧸ advancedRowLattice a b c d := ↑(f i)
  apply Infinite.of_injective e
  intro i j equality
  have diff : f i - f j ∈ advancedRowLattice a b c d := QuotientAddGroup.eq_iff_sub_mem.mp equality
  have he := vanish _ diff
  by_cases zero : lambda = 0
  · have nz : mu ≠ 0 := nonzero.resolve_left (by simp [zero])
    have product : mu * ((i : ℤ) - (j : ℤ)) = 0 := by
      simpa [f, zero] using he
    exact Int.ofNat_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left nz))
  · have product : lambda * ((i : ℤ) - (j : ℤ)) = 0 := by
      simpa only [f, ite_eq_right zero, Prod.fst_sub, Prod.snd_sub, sub_self, mul_zero, add_zero] using he
    exact Int.ofNat_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left zero))

end


section

-- x.grp.cosets.index.14, the quotient maps give both finite cardinality bounds.
theorem choiceFreeIndexFactorBounds {G : Type*} [Group G] {K H : Subgroup G}
    (le : K ≤ H) [Finite (G ⧸ K)] :
    Finite (G ⧸ H) ∧ Finite (H ⧸ K.subgroupOf H) ∧
      H.index ≤ K.index ∧ (K.subgroupOf H).index ≤ K.index := by
  have sup := choiceFreeCosetMapSurjective le
  have inj := includedSubgroupCosetMapInjective H K
  exact ⟨Finite.of_surjective _ sup, Finite.of_injective _ inj,
    Nat.card_le_card_of_surjective _ sup, Nat.card_le_card_of_injective _ inj⟩

-- x.grp.cosets.index.17, discharge the quoted additive power-landing step.
theorem indexTwoIntegerVectorSubgroupsExactCount (n : ℕ) :
    Nat.card {H : AddSubgroup (Fin n → ℤ) // H.index = 2} = 2 ^ n - 1 := by
  apply indexTwoIntegerVectorSubgroupsCount
  intro H idx x
  let K := H.toSubgroup
  have kidx : K.index = 2 := idx
  let : Finite (Multiplicative (Fin n → ℤ) ⧸ K) :=
    (Subgroup.index_ne_zero_iff_finite).mp (by rw [kidx]; decide)
  obtain ⟨k, positive, bound, membership⟩ :=
    (powerLandsByPigeonhole K (Multiplicative.ofAdd x)).1
  rw [kidx] at bound
  exact ⟨k, positive, bound, membership⟩

end

section

open Finset

private abbrev AdvancedCube (k : ℕ) := Fin k → ZMod 2

private def advancedCubeBasis {k : ℕ} (i : Fin k) : AdvancedCube k := Pi.single i 1

private def advancedCubeTail (k j : ℕ) : AddSubgroup (AdvancedCube k) where
  carrier := {x | ∀ i : Fin k, i.val < j → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  neg_mem' := by
    intro x hx i hi
    change -x i = 0
    rw [hx i hi, neg_zero]

private theorem advancedCubeExpandByCoordinates {k : ℕ} (x : AdvancedCube k) :
    (∑ i : Fin k, x i • advancedCubeBasis i) = x := by
  classical
  ext j
  rw [Finset.sum_apply]
  simp [advancedCubeBasis, Pi.single_apply]

private theorem advancedCubeCoordinateValues (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

-- x.grp.cosets.index.11(c), tail of the basis spans exactly the vectors vanishing in earlier positions.
theorem indexElementaryAbelianTailIsBasisSpan (k j : ℕ) :
    AddSubgroup.closure {x : AdvancedCube k | ∃ i : Fin k, j ≤ i.val ∧ x = advancedCubeBasis i} =
      advancedCubeTail k j := by
  classical
  let S := {x : AdvancedCube k | ∃ i : Fin k, j ≤ i.val ∧ x = advancedCubeBasis i}
  change AddSubgroup.closure S = advancedCubeTail k j
  apply le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ?_
  · rintro x ⟨i, hi, rfl⟩ l hl
    have ne : l ≠ i := fun h => by have eq := congrArg Fin.val h; omega
    simp [advancedCubeBasis, ne]
  · intro x hx
    rw [← advancedCubeExpandByCoordinates x]
    apply AddSubgroup.sum_mem
    intro i _
    rcases advancedCubeCoordinateValues (x i) with zero | one
    · rw [zero, zero_smul]
      exact (AddSubgroup.closure S).zero_mem
    · rw [one, one_smul]
      have h : j ≤ i.val := by
        by_contra! less
        have xi := hx i less
        exact (by decide : (1 : ZMod 2) ≠ 0) (one.symm.trans xi)
      exact AddSubgroup.subset_closure ⟨i, h, rfl⟩

-- x.grp.cosets.index.11(c), the k tail spans form the strict descending tower.
theorem indexElementaryAbelianBasisTower (k : ℕ) :
    StrictAnti (fun j : Fin (k + 1) => advancedCubeTail k j.val) ∧
      advancedCubeTail k 0 = ⊤ ∧ advancedCubeTail k k = ⊥ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j ij
    have hij : i.val < j.val := ij
    have jb := j.isLt
    have incl : advancedCubeTail k j.val ≤ advancedCubeTail k i.val :=
      fun x hx p hp => hx p (hp.trans hij)
    refine lt_of_le_not_ge incl ?_
    intro opposite
    let l : Fin k := ⟨i.val, by omega⟩
    have member : advancedCubeBasis l ∈ advancedCubeTail k i.val := by
      intro m hm
      have ne : l ≠ m := fun e => by have q := congrArg Fin.val e; change i.val = m.val at q; omega
      simp [advancedCubeBasis, ne]
    have obstruction := opposite member l hij
    simp [advancedCubeBasis] at obstruction
  · apply top_le_iff.mp
    intro x _ i hi
    omega
  · apply le_antisymm ?_ bot_le
    intro x hx
    apply AddSubgroup.mem_bot.mpr
    funext i
    exact hx i i.isLt

private def advancedCubeSumFromCoefficients {k : ℕ} (X : Finset (AdvancedCube k)) :
    (X → ZMod 2) →+ AdvancedCube k where
  toFun coeff := ∑ x, coeff x • (x : AdvancedCube k)
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]

-- x.grp.cosets.index.11(c), the coefficient sum is exactly a sum over a subset.
theorem indexElementaryAbelianSumUsesOnlySelectedFactors {k : ℕ}
    (X : Finset (AdvancedCube k)) (coeff : X → ZMod 2) :
    advancedCubeSumFromCoefficients X coeff =
      ∑ x ∈ (univ : Finset X).filter (fun x => coeff x = 1), (x : AdvancedCube k) := by
  classical
  change (∑ x : X, coeff x • (x : AdvancedCube k)) = _
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by
    rcases advancedCubeCoordinateValues (coeff x) with zero | one
    · simp [zero]
    · simp [one]

-- x.grp.cosets.index.11(c), at most 2^j subset sums means k generators are necessary.
theorem indexElementaryAbelianGeneratorLowerBound {k : ℕ} (X : Finset (AdvancedCube k))
    (generates : AddSubgroup.closure (X : Set (AdvancedCube k)) = ⊤) : k ≤ X.card := by
  classical
  let f := advancedCubeSumFromCoefficients X
  have inRange : (X : Set (AdvancedCube k)) ⊆ f.range := by
    intro x hx
    let a : X := ⟨x, hx⟩
    refine ⟨Pi.single a 1, ?_⟩
    change (∑ y : X, (Pi.single a (1 : ZMod 2) : X → ZMod 2) y • (y : AdvancedCube k)) = x
    simp [Pi.single_apply, ite_smul, a]
  have holds : (⊤ : AddSubgroup (AdvancedCube k)) ≤ f.range := by
    rw [← generates]
    exact (AddSubgroup.closure_le _).mpr inRange
  have surj := AddMonoidHom.range_eq_top.mp (top_le_iff.mp holds)
  have size := Fintype.card_le_of_surjective f surj
  have total : Fintype.card (AdvancedCube k) = 2 ^ k := by simp [Fintype.card_pi, ZMod.card]
  have choices : Fintype.card (X → ZMod 2) = 2 ^ X.card := by
    simp [Fintype.card_pi, ZMod.card]
  rw [total, choices] at size
  by_contra! h
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)) size

theorem indexElementaryAbelianBasisAchievesLowerBound (k : ℕ) :
    ∃ X : Finset (AdvancedCube k), X.card = k ∧ AddSubgroup.closure (X : Set (AdvancedCube k)) = ⊤ := by
  classical
  let X := (univ : Finset (Fin k)).image advancedCubeBasis
  have inj : Function.Injective (advancedCubeBasis (k := k)) := by
    intro i j eq
    by_contra ne
    have e := congrFun eq i
    have left : advancedCubeBasis i i = 1 := Pi.single_eq_same i 1
    have right : advancedCubeBasis j i = 0 := by
      simp [advancedCubeBasis, ne]
    rw [left, right] at e
    exact (by decide : (1 : ZMod 2) ≠ 0) e
  have card : X.card = k := by rw [Finset.card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  have setEq : (X : Set (AdvancedCube k)) =
      {x | ∃ i : Fin k, 0 ≤ i.val ∧ x = advancedCubeBasis i} := by
    ext x
    simp [X, eq_comm]
  exact ⟨X, card, by rw [setEq, indexElementaryAbelianTailIsBasisSpan,
    (indexElementaryAbelianBasisTower k).2.1]⟩

end

section

-- x.grp.cosets.index.10(b), an algebraic complex root of a unit is again a unit.
theorem indexComplexUnitsHaveRoots (x : ℂˣ) (m : ℕ) (hm : 0 < m) :
    ∃ y : ℂˣ, y ^ m = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hm
  have nz : z ≠ 0 := by
    intro eq
    rw [eq, zero_pow (Nat.ne_of_gt hm)] at hz
    exact Units.ne_zero x hz.symm
  refine ⟨Units.mk0 z nz, Units.ext ?_⟩
  simpa using hz

-- x.grp.cosets.index.10(b), dividing a rational representative gives a root modulo integers.
theorem indexRationalModIntegersHaveRoots
    (x : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) (m : ℕ) (hm : 0 < m) :
    ∃ y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), m • y = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    let π := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
    refine ⟨π (x / m), ?_⟩
    change m • π (x / m) = π x
    rw [← map_nsmul]
    congr 1
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hm)]

-- x.grp.cosets.index.10(b), a root of a norm-one complex number has norm one.
theorem indexCircleHasRoots (x : Circle) (m : ℕ) (hm : 0 < m) :
    ∃ y : Circle, y ^ m = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hm
  have normPow : ‖z‖ ^ m = 1 := by rw [← norm_pow, hz, Circle.norm_coe]
  have normOne : ‖z‖ = 1 := by
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hm)).mp (by simpa using normPow)
  refine ⟨⟨z, ?_⟩, ?_⟩
  · exact mem_sphere_zero_iff_norm.mpr normOne
  · exact Subtype.ext hz

end

section

private abbrev OrbitAlternativeS4 := Equiv.Perm (Fin 4)

private abbrev advancedS4PointStabilizer : Subgroup OrbitAlternativeS4 :=
  MulAction.stabilizer OrbitAlternativeS4 (3 : Fin 4)

-- x.grp.cosets.index.08(a), an intermediate orbit is either the fourth point or all four points.
theorem indexFourthPointIntermediateOrbit (M : Subgroup OrbitAlternativeS4)
    (incl : advancedS4PointStabilizer ≤ M) :
    MulAction.orbit M (3 : Fin 4) = {3} ∨ MulAction.orbit M (3 : Fin 4) = Set.univ := by
  by_cases allFix : ∀ a : M, (a : OrbitAlternativeS4) 3 = 3
  · left
    ext i
    constructor
    · rintro ⟨a, ha⟩
      exact ha.symm.trans (allFix a)
    · intro hi
      have eq : i = 3 := hi
      subst i
      exact MulAction.mem_orbit_self _
  · push Not at allFix
    obtain ⟨a, aMissing⟩ := allFix
    right
    apply Set.eq_univ_of_forall
    intro i
    by_cases atFour : i = 3
    · subst i
      exact MulAction.mem_orbit_self _
    · let τ := Equiv.swap ((a : OrbitAlternativeS4) 3) i
      have fix : τ ∈ advancedS4PointStabilizer :=
        Equiv.swap_apply_of_ne_of_ne (Ne.symm aMissing) (Ne.symm atFour)
      refine ⟨(⟨τ, incl fix⟩ : M) * a, ?_⟩
      change τ ((a : OrbitAlternativeS4) 3) = i
      exact Equiv.swap_apply_left _ _

-- x.grp.cosets.index.08(a), the orbit-stabilizer route multiplies 1 or 4 by 6.
theorem indexFourthPointStabilizerMaximalByOrbit (M : Subgroup OrbitAlternativeS4)
    (incl : advancedS4PointStabilizer ≤ M) :
    (Nat.card M = 6 ∧ M = advancedS4PointStabilizer) ∨ (Nat.card M = 24 ∧ M = ⊤) := by
  have total : Nat.card OrbitAlternativeS4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have index : advancedS4PointStabilizer.index = 4 := by
    rw [MulAction.index_stabilizer_of_transitive OrbitAlternativeS4 (3 : Fin 4), Nat.card_fin]
  have sixTimes := advancedS4PointStabilizer.card_mul_index
  rw [index, total] at sixTimes
  have six : Nat.card advancedS4PointStabilizer = 6 := by omega
  let e : ↥(MulAction.stabilizer M (3 : Fin 4)) ≃ advancedS4PointStabilizer :=
    { toFun := fun a => ⟨(a.val : OrbitAlternativeS4), a.property⟩
      invFun := fun a => ⟨⟨a.val, incl a.property⟩, a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have order : Nat.card (MulAction.orbit M (3 : Fin 4)) * 6 = Nat.card M := by
    rw [← six, ← Nat.card_congr e, ← Nat.card_prod,
      Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup M (3 : Fin 4))]
  rcases indexFourthPointIntermediateOrbit M incl with singleton | full
  · rw [singleton, Nat.card_unique, one_mul] at order
    exact Or.inl ⟨order.symm, (Subgroup.eq_of_le_of_card_ge incl (by omega)).symm⟩
  · rw [full, Nat.card_congr (Equiv.Set.univ (Fin 4)), Nat.card_fin] at order
    have card : Nat.card M = 24 := order.symm
    exact Or.inr ⟨card, Subgroup.eq_top_of_card_eq M (card.trans total.symm)⟩

end

end Arche.Lessons.Cosets.Index
