import Arche.Lessons.Homomorphisms.Correspondence

set_option autoImplicit false

namespace Arche.Lessons.Homomorphisms.CorrespondenceByCosets

open Subgroup Arche.Lessons.Homomorphisms.Correspondence
open scoped Pointwise

universe u w
variable {G : Type u} [Group G] (N : Subgroup G) [N.Normal]

omit [N.Normal] in
/-- grp.homs.correspondence.proof-union-of-cosets, part 2. Apply (1) twice. -/
theorem union_monotone {S T : Set (G ⧸ N)} (h : S ⊆ T) :
    unionOfCosets N S ⊆ unionOfCosets N T := by
  intro x hx
  exact (unionOfCosetsMembership N T x).mpr (h ((unionOfCosetsMembership N S x).mp hx))

/-- grp.homs.correspondence.proof-union-of-cosets, all five parts of grp.homs.correspondence. -/
theorem correspondence :
    ∃ e : {H : Subgroup G // N ≤ H} ≃o Subgroup (G ⧸ N),
      (∀ H, (e H : Set (G ⧸ N)) = {t | ∃ h ∈ H.1, (h : G ⧸ N) = t}) ∧
      (∀ S, ((e.symm S).1 : Set G) = {x : G | (x : G ⧸ N) ∈ S}) ∧
      (∀ S, ((e.symm S).1 : Set G) =
        ⋃ a ∈ {x : G | (x : G ⧸ N) ∈ S}, a • (N : Set G)) ∧
      (∀ S, (e.symm S).1 = S.comap (QuotientGroup.mk' N)) ∧
      (∀ H, e.symm (e H) = H) ∧ (∀ S, e (e.symm S) = S) ∧
      (∀ H K, H.1 ≤ K.1 ↔ e H ≤ e K) ∧ (∀ H K, H.1 < K.1 ↔ e H < e K) ∧
      (∀ (I : Type w) [Nonempty I] (H : I → {H : Subgroup G // N ≤ H}),
        ∃ (m : N ≤ ⨅ i, (H i).1) (j : N ≤ closure (⋃ i, ((H i).1 : Set G))),
          e ⟨⨅ i, (H i).1, m⟩ = ⨅ i, e (H i) ∧
          e ⟨closure (⋃ i, ((H i).1 : Set G)), j⟩ =
            closure (⋃ i, (e (H i) : Set (G ⧸ N)))) ∧
      (∀ H K : {H : Subgroup G // N ≤ H}, H.1 ≤ K.1 →
        ∃ (p : ∀ k : K.1, ((k : G) : G ⧸ N) ∈ e K)
          (β : (K.1 ⧸ H.1.subgroupOf K.1) ≃ ((e K) ⧸ (e H).subgroupOf (e K))),
          (∀ k : K.1, β k = (⟨↑(k : G), p k⟩ : e K)) ∧
          Cardinal.mk (K.1 ⧸ H.1.subgroupOf K.1) =
            Cardinal.mk ((e K) ⧸ (e H).subgroupOf (e K)) ∧
          (Finite G →
            Nat.card (e H) = Nat.card H.1 / Nat.card N ∧
            H.1.relIndex K.1 = Nat.card K.1 / Nat.card H.1 ∧
            Nat.card K.1 / Nat.card H.1 =
              (Nat.card K.1 / Nat.card N) / (Nat.card H.1 / Nat.card N) ∧
            (e H).relIndex (e K) =
              (Nat.card K.1 / Nat.card N) / (Nat.card H.1 / Nat.card N)) ∧
          ∃ hn : (H.1.subgroupOf K.1).Normal ↔ ((e H).subgroupOf (e K)).Normal,
            ∀ h : (H.1.subgroupOf K.1).Normal,
              letI := hn.mp h
              ∃ φ : (K.1 ⧸ H.1.subgroupOf K.1) ≃* ((e K) ⧸ (e H).subgroupOf (e K)),
                φ.toEquiv = β ∧ ∀ k : K.1, φ k = (⟨↑(k : G), p k⟩ : e K)) ∧
      (∀ H, H.1.Normal ↔ (e H).Normal) ∧
      ∃ b : {H : Subgroup G // N ≤ H ∧ H.Normal} ≃
          {S : Subgroup (G ⧸ N) // S.Normal},
        (∀ H, (b H).1 = e ⟨H.1, H.2.1⟩) ∧ (∀ S, (b.symm S).1 = (e.symm S.1).1) := by
  have union := unionOfCosetsMembership N
  let A := {H : Subgroup G // N ≤ H}
  have down (H : A) (x : G) : x ∈ H.1 ↔ (x : G ⧸ N) ∈ quotientSubgroupByCosets N H.1 := by
    exact (Set.ext_iff.mp (subgroupAboveIsUnionOfItsCosets N H.1 H.2) x).symm.trans
      (union _ x)
  have up (S : Subgroup (G ⧸ N)) : N ≤ subgroupFromUnion N S ∧
      quotientSubgroupByCosets N (subgroupFromUnion N S) = S :=
    ⟨subgroupFromUnionContainsKernel N S, quotientOfSubgroupFromUnion N S⟩
  let inverse_maps : A ≃ Subgroup (G ⧸ N) :=
    { toFun := fun H => quotientSubgroupByCosets N H.1
      invFun := fun S => ⟨subgroupFromUnion N S, (up S).1⟩
      left_inv := fun H => Subtype.ext (SetLike.coe_injective
        (subgroupAboveIsUnionOfItsCosets N H.1 H.2))
      right_inv := fun S => (up S).2 }
  have order (H K : A) : H.1 ≤ K.1 ↔ inverse_maps H ≤ inverse_maps K := by
    constructor
    · intro incl
      rintro _ ⟨x, rfl⟩
      exact (down K x).mp (incl x.2)
    · exact fun incl x hx => (down K x).mpr (incl ((down H x).mp hx))
  let e : A ≃o Subgroup (G ⧸ N) :=
    { toEquiv := inverse_maps
      map_rel_iff' := fun {H K} => (order H K).symm }
  have strict (H K : A) : H.1 < K.1 ↔ e H < e K := by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
    exact and_congr (order H K) (not_congr (order K H))
  have families (I : Type w) [Nonempty I] (H : I → A) :
      ∃ (m : N ≤ ⨅ i, (H i).1) (j : N ≤ closure (⋃ i, ((H i).1 : Set G))),
        e ⟨⨅ i, (H i).1, m⟩ = ⨅ i, e (H i) ∧
        e ⟨closure (⋃ i, ((H i).1 : Set G)), j⟩ =
          closure (⋃ i, (e (H i) : Set (G ⧸ N))) := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨le_iInf fun t => (H t).2,
      fun _ hx => subset_closure (Set.mem_iUnion.mpr ⟨i, (H i).2 hx⟩),
      quotientIntersectionByCosetMembership N H, quotientJoinByWordEvaluation N H⟩
  have project (K : A) (k : K.1) : ((k : G) : G ⧸ N) ∈ e K := (down K k).mp k.2
  let q (K : A) : K.1 →* e K :=
    { toFun := fun k => ⟨↑(k : G), project K k⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have onto (K : A) : Function.Surjective (q K) := by
    rintro ⟨_, k, rfl⟩
    exact ⟨k, rfl⟩
  have index (H K : A) :
      ∃ β : (K.1 ⧸ H.1.subgroupOf K.1) ≃ ((e K) ⧸ (e H).subgroupOf (e K)),
        ∀ k : K.1, β k = q K k := by
    have chain {a b : K.1} : (a : K.1 ⧸ H.1.subgroupOf K.1) = b ↔
        (q K a : (e K) ⧸ (e H).subgroupOf (e K)) = q K b := by
      rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
      exact down H (↑(a⁻¹ * b) : G)
    let F : K.1 ⧸ H.1.subgroupOf K.1 → (e K) ⧸ (e H).subgroupOf (e K) :=
      Quotient.lift (fun a => (q K a : (e K) ⧸ (e H).subgroupOf (e K)))
        (fun _ _ h => chain.mp (Quotient.sound h))
    refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun _ => rfl⟩
    · exact fun x y => Quotient.inductionOn₂ x y (fun _ _ h => chain.mpr h)
    · exact fun z => Quotient.inductionOn z fun x => by
        obtain ⟨a, rfl⟩ := onto K x
        exact ⟨a, rfl⟩
  have ratio {X : Type u} [Group X] [Finite X] (H K : Subgroup X) (h : H ≤ K) :
      H.relIndex K = Nat.card K / Nat.card H := by
    change (H.subgroupOf K).index = _
    rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]
  have size [Finite G] (H : A) : Nat.card (e H) = Nat.card H.1 / Nat.card N := by
    let B : A := ⟨N, le_rfl⟩
    have zero : e B = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨x, rfl⟩
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff _).mpr x.2)
    obtain ⟨β, _⟩ := index B H
    have h : (e B).relIndex (e H) = N.relIndex H.1 := Nat.card_congr β.symm
    rw [ratio (e B) (e H) ((order B H).mp H.2), zero, ratio _ _ H.2] at h
    simpa using h
  have normality (H K : A) :
      (H.1.subgroupOf K.1).Normal ↔ ((e H).subgroupOf (e K)).Normal := by
    have mem (x : K.1) : x ∈ H.1.subgroupOf K.1 ↔ q K x ∈ (e H).subgroupOf (e K) :=
      down H x
    have conj (k h : K.1) : q K (k*h*k⁻¹) = q K k * q K h * (q K k)⁻¹ := by
      rw [map_mul, map_mul, map_inv]
    constructor
    · intro hn
      constructor
      intro y hy z
      obtain ⟨h, rfl⟩ := onto K y
      obtain ⟨k, rfl⟩ := onto K z
      rw [← conj]
      exact (mem _).mp (hn.conj_mem h ((mem h).mpr hy) k)
    · intro hn
      constructor
      intro h hh k
      apply (mem _).mpr
      rw [conj]
      exact hn.conj_mem _ ((mem h).mp hh) _
  refine ⟨e, ?_, fun S => Set.ext fun x => union S x, ?_, fun S => SetLike.ext fun x => union S x,
    e.symm_apply_apply, e.apply_symm_apply, order, strict, families, ?_, ?_⟩
  · intro H
    ext t
    change (∃ h : H.1, ((h : G) : G ⧸ N) = t) ↔ ∃ h ∈ H.1, (h : G ⧸ N) = t
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, ht⟩ => ⟨⟨x, hx⟩, ht⟩⟩
  · intro S
    change unionOfCosets N S = _
    simp only [unionOfCosets, Set.iUnion_subtype, Set.mem_ofPred_eq]
    rfl
  · intro H K inc
    obtain ⟨β, val⟩ := index H K
    refine ⟨project K, β, val, Cardinal.mk_congr β, ?_, normality H K, ?_⟩
    · intro fin
      have l := ratio _ _ inc
      have r : (e H).relIndex (e K) = Nat.card (e K) / Nat.card (e H) :=
        ratio _ _ ((order H K).mp inc)
      rw [size, size] at r
      exact ⟨size H, l, l.symm.trans ((Nat.card_congr β).trans r), r⟩
    · intro h
      let := (normality H K).mp h
      refine ⟨{ toEquiv := β, map_mul' := ?_ }, rfl, val⟩
      exact fun x y => Quotient.inductionOn₂ x y fun a b => by
        change β (↑(a*b)) = β (↑a) * β (↑b)
        rw [val, val, val, map_mul]
        rfl
  · let T : A := ⟨⊤, le_top⟩
    have top : e T = ⊤ := by
      apply top_unique
      rw [← e.apply_symm_apply ⊤]
      exact (order _ T).mp le_top
    have absolute (H : A) : H.1.Normal ↔ (e H).Normal := by
      have h := normality H T
      rw [top] at h
      change (H.1.subgroupOf ⊤).Normal ↔ _ at h
      simpa only [normal_subgroupOf_iff_le_normalizer (show H.1 ≤ ⊤ from le_top),
        normal_subgroupOf_iff_le_normalizer (show e H ≤ ⊤ from le_top),
        top_le_iff, normalizer_eq_top_iff] using h
    refine ⟨absolute, ⟨fun H => ⟨e ⟨H.1, H.2.1⟩, (absolute _).mp H.2.2⟩,
      fun S => ⟨(e.symm S.1).1, (e.symm S.1).2,
        (absolute _).mpr (by rw [e.apply_symm_apply]; exact S.2)⟩,
      fun H => Subtype.ext (congrArg (fun x : A => x.1) (e.symm_apply_apply ⟨H.1, H.2.1⟩)),
      fun S => Subtype.ext (e.apply_symm_apply S.1)⟩, fun _ => rfl, fun _ => rfl⟩

/-- grp.homs.correspondence.proof-union-of-cosets, where containment enters. -/
theorem containment :
    ∃ D : Subgroup G → Subgroup (G ⧸ N),
      (∀ H, (D H : Set (G ⧸ N)) = {t | ∃ h ∈ H, (h : G ⧸ N) = t}) ∧
      (∀ H, {x : G | (x : G ⧸ N) ∈ D H} = (H : Set G) * (N : Set G)) ∧
      (∀ H : Subgroup G, (H : Set G) * (N : Set G) = H ↔ N ≤ H) ∧
      (∀ H K, H ≤ K → D H ≤ D K) ∧
      (∀ H K, N ≤ K → D H ≤ D K → H ≤ K) ∧
      (∀ S : Subgroup (G ⧸ N), N ≤ S.comap (QuotientGroup.mk' N) ∧
        D (S.comap (QuotientGroup.mk' N)) = S) := by
  let D (H : Subgroup G) := quotientSubgroupByCosets N H
  have product (H : Subgroup G) :
      {x : G | (x : G ⧸ N) ∈ D H} = (H : Set G) * (N : Set G) := by
    ext x
    constructor
    · rintro ⟨h, eq⟩
      exact ⟨h, h.2, (h : G)⁻¹*x, QuotientGroup.eq.mp eq, mul_inv_cancel_left _ _⟩
    · rintro ⟨h, hh, n, hn, rfl⟩
      exact ⟨⟨h, hh⟩, QuotientGroup.eq.mpr (by simpa using hn : h⁻¹ * (h*n) ∈ N)⟩
  have fixed (H : Subgroup G) : (H : Set G) * (N : Set G) = H ↔ N ≤ H := by
    constructor
    · intro eq n hn
      change n ∈ (H : Set G)
      rw [← eq]
      exact ⟨1, H.one_mem, n, hn, one_mul _⟩
    · intro h
      ext x
      constructor
      · rintro ⟨a, ha, n, hn, rfl⟩
        exact H.mul_mem ha (h hn)
      · exact fun hx => ⟨x, hx, 1, N.one_mem, mul_one _⟩
  refine ⟨D, ?_, product, fixed, ?_, ?_, ?_⟩
  · intro H
    ext t
    change (∃ h : H, ((h : G) : G ⧸ N) = t) ↔ ∃ h ∈ H, (h : G ⧸ N) = t
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, ht⟩ => ⟨⟨x, hx⟩, ht⟩⟩
  · intro H K le
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, le x.2⟩, rfl⟩
  · intro H K above le x hx
    change x ∈ (K : Set G)
    rw [← (fixed K).mpr above, ← product]
    exact le ⟨⟨x, hx⟩, rfl⟩
  · intro S
    have eq : S.comap (QuotientGroup.mk' N) = subgroupFromUnion N S :=
      SetLike.ext fun x => (unionOfCosetsMembership N S x).symm
    rw [eq]
    exact ⟨subgroupFromUnionContainsKernel N S, quotientOfSubgroupFromUnion N S⟩

/-- grp.homs.correspondence.proof-union-of-cosets, extreme cases. -/
theorem extreme_cases (G : Type u) [Group G] :
    (∀ H : Subgroup G, (⊥ : Subgroup G) ≤ H) ∧
    (∀ H : Subgroup G, (⊤ : Subgroup G) ≤ H ↔ H = ⊤) ∧
    Subsingleton (G ⧸ (⊤ : Subgroup G)) ∧
    ∀ S T : Subgroup (G ⧸ (⊤ : Subgroup G)), S = T := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ => QuotientGroup.eq.mpr (mem_top _)⟩
  refine ⟨fun _ => bot_le, fun _ => top_le_iff, inferInstance, ?_⟩
  intro S T
  ext x
  rw [Subsingleton.elim x 1]
  exact iff_of_true S.one_mem T.one_mem

/-- grp.homs.false-correspondence-all-subgroups.witness, the image and its fibres. -/
theorem image_of_any_subgroup :
    Function.Surjective (fun H : Subgroup G => (H ⊔ N).map (QuotientGroup.mk' N)) ∧
    ∀ H K : Subgroup G, (H ⊔ N).map (QuotientGroup.mk' N) =
      (K ⊔ N).map (QuotientGroup.mk' N) ↔
      (H : Set G) * (N : Set G) = (K : Set G) * (N : Set G) := by
  obtain ⟨e, carrier, _⟩ := correspondence.{u,0} N
  have formula (H : Subgroup G) (h : N ≤ H) :
      e ⟨H, h⟩ = H.map (QuotientGroup.mk' N) := SetLike.coe_injective (carrier ⟨H, h⟩)
  constructor
  · intro S
    obtain ⟨H, rfl⟩ := e.surjective S
    exact ⟨H.1, by dsimp only; rw [sup_eq_left.mpr H.2, ← formula _ H.2]⟩
  · intro H K
    rw [← formula _ le_sup_right, ← formula _ le_sup_right, e.injective.eq_iff,
      Subtype.ext_iff, ← mul_normal, ← mul_normal, SetLike.coe_set_eq]

/-- grp.homs.false-correspondence-all-subgroups.witness, HN/N is the image of H. -/
theorem formula {X : Type*} [Group X] (M : Subgroup X) [M.Normal] (H : Subgroup X) :
    (H ⊔ M).map (QuotientGroup.mk' M) = H.map (QuotientGroup.mk' M) := by
  obtain ⟨D, carrier, product, _⟩ := containment M
  have eq (L : Subgroup X) : D L = L.map (QuotientGroup.mk' M) :=
    SetLike.coe_injective (carrier L)
  rw [← eq, ← eq]
  ext t
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M t
  exact Set.ext_iff.mp (by
    rw [product, product, ← mul_normal, ← mul_normal, sup_assoc, sup_idem] :
      {x : X | (x : X ⧸ M) ∈ D (H ⊔ M)} = {x : X | (x : X ⧸ M) ∈ D H}) x

open DihedralGroup

/-- grp.homs.false-correspondence-all-subgroups.witness, the two counterexamples
and the image formula. In Mathlib sr i means s times r^i, so r²s = sr (-2) = sr 2. -/
theorem all_subgroups_not_injective :
    (∀ (X : Type u) [Group X] (M : Subgroup X) [M.Normal] (H : Subgroup X),
      (↑((H ⊔ M).map (QuotientGroup.mk' M)) : Set (X ⧸ M)) =
        {t | ∃ h ∈ H, (h : X ⧸ M) = t}) ∧
    (∀ (X : Type u) [Group X] [Subsingleton X] (M : Subgroup X) [M.Normal],
      Function.Injective (fun H : Subgroup X => (H ⊔ M).map (QuotientGroup.mk' M))) ∧
    (let M : Subgroup (Multiplicative (ZMod 2)) := ⊤
     let f := QuotientGroup.mk' M
     (⊥ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊤ ∧
       (⊥ : Subgroup (Multiplicative (ZMod 2))).map f = ⊥ ∧
       (⊤ : Subgroup (Multiplicative (ZMod 2))).map f = ⊥ ∧
       ¬ Function.Injective (fun H : Subgroup _ => (H ⊔ M).map f)) ∧
    (let z : DihedralGroup 4 := r 2
     let s : DihedralGroup 4 := sr 0
     let t : DihedralGroup 4 := sr 2
     let M := zpowers z
     let A := zpowers s
     let B := zpowers t
     let V : Set (DihedralGroup 4) := {1, z, s, t}
     ∃ _hn : M.Normal,
       let f := QuotientGroup.mk' M
       z*s = t ∧ (A : Set _) * (M : Set _) = V ∧ (B : Set _) * (M : Set _) = V ∧
       A ≠ B ∧ Nat.card A = 2 ∧ Nat.card B = 2 ∧
       A.map f = B.map f ∧ (A.map f : Set _) = {1, f s} ∧
       (∃ L : Subgroup (DihedralGroup 4), (L : Set _) = V ∧ A.map f = L.map f) ∧
       ¬ Function.Injective (fun H : Subgroup _ => (H ⊔ M).map f)) := by
  refine ⟨fun X _ M _ H => by rw [formula]; rfl, ?_, ?_, ?_⟩
  · intro X _ _ M _ H K _
    ext x
    rw [Subsingleton.elim x 1]
    exact iff_of_true H.one_mem K.one_mem
  · let X := Multiplicative (ZMod 2)
    let M : Subgroup X := ⊤
    have trivial (H : Subgroup X) : H.map (QuotientGroup.mk' M) = ⊥ :=
      (extreme_cases X).2.2.2 _ _
    refine ⟨bot_ne_top, trivial _, trivial _, ?_⟩
    intro inj
    exact bot_ne_top (inj (show ((⊥ : Subgroup X) ⊔ M).map (QuotientGroup.mk' M) =
      (⊤ ⊔ M).map (QuotientGroup.mk' M) by rw [trivial, trivial]))
  · intro z s t M A B V
    have pair (a : DihedralGroup 4) (h : orderOf a = 2) :
        (zpowers a : Set _) = {1, a} := by
      ext x
      simp only [SetLike.mem_coe, mem_zpowers_iff_mem_range_orderOf, h,
        Finset.range_add_one, Finset.range_zero, Finset.image_insert, Finset.image_empty,
        pow_zero, pow_one, Finset.mem_insert, Finset.notMem_empty, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      tauto
    have Z : (M : Set _) = {1, z} := pair z (by rw [orderOf_r]; rfl)
    have S : (A : Set _) = {1, s} := pair s (orderOf_sr _)
    have T : (B : Set _) = {1, t} := pair t (orderOf_sr _)
    have negTwo : -(2 : ZMod 4) = 2 := by decide
    have rotations (i : ZMod 4) : r i * z = z * r i := by
      change r i * r 2 = r 2 * r i
      rw [r_mul_r, r_mul_r, add_comm]
    have reflection : s * z = z * s := by
      change sr (0 : ZMod 4) * r 2 = r 2 * sr 0
      rw [sr_mul_r, r_mul_sr, zero_add, zero_sub, negTwo]
    have comm (a : DihedralGroup 4) : a * z = z * a := by
      cases a with
      | r i => exact rotations i
      | sr i =>
        have word : sr i = s * r i := by
          change sr i = sr 0 * r i
          rw [sr_mul_r, zero_add]
        rw [word, mul_assoc, rotations, ← mul_assoc, reflection, mul_assoc]
    have hn : M.Normal := by
      constructor
      intro x hx g
      change x ∈ (M : Set _) at hx
      rw [Z] at hx
      rcases hx with rfl | hx
      · simp
      · change x = z at hx
        subst x
        rw [show g*z = z*g from comm g, mul_inv_cancel_right]
        exact mem_zpowers _
    refine ⟨hn, ?_⟩
    intro f
    have sz : s*z = t := by
      change sr (0 : ZMod 4) * r 2 = sr 2
      rw [sr_mul_r, zero_add]
    have tz : t*z = s := by
      change sr (2 : ZMod 4) * r 2 = sr 0
      rw [sr_mul_r, ← sub_neg_eq_add, negTwo, sub_self]
    have prod (a : DihedralGroup 4) :
        ({1, a} : Set _) * ({1, z} : Set _) = {1, z, a, a*z} := by
      ext x
      simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨b, hb, c, hc, rfl⟩
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, one_mul _⟩
        · exact ⟨1, Or.inl rfl, z, Or.inr rfl, one_mul _⟩
        · exact ⟨x, Or.inr rfl, 1, Or.inl rfl, mul_one _⟩
        · exact ⟨a, Or.inr rfl, z, Or.inr rfl, rfl⟩
    have pa : (A : Set _) * (M : Set _) = V := by rw [S, Z, prod, sz]
    have pb : (B : Set _) * (M : Set _) = V := by
      rw [T, Z, prod, tz]
      ext x
      simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have diff : A ≠ B := by
      intro eq
      have h : s ∈ (B : Set _) := eq ▸ (show s ∈ A from mem_zpowers _)
      rw [T] at h
      exact (by decide : s ∉ ({1, t} : Set (DihedralGroup 4))) h
    have same : (A ⊔ M).map f = (B ⊔ M).map f :=
      ((image_of_any_subgroup M).2 A B).mpr (pa.trans pb.symm)
    refine ⟨reflection.symm.trans sz, pa, pb, diff, (Nat.card_zpowers _).trans (orderOf_sr _),
      (Nat.card_zpowers _).trans (orderOf_sr _), ?_, ?_,
      ⟨A ⊔ M, (mul_normal A M).trans pa, (formula M A).symm⟩, fun inj => diff (inj same)⟩
    · exact (formula M A).symm.trans (same.trans (formula M B))
    · change f '' (A : Set _) = _
      rw [S, Set.image_insert_eq, Set.image_singleton, map_one]

end Arche.Lessons.Homomorphisms.CorrespondenceByCosets
