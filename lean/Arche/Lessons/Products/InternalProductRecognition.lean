import Arche.Lessons.Products.InternalDirectProduct

set_option autoImplicit false

namespace Arche.Lessons.Products.InternalProductRecognition

open InternalDirectProduct DirectProduct Subgroup
open scoped Pointwise

universe u v w
variable {G : Type u} [Group G]

/-- grp.products.internal-direct-product.proof-multiplication-map, both directions. -/
theorem product_recognition :
    (∀ (H K : Subgroup G), H.Normal → K.Normal → (H : Set G) * (K : Set G) = Set.univ →
      H ⊓ K = ⊥ → ∃ μ : H × K ≃* G, ∀ h k, μ (h, k) = (h : G) * (k : G)) ∧
    (∀ {A : Type v} {B : Type w} [Group A] [Group B] (θ : A × B ≃* G),
      let H := (firstFactor A B).map θ.toMonoidHom
      let K := (secondFactor A B).map θ.toMonoidHom
      H.Normal ∧ K.Normal ∧ (H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥ ∧
      (∃ α : A ≃* H, ∀ a, (α a : G) = θ (a, 1)) ∧
      (∃ β : B ≃* K, ∀ b, (β b : G) = θ (1, b))) := by
  constructor
  · intro H K hN kN full meet
    have commute := normalFactorsCommuteByCommutator H K meet
    have homomorphism : ∃ μ : H × K →* G, ∀ x, μ x = (x.1 : G) * (x.2 : G) :=
      ⟨multiplyFactorsHom H K commute, fun _ => rfl⟩
    obtain ⟨μ, formula⟩ := homomorphism
    have kernel (x : H × K) : x ∈ μ.ker ↔
        ∃ g : ↥(H ⊓ K : Subgroup G), (x.1 : G) = g ∧ (x.2 : G) = (g : G)⁻¹ := by
      rw [MonoidHom.mem_ker, formula]
      exact multiplyFactorsKernelDescription H K commute x
    have trivial_kernel : μ.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨g, hg, kg⟩ := (kernel x).mp hx
      have one : (g : G) = 1 := mem_bot.mp (meet ▸ g.property : (g : G) ∈ (⊥ : Subgroup G))
      rw [one, inv_one] at kg
      exact mem_bot.mpr (Prod.ext (Subtype.ext (hg.trans one)) (Subtype.ext kg))
    have injective := μ.ker_eq_bot_iff.mp trivial_kernel
    have image : Function.Surjective μ := by
      intro g
      obtain ⟨x, hx⟩ := (multiplyFactorsOntoIffProduct H K).mpr full g
      exact ⟨x, (formula x).trans hx⟩
    exact ⟨MulEquiv.ofBijective μ ⟨injective, image⟩, fun h k => formula (h, k)⟩
  · intro A B _ _ θ
    let L := firstFactor A B
    let R := secondFactor A B
    have coordinate_factors : L.Normal ∧ R.Normal ∧
        (L : Set (A × B)) * (R : Set (A × B)) = Set.univ ∧ L ⊓ R = ⊥ := by
      refine ⟨firstFactorNormal, secondFactorNormal, Set.eq_univ_of_forall ?_,
        factorsMeetOnlyInIdentity⟩
      rintro ⟨a, b⟩
      exact ⟨(a, 1), ⟨mem_top _, mem_bot.mpr rfl⟩, (1, b), ⟨mem_bot.mpr rfl, mem_top _⟩,
        (factorsCommuteAndMultiply a b).1⟩
    let f := θ.toMonoidHom
    have transport : (L.map f).Normal ∧ (R.map f).Normal ∧
        (L.map f : Set G) * (R.map f : Set G) = Set.univ ∧ L.map f ⊓ R.map f = ⊥ := by
      obtain ⟨lN, rN, full, meet⟩ := coordinate_factors
      refine ⟨lN.map f θ.surjective, rN.map f θ.surjective, ?_, ?_⟩
      · apply Set.eq_univ_of_forall
        intro g
        obtain ⟨x, rfl⟩ := θ.surjective g
        have hx : x ∈ (L : Set (A × B)) * (R : Set (A × B)) := full ▸ Set.mem_univ _
        obtain ⟨a, ha, b, hb, rfl⟩ := hx
        exact ⟨θ a, ⟨a, ha, rfl⟩, θ b, ⟨b, hb, rfl⟩, (map_mul θ a b).symm⟩
      · rw [← Subgroup.map_inf L R f θ.injective, meet, Subgroup.map_bot]
    obtain ⟨hn, kn, full, meet⟩ := transport
    exact ⟨hn, kn, full, meet,
      ⟨firstFactorIso.trans (L.equivMapOfInjective f θ.injective), fun _ => rfl⟩,
      ⟨secondFactorIso.trans (R.equivMapOfInjective f θ.injective), fun _ => rfl⟩⟩

/-- grp.products.internal-direct-product, the identity isomorphism case. -/
theorem external_is_internal (A : Type v) (B : Type w) [Group A] [Group B] :
    (firstFactor A B).Normal ∧ (secondFactor A B).Normal ∧
    (firstFactor A B : Set (A × B)) * (secondFactor A B : Set (A × B)) = Set.univ ∧
    firstFactor A B ⊓ secondFactor A B = ⊥ := by
  obtain ⟨hn, kn, full, meet, _⟩ := product_recognition.2 (MulEquiv.refl (A × B))
  simpa only [show (MulEquiv.refl (A × B)).toMonoidHom = MonoidHom.id _ from rfl,
    Subgroup.map_id] using And.intro hn (And.intro kn (And.intro full meet))

/-- grp.products.internal-direct-product, final paragraph with ambient subgroup HK. -/
theorem product_of_normal_factors (H K : Subgroup G) [H.Normal] [K.Normal]
    (meet : H ⊓ K = ⊥) :
    ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G) ∧ H ≤ P ∧ K ≤ P ∧
      (H.subgroupOf P).Normal ∧ (K.subgroupOf P).Normal ∧
      (H.subgroupOf P : Set P) * (K.subgroupOf P : Set P) = Set.univ ∧
      H.subgroupOf P ⊓ K.subgroupOf P = ⊥ ∧
      ∃ μ : H × K ≃* P, ∀ h k, (μ (h, k) : G) = (h : G) * (k : G) := by
  let P := H ⊔ K
  have product_set : (P : Set G) = (H : Set G) * (K : Set G) :=
    Set.ext fun _ => mem_sup_of_normal_right
  have hP : H ≤ P := le_sup_left
  have kP : K ≤ P := le_sup_right
  have hn : (H.subgroupOf P).Normal := inferInstance
  have kn : (K.subgroupOf P).Normal := inferInstance
  have inside_meet : H.subgroupOf P ⊓ K.subgroupOf P = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have mem : (x : G) ∈ H ⊓ K := ⟨hx.1, hx.2⟩
    rw [meet] at mem
    exact mem_bot.mpr (Subtype.ext (mem_bot.mp mem))
  have inside_product : (H.subgroupOf P : Set P) * (K.subgroupOf P : Set P) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have mem : (x : G) ∈ (H : Set G) * (K : Set G) := product_set ▸ x.property
    obtain ⟨h, hh, k, hk, eq⟩ := mem
    exact ⟨⟨h, hP hh⟩, hh, ⟨k, kP hk⟩, hk, Subtype.ext eq⟩
  obtain ⟨e, formula⟩ := (product_recognition.{u,u,u} (G := P)).1 _ _ hn kn inside_product inside_meet
  let α := (subgroupOfEquivOfLe hP).symm
  let β := (subgroupOfEquivOfLe kP).symm
  exact ⟨P, product_set, hP, kP, hn, kn, inside_product, inside_meet,
    (α.prodCongr β).trans e, fun h k => congrArg Subtype.val (formula (α h) (β k))⟩

/-- grp.products.internal-direct-product-equivalents.proof-cycle-of-implications. -/
theorem three_descriptions (H K : Subgroup G) :
    List.TFAE [
      H.Normal ∧ K.Normal ∧ (H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥,
      FactorsCommute H K ∧ ∀ g : G, ∃! x : H × K, (x.1 : G) * (x.2 : G) = g,
      ∃ μ : H × K ≃* G, ∀ h k, μ (h, k) = (h : G) * (k : G)] := by
  tfae_have a_to_b : 1 → 2 := by
    rintro ⟨hn, kn, full, meet⟩
    refine ⟨normalFactorsCommuteByCommutator H K meet, ?_⟩
    intro g
    obtain ⟨x, hx⟩ := (multiplyFactorsOntoIffProduct H K).mpr full g
    exact ⟨x, hx, fun y hy => (uniqueRepresentationIffTrivialMeet H K).mpr meet
      (hy.trans hx.symm)⟩
  tfae_have b_to_c : 2 → 3 := by
    rintro ⟨commute, unique⟩
    let μ := multiplyFactorsHom H K commute
    have onto : Function.Surjective μ := fun g => (unique g).exists
    have inj : Function.Injective μ := fun {x y} eq => (unique (μ y)).unique eq rfl
    exact ⟨MulEquiv.ofBijective μ ⟨inj, onto⟩, fun _ _ => rfl⟩
  tfae_have c_to_a : 3 → 1 := by
    rintro ⟨μ, formula⟩
    obtain ⟨hn, kn, meet, full⟩ := recognitionCycleFromMultiplicationIso H K μ formula
    exact ⟨hn, kn, full, meet⟩
  tfae_finish

end Arche.Lessons.Products.InternalProductRecognition
