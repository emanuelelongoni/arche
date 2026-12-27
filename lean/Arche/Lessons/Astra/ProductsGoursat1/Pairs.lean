import Arche.Lessons.Products.Goursat


namespace Arche.Lessons.Astra.ProductsGoursat1.Pairs

open Arche.Lessons.Products.Goursat
variable {G H : Type*} [Group G] [Group H]

def sizes (L : Subgroup (G × H)) : Prop :=
  Nat.card L = Nat.card (projectionA L) * Nat.card (axisB L) ∧
  Nat.card L = Nat.card (axisA L) * Nat.card (projectionB L)

abbrev matchType (L : Subgroup (G × H)) :=
  (projectionA L ⧸ axisA L) ≃* (projectionB L ⧸ axisB L)

def matched (L : Subgroup (G × H)) (e : matchType L) : Prop :=
  ∀ (a : projectionA L) (b : projectionB L),
    (a.val,b.val) ∈ L ↔ e (QuotientGroup.mk' (axisA L) a) = QuotientGroup.mk' (axisB L) b

lemma samePairs (L : Subgroup (G × H)) : matched L (goursatCosetIsoByPairs L) := by
  intro a b
  have h := (goursatDataByPairs L).mem_subgroup a.val b.val
  rw [subgroupOfGoursatDataByPairs] at h
  rw [h]
  exact ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨a.property,b.property,e⟩⟩

lemma graph (L : Subgroup (G × H)) :
    ((quotientA L).prod (quotientB L)).range =
      (goursatCosetIsoByPairs L).toMonoidHom.graph := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨x,hx⟩
    change (quotientA L x,quotientB L x) = (a,b) at hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    exact goursatCosetIsoByPairs_apply L x
  · intro h
    obtain ⟨x,rfl⟩ := quotientA_surjective L a
    exact ⟨x,Prod.ext rfl ((goursatCosetIsoByPairs_apply L x).symm.trans h)⟩

lemma quotient_graph (L : Subgroup (G × H)) :
    ∃ f : L →* ((projectionA L ⧸ axisA L) × (projectionB L ⧸ axisB L)),
      (∀ x, f x = (quotientA L x, quotientB L x)) ∧ f.ker = goursatCommonKernel L ∧
      Nonempty ((L ⧸ f.ker) ≃* (goursatCosetIsoByPairs L).toMonoidHom.graph) := by
  let f := (quotientA L).prod (quotientB L)
  refine ⟨f,fun _ => rfl,?_,⟨(QuotientGroup.quotientKerEquivRange f).trans
    (MulEquiv.subgroupCongr (graph L))⟩⟩
  ext x
  change (quotientA L x,quotientB L x) = (1,1) ↔ _
  rw [Prod.mk.injEq,quotientA_eq_one_iff,quotientB_eq_one_iff,goursatCommonKernel_mk]

abbrev axes (L : Subgroup (G × H)) := (ambientAxisA L).prod (ambientAxisB L)

lemma contains (L : Subgroup (G × H)) : axes L ≤ L := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  have h := L.mul_mem (show (a,1) ∈ L from ha) (show (1,b) ∈ L from hb)
  simpa only [Prod.mul_def,mul_one,one_mul] using h

lemma cosets (L : Subgroup (G × H)) :
    (L : Set (G × H)) = ⋃ x ∈ (L : Set (G × H)), (x * ·) '' (axes L : Set (G × H)) := by
  ext y
  rw [Set.mem_iUnion₂]
  refine ⟨fun hy => ⟨y,hy,1,(axes L).one_mem,mul_one _⟩,?_⟩
  rintro ⟨x,hx,z,hz,rfl⟩
  exact L.mul_mem hx (contains L hz)

abbrev C2 := Multiplicative (ZMod 2)
def separateSections : Prop :=
  (⊥ : Subgroup C2) ≠ ⊤ ∧
  Subsingleton (↥(⊥ : Subgroup C2) ⧸ (⊤ : Subgroup ↥(⊥ : Subgroup C2))) ∧
  Subsingleton (↥(⊤ : Subgroup C2) ⧸ (⊤ : Subgroup ↥(⊤ : Subgroup C2)))

theorem pairs :
    (∀ L : Subgroup (G × H),
      (axisA L).Normal ∧ (axisB L).Normal ∧
      (∀ f : (projectionA L ⧸ axisA L) → (projectionB L ⧸ axisB L),
        (∀ x : L, f (quotientA L x) = quotientB L x) ↔ f = ⇑(goursatCosetIsoByPairs L)) ∧
      matched L (goursatCosetIsoByPairs L) ∧ (goursatDataByPairs L).subgroup = L ∧
      (Finite G → Finite H → sizes L) ∧ axes L ≤ L ∧
      (L : Set (G × H)) = ⋃ x ∈ (L : Set (G × H)), (x * ·) '' (axes L : Set (G × H)) ∧
      (∃ f : L →* ((projectionA L ⧸ axisA L) × (projectionB L ⧸ axisB L)),
        (∀ x, f x = (quotientA L x, quotientB L x)) ∧ f.ker = goursatCommonKernel L ∧
        Nonempty ((L ⧸ f.ker) ≃* (goursatCosetIsoByPairs L).toMonoidHom.graph)) ∧
      (L = (projectionA L).prod (projectionB L) ↔ (projectionA L).prod (⊥ : Subgroup H) ≤ L) ∧
      (L = (projectionA L).prod (projectionB L) ↔ (⊥ : Subgroup G).prod (projectionB L) ≤ L)) ∧
    (∀ Q : GoursatData G H,
      (∀ a b, (a,b) ∈ Q.subgroup ↔ ∃ (ha : a ∈ Q.A) (hb : b ∈ Q.B),
        Q.theta (QuotientGroup.mk' Q.A0 ⟨a,ha⟩) = QuotientGroup.mk' Q.B0 ⟨b,hb⟩) ∧
      projectionA Q.subgroup = Q.A ∧ projectionB Q.subgroup = Q.B ∧
      (∀ a : Q.A, (a.val,1) ∈ Q.subgroup ↔ a ∈ Q.A0) ∧
      (∀ b : Q.B, (1,b.val) ∈ Q.subgroup ↔ b ∈ Q.B0) ∧
      goursatDataByPairs Q.subgroup = Q) ∧
    Function.Bijective (goursatDataByPairs (G := G) (H := H)) ∧ separateSections := by
  refine ⟨fun L => ⟨inferInstance,inferInstance,?_,samePairs L,subgroupOfGoursatDataByPairs L,
    fun _ _ => goursatOrderByProjectionFibres L,contains L,cosets L,quotient_graph L,
    goursatEx06ProductIffContainsFirstAxis L,goursatEx06ProductIffContainsSecondAxis L⟩,
    fun Q => ⟨Q.mem_subgroup,Q.projectsToA,Q.projectsToB,Q.axisFirstMembership,
      Q.axisSecondMembership,goursatByPairs.apply_symm_apply Q⟩,
    (goursatByPairs (G := G) (H := H)).bijective,bot_ne_top,
    QuotientGroup.subsingleton_iff.mpr rfl,QuotientGroup.subsingleton_iff.mpr rfl⟩
  intro f
  constructor
  · intro hf
    funext a
    obtain ⟨x,rfl⟩ := quotientA_surjective L a
    exact (hf x).trans (goursatCosetIsoByPairs_apply L x).symm
  · rintro rfl
    exact goursatCosetIsoByPairs_apply L

theorem common (L : Subgroup (G × H)) :
    (axisA L).Normal ∧ (axisB L).Normal ∧
    (quotientA L).ker = goursatCommonKernel L ∧ (quotientB L).ker = goursatCommonKernel L ∧
    (∃! e : matchType L, ∀ x : L, e (quotientA L x) = quotientB L x) ∧
    matched L (goursatCosetIsoByCommonKernel L) ∧ (Finite G → Finite H → sizes L) := by
  refine ⟨axisANormalByProjectionOfKernel L,axisBNormalByProjectionOfKernel L,
    goursatQuotientA_commonKernel L,goursatQuotientB_commonKernel L,
    ⟨goursatCosetIsoByCommonKernel L,goursatCosetIsoByCommonKernel_apply L,?_⟩,?_,
    fun _ _ => goursatOrderByCommonQuotient L⟩
  · intro e he
    apply MulEquiv.ext
    intro a
    obtain ⟨x,rfl⟩ := quotientA_surjective L a
    exact (he x).trans (goursatCosetIsoByCommonKernel_apply L x).symm
  · intro a b
    have h : (a,b) ∈ goursatInProjectionProduct L ↔ (a.val,b.val) ∈ L := by
      constructor
      · rintro ⟨x,hx⟩
        change (projectA L x,projectB L x) = (a,b) at hx
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
        exact x.property
      · intro hx
        exact ⟨⟨(a.val,b.val),hx⟩,rfl⟩
    rw [← h,goursatProjectionProductByCorrespondence]
    rfl

end Arche.Lessons.Astra.ProductsGoursat1.Pairs
