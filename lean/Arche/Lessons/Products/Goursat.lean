import Mathlib
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Products.ProductHomomorphisms
import Arche.Lessons.Cosets.SubgroupProducts
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Lessons.Homomorphisms.MapsFromCyclic

namespace Arche.Lessons.Products.Goursat

section

section ProductProjections

variable {G H : Type*} [Group G] [Group H]

def projectionA (L : Subgroup (G × H)) : Subgroup G := L.map (MonoidHom.fst G H)

def projectionB (L : Subgroup (G × H)) : Subgroup H := L.map (MonoidHom.snd G H)

def projectA (L : Subgroup (G × H)) : L →* projectionA L := (MonoidHom.fst G H).subgroupMap L

def projectB (L : Subgroup (G × H)) : L →* projectionB L := (MonoidHom.snd G H).subgroupMap L

theorem projectA_surjective (L : Subgroup (G × H)) : Function.Surjective (projectA L) :=
  (MonoidHom.fst G H).subgroupMap_surjective L

theorem projectB_surjective (L : Subgroup (G × H)) : Function.Surjective (projectB L) :=
  (MonoidHom.snd G H).subgroupMap_surjective L

def axisA (L : Subgroup (G × H)) : Subgroup (projectionA L) :=
  L.comap ((MonoidHom.inl G H).comp (projectionA L).subtype)

def axisB (L : Subgroup (G × H)) : Subgroup (projectionB L) :=
  L.comap ((MonoidHom.inr G H).comp (projectionB L).subtype)

theorem axisA_mem (L : Subgroup (G × H)) (a : projectionA L) :
    a ∈ axisA L ↔ (a.val, (1 : H)) ∈ L := Iff.rfl

theorem axisB_mem (L : Subgroup (G × H)) (b : projectionB L) :
    b ∈ axisB L ↔ ((1 : G), b.val) ∈ L := Iff.rfl

/-- Proof A. Choose a paired lift of the conjugating element and conjugate the axis element. -/
instance axisANormalByPairs (L : Subgroup (G × H)) : (axisA L).Normal where
  conj_mem x hx a := by
    obtain ⟨y,hy⟩ := projectA_surjective L a
    have first : y.val.1 = a.val := congrArg Subtype.val hy
    apply (axisA_mem L _).mpr
    have member := L.mul_mem (L.mul_mem y.property ((axisA_mem L x).mp hx)) (L.inv_mem y.property)
    convert member using 1
    apply Prod.ext
    · change a.val * x.val * a.val⁻¹ = y.val.1 * x.val * y.val.1⁻¹
      rw [first]
    · change 1 = y.val.2 * 1 * y.val.2⁻¹
      rw [mul_one, mul_inv_cancel]

instance axisBNormalByPairs (L : Subgroup (G × H)) : (axisB L).Normal where
  conj_mem x hx b := by
    obtain ⟨y,hy⟩ := projectB_surjective L b
    have second : y.val.2 = b.val := congrArg Subtype.val hy
    apply (axisB_mem L _).mpr
    have member := L.mul_mem (L.mul_mem y.property ((axisB_mem L x).mp hx)) (L.inv_mem y.property)
    convert member using 1
    apply Prod.ext
    · change 1 = y.val.1 * 1 * y.val.1⁻¹
      rw [mul_one, mul_inv_cancel]
    · change b.val * x.val * b.val⁻¹ = y.val.2 * x.val * y.val.2⁻¹
      rw [second]

structure GoursatData (G H : Type*) [Group G] [Group H] where
  A : Subgroup G
  B : Subgroup H
  A0 : Subgroup A
  B0 : Subgroup B
  normalA : A0.Normal
  normalB : B0.Normal
  theta : let _ := normalA; let _ := normalB; A ⧸ A0 ≃* B ⧸ B0

instance (Q : GoursatData G H) : Q.A0.Normal := Q.normalA
instance (Q : GoursatData G H) : Q.B0.Normal := Q.normalB

def GoursatData.pairSubgroup (Q : GoursatData G H) : Subgroup (Q.A × Q.B) where
  carrier := {p | Q.theta (QuotientGroup.mk' Q.A0 p.1) = QuotientGroup.mk' Q.B0 p.2}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change Q.theta (QuotientGroup.mk' Q.A0 x.1) = QuotientGroup.mk' Q.B0 x.2 at hx
    change Q.theta (QuotientGroup.mk' Q.A0 y.1) = QuotientGroup.mk' Q.B0 y.2 at hy
    change Q.theta (QuotientGroup.mk' Q.A0 (x.1 * y.1)) = QuotientGroup.mk' Q.B0 (x.2 * y.2)
    rw [map_mul, map_mul, map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change Q.theta (QuotientGroup.mk' Q.A0 x.1) = QuotientGroup.mk' Q.B0 x.2 at hx
    change Q.theta (QuotientGroup.mk' Q.A0 x.1⁻¹) = QuotientGroup.mk' Q.B0 x.2⁻¹
    rw [map_inv, map_inv, map_inv, hx]

def GoursatData.subgroup (Q : GoursatData G H) : Subgroup (G × H) :=
  Q.pairSubgroup.map (Q.A.subtype.prodMap Q.B.subtype)

theorem GoursatData.mem_subgroup (Q : GoursatData G H) (a : G) (b : H) :
    (a,b) ∈ Q.subgroup ↔ ∃ (ha : a ∈ Q.A) (hb : b ∈ Q.B),
      Q.theta (QuotientGroup.mk' Q.A0 ⟨a,ha⟩) = QuotientGroup.mk' Q.B0 ⟨b,hb⟩ := by
  constructor
  · rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩, matchCosets, pairEq⟩
    change (x,y) = (a,b) at pairEq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pairEq
    exact ⟨hx,hy,matchCosets⟩
  · rintro ⟨ha,hb,h⟩
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩), h, rfl⟩

end ProductProjections

end

section

section ExplicitPairs

variable {G H : Type*} [Group G] [Group H]

def quotientA (L : Subgroup (G × H)) : L →* (projectionA L ⧸ axisA L) :=
  (QuotientGroup.mk' (axisA L)).comp (projectA L)

def quotientB (L : Subgroup (G × H)) : L →* (projectionB L ⧸ axisB L) :=
  (QuotientGroup.mk' (axisB L)).comp (projectB L)

theorem quotientA_surjective (L : Subgroup (G × H)) : Function.Surjective (quotientA L) :=
  (QuotientGroup.mk'_surjective _).comp (projectA_surjective L)

theorem quotientB_surjective (L : Subgroup (G × H)) : Function.Surjective (quotientB L) :=
  (QuotientGroup.mk'_surjective _).comp (projectB_surjective L)

theorem quotientA_eq_one_iff (L : Subgroup (G × H)) (x : L) :
    quotientA L x = 1 ↔ (x.val.1, (1 : H)) ∈ L := by
  change (QuotientGroup.mk' (axisA L)) (projectA L x) = 1 ↔ _
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  rfl

theorem quotientB_eq_one_iff (L : Subgroup (G × H)) (x : L) :
    quotientB L x = 1 ↔ ((1 : G), x.val.2) ∈ L := by
  change (QuotientGroup.mk' (axisB L)) (projectB L x) = 1 ↔ _
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  rfl

theorem sameCosetExactlyWhenOtherSame (L : Subgroup (G × H)) (x y : L) :
    quotientA L x = quotientA L y ↔ quotientB L x = quotientB L y := by
  have a : quotientA L x = quotientA L y ↔ quotientA L (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one]
  have b : quotientB L x = quotientB L y ↔ quotientB L (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one]
  rw [a, b, quotientA_eq_one_iff, quotientB_eq_one_iff]
  let z := x⁻¹ * y
  change (z.val.1, (1 : H)) ∈ L ↔ ((1 : G), z.val.2) ∈ L
  constructor
  · intro h
    have strip := L.mul_mem (L.inv_mem h) z.property
    rwa [show (z.val.1, (1 : H))⁻¹ * z.val = ((1 : G), z.val.2) by
      exact Prod.ext (inv_mul_cancel _) (by simp)] at strip
  · intro h
    have strip := L.mul_mem (L.inv_mem h) z.property
    rwa [show ((1 : G), z.val.2)⁻¹ * z.val = (z.val.1, (1 : H)) by
      exact Prod.ext (by simp) (inv_mul_cancel _)] at strip

private noncomputable def matchedCosetFunction (L : Subgroup (G × H)) :
    (projectionA L ⧸ axisA L) → (projectionB L ⧸ axisB L) :=
  fun a => quotientB L ((quotientA_surjective L) a).choose

theorem matchedCosetFunctionOnPair (L : Subgroup (G × H)) (x : L) :
    matchedCosetFunction L (quotientA L x) = quotientB L x :=
  (sameCosetExactlyWhenOtherSame L _ x).mp ((quotientA_surjective L) _).choose_spec

/-- Proof A. Choose a paired representative of a coset and check its value is independent. -/
noncomputable def goursatCosetIsoByPairs (L : Subgroup (G × H)) :
    (projectionA L ⧸ axisA L) ≃* (projectionB L ⧸ axisB L) := by
  let f : (projectionA L ⧸ axisA L) →* (projectionB L ⧸ axisB L) :=
    { toFun := matchedCosetFunction L
      map_one' := by
        simpa only [map_one] using matchedCosetFunctionOnPair L 1
      map_mul' := by
        intro a b
        obtain ⟨x, rfl⟩ := quotientA_surjective L a
        obtain ⟨y, rfl⟩ := quotientA_surjective L b
        rw [← map_mul, matchedCosetFunctionOnPair, map_mul, matchedCosetFunctionOnPair,
          matchedCosetFunctionOnPair] }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨x, rfl⟩ := quotientA_surjective L a
    obtain ⟨y, rfl⟩ := quotientA_surjective L b
    change matchedCosetFunction L (quotientA L x) = matchedCosetFunction L (quotientA L y) at h
    rw [matchedCosetFunctionOnPair, matchedCosetFunctionOnPair] at h
    exact (sameCosetExactlyWhenOtherSame L x y).mpr h
  · intro b
    obtain ⟨x, rfl⟩ := quotientB_surjective L b
    exact ⟨quotientA L x, matchedCosetFunctionOnPair L x⟩

theorem goursatCosetIsoByPairs_apply (L : Subgroup (G × H)) (x : L) :
    goursatCosetIsoByPairs L (quotientA L x) = quotientB L x :=
  matchedCosetFunctionOnPair L x

theorem matchingCosetIsoUnique (L : Subgroup (G × H))
    (e : (projectionA L ⧸ axisA L) ≃* (projectionB L ⧸ axisB L))
    (h : ∀ x : L, e (quotientA L x) = quotientB L x) : e = goursatCosetIsoByPairs L := by
  apply MulEquiv.ext
  intro a
  obtain ⟨x, rfl⟩ := quotientA_surjective L a
  exact (h x).trans (goursatCosetIsoByPairs_apply L x).symm

noncomputable def goursatDataByPairs (L : Subgroup (G × H)) : GoursatData G H where
  A := projectionA L
  B := projectionB L
  A0 := axisA L
  B0 := axisB L
  normalA := inferInstance
  normalB := inferInstance
  theta := goursatCosetIsoByPairs L

theorem subgroupOfGoursatDataByPairs (L : Subgroup (G × H)) :
    (goursatDataByPairs L).subgroup = L := by
  ext ⟨a,b⟩
  rw [(goursatDataByPairs L).mem_subgroup]
  change (∃ (ha : a ∈ projectionA L) (hb : b ∈ projectionB L),
    goursatCosetIsoByPairs L (QuotientGroup.mk' (axisA L) ⟨a,ha⟩) =
      QuotientGroup.mk' (axisB L) ⟨b,hb⟩) ↔ _
  constructor
  · rintro ⟨ha,hb,matchCosets⟩
    obtain ⟨z, hz⟩ := projectA_surjective L ⟨a,ha⟩
    have zA : z.val.1 = a := congrArg Subtype.val hz
    have same : QuotientGroup.mk' (axisB L) (projectB L z) =
        QuotientGroup.mk' (axisB L) ⟨b,hb⟩ := by
      have h := goursatCosetIsoByPairs_apply L z
      change goursatCosetIsoByPairs L (QuotientGroup.mk' (axisA L) (projectA L z)) = _ at h
      rw [hz] at h
      exact h.symm.trans matchCosets
    let d : projectionB L := (projectB L z)⁻¹ * ⟨b,hb⟩
    have hd : d ∈ axisB L := by
      rw [← QuotientGroup.ker_mk' (axisB L)]
      change QuotientGroup.mk' (axisB L) ((projectB L z)⁻¹ * ⟨b,hb⟩) = 1
      rw [map_mul, map_inv, same, inv_mul_cancel]
    have close := L.mul_mem z.property ((axisB_mem L d).mp hd)
    rwa [show z.val * ((1 : G), d.val) = (a,b) by
      exact Prod.ext ((mul_one z.val.1).trans zA) (by change z.val.2 * (z.val.2⁻¹ * b) = b; group)] at close
  · intro h
    let z : L := ⟨(a,b),h⟩
    exact ⟨(projectA L z).property, (projectB L z).property, goursatCosetIsoByPairs_apply L z⟩


theorem GoursatData.projectsToA (Q : GoursatData G H) : projectionA Q.subgroup = Q.A := by
  ext a
  change (∃ x ∈ Q.subgroup, x.1 = a) ↔ a ∈ Q.A
  constructor
  · rintro ⟨⟨a,b⟩, hx, rfl⟩
    exact ((Q.mem_subgroup a b).mp hx).choose
  · intro ha
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective Q.B0 (Q.theta (QuotientGroup.mk' Q.A0 ⟨a,ha⟩))
    exact ⟨(a,b.val), (Q.mem_subgroup _ _).mpr ⟨ha,b.property,hb.symm⟩, rfl⟩

theorem GoursatData.projectsToB (Q : GoursatData G H) : projectionB Q.subgroup = Q.B := by
  ext b
  change (∃ x ∈ Q.subgroup, x.2 = b) ↔ b ∈ Q.B
  constructor
  · rintro ⟨⟨a,b⟩, hx, rfl⟩
    exact ((Q.mem_subgroup a b).mp hx).choose_spec.choose
  · intro hb
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective Q.A0 (Q.theta.symm (QuotientGroup.mk' Q.B0 ⟨b,hb⟩))
    have equality := (congrArg Q.theta ha).trans (Q.theta.apply_symm_apply _)
    exact ⟨(a.val,b), (Q.mem_subgroup _ _).mpr ⟨a.property,hb,equality⟩,rfl⟩

theorem GoursatData.axisFirstMembership (Q : GoursatData G H) (a : Q.A) :
    (a.val, (1 : H)) ∈ Q.subgroup ↔ a ∈ Q.A0 := by
  rw [Q.mem_subgroup]
  constructor
  · rintro ⟨ha,hb,h⟩
    change Q.theta (QuotientGroup.mk' Q.A0 a) = QuotientGroup.mk' Q.B0 1 at h
    rw [map_one, ← Q.theta.map_one, Q.theta.injective.eq_iff,
      ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h
    exact h
  · intro h
    refine ⟨a.property,Q.B.one_mem,?_⟩
    change Q.theta (QuotientGroup.mk' Q.A0 a) = QuotientGroup.mk' Q.B0 1
    have ker : (QuotientGroup.mk' Q.A0) a = 1 := by
      rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [ker, map_one, map_one]

theorem GoursatData.axisSecondMembership (Q : GoursatData G H) (b : Q.B) :
    ((1 : G), b.val) ∈ Q.subgroup ↔ b ∈ Q.B0 := by
  rw [Q.mem_subgroup]
  constructor
  · rintro ⟨ha,hb,h⟩
    change Q.theta (QuotientGroup.mk' Q.A0 1) = QuotientGroup.mk' Q.B0 b at h
    rw [map_one, map_one, eq_comm, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h
    exact h
  · intro h
    refine ⟨Q.A.one_mem,b.property,?_⟩
    change Q.theta (QuotientGroup.mk' Q.A0 1) = QuotientGroup.mk' Q.B0 b
    have ker : (QuotientGroup.mk' Q.B0) b = 1 := by
      rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rw [ker, map_one, map_one]

/-- Recover both projections, both axis subgroups, and then the original quotient map. -/
theorem GoursatData.subgroup_injective : Function.Injective (GoursatData.subgroup (G := G) (H := H)) := by
  intro Q P eq
  have hA := Q.projectsToA.symm.trans ((congrArg projectionA eq).trans P.projectsToA)
  have hB := Q.projectsToB.symm.trans ((congrArg projectionB eq).trans P.projectsToB)
  rcases Q with ⟨A,B,A0,B0,nA,nB,θ⟩
  rcases P with ⟨A',B',A0',B0',nA',nB',θ'⟩
  change A = A' at hA
  change B = B' at hB
  subst A'
  subst B'
  have firstAxis : A0 = A0' := by
    ext a
    exact (GoursatData.axisFirstMembership ⟨A,B,A0,B0,nA,nB,θ⟩ a).symm.trans
      ((SetLike.ext_iff.mp eq ((a : G),1)).trans
        (GoursatData.axisFirstMembership ⟨A,B,A0',B0',nA',nB',θ'⟩ a))
  have secondAxis : B0 = B0' := by
    ext b
    exact (GoursatData.axisSecondMembership ⟨A,B,A0,B0,nA,nB,θ⟩ b).symm.trans
      ((SetLike.ext_iff.mp eq (1,(b : H))).trans
        (GoursatData.axisSecondMembership ⟨A,B,A0',B0',nA',nB',θ'⟩ b))
  subst A0'
  subst B0'
  let _ := nA
  let _ := nB
  have cosets : θ = θ' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective A0 x
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective B0 (θ (QuotientGroup.mk' A0 a))
    have member := (GoursatData.mem_subgroup ⟨A,B,A0,B0,nA,nB,θ⟩ a.val b.val).mpr
      ⟨a.property,b.property,hb.symm⟩
    have same := (GoursatData.mem_subgroup ⟨A,B,A0,B0,nA',nB',θ'⟩ a.val b.val).mp
      ((SetLike.ext_iff.mp eq (a.val,b.val)).mp member)
    exact hb.symm.trans same.choose_spec.choose_spec.symm
  subst θ'
  rfl

noncomputable def goursatByPairs : Subgroup (G × H) ≃ GoursatData G H where
  toFun := goursatDataByPairs
  invFun := GoursatData.subgroup
  left_inv := subgroupOfGoursatDataByPairs
  right_inv Q := GoursatData.subgroup_injective (subgroupOfGoursatDataByPairs Q.subgroup)

end ExplicitPairs

end

section

open scoped BigOperators

section CommonKernel

variable {G H : Type*} [Group G] [Group H]

private def placeAxisA (L : Subgroup (G × H)) : axisA L →* L where
  toFun x := ⟨(x.val.val,1),(axisA_mem L x.val).mp x.property⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (one_mul 1).symm)

private def placeAxisB (L : Subgroup (G × H)) : axisB L →* L where
  toFun x := ⟨(1,x.val.val),(axisB_mem L x.val).mp x.property⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul 1).symm rfl)

theorem projectAKernelIsOtherAxis (L : Subgroup (G × H)) :
    (projectA L).ker = (placeAxisB L).range := by
  ext x
  constructor
  · intro hx
    have fst : x.val.1 = (1 : G) := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have mem : (1,x.val.2) ∈ L := by simpa only [← fst] using x.property
    exact ⟨⟨projectB L x, mem⟩, Subtype.ext (Prod.ext fst.symm rfl)⟩
  · rintro ⟨y,rfl⟩
    exact MonoidHom.mem_ker.mpr (Subtype.ext rfl)

theorem projectBKernelIsOtherAxis (L : Subgroup (G × H)) :
    (projectB L).ker = (placeAxisA L).range := by
  ext x
  constructor
  · intro hx
    have snd : x.val.2 = (1 : H) := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have mem : (x.val.1,1) ∈ L := by simpa only [← snd] using x.property
    exact ⟨⟨projectA L x, mem⟩, Subtype.ext (Prod.ext rfl snd.symm)⟩
  · rintro ⟨y,rfl⟩
    exact MonoidHom.mem_ker.mpr (Subtype.ext rfl)

theorem axisANormalByProjectionOfKernel (L : Subgroup (G × H)) : (axisA L).Normal := by
  have eq : ((projectB L).ker.map (projectA L)) = axisA L := by
    rw [projectBKernelIsOtherAxis, ← MonoidHom.range_comp]
    ext a
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro ha
      exact ⟨⟨a,ha⟩, Subtype.ext rfl⟩
  rw [← eq]
  exact Subgroup.Normal.map inferInstance _ (projectA_surjective L)

theorem axisBNormalByProjectionOfKernel (L : Subgroup (G × H)) : (axisB L).Normal := by
  have eq : ((projectA L).ker.map (projectB L)) = axisB L := by
    rw [projectAKernelIsOtherAxis, ← MonoidHom.range_comp]
    ext b
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hb
      exact ⟨⟨b,hb⟩, Subtype.ext rfl⟩
  rw [← eq]
  exact Subgroup.Normal.map inferInstance _ (projectB_surjective L)

def goursatCommonKernel (L : Subgroup (G × H)) : Subgroup L :=
  ((axisA L).prod (axisB L)).comap ((projectA L).prod (projectB L))

theorem goursatCommonKernel_mk (L : Subgroup (G × H)) (x : L) :
    x ∈ goursatCommonKernel L ↔ (x.val.1,1) ∈ L ∧ (1,x.val.2) ∈ L := Iff.rfl

theorem goursatQuotientA_commonKernel (L : Subgroup (G × H)) :
    (quotientA L).ker = goursatCommonKernel L := by
  ext x
  rw [MonoidHom.mem_ker, quotientA_eq_one_iff, goursatCommonKernel_mk]
  constructor
  · intro h
    have strip := L.mul_mem (L.inv_mem h) x.property
    have hp : (x.val.1,(1 : H))⁻¹ * x.val = ((1 : G),x.val.2) :=
      Prod.ext (inv_mul_cancel _) (by simp)
    exact ⟨h,hp ▸ strip⟩
  · exact And.left

theorem goursatQuotientB_commonKernel (L : Subgroup (G × H)) :
    (quotientB L).ker = goursatCommonKernel L := by
  ext x
  rw [MonoidHom.mem_ker, quotientB_eq_one_iff, goursatCommonKernel_mk]
  constructor
  · intro h
    have strip := L.mul_mem (L.inv_mem h) x.property
    have hp : ((1 : G),x.val.2)⁻¹ * x.val = (x.val.1,(1 : H)) :=
      Prod.ext (by simp) (inv_mul_cancel _)
    exact ⟨hp ▸ strip,h⟩
  · exact And.right

theorem goursatQuotientSameKernel (L : Subgroup (G × H)) : (quotientA L).ker = (quotientB L).ker :=
  (goursatQuotientA_commonKernel L).trans (goursatQuotientB_commonKernel L).symm

/-- Proof B. Both maps descend to the same quotient of L, using the first isomorphism theorem. -/
noncomputable def goursatCosetIsoByCommonKernel (L : Subgroup (G × H)) :
    (projectionA L ⧸ axisA L) ≃* (projectionB L ⧸ axisB L) :=
  ((QuotientGroup.quotientKerEquivOfSurjective (quotientA L) (quotientA_surjective L)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq (goursatQuotientSameKernel L))).trans
      (QuotientGroup.quotientKerEquivOfSurjective (quotientB L) (quotientB_surjective L))

theorem goursatCosetIsoByCommonKernel_apply (L : Subgroup (G × H)) (x : L) :
    goursatCosetIsoByCommonKernel L (quotientA L x) = quotientB L x := by
  change (QuotientGroup.quotientKerEquivOfSurjective (quotientB L) (quotientB_surjective L))
    (QuotientGroup.quotientMulEquivOfEq (goursatQuotientSameKernel L)
      ((QuotientGroup.quotientKerEquivOfSurjective (quotientA L) (quotientA_surjective L)).symm
        (quotientA L x))) = _
  have applyA : (QuotientGroup.quotientKerEquivOfSurjective (quotientA L) (quotientA_surjective L))
      (QuotientGroup.mk x) = quotientA L x := rfl
  rw [← applyA, MulEquiv.symm_apply_apply]
  rfl

theorem goursatCosetProofsAgree (L : Subgroup (G × H)) :
    goursatCosetIsoByCommonKernel L = goursatCosetIsoByPairs L :=
  matchingCosetIsoUnique L _ (goursatCosetIsoByCommonKernel_apply L)

def goursatInProjectionProduct (L : Subgroup (G × H)) :
    Subgroup (projectionA L × projectionB L) := ((projectA L).prod (projectB L)).range

def goursatQuotientPair (L : Subgroup (G × H)) :
    projectionA L × projectionB L →* (projectionA L ⧸ axisA L) × (projectionB L ⧸ axisB L) :=
  (QuotientGroup.mk' (axisA L)).prodMap (QuotientGroup.mk' (axisB L))

theorem goursatProjectionProductByCorrespondence (L : Subgroup (G × H)) :
    goursatInProjectionProduct L =
      (goursatCosetIsoByCommonKernel L).toMonoidHom.graph.comap (goursatQuotientPair L) := by
  have ker : (goursatQuotientPair L).ker ≤ goursatInProjectionProduct L := by
    rintro ⟨a,b⟩ h
    have a0 : a ∈ axisA L := by
      rw [← QuotientGroup.ker_mk' (axisA L)]
      exact MonoidHom.mem_ker.mpr (congrArg Prod.fst (MonoidHom.mem_ker.mp h))
    have b0 : b ∈ axisB L := by
      rw [← QuotientGroup.ker_mk' (axisB L)]
      exact MonoidHom.mem_ker.mpr (congrArg Prod.snd (MonoidHom.mem_ker.mp h))
    have mem := L.mul_mem ((axisA_mem L a).mp a0) ((axisB_mem L b).mp b0)
    refine ⟨⟨(a.val,b.val), ?_⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)⟩
    simpa only [Prod.mul_def, mul_one, one_mul] using mem
  have image : (goursatInProjectionProduct L).map (goursatQuotientPair L) =
      (goursatCosetIsoByCommonKernel L).toMonoidHom.graph := by
    ext ⟨a,b⟩
    constructor
    · rintro ⟨_,⟨x,rfl⟩,eq⟩
      change (quotientA L x, quotientB L x) = (a,b) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact goursatCosetIsoByCommonKernel_apply L x
    · intro h
      obtain ⟨x,hx⟩ := quotientA_surjective L a
      have hy : quotientB L x = b := by
        rw [← goursatCosetIsoByCommonKernel_apply L x, hx]
        exact h
      exact ⟨(projectA L x, projectB L x), Set.mem_range_self x, Prod.ext hx hy⟩
  rw [← image, Subgroup.comap_map_eq_self ker]


private noncomputable def axisAEquivProjectBKernel (L : Subgroup (G × H)) :
    axisA L ≃* (projectB L).ker :=
  (MonoidHom.ofInjective (f := placeAxisA L) (fun x y eq => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : L => z.val.1) eq)).trans
      (MulEquiv.subgroupCongr (projectBKernelIsOtherAxis L).symm)

private noncomputable def axisBEquivProjectAKernel (L : Subgroup (G × H)) :
    axisB L ≃* (projectA L).ker :=
  (MonoidHom.ofInjective (f := placeAxisB L) (fun x y eq => by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : L => z.val.2) eq)).trans
      (MulEquiv.subgroupCongr (projectAKernelIsOtherAxis L).symm)

private def fibreEquivKernelAt {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (x : X) :
    {z : X // f z = f x} ≃ f.ker where
  toFun z := ⟨x⁻¹ * z, MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, z.property, inv_mul_cancel])⟩
  invFun z := ⟨x * z, by rw [map_mul, MonoidHom.mem_ker.mp z.property, mul_one]⟩
  left_inv z := Subtype.ext (mul_inv_cancel_left x z)
  right_inv z := Subtype.ext (inv_mul_cancel_left x z)

private theorem monoidHomCardByCountingFibres {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (f : X →* Y) (surj : Function.Surjective f) :
    Nat.card X = Nat.card Y * Nat.card f.ker := by
  classical
  let : Fintype Y := Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  have each (y : Y) : Nat.card {x : X // f x = y} = Nat.card f.ker := by
    obtain ⟨x,rfl⟩ := surj y
    exact Nat.card_congr (fibreEquivKernelAt f x)
  simp_rw [each]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card (α := Y)]
  rfl

theorem goursatOrderByProjectionFibres [Finite G] [Finite H] (L : Subgroup (G × H)) :
    Nat.card L = Nat.card (projectionA L) * Nat.card (axisB L) ∧
      Nat.card L = Nat.card (axisA L) * Nat.card (projectionB L) := by
  constructor
  · rw [monoidHomCardByCountingFibres (projectA L) (projectA_surjective L),
      Nat.card_congr (axisBEquivProjectAKernel L).symm.toEquiv]
  · rw [monoidHomCardByCountingFibres (projectB L) (projectB_surjective L),
      Nat.card_congr (axisAEquivProjectBKernel L).symm.toEquiv, mul_comm]

def commonKernelIsoOfAxisProduct (L : Subgroup (G × H)) :
    goursatCommonKernel L ≃* axisA L × axisB L where
  toFun x := (⟨projectA L x.val,x.property.1⟩,⟨projectB L x.val,x.property.2⟩)
  invFun x :=
    let z := placeAxisA L x.1 * placeAxisB L x.2
    ⟨z, (goursatCommonKernel_mk L z).mpr ⟨by
          change (x.1.val.val * 1, (1 : H)) ∈ L
          simpa only [mul_one] using (axisA_mem L x.1.val).mp x.1.property,
        by
          change ((1 : G), 1 * x.2.val.val) ∈ L
          simpa only [one_mul] using (axisB_mem L x.2.val).mp x.2.property⟩⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext (mul_one _) (one_mul _)))
  right_inv x :=
    Prod.ext (Subtype.ext (Subtype.ext (mul_one _))) (Subtype.ext (Subtype.ext (one_mul _)))
  map_mul' _ _ := rfl

theorem goursatOrderByCommonQuotient [Finite G] [Finite H] (L : Subgroup (G × H)) :
    Nat.card L = Nat.card (projectionA L) * Nat.card (axisB L) ∧
      Nat.card L = Nat.card (axisA L) * Nat.card (projectionB L) := by
  have cardKer := Nat.card_congr (commonKernelIsoOfAxisProduct L).toEquiv
  rw [Nat.card_prod] at cardKer
  have cardA := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (quotientA L) (quotientA_surjective L)).toEquiv
  have cardB := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (quotientB L) (quotientB_surjective L)).toEquiv
  have orderA := (quotientA L).ker.card_mul_index
  rw [(quotientA L).ker.index_eq_card, cardA, goursatQuotientA_commonKernel, cardKer] at orderA
  have orderB := (quotientB L).ker.card_mul_index
  rw [(quotientB L).ker.index_eq_card, cardB, goursatQuotientB_commonKernel, cardKer] at orderB
  have a := (axisA L).card_mul_index
  have b := (axisB L).card_mul_index
  rw [(axisA L).index_eq_card] at a
  rw [(axisB L).index_eq_card] at b
  constructor
  · calc
      Nat.card L = (Nat.card (axisA L) * Nat.card (axisB L)) * Nat.card (projectionA L ⧸ axisA L) := orderA.symm
      _ = (Nat.card (axisA L) * Nat.card (projectionA L ⧸ axisA L)) * Nat.card (axisB L) := by ac_rfl
      _ = _ := congrArg (· * Nat.card (axisB L)) a
  · calc
      Nat.card L = (Nat.card (axisA L) * Nat.card (axisB L)) * Nat.card (projectionB L ⧸ axisB L) := orderB.symm
      _ = Nat.card (axisA L) * (Nat.card (axisB L) * Nat.card (projectionB L ⧸ axisB L)) := by rw [mul_assoc]
      _ = _ := congrArg (Nat.card (axisA L) * ·) b

end CommonKernel


def orderedNaturalPairs : AddSubmonoid (ℕ × ℕ) where
  carrier := {x | x.1 ≤ x.2}
  zero_mem' := by change (0 : ℕ) ≤ 0; exact le_rfl
  add_mem' {x y} hx hy := Nat.add_le_add (show x.1 ≤ x.2 from hx) (show y.1 ≤ y.2 from hy)

theorem orderedNaturalPairsAreSubdirect :
    Function.Surjective (fun x : orderedNaturalPairs => x.val.1) ∧
      Function.Surjective (fun x : orderedNaturalPairs => x.val.2) :=
  ⟨fun n => ⟨⟨(n,n),by change n ≤ n; exact le_rfl⟩,rfl⟩, fun n => ⟨⟨(n,n),by change n ≤ n; exact le_rfl⟩,rfl⟩⟩

theorem orderedNaturalPairsAreNotAQuotientGraph {A B : Type*}
    (a : ℕ → A) (b : ℕ → B) (e : A ≃ B) :
    ¬ ∀ i j, (i,j) ∈ orderedNaturalPairs ↔ e (a i) = b j := by
  intro h
  have zero := (h 0 0).mp (by change (0 : ℕ) ≤ 0; decide)
  have matchZeroOne := (h 0 1).mp (by change (0 : ℕ) ≤ 1; decide)
  have one := (h 1 1).mp (by change (1 : ℕ) ≤ 1; decide)
  exact (by decide : ¬ 1 ≤ 0) (by
    have impossible := (h 1 0).mpr (one.trans (matchZeroOne.symm.trans zero))
    exact impossible)

end

section

section FibreProducts

variable {G H Q : Type*} [Group G] [Group H] [Group Q]

def goursatFibreProduct (a : G →* Q) (b : H →* Q) : Subgroup (G × H) where
  carrier := {x | a x.1 = b x.2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change a x.1 = b x.2 at hx
    change a y.1 = b y.2 at hy
    change a (x.1 * y.1) = b (x.2 * y.2)
    rw [map_mul, map_mul, hx, hy]
  inv_mem' {x} hx := by
    change a x.1 = b x.2 at hx
    change a x.1⁻¹ = b x.2⁻¹
    rw [map_inv, map_inv, hx]

def GoursatSubdirect (L : Subgroup (G × H)) : Prop :=
  Function.Surjective (fun x : L => x.val.1) ∧ Function.Surjective (fun x : L => x.val.2)

def ambientAxisA (L : Subgroup (G × H)) : Subgroup G := L.comap (MonoidHom.inl G H)

def ambientAxisB (L : Subgroup (G × H)) : Subgroup H := L.comap (MonoidHom.inr G H)

theorem fibreProductSubdirect (a : G →* Q) (b : H →* Q)
    (ontoA : Function.Surjective a) (ontoB : Function.Surjective b) :
    GoursatSubdirect (goursatFibreProduct a b) := by
  constructor
  · intro g
    obtain ⟨h,hh⟩ := ontoB (a g)
    exact ⟨⟨(g,h), hh.symm⟩, rfl⟩
  · intro h
    obtain ⟨g,hg⟩ := ontoA (b h)
    exact ⟨⟨(g,h), hg⟩, rfl⟩

theorem fibreProductAxisParts (a : G →* Q) (b : H →* Q) :
    ambientAxisA (goursatFibreProduct a b) = a.ker ∧
      ambientAxisB (goursatFibreProduct a b) = b.ker ∧
        a.ker.prod b.ker ≤ goursatFibreProduct a b := by
  refine ⟨?_,?_,?_⟩
  · ext g
    change a g = b 1 ↔ a g = 1
    rw [map_one]
  · ext h
    change a 1 = b h ↔ b h = 1
    rw [map_one, eq_comm]
  · rintro ⟨g,h⟩ ⟨a1,b1⟩
    exact (MonoidHom.mem_ker.mp a1).trans (MonoidHom.mem_ker.mp b1).symm

theorem ambientAxisA_normal_of_subdirect (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    (ambientAxisA L).Normal where
  conj_mem x hx g := by
    obtain ⟨u,hu⟩ := subdirect.1 g
    have mem := L.mul_mem (L.mul_mem u.property hx) (L.inv_mem u.property)
    change (g * x * g⁻¹, (1 : H)) ∈ L
    change (u.val.1 * x * u.val.1⁻¹, u.val.2 * 1 * u.val.2⁻¹) ∈ L at mem
    change u.val.1 = g at hu
    rwa [hu, mul_one, mul_inv_cancel] at mem

theorem ambientAxisB_normal_of_subdirect (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    (ambientAxisB L).Normal where
  conj_mem y hy h := by
    obtain ⟨u,hu⟩ := subdirect.2 h
    have mem := L.mul_mem (L.mul_mem u.property hy) (L.inv_mem u.property)
    change ((1 : G), h * y * h⁻¹) ∈ L
    change (u.val.1 * 1 * u.val.1⁻¹, u.val.2 * y * u.val.2⁻¹) ∈ L at mem
    change u.val.2 = h at hu
    rwa [hu, mul_one, mul_inv_cancel] at mem

private noncomputable def projectionAFull (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    projectionA L ≃* G :=
  MulEquiv.ofBijective (projectionA L).subtype ⟨Subtype.val_injective, fun x => by
    obtain ⟨z,hz⟩ := subdirect.1 x
    exact ⟨projectA L z,hz⟩⟩

private noncomputable def projectionBFull (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    projectionB L ≃* H :=
  MulEquiv.ofBijective (projectionB L).subtype ⟨Subtype.val_injective, fun y => by
    obtain ⟨z,hz⟩ := subdirect.2 y
    exact ⟨projectB L z,hz⟩⟩

private theorem fullProjectionA_axis (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    (axisA L).map (projectionAFull L subdirect).toMonoidHom = ambientAxisA L := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hg
    obtain ⟨x,hx⟩ := (projectionAFull L subdirect).surjective g
    refine ⟨x,?_ ,hx⟩
    change ((projectionAFull L subdirect) x, (1 : H)) ∈ L
    rw [hx]
    exact hg

private theorem fullProjectionB_axis (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    (axisB L).map (projectionBFull L subdirect).toMonoidHom = ambientAxisB L := by
  ext h
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hh
    obtain ⟨y,hy⟩ := (projectionBFull L subdirect).surjective h
    refine ⟨y,?_ ,hy⟩
    change ((1 : G), (projectionBFull L subdirect) y) ∈ L
    rw [hy]
    exact hh

noncomputable def subdirectQuotientIso (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    let _ := ambientAxisA_normal_of_subdirect L subdirect
    let _ := ambientAxisB_normal_of_subdirect L subdirect
    G ⧸ ambientAxisA L ≃* H ⧸ ambientAxisB L :=
  let _ := ambientAxisA_normal_of_subdirect L subdirect
  let _ := ambientAxisB_normal_of_subdirect L subdirect
  let cA := QuotientGroup.congr (axisA L) (ambientAxisA L) (projectionAFull L subdirect)
    (fullProjectionA_axis L subdirect)
  let cB := QuotientGroup.congr (axisB L) (ambientAxisB L) (projectionBFull L subdirect)
    (fullProjectionB_axis L subdirect)
  (cA.symm.trans (goursatCosetIsoByPairs L)).trans cB

theorem subdirectMembershipByQuotientIso (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L)
    (g : G) (h : H) :
    let _ := ambientAxisA_normal_of_subdirect L subdirect
    let _ := ambientAxisB_normal_of_subdirect L subdirect
    (g,h) ∈ L ↔ subdirectQuotientIso L subdirect (QuotientGroup.mk' (ambientAxisA L) g) =
      QuotientGroup.mk' (ambientAxisB L) h := by
  dsimp only
  let _ := ambientAxisA_normal_of_subdirect L subdirect
  let _ := ambientAxisB_normal_of_subdirect L subdirect
  obtain ⟨x,rfl⟩ := (projectionAFull L subdirect).surjective g
  obtain ⟨y,rfl⟩ := (projectionBFull L subdirect).surjective h
  let cA := QuotientGroup.congr (axisA L) (ambientAxisA L) (projectionAFull L subdirect)
    (fullProjectionA_axis L subdirect)
  let cB := QuotientGroup.congr (axisB L) (ambientAxisB L) (projectionBFull L subdirect)
    (fullProjectionB_axis L subdirect)
  change (x.val, y.val) ∈ L ↔
    cB (goursatCosetIsoByPairs L (cA.symm (QuotientGroup.mk' _ ((projectionAFull L subdirect) x)))) =
      QuotientGroup.mk' _ ((projectionBFull L subdirect) y)
  have onA : cA (QuotientGroup.mk' (axisA L) x) =
      QuotientGroup.mk' (ambientAxisA L) ((projectionAFull L subdirect) x) := rfl
  have onB : cB (QuotientGroup.mk' (axisB L) y) =
      QuotientGroup.mk' (ambientAxisB L) ((projectionBFull L subdirect) y) := rfl
  rw [← onA, ← onB, MulEquiv.symm_apply_apply, cB.injective.eq_iff]
  have reconstruct := (SetLike.ext_iff.mp (subgroupOfGoursatDataByPairs L) (x.val, y.val)).symm
  exact reconstruct.trans (((goursatDataByPairs L).mem_subgroup _ _).trans
    ⟨fun ⟨_,_,eq⟩ => eq, fun eq => ⟨x.property,y.property,eq⟩⟩)

theorem everySubdirectIsFibreProduct (L : Subgroup (G × H)) (subdirect : GoursatSubdirect L) :
    let _ := ambientAxisA_normal_of_subdirect L subdirect
    let _ := ambientAxisB_normal_of_subdirect L subdirect
    L = goursatFibreProduct
      ((subdirectQuotientIso L subdirect).toMonoidHom.comp (QuotientGroup.mk' (ambientAxisA L)))
      (QuotientGroup.mk' (ambientAxisB L)) := by
  dsimp only
  exact SetLike.ext (fun x => subdirectMembershipByQuotientIso L subdirect x.1 x.2)

theorem fibreProductIsoOnQuotients (a : G →* Q) (b : H →* Q)
    (ontoA : Function.Surjective a) (ontoB : Function.Surjective b) :
    let L := goursatFibreProduct a b
    let subdirect := fibreProductSubdirect a b ontoA ontoB
    let _ := ambientAxisA_normal_of_subdirect L subdirect
    let _ := ambientAxisB_normal_of_subdirect L subdirect
    subdirectQuotientIso L subdirect =
      ((QuotientGroup.quotientMulEquivOfEq (fibreProductAxisParts a b).1).trans
        (QuotientGroup.quotientKerEquivOfSurjective a ontoA)).trans
        (((QuotientGroup.quotientMulEquivOfEq (fibreProductAxisParts a b).2.1).trans
          (QuotientGroup.quotientKerEquivOfSurjective b ontoB)).symm) := by
  dsimp only
  let full := fibreProductSubdirect a b ontoA ontoB
  let _ := ambientAxisA_normal_of_subdirect (goursatFibreProduct a b) full
  let _ := ambientAxisB_normal_of_subdirect (goursatFibreProduct a b) full
  apply MulEquiv.ext
  intro coset
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (ambientAxisA (goursatFibreProduct a b)) coset
  obtain ⟨h,eq⟩ := ontoB (a g)
  have matched := (subdirectMembershipByQuotientIso (goursatFibreProduct a b)
    (fibreProductSubdirect a b ontoA ontoB) g h).mp eq.symm
  rw [matched]
  apply (((QuotientGroup.quotientMulEquivOfEq (fibreProductAxisParts a b).2.1).trans
    (QuotientGroup.quotientKerEquivOfSurjective b ontoB))).injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact eq

theorem properSubdirectGivesNontrivialQuotient (L : Subgroup (G × H))
    (subdirect : GoursatSubdirect L) (proper : L ≠ ⊤) :
    let _ := ambientAxisA_normal_of_subdirect L subdirect
    let _ := ambientAxisB_normal_of_subdirect L subdirect
    Nontrivial (G ⧸ ambientAxisA L) ∧ Nontrivial (H ⧸ ambientAxisB L) := by
  dsimp only
  let _ := ambientAxisA_normal_of_subdirect L subdirect
  let _ := ambientAxisB_normal_of_subdirect L subdirect
  have large : Nontrivial (H ⧸ ambientAxisB L) := by
    by_contra no
    let : Subsingleton (H ⧸ ambientAxisB L) := not_nontrivial_iff_subsingleton.mp no
    exact proper ((Subgroup.eq_top_iff' L).mpr (fun ⟨g,h⟩ =>
      (subdirectMembershipByQuotientIso L subdirect g h).mpr (Subsingleton.elim _ _)))
  let : Nontrivial (H ⧸ ambientAxisB L) := large
  exact ⟨(subdirectQuotientIso L subdirect).symm.injective.nontrivial, large⟩

end FibreProducts

end

section

open scoped BigOperators

section Choices

variable {G H : Type*} [Group G] [Group H]

abbrev NormalAxisChoices (G : Type*) [Group G] := {A : Subgroup G // A.Normal}

instance normalAxisChoiceInstance (a : NormalAxisChoices G) : a.val.Normal := a.property

abbrev SubdirectChoices (G H : Type*) [Group G] [Group H] :=
  Σ b : NormalAxisChoices H, Σ a : NormalAxisChoices G, G ⧸ a.val ≃* H ⧸ b.val

def subdirectGroupOfChoices (c : SubdirectChoices G H) : Subgroup (G × H) :=
  goursatFibreProduct (c.2.2.toMonoidHom.comp (QuotientGroup.mk' c.2.1.val))
    (QuotientGroup.mk' c.1.val)

theorem subdirectGroupOfChoices_isSubdirect (c : SubdirectChoices G H) :
    GoursatSubdirect (subdirectGroupOfChoices c) :=
  fibreProductSubdirect _ _ (c.2.2.surjective.comp (QuotientGroup.mk'_surjective _))
    (QuotientGroup.mk'_surjective _)

theorem subdirectGroupOfChoices_axes (c : SubdirectChoices G H) :
    ambientAxisA (subdirectGroupOfChoices c) = c.2.1.val ∧
      ambientAxisB (subdirectGroupOfChoices c) = c.1.val := by
  rcases c with ⟨B,A,e⟩
  have axes := fibreProductAxisParts (e.toMonoidHom.comp (QuotientGroup.mk' A.val)) (QuotientGroup.mk' B.val)
  refine ⟨axes.1.trans ?_,axes.2.1.trans (QuotientGroup.ker_mk' _)⟩
  ext g
  change e (QuotientGroup.mk' A.val g) = 1 ↔ g ∈ A.val
  rw [← e.map_one, e.injective.eq_iff]
  exact MonoidHom.mem_ker.symm.trans (SetLike.ext_iff.mp (QuotientGroup.ker_mk' A.val) g)

theorem subdirectGroupOfChoices_injective : Function.Injective (subdirectGroupOfChoices (G := G) (H := H)) := by
  rintro ⟨B,A,e⟩ ⟨B',A',f⟩ h
  have b : B = B' := Subtype.ext ((subdirectGroupOfChoices_axes ⟨B,A,e⟩).2.symm.trans
    ((congrArg ambientAxisB h).trans (subdirectGroupOfChoices_axes ⟨B',A',f⟩).2))
  have a : A = A' := Subtype.ext ((subdirectGroupOfChoices_axes ⟨B,A,e⟩).1.symm.trans
    ((congrArg ambientAxisA h).trans (subdirectGroupOfChoices_axes ⟨B',A',f⟩).1))
  subst B'
  subst A'
  have mapEq : e = f := by
    apply MulEquiv.ext
    intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective A.val x
    obtain ⟨k,hk⟩ := QuotientGroup.mk'_surjective B.val (e (QuotientGroup.mk' A.val g))
    have same := (SetLike.ext_iff.mp h (g,k)).mp hk.symm
    exact hk.symm.trans same.symm
  subst f
  rfl

noncomputable def subdirectChoicesEquiv :
    {L : Subgroup (G × H) // GoursatSubdirect L} ≃ SubdirectChoices G H where
  toFun L :=
    ⟨⟨ambientAxisB L.val,ambientAxisB_normal_of_subdirect L.val L.property⟩,
      ⟨⟨ambientAxisA L.val,ambientAxisA_normal_of_subdirect L.val L.property⟩,
      subdirectQuotientIso L.val L.property⟩⟩
  invFun c := ⟨subdirectGroupOfChoices c,subdirectGroupOfChoices_isSubdirect c⟩
  left_inv L := Subtype.ext (everySubdirectIsFibreProduct L.val L.property).symm
  right_inv c := subdirectGroupOfChoices_injective
    (everySubdirectIsFibreProduct (subdirectGroupOfChoices c) (subdirectGroupOfChoices_isSubdirect c)).symm

theorem subdirectGroupOfChoices_card [Finite G] [Finite H] (c : SubdirectChoices G H) :
    Nat.card (subdirectGroupOfChoices c) = Nat.card G * Nat.card c.1.val := by
  have core := (goursatOrderByProjectionFibres (subdirectGroupOfChoices c)).1
  let L := subdirectGroupOfChoices c
  have full := subdirectGroupOfChoices_isSubdirect c
  have projected : projectionA L = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    obtain ⟨g,hg⟩ := full.1 x
    exact ⟨g.val,g.property,hg⟩
  have aCount := Nat.card_congr ((MulEquiv.subgroupCongr projected).trans Subgroup.topEquiv).toEquiv
  have fullB : projectionB L = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    obtain ⟨g,hg⟩ := full.2 x
    exact ⟨g.val,g.property,hg⟩
  have image : (axisB L).map (projectionB L).subtype = c.1.val := by
    rw [← (subdirectGroupOfChoices_axes c).2]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,fullB.symm ▸ Subgroup.mem_top x⟩,hx,rfl⟩
  let e : axisB L ≃* (axisB L).map (projectionB L).subtype :=
    MulEquiv.ofBijective ((projectionB L).subtype.subgroupMap (axisB L))
      ⟨fun x y eq => Subtype.ext (Subtype.val_injective (congrArg (fun z : (axisB L).map (projectionB L).subtype => z.val) eq)),
        (projectionB L).subtype.subgroupMap_surjective _⟩
  have transport : Nat.card (axisB L) = Nat.card c.1.val :=
    Nat.card_congr (e.trans (MulEquiv.subgroupCongr image)).toEquiv
  exact core.trans (congrArg₂ Nat.mul aCount transport)

theorem fibreProductCardByQuotientCount [Finite G] [Finite H] {Q : Type*} [Group Q] (a : G →* Q) (b : H →* Q)
    (ontoA : Function.Surjective a) (ontoB : Function.Surjective b) :
    Nat.card (goursatFibreProduct a b) = Nat.card G * Nat.card H / Nat.card Q := by
  let L := goursatFibreProduct a b
  let sub : {L : Subgroup (G × H) // GoursatSubdirect L} :=
    ⟨L, fibreProductSubdirect a b ontoA ontoB⟩
  let c := subdirectChoicesEquiv sub
  have built : subdirectGroupOfChoices c = L :=
    congrArg Subtype.val (subdirectChoicesEquiv.symm_apply_apply sub)
  have size := subdirectGroupOfChoices_card c
  rw [built] at size
  have kernel : c.1.val = b.ker := (fibreProductAxisParts a b).2.1
  rw [kernel] at size
  have hOrder := b.ker.card_mul_index
  rw [b.ker.index_eq_card, Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective b ontoB).toEquiv] at hOrder
  have finite : Finite Q := Finite.of_surjective a ontoA
  rw [size, ← hOrder, ← mul_assoc, Nat.mul_div_cancel _ Nat.card_pos]

end Choices

end

section

section NormalProducts

variable {G H : Type*} [Group G] [Group H]

theorem ambientAxisA_normal_of_normal (L : Subgroup (G × H)) [L.Normal] :
    (ambientAxisA L).Normal := Subgroup.Normal.comap inferInstance _

theorem ambientAxisB_normal_of_normal (L : Subgroup (G × H)) [L.Normal] :
    (ambientAxisB L).Normal := Subgroup.Normal.comap inferInstance _

theorem trivialAxesNormalProductIsCentral (L : Subgroup (G × H)) [normal : L.Normal]
    (first : ambientAxisA L = ⊥) (second : ambientAxisB L = ⊥) :
    L ≤ (Subgroup.center G).prod (Subgroup.center H) := by
  rintro ⟨a,b⟩ hx
  constructor
  · apply Subgroup.mem_center_iff.mpr
    intro g
    have mem := L.mul_mem (normal.conj_mem _ hx (g, (1 : H))) (L.inv_mem hx)
    have formula : (g,(1 : H)) * (a,b) * (g,1)⁻¹ * (a,b)⁻¹ =
        (g * a * g⁻¹ * a⁻¹, 1) := by
      exact Prod.ext rfl (by change 1 * b * (1 : H)⁻¹ * b⁻¹ = 1; simp)
    rw [formula] at mem
    have axis : g * a * g⁻¹ * a⁻¹ ∈ ambientAxisA L := mem
    rw [first] at axis
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp axis))
  · apply Subgroup.mem_center_iff.mpr
    intro h
    have mem := L.mul_mem (normal.conj_mem _ hx ((1 : G), h)) (L.inv_mem hx)
    have formula : ((1 : G),h) * (a,b) * (1,h)⁻¹ * (a,b)⁻¹ =
        (1, h * b * h⁻¹ * b⁻¹) := by
      exact Prod.ext (by change 1 * a * (1 : G)⁻¹ * a⁻¹ = 1; simp) rfl
    rw [formula] at mem
    have axis : h * b * h⁻¹ * b⁻¹ ∈ ambientAxisB L := mem
    rw [second] at axis
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp (Subgroup.mem_bot.mp axis))

private theorem trivialRelativeAxisA (L : Subgroup (G × H)) (h : ambientAxisA L = ⊥) : axisA L = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have mem : a.val ∈ ambientAxisA L := ha
  rw [h] at mem
  exact Subtype.ext (Subgroup.mem_bot.mp mem)

private theorem trivialRelativeAxisB (L : Subgroup (G × H)) (h : ambientAxisB L = ⊥) : axisB L = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro b hb
  have mem : b.val ∈ ambientAxisB L := hb
  rw [h] at mem
  exact Subtype.ext (Subgroup.mem_bot.mp mem)

noncomputable def axisFreeGraphIso (L : Subgroup (G × H))
    (first : ambientAxisA L = ⊥) (second : ambientAxisB L = ⊥) :
    projectionA L ≃* projectionB L :=
  ((QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq
    (trivialRelativeAxisA L first).symm)).trans (goursatCosetIsoByPairs L)).trans
      ((QuotientGroup.quotientMulEquivOfEq (trivialRelativeAxisB L second)).trans QuotientGroup.quotientBot)

theorem axisFreeGraphIso_apply (L : Subgroup (G × H))
    (first : ambientAxisA L = ⊥) (second : ambientAxisB L = ⊥) (x : L) :
    axisFreeGraphIso L first second (projectA L x) = projectB L x := by
  have lift (y : projectionA L) : QuotientGroup.quotientBot.symm y = QuotientGroup.mk y := by
    apply QuotientGroup.quotientBot.injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  change QuotientGroup.quotientBot (QuotientGroup.quotientMulEquivOfEq (trivialRelativeAxisB L second)
    (goursatCosetIsoByPairs L (QuotientGroup.quotientMulEquivOfEq (trivialRelativeAxisA L first).symm
      (QuotientGroup.quotientBot.symm (projectA L x))))) = projectB L x
  rw [lift, QuotientGroup.quotientMulEquivOfEq_mk, show QuotientGroup.mk (projectA L x) = quotientA L x from rfl,
    goursatCosetIsoByPairs_apply, show quotientB L x = QuotientGroup.mk (projectB L x) from rfl,
    QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

theorem axisFreeSubgroupIsGraph (L : Subgroup (G × H))
    (first : ambientAxisA L = ⊥) (second : ambientAxisB L = ⊥) :
    L = (axisFreeGraphIso L first second).toMonoidHom.graph.map
      ((projectionA L).subtype.prodMap (projectionB L).subtype) := by
  ext ⟨a,b⟩
  constructor
  · intro h
    let x : L := ⟨(a,b),h⟩
    exact ⟨(projectA L x,projectB L x),axisFreeGraphIso_apply L first second x,rfl⟩
  · rintro ⟨⟨a',b'⟩,matched,equal⟩
    change (a'.val,b'.val) = (a,b) at equal
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
    obtain ⟨x,hx⟩ := projectA_surjective L a'
    have hB := ((congrArg (axisFreeGraphIso L first second) hx).symm.trans
      (axisFreeGraphIso_apply L first second x)).symm.trans matched
    have eq : x.val = (a'.val,b'.val) := Prod.ext (congrArg Subtype.val hx) (congrArg Subtype.val hB)
    exact eq ▸ x.property


/-- The alternate argument conjugates pairs in the graph and uses its one-to-one matching. -/
theorem trivialAxesNormalProductIsCentralByGraph (L : Subgroup (G × H)) [normal : L.Normal]
    (first : ambientAxisA L = ⊥) (second : ambientAxisB L = ⊥) :
    L ≤ (Subgroup.center G).prod (Subgroup.center H) := by
  rintro ⟨a,b⟩ hx
  let x : L := ⟨(a,b),hx⟩
  let e := axisFreeGraphIso L first second
  have matchX : e (projectA L x) = projectB L x := axisFreeGraphIso_apply L first second x
  constructor
  · apply Subgroup.mem_center_iff.mpr
    intro g
    let y : L := ⟨(g * a * g⁻¹,b), by
      have m := normal.conj_mem _ hx (g,(1 : H))
      convert m using 1
      exact Prod.ext rfl (by change b = 1 * b * (1 : H)⁻¹; simp)⟩
    have matchY : e (projectA L y) = projectB L y := axisFreeGraphIso_apply L first second y
    have both : projectA L y = projectA L x := e.injective (matchY.trans matchX.symm)
    have h : g*a*g⁻¹ = a := congrArg Subtype.val both
    exact mul_inv_eq_iff_eq_mul.mp h
  · apply Subgroup.mem_center_iff.mpr
    intro h
    let y : L := ⟨(a,h * b * h⁻¹), by
      have m := normal.conj_mem _ hx ((1 : G),h)
      convert m using 1
      exact Prod.ext (by change a = 1 * a * (1 : G)⁻¹; simp) rfl⟩
    have matchY : e (projectA L y) = projectB L y := axisFreeGraphIso_apply L first second y
    have same : projectA L y = projectA L x := Subtype.ext rfl
    have both := matchY.symm.trans ((congrArg e same).trans matchX)
    have eq : h*b*h⁻¹ = b := congrArg Subtype.val both
    exact mul_inv_eq_iff_eq_mul.mp eq

theorem centralGraphNormalAndAxisFree (A : Subgroup G) (B : Subgroup H)
    (cA : A ≤ Subgroup.center G) (cB : B ≤ Subgroup.center H) (e : A ≃* B) :
    let N := e.toMonoidHom.graph.map (A.subtype.prodMap B.subtype)
    N.Normal ∧ ambientAxisA N = ⊥ ∧ ambientAxisB N = ⊥ := by
  dsimp only
  constructor
  · constructor
    rintro _ ⟨⟨a,b⟩,matchCosets,rfl⟩ ⟨g,h⟩
    have ca := (Subgroup.mem_center_iff.mp (cA a.property)) g
    have cb := (Subgroup.mem_center_iff.mp (cB b.property)) h
    refine ⟨(a,b),matchCosets,Prod.ext ?_ ?_⟩
    · change a.val = g * a.val * g⁻¹
      rw [ca, mul_assoc, mul_inv_cancel, mul_one]
    · change b.val = h * b.val * h⁻¹
      rw [cb, mul_assoc, mul_inv_cancel, mul_one]
  · constructor
    · apply (Subgroup.eq_bot_iff_forall _).mpr
      rintro x ⟨⟨a,b⟩,pairMatch,h⟩
      change e a = b at pairMatch
      change (a.val,b.val) = (x,1) at h
      have beq : b = 1 := Subtype.ext (congrArg Prod.snd h)
      have aeq : a = 1 := e.injective (pairMatch.trans (beq.trans e.map_one.symm))
      exact (congrArg Prod.fst h).symm.trans (congrArg Subtype.val aeq)
    · apply (Subgroup.eq_bot_iff_forall _).mpr
      rintro y ⟨⟨a,b⟩,pairMatch,h⟩
      change e a = b at pairMatch
      change (a.val,b.val) = (1,y) at h
      have aeq : a = 1 := Subtype.ext (congrArg Prod.fst h)
      have beq : b = 1 := pairMatch.symm.trans ((congrArg e aeq).trans e.map_one)
      exact (congrArg Prod.snd h).symm.trans (congrArg Subtype.val beq)

theorem ambientFullAxisAForcesProduct (L : Subgroup (G × H)) (full : ambientAxisA L = ⊤) :
    L = (⊤ : Subgroup G).prod (ambientAxisB L) := by
  ext ⟨a,b⟩
  have ha : (a, (1 : H)) ∈ L := show a ∈ ambientAxisA L from full.symm ▸ Subgroup.mem_top _
  constructor
  · intro hab
    refine ⟨Subgroup.mem_top _, ?_⟩
    have strip := L.mul_mem (L.inv_mem ha) hab
    change ((1 : G), b) ∈ L
    rwa [show (a,(1 : H))⁻¹ * (a,b) = ((1 : G), b) by exact Prod.ext (inv_mul_cancel _) (by simp)] at strip
  · intro hb
    have join := L.mul_mem ha (show ((1 : G), b) ∈ L from hb.2)
    rwa [show (a,(1 : H)) * (1,b) = (a,b) by exact Prod.ext (mul_one _) (one_mul _)] at join

theorem ambientFullAxisBForcesProduct (L : Subgroup (G × H)) (full : ambientAxisB L = ⊤) :
    L = (ambientAxisA L).prod (⊤ : Subgroup H) := by
  ext ⟨a,b⟩
  have hb : ((1 : G), b) ∈ L := show b ∈ ambientAxisB L from full.symm ▸ Subgroup.mem_top _
  constructor
  · intro hab
    refine ⟨?_, Subgroup.mem_top _⟩
    have strip := L.mul_mem hab (L.inv_mem hb)
    change (a, (1 : H)) ∈ L
    rwa [show (a,b) * ((1 : G), b)⁻¹ = (a,(1 : H)) by exact Prod.ext (by simp) (mul_inv_cancel _)] at strip
  · intro ha
    have join := L.mul_mem (show (a, (1 : H)) ∈ L from ha.1) hb
    rwa [show (a,(1 : H)) * (1,b) = (a,b) by exact Prod.ext (mul_one _) (one_mul _)] at join

open Arche.Lessons.Products.DirectProduct in
theorem nonabelianSimpleProductNormalSubgroups [IsSimpleGroup G] [IsSimpleGroup H]
    (noncommG : ¬ IsMulCommutative G) (noncommH : ¬ IsMulCommutative H)
    (L : Subgroup (G × H)) :
    L.Normal ↔ L = ⊥ ∨ L = firstFactor G H ∨ L = secondFactor G H ∨ L = ⊤ := by
  constructor
  · intro norm
    let _ := norm
    let _ := ambientAxisA_normal_of_normal L
    let _ := ambientAxisB_normal_of_normal L
    obtain a | a := IsSimpleGroup.eq_bot_or_eq_top_of_normal (ambientAxisA L)
    · obtain b | b := IsSimpleGroup.eq_bot_or_eq_top_of_normal (ambientAxisB L)
      · left
        have zG := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
          (noncommG ∘ Subgroup.center_eq_top_iff.mp)
        have zH := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center H)).resolve_right
          (noncommH ∘ Subgroup.center_eq_top_iff.mp)
        have below := trivialAxesNormalProductIsCentral L a b
        rw [zG,zH,Subgroup.bot_prod_bot] at below
        exact le_antisymm below bot_le
      · exact Or.inr (Or.inr (Or.inl ((ambientFullAxisBForcesProduct L b).trans (by rw [a]; rfl))))
    · obtain b | b := IsSimpleGroup.eq_bot_or_eq_top_of_normal (ambientAxisB L)
      · exact Or.inr (Or.inl ((ambientFullAxisAForcesProduct L a).trans (by rw [b]; rfl)))
      · exact Or.inr (Or.inr (Or.inr ((ambientFullAxisAForcesProduct L a).trans
          (by rw [b, Subgroup.top_prod_top]))))
  · rintro (rfl | rfl | rfl | rfl) <;> infer_instance

end NormalProducts

end

section

section Diagonal

variable {G : Type*} [Group G]

def goursatDiagonal : Subgroup (G × G) := (MonoidHom.id G).graph

def diagonalOvergroup (N : Subgroup G) [normal : N.Normal] : Subgroup (G × G) where
  carrier := { x | x.1⁻¹ * x.2 ∈ N }
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change x.1⁻¹ * x.2 ∈ N at hx
    change y.1⁻¹ * y.2 ∈ N at hy
    change (x.1 * y.1)⁻¹ * (x.2 * y.2) ∈ N
    rw [show (x.1 * y.1)⁻¹ * (x.2 * y.2) =
      (y.1⁻¹ * (x.1⁻¹ * x.2) * y.1⁻¹⁻¹) * (y.1⁻¹ * y.2) by group]
    exact N.mul_mem (normal.conj_mem _ hx y.1⁻¹) hy
  inv_mem' {x} hx := by
    change x.1⁻¹ * x.2 ∈ N at hx
    change x.1⁻¹⁻¹ * x.2⁻¹ ∈ N
    rw [show x.1⁻¹⁻¹ * x.2⁻¹ = x.1 * (x.1⁻¹ * x.2)⁻¹ * x.1⁻¹ by group]
    exact normal.conj_mem _ (N.inv_mem hx) x.1

theorem diagonalLeDiagonalOvergroup (N : Subgroup G) [N.Normal] :
    goursatDiagonal ≤ diagonalOvergroup N := by
  rintro ⟨g,h⟩ eq
  change g = h at eq
  change g⁻¹ * h ∈ N
  rw [eq, inv_mul_cancel]
  exact N.one_mem

theorem diagonalOvergroupAxis (N : Subgroup G) [N.Normal] :
    ambientAxisB (diagonalOvergroup N) = N := by
  ext x
  change (1 : G)⁻¹ * x ∈ N ↔ x ∈ N
  rw [inv_one, one_mul]

theorem diagonalOvergroupByShear (L : Subgroup (G × G)) (h : goursatDiagonal ≤ L) :
    let _ := ambientAxisB_normal_of_subdirect L
      ⟨fun g => ⟨⟨(g,g),h rfl⟩,rfl⟩, fun g => ⟨⟨(g,g),h rfl⟩,rfl⟩⟩
    L = diagonalOvergroup (ambientAxisB L) := by
  dsimp only
  ext ⟨g,k⟩
  change (g,k) ∈ L ↔ (1,g⁻¹ * k) ∈ L
  have axis (x : G) : (x,x) ∈ L := h rfl
  constructor
  · intro l
    have mem := L.mul_mem (L.inv_mem (axis g)) l
    rwa [show (g,g)⁻¹ * (g,k) = (1,g⁻¹ * k) by exact Prod.ext (inv_mul_cancel _) rfl] at mem
  · intro l
    have mem := L.mul_mem (axis g) l
    rwa [show (g,g) * (1,g⁻¹ * k) = (g,k) by exact Prod.ext (mul_one _) (mul_inv_cancel_left _ _)] at mem

theorem diagonalOvergroupInclusion (N M : Subgroup G) [N.Normal] [M.Normal] :
    diagonalOvergroup N ≤ diagonalOvergroup M ↔ N ≤ M := by
  constructor
  · intro h x hx
    have mem : (1,x) ∈ diagonalOvergroup N := by
      change (1 : G)⁻¹ * x ∈ N
      simpa only [inv_one, one_mul] using hx
    have hm := h mem
    change (1 : G)⁻¹ * x ∈ M at hm
    simpa only [inv_one, one_mul] using hm
  · exact fun h x hx => h hx

theorem diagonalOvergroupByCosets (N : Subgroup G) [N.Normal] (g h : G) :
    (g,h) ∈ diagonalOvergroup N ↔ QuotientGroup.mk' N g = QuotientGroup.mk' N h := by
  change g⁻¹ * h ∈ N ↔ _
  have mem : g⁻¹ * h ∈ N ↔ (QuotientGroup.mk' N) (g⁻¹ * h) = 1 :=
    (SetLike.ext_iff.mp (QuotientGroup.ker_mk' N) _).symm.trans MonoidHom.mem_ker
  rw [mem, map_mul, map_inv, inv_mul_eq_one]

private theorem diagonalProjectionFull (L : Subgroup (G × G)) (h : goursatDiagonal ≤ L) :
    GoursatSubdirect L :=
  ⟨fun g => ⟨⟨(g,g),h rfl⟩,rfl⟩, fun g => ⟨⟨(g,g),h rfl⟩,rfl⟩⟩

/-- Proof B. The diagonal pairs force both coordinate cosets to have the same kernel. -/
theorem diagonalForcesEqualAmbientAxes (L : Subgroup (G × G)) (contains : goursatDiagonal ≤ L) :
    ambientAxisA L = ambientAxisB L := by
  let full := diagonalProjectionFull L contains
  let _ := ambientAxisA_normal_of_subdirect L full
  let _ := ambientAxisB_normal_of_subdirect L full
  let e := subdirectQuotientIso L full
  ext x
  rw [← QuotientGroup.ker_mk' (ambientAxisA L), ← QuotientGroup.ker_mk' (ambientAxisB L),
    MonoidHom.mem_ker, MonoidHom.mem_ker]
  have equal := (subdirectMembershipByQuotientIso L full x x).mp (contains rfl)
  change e (QuotientGroup.mk' _ x) = QuotientGroup.mk' _ x at equal
  rw [← equal, ← e.map_one, e.injective.eq_iff]

theorem diagonalOvergroupByGoursatData (L : Subgroup (G × G)) (contains : goursatDiagonal ≤ L) :
    let _ := ambientAxisB_normal_of_subdirect L (diagonalProjectionFull L contains)
    L = diagonalOvergroup (ambientAxisB L) := by
  dsimp only
  let full := diagonalProjectionFull L contains
  let _ := ambientAxisA_normal_of_subdirect L full
  let _ := ambientAxisB_normal_of_subdirect L full
  let e := subdirectQuotientIso L full
  have same (g : G) : e (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g :=
    (subdirectMembershipByQuotientIso L full g g).mp (contains rfl)
  ext ⟨g,h⟩
  have iff := subdirectMembershipByQuotientIso L full g h
  dsimp only at iff
  rw [diagonalOvergroupByCosets, iff]
  change e (QuotientGroup.mk' _ g) = _ ↔ _
  rw [same]

noncomputable def diagonalOvergroupsByNormalSubgroups :
    {N : Subgroup G // N.Normal} ≃ {L : Subgroup (G × G) // goursatDiagonal ≤ L} where
  toFun N :=
    let _ := N.property
    ⟨diagonalOvergroup N.val, diagonalLeDiagonalOvergroup N.val⟩
  invFun L := ⟨ambientAxisB L.val, ambientAxisB_normal_of_subdirect L.val
    (diagonalProjectionFull L.val L.property)⟩
  left_inv N :=
    let _ := N.property
    Subtype.ext (diagonalOvergroupAxis N.val)
  right_inv L := Subtype.ext (diagonalOvergroupByShear L.val L.property).symm

theorem bottomDiagonalOvergroup : diagonalOvergroup (⊥ : Subgroup G) = goursatDiagonal := by
  ext ⟨g,h⟩
  change g⁻¹ * h ∈ (⊥ : Subgroup G) ↔ g = h
  rw [Subgroup.mem_bot, inv_mul_eq_one]

theorem topDiagonalOvergroup : diagonalOvergroup (⊤ : Subgroup G) = ⊤ := by
  exact (Subgroup.eq_top_iff' _).mpr (fun x => show x.1⁻¹ * x.2 ∈ (⊤ : Subgroup G) from trivial)

theorem diagonalNormalExactlyAbelian : (goursatDiagonal (G := G)).Normal ↔ IsMulCommutative G := by
  constructor
  · intro norm
    refine ⟨⟨fun g h => ?_⟩⟩
    have c := norm.conj_mem (h,h) rfl (g,1)
    change g * h * g⁻¹ = 1 * h * 1⁻¹ at c
    rw [one_mul, inv_one, mul_one] at c
    exact (mul_inv_eq_iff_eq_mul.mp c)
  · intro comm
    refine ⟨fun x hx y => ?_⟩
    have move : y * x = x * y := Prod.ext (comm.is_comm.comm _ _) (comm.is_comm.comm _ _)
    rwa [move, mul_assoc, mul_inv_cancel, mul_one]

theorem diagonalMaximalExactlySimple : IsCoatom (goursatDiagonal (G := G)) ↔ IsSimpleGroup G := by
  constructor
  · intro max
    rcases max with ⟨proper,upper⟩
    have nts : Nontrivial G := by
      by_contra no
      let : Subsingleton G := not_nontrivial_iff_subsingleton.mp no
      exact proper ((Subgroup.eq_top_iff' _).mpr fun ⟨x,y⟩ => Subsingleton.elim x y)
    refine { toNontrivial := nts, eq_bot_or_eq_top_of_normal := fun N _ => ?_ }
    by_cases h : diagonalOvergroup N = goursatDiagonal
    · left
      exact (diagonalOvergroupAxis N).symm.trans
        ((congrArg ambientAxisB (h.trans bottomDiagonalOvergroup.symm)).trans (diagonalOvergroupAxis _))
    · right
      have top := upper (diagonalOvergroup N) (lt_of_le_of_ne (diagonalLeDiagonalOvergroup N) (fun eq => h eq.symm))
      exact (diagonalOvergroupAxis N).symm.trans
        ((congrArg ambientAxisB (top.trans topDiagonalOvergroup.symm)).trans (diagonalOvergroupAxis _))
  · intro simple
    let : IsSimpleGroup G := simple
    obtain ⟨x,hx⟩ := exists_ne (1 : G)
    refine ⟨fun h => ?_, fun L larger => ?_⟩
    · have hmem : (x,(1 : G)) ∈ goursatDiagonal := h.symm ▸ Subgroup.mem_top _
      exact hx hmem
    · let full := diagonalProjectionFull L larger.le
      let _ := ambientAxisB_normal_of_subdirect L full
      have equality := diagonalOvergroupByShear L larger.le
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (ambientAxisB L) with low | high
      · have : diagonalOvergroup (ambientAxisB L) = goursatDiagonal := by
          rw [← bottomDiagonalOvergroup]
          exact le_antisymm ((diagonalOvergroupInclusion _ _).mpr low.le)
            ((diagonalOvergroupInclusion _ _).mpr low.ge)
        exact (larger.ne (equality.trans this).symm).elim
      · apply le_antisymm le_top
        rw [equality, ← topDiagonalOvergroup]
        exact (diagonalOvergroupInclusion _ _).mpr high.ge

end Diagonal

end

section

open scoped BigOperators

section GeneratorCounting

variable {V : Type*} [Group V] [Finite V] (p : ℕ) [Fact p.Prime] (exponent : ∀ x : V, x ^ p = 1)

abbrev SubgroupsOfCard (V : Type*) [Group V] (n : ℕ) := {S : Subgroup V // Nat.card S = n}

omit [Finite V] [Fact p.Prime] in
private theorem sameGeneratorPair {S T : Subgroup V} (hs : Nat.card S = p) (ht : Nat.card T = p)
    (e : S = T) (x : S) (y : T) (hx : x ≠ 1) (hy : y ≠ 1) (equal : x.val = y.val) :
    (⟨⟨S,hs⟩,⟨x,hx⟩⟩ : Σ S : SubgroupsOfCard V p, {x : S.val // x ≠ 1}) =
      ⟨⟨T,ht⟩,⟨y,hy⟩⟩ := by
  subst T
  have hxy : x = y := Subtype.ext equal
  subst y
  rfl

noncomputable def generatorPairsByGeneratingElements :
    (Σ S : SubgroupsOfCard V p, {x : S.val // x ≠ 1}) ≃ {x : V // x ≠ 1} where
  toFun sx := ⟨sx.2.val.val, fun h => sx.2.property (Subtype.ext h)⟩
  invFun x := ⟨⟨Subgroup.zpowers x.val,
    (Nat.card_zpowers _).trans (orderOf_eq_prime (exponent x.val) x.property)⟩,
      ⟨⟨x.val, Subgroup.mem_zpowers _⟩, fun h => x.property (congrArg Subtype.val h)⟩⟩
  left_inv sx := by
    rcases sx with ⟨⟨S,card⟩, ⟨x,hx⟩⟩
    have equality : Subgroup.zpowers x.val = S := by
      have inside := Subgroup.zpowers_le.mpr x.property
      have sxCard := (Nat.card_zpowers x.val).trans
        (orderOf_eq_prime (exponent x.val) (fun h => hx (Subtype.ext h)))
      exact Subgroup.eq_of_le_of_card_ge inside (card.trans sxCard.symm).le
    exact sameGeneratorPair p _ _ equality _ _ _ _ rfl
  right_inv _ := Subtype.ext rfl

theorem nonidentityCardFromRemovingOne (A : Type*) [Group A] [Finite A] :
    Nat.card {x : A // x ≠ 1} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card (α := A), Nat.card_eq_fintype_card]
  have complement := Fintype.card_subtype_compl (fun x : A => x = 1)
  have singleton : Fintype.card {x : A // x = 1} = 1 := by
    let e : {x : A // x = 1} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨1,rfl⟩, fun x => Subtype.ext x.property.symm, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_unit]
  rw [complement, singleton]

include exponent in
theorem primeSubgroupDoubleCount :
    Nat.card (SubgroupsOfCard V p) * (p - 1) = Nat.card V - 1 := by
  classical
  let : Fintype (SubgroupsOfCard V p) := Fintype.ofFinite _
  have both := Nat.card_congr (generatorPairsByGeneratingElements p exponent)
  rw [Nat.card_sigma, nonidentityCardFromRemovingOne] at both
  have within (S : SubgroupsOfCard V p) : Nat.card {x : S.val // x ≠ 1} = p-1 := by
    rw [nonidentityCardFromRemovingOne,S.property]
  simp_rw [within, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at both
  simpa only [Nat.card_eq_fintype_card (α := SubgroupsOfCard V p), Nat.cast_id] using both

end GeneratorCounting

section Plane

variable (p : ℕ) [Fact p.Prime]

abbrev GoursatPrimeC (p : ℕ) := Multiplicative (ZMod p)

private theorem planePow (x : GoursatPrimeC p × GoursatPrimeC p) : x ^ p = 1 := by
  apply Prod.ext
  · change p • x.1.toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · change p • x.2.toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem primePlaneOrderPByGenerators :
    Nat.card (SubgroupsOfCard (GoursatPrimeC p × GoursatPrimeC p) p) = p + 1 := by
  have h := primeSubgroupDoubleCount p (planePow p)
  rw [Nat.card_prod, show Nat.card (GoursatPrimeC p) = p from Nat.card_zmod p] at h
  have prime : p.Prime := Fact.out
  have arithmetic : p*p-1 = (p+1)*(p-1) := by
    have hp := prime.two_le
    rw [Nat.mul_sub_left_distrib, Nat.add_mul, one_mul, Nat.mul_one]
    omega
  rw [arithmetic] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt prime.one_lt) h

theorem primePlaneOnlyThreeSubgroupOrders (S : Subgroup (GoursatPrimeC p × GoursatPrimeC p)) :
    S = ⊥ ∨ Nat.card S = p ∨ S = ⊤ := by
  have d := Subgroup.card_subgroup_dvd_card S
  rw [Nat.card_prod, show Nat.card (GoursatPrimeC p) = p from Nat.card_zmod p, ← pow_two] at d
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp d
  interval_cases k
  · left; exact (Subgroup.eq_bot_iff_card _).mpr (h.trans (pow_zero p))
  · exact Or.inr (Or.inl (h.trans (pow_one p)))
  · refine Or.inr (Or.inr ?_)
    apply (Subgroup.card_eq_iff_eq_top _).mp
    rwa [Nat.card_prod, show Nat.card (GoursatPrimeC p) = p from Nat.card_zmod p, ← pow_two]

private noncomputable def planeAllSubgroupsDecomposition :
    Subgroup (GoursatPrimeC p × GoursatPrimeC p) ≃
      Option (Option (SubgroupsOfCard (GoursatPrimeC p × GoursatPrimeC p) p)) := by
  classical
  let d : Subgroup (GoursatPrimeC p × GoursatPrimeC p) → Option (Option (SubgroupsOfCard _ p)) :=
    fun S => if bottom : S = ⊥ then none else
      if top : S = ⊤ then some none else
        some (some ⟨S,((primePlaneOnlyThreeSubgroupOrders p S).resolve_left bottom).resolve_right top⟩)
  let r : Option (Option (SubgroupsOfCard (GoursatPrimeC p × GoursatPrimeC p) p)) →
      Subgroup (GoursatPrimeC p × GoursatPrimeC p)
    | none => ⊥
    | some none => ⊤
    | some (some S) => S.val
  have card : Nat.card (GoursatPrimeC p × GoursatPrimeC p) = p*p := by
    rw [Nat.card_prod, show Nat.card (GoursatPrimeC p) = p from Nat.card_zmod p]
  have prime : p.Prime := Fact.out
  refine ⟨d,r,fun S => ?_, fun o => ?_⟩
  · by_cases bot : S = ⊥
    · simp [d,r,bot]
    · by_cases top : S = ⊤ <;> simp [d,r,bot,top]
  · rcases o with _|(_|S)
    · simp [d,r]
    · simp [d,r]
    · have nb : S.val ≠ ⊥ := by
        intro h
        have so := S.property
        rw [h,Subgroup.card_bot] at so
        exact prime.ne_one so.symm
      have nt : S.val ≠ ⊤ := by
        intro h
        have so := S.property
        rw [h,Subgroup.card_top,card] at so
        exact (Nat.ne_of_lt (by nlinarith [prime.two_le] : p < p*p)) so.symm
      simp [d,r,nb,nt]

theorem primePlaneAllSubgroupsByGeneratorCounting :
    Nat.card (Subgroup (GoursatPrimeC p × GoursatPrimeC p)) = p+3 := by
  rw [Nat.card_congr (planeAllSubgroupsDecomposition p), Finite.card_option, Finite.card_option,
    primePlaneOrderPByGenerators]


open Arche.Lessons.Products.DirectProduct in
private def axisOrPrimeGraph (p : ℕ) :
    Bool ⊕ MulAut (GoursatPrimeC p) → Subgroup (GoursatPrimeC p × GoursatPrimeC p)
  | .inl false => firstFactor _ _
  | .inl true => secondFactor _ _
  | .inr e => e.toMonoidHom.graph

omit [Fact p.Prime] in
private theorem primeCoordinateCard : Nat.card (GoursatPrimeC p) = p := Nat.card_zmod p

open Arche.Lessons.Products.DirectProduct in
private theorem axisOrPrimeGraphCard (choice : Bool ⊕ MulAut (GoursatPrimeC p)) :
    Nat.card (axisOrPrimeGraph p choice) = p := by
  rcases choice with (_|_)|e
  · exact (Nat.card_congr firstFactorIso.symm.toEquiv).trans (primeCoordinateCard p)
  · exact (Nat.card_congr secondFactorIso.symm.toEquiv).trans (primeCoordinateCard p)
  · let iso : e.toMonoidHom.graph ≃ GoursatPrimeC p :=
      ⟨fun x => x.val.1, fun x => ⟨(x,e x),rfl⟩,
        fun x => Subtype.ext (Prod.ext rfl x.property), fun _ => rfl⟩
    exact (Nat.card_congr iso).trans (primeCoordinateCard p)

open Arche.Lessons.Products.DirectProduct in
private theorem axisOrPrimeGraphDistinction :
    Function.Injective (axisOrPrimeGraph p) := by
  have large : 1 < Nat.card (GoursatPrimeC p) := (primeCoordinateCard p).symm ▸ (Fact.out : p.Prime).one_lt
  let : Nontrivial (GoursatPrimeC p) := (Finite.one_lt_card_iff_nontrivial).mp large
  obtain ⟨g, hg⟩ := exists_ne (1 : GoursatPrimeC p)
  rintro ((_ | _) | e) ((_ | _) | f) h
  · rfl
  · change firstFactor _ _ = secondFactor _ _ at h
    have mem : (g,(1 : GoursatPrimeC p)) ∈ secondFactor _ _ :=
      h ▸ (show (g,(1 : GoursatPrimeC p)) ∈ firstFactor _ _ from ⟨trivial,Subgroup.mem_bot.mpr rfl⟩)
    exact (hg (Subgroup.mem_bot.mp mem.1)).elim
  · change firstFactor _ _ = f.toMonoidHom.graph at h
    have mem : (g,(1 : GoursatPrimeC p)) ∈ f.toMonoidHom.graph :=
      h ▸ (show (g,(1 : GoursatPrimeC p)) ∈ firstFactor _ _ from ⟨trivial,Subgroup.mem_bot.mpr rfl⟩)
    exact (hg (f.injective (mem.trans f.map_one.symm))).elim
  · change secondFactor _ _ = firstFactor _ _ at h
    have mem : (g,(1 : GoursatPrimeC p)) ∈ secondFactor _ _ :=
      h.symm ▸ (show (g,(1 : GoursatPrimeC p)) ∈ firstFactor _ _ from ⟨trivial,Subgroup.mem_bot.mpr rfl⟩)
    exact (hg (Subgroup.mem_bot.mp mem.1)).elim
  · rfl
  · change secondFactor _ _ = f.toMonoidHom.graph at h
    have mem : ((1 : GoursatPrimeC p),g) ∈ f.toMonoidHom.graph :=
      h ▸ (show ((1 : GoursatPrimeC p),g) ∈ secondFactor _ _ from ⟨Subgroup.mem_bot.mpr rfl,trivial⟩)
    exact (hg (mem.symm.trans f.map_one)).elim
  · change e.toMonoidHom.graph = firstFactor _ _ at h
    have mem : (g,(1 : GoursatPrimeC p)) ∈ e.toMonoidHom.graph :=
      h.symm ▸ (show (g,(1 : GoursatPrimeC p)) ∈ firstFactor _ _ from ⟨trivial,Subgroup.mem_bot.mpr rfl⟩)
    exact (hg (e.injective (mem.trans e.map_one.symm))).elim
  · change e.toMonoidHom.graph = secondFactor _ _ at h
    have mem : ((1 : GoursatPrimeC p),g) ∈ e.toMonoidHom.graph :=
      h.symm ▸ (show ((1 : GoursatPrimeC p),g) ∈ secondFactor _ _ from ⟨Subgroup.mem_bot.mpr rfl,trivial⟩)
    exact (hg (mem.symm.trans e.map_one)).elim
  · apply congrArg Sum.inr
    apply MulEquiv.ext
    intro x
    have mem : (x,e x) ∈ e.toMonoidHom.graph := rfl
    change e.toMonoidHom.graph = f.toMonoidHom.graph at h
    exact (show (x,e x) ∈ f.toMonoidHom.graph from h ▸ mem).symm

open Arche.Lessons.Products.DirectProduct in
private theorem axisOrPrimeGraphExhausts (L : Subgroup (GoursatPrimeC p × GoursatPrimeC p))
    (size : Nat.card L = p) : ∃ t, axisOrPrimeGraph p t = L := by
  let C := GoursatPrimeC p
  let : Fact (Nat.card C).Prime := ⟨(primeCoordinateCard p).symm ▸ (Fact.out : p.Prime)⟩
  have a : projectionA L = ⊥ ∨ projectionA L = ⊤ := (projectionA L).eq_bot_or_eq_top_of_prime_card
  have b : projectionB L = ⊥ ∨ projectionB L = ⊤ := (projectionB L).eq_bot_or_eq_top_of_prime_card
  rcases a with a | a
  · refine ⟨.inl true, (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
    · rintro ⟨x,y⟩ h
      have m : x ∈ projectionA L := ⟨(x,y),h,rfl⟩
      rw [a] at m
      exact ⟨m,trivial⟩
    · exact (size.trans (axisOrPrimeGraphCard p (.inl true)).symm).ge
  · rcases b with b | b
    · refine ⟨.inl false, (Subgroup.eq_of_le_of_card_ge ?_ ?_).symm⟩
      · rintro ⟨x,y⟩ h
        have m : y ∈ projectionB L := ⟨(x,y),h,rfl⟩
        rw [b] at m
        exact ⟨trivial,m⟩
      · exact (size.trans (axisOrPrimeGraphCard p (.inl false)).symm).ge
    · have aCard : Nat.card (projectionA L) = p := by rw [a,Subgroup.card_top,primeCoordinateCard]
      have bCard : Nat.card (projectionB L) = p := by rw [b,Subgroup.card_top,primeCoordinateCard]
      have both := goursatOrderByProjectionFibres L
      have ppos : 0 < p := (Fact.out : p.Prime).pos
      have axisAcard : Nat.card (axisA L) = 1 := by
        have x := both.2
        rw [size,bCard] at x
        exact (Nat.eq_of_mul_eq_mul_right ppos ((one_mul p).trans x)).symm
      have axisBcard : Nat.card (axisB L) = 1 := by
        have x := both.1
        rw [size,aCard] at x
        exact (Nat.eq_of_mul_eq_mul_left ppos ((mul_one p).trans x)).symm
      have ambA : ambientAxisA L = ⊥ := by
        apply (Subgroup.eq_bot_iff_forall _).mpr
        intro x hx
        have inA : x ∈ projectionA L := ⟨(x,1),hx,rfl⟩
        have inAxis : (⟨x,inA⟩ : projectionA L) ∈ axisA L := hx
        rw [(Subgroup.eq_bot_iff_card _).mpr axisAcard] at inAxis
        exact congrArg Subtype.val (Subgroup.mem_bot.mp inAxis)
      have ambB : ambientAxisB L = ⊥ := by
        apply (Subgroup.eq_bot_iff_forall _).mpr
        intro x hx
        have inB : x ∈ projectionB L := ⟨(1,x),hx,rfl⟩
        have inAxis : (⟨x,inB⟩ : projectionB L) ∈ axisB L := hx
        rw [(Subgroup.eq_bot_iff_card _).mpr axisBcard] at inAxis
        exact congrArg Subtype.val (Subgroup.mem_bot.mp inAxis)
      let ea := (MulEquiv.subgroupCongr a).trans Subgroup.topEquiv
      let eb := (MulEquiv.subgroupCongr b).trans Subgroup.topEquiv
      let e := (ea.symm.trans (axisFreeGraphIso L ambA ambB)).trans eb
      refine ⟨.inr e,?_⟩
      change e.toMonoidHom.graph = L
      rw [axisFreeSubgroupIsGraph L ambA ambB]
      ext ⟨x,y⟩
      constructor
      · intro matching
        refine ⟨(ea.symm x, (axisFreeGraphIso L ambA ambB) (ea.symm x)),rfl,?_⟩
        exact Prod.ext (ea.apply_symm_apply x) matching
      · rintro ⟨⟨u,v⟩,matched,equal⟩
        change e x = y
        change (ea u, eb v) = (x,y) at equal
        have firstEq : ea u = x := congrArg Prod.fst equal
        have secondEq : eb v = y := congrArg Prod.snd equal
        rw [← firstEq, ← secondEq]
        change eb (axisFreeGraphIso L ambA ambB (ea.symm (ea u))) = eb v
        rw [ea.symm_apply_apply]
        exact congrArg eb matched

theorem primePlaneOrderPByAxesAndGraphs :
    Nat.card (SubgroupsOfCard (GoursatPrimeC p × GoursatPrimeC p) p) = p+1 := by
  classical
  let e : (Bool ⊕ MulAut (GoursatPrimeC p)) ≃ SubgroupsOfCard (GoursatPrimeC p × GoursatPrimeC p) p :=
    Equiv.ofBijective (fun c => ⟨axisOrPrimeGraph p c, axisOrPrimeGraphCard p c⟩)
      ⟨fun _ _ h => axisOrPrimeGraphDistinction p (congrArg Subtype.val h),
        fun L => by
          obtain ⟨c,h⟩ := axisOrPrimeGraphExhausts p L.val L.property
          exact ⟨c,Subtype.ext h⟩⟩
  let : IsCyclic (GoursatPrimeC p) := isCyclic_of_prime_card (primeCoordinateCard p)
  rw [← Nat.card_congr e, Nat.card_sum, IsCyclic.card_mulAut, primeCoordinateCard,
    Nat.totient_prime (Fact.out : p.Prime)]
  have hp := (Fact.out : p.Prime).pos
  have card : Nat.card Bool = 2 := Nat.card_eq_fintype_card
  rw [card]
  omega

theorem primePlaneAllSubgroupsByAxesAndGraphs :
    Nat.card (Subgroup (GoursatPrimeC p × GoursatPrimeC p)) = p+3 := by
  rw [Nat.card_congr (planeAllSubgroupsDecomposition p), Finite.card_option, Finite.card_option,
    primePlaneOrderPByAxesAndGraphs]

end Plane

end

section

section NamedGraphExamples

variable {G H : Type*} [Group G] [Group H]

private def goursatNamedGraphMap (f : G →* H) : G →* G × H :=
  (MonoidHom.id G).prod f

def goursatNamedGraph (f : G →* H) : Subgroup (G × H) :=
  (goursatNamedGraphMap f).range

theorem goursatNamedGraphMembership (f : G →* H) (p : G × H) :
    p ∈ goursatNamedGraph f ↔ f p.1=p.2 := by
  constructor
  · rintro ⟨x,h⟩
    have haveOne := congrArg (fun q : G × H => q.1) h
    have haveTwo := congrArg (fun q : G × H => q.2) h
    change x=p.1 at haveOne
    change f x=p.2 at haveTwo
    exact haveOne ▸ haveTwo
  · intro h
    exact ⟨p.1,Prod.ext rfl h⟩

private def goursatNamedFirstAxis (L : Subgroup (G × H)) : Subgroup G :=
  L.comap (MonoidHom.inl G H)

private def goursatNamedSecondAxis (L : Subgroup (G × H)) : Subgroup H :=
  L.comap (MonoidHom.inr G H)

theorem goursatNamedGraphProjectionAndAxes (f : G →* H) :
    (goursatNamedGraph f).map (MonoidHom.fst G H)=⊤ ∧
    (goursatNamedGraph f).map (MonoidHom.snd G H)=f.range ∧
    goursatNamedFirstAxis (goursatNamedGraph f)=f.ker ∧
    goursatNamedSecondAxis (goursatNamedGraph f)=⊥ := by
  refine ⟨?_,?_,?_,?_⟩
  · apply top_unique
    intro g _
    exact ⟨(g,f g),(goursatNamedGraphMembership f _).mpr rfl,rfl⟩
  · ext h
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.1,(goursatNamedGraphMembership f _).mp hp⟩
    · rintro ⟨g,rfl⟩
      exact ⟨(g,f g),(goursatNamedGraphMembership f _).mpr rfl,rfl⟩
  · ext g
    exact goursatNamedGraphMembership f (g,1)
  · ext h
    change (1,h) ∈ goursatNamedGraph f ↔ _
    rw [goursatNamedGraphMembership,Subgroup.mem_bot]
    change f 1=h ↔ h=1
    rw [map_one,eq_comm]

noncomputable def goursatNamedGraphFirstIsomorphism (f : G →* H) :
    G ⧸ f.ker ≃* f.range :=
  QuotientGroup.quotientKerEquivRange f

theorem goursatNamedGraphFirstIsomorphismFormula (f : G →* H) (x : G) :
    (goursatNamedGraphFirstIsomorphism f (QuotientGroup.mk' f.ker x)).val=f x := rfl

theorem goursatNamedGraphsCharacterizedByProjectionAndAxis (L : Subgroup (G × H)) :
    (∃ f : G →* H, L=goursatNamedGraph f) ↔
      L.map (MonoidHom.fst G H)=⊤ ∧ goursatNamedSecondAxis L=⊥ := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨(goursatNamedGraphProjectionAndAxes f).1,(goursatNamedGraphProjectionAndAxes f).2.2.2⟩
  · rintro ⟨whole,axis⟩
    let fst := (MonoidHom.fst G H).comp L.subtype
    have inj : Function.Injective fst := by
      apply (MonoidHom.ker_eq_bot_iff _).mp
      apply le_bot_iff.mp
      intro p hp
      have first : p.val.1=1 := hp
      have second : p.val.2 ∈ goursatNamedSecondAxis L := by
        change (1,p.val.2) ∈ L
        exact (Prod.ext first rfl : p.val=(1,p.val.2)) ▸ p.property
      rw [axis,Subgroup.mem_bot] at second
      exact Subgroup.mem_bot.mpr (Subtype.ext (Prod.ext first second))
    have surj : Function.Surjective fst := by
      intro x
      have member : x ∈ L.map (MonoidHom.fst G H) := whole.symm ▸ Subgroup.mem_top x
      obtain ⟨p,hp,e⟩ := member
      exact ⟨⟨p,hp⟩,e⟩
    let e := MulEquiv.ofBijective fst ⟨inj,surj⟩
    let f := (MonoidHom.snd G H).comp (L.subtype.comp e.symm.toMonoidHom)
    refine ⟨f,?_⟩
    ext p
    rw [goursatNamedGraphMembership]
    constructor
    · intro hp
      exact congrArg (fun z : L => z.val.2) (e.symm_apply_apply ⟨p,hp⟩)
    · intro hp
      have first : (e.symm p.1).val.1=p.1 := e.apply_symm_apply _
      have eq : (e.symm p.1).val=p := Prod.ext first hp
      exact eq ▸ (e.symm p.1).property

private abbrev GoursatNamedS3 := Equiv.Perm (Fin 3)
private abbrev GoursatNamedSigns := ℤˣ

private theorem goursatNamedS3SignSurjective :
    Function.Surjective (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns) := by
  intro u
  rcases Int.units_eq_one_or u with rfl|rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨Equiv.swap 0 1,by decide⟩

theorem goursatNamedSignGraphData :
    (goursatNamedGraph (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns)).map
      (MonoidHom.fst GoursatNamedS3 GoursatNamedSigns)=⊤ ∧
    (goursatNamedGraph (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns)).map
      (MonoidHom.snd GoursatNamedS3 GoursatNamedSigns)=⊤ ∧
    goursatNamedFirstAxis (goursatNamedGraph (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns)) =
      alternatingGroup (Fin 3) ∧
    goursatNamedSecondAxis (goursatNamedGraph (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns)) = ⊥ := by
  obtain ⟨A,B,C,D⟩ := goursatNamedGraphProjectionAndAxes
    (Equiv.Perm.sign : GoursatNamedS3 →* GoursatNamedSigns)
  rw [MonoidHom.range_eq_top.mpr goursatNamedS3SignSurjective] at B
  exact ⟨A,B,C,D⟩

private def goursatNamedSignMultiply : GoursatNamedS3 × GoursatNamedS3 →* GoursatNamedSigns :=
  Equiv.Perm.sign.coprod Equiv.Perm.sign

def goursatNamedEqualSign : Subgroup (GoursatNamedS3 × GoursatNamedS3) :=
  goursatNamedSignMultiply.ker

theorem goursatNamedEqualSignMembership (x : GoursatNamedS3 × GoursatNamedS3) :
    x∈goursatNamedEqualSign ↔ Equiv.Perm.sign x.1 = Equiv.Perm.sign x.2 := by
  change Equiv.Perm.sign x.1*Equiv.Perm.sign x.2=1 ↔ _
  constructor
  · intro h
    calc
      Equiv.Perm.sign x.1 = Equiv.Perm.sign x.1 *
          (Equiv.Perm.sign x.2*Equiv.Perm.sign x.2) := by rw [Int.units_mul_self,mul_one]
      _ = Equiv.Perm.sign x.2 := by rw [← mul_assoc,h,one_mul]
  · intro h
    rw [h,Int.units_mul_self]

theorem goursatNamedEqualSignAxesAndOrder :
    goursatNamedEqualSign.Normal ∧
    goursatNamedEqualSign.map (MonoidHom.fst _ _)=⊤ ∧
    goursatNamedEqualSign.map (MonoidHom.snd _ _)=⊤ ∧
    goursatNamedFirstAxis goursatNamedEqualSign=alternatingGroup (Fin 3) ∧
    goursatNamedSecondAxis goursatNamedEqualSign=alternatingGroup (Fin 3) ∧
    Nat.card goursatNamedEqualSign=18 ∧ goursatNamedEqualSign≠⊤ := by
  have surj : Function.Surjective goursatNamedSignMultiply := by
    intro u
    obtain ⟨x,hx⟩ := goursatNamedS3SignSurjective u
    refine ⟨(x,1),?_⟩
    change Equiv.Perm.sign x*Equiv.Perm.sign (1 : GoursatNamedS3)=u
    rw [map_one,mul_one,hx]
  have idx : goursatNamedEqualSign.index=2 := by
    change Nat.card ((GoursatNamedS3 × GoursatNamedS3) ⧸ goursatNamedSignMultiply.ker)=2
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ surj).toEquiv).trans
      (by rw [Nat.card_eq_fintype_card]; decide)
  have size := goursatNamedEqualSign.card_mul_index
  rw [idx, Nat.card_prod, show Nat.card GoursatNamedS3=6 from Nat.card_eq_fintype_card.trans (by decide)] at size
  refine ⟨show goursatNamedSignMultiply.ker.Normal from inferInstance,?_,?_,?_,?_,by omega,?_⟩
  · apply top_unique
    intro g _
    exact ⟨(g,g),(goursatNamedEqualSignMembership _).mpr rfl,rfl⟩
  · apply top_unique
    intro g _
    exact ⟨(g,g),(goursatNamedEqualSignMembership _).mpr rfl,rfl⟩
  · ext g
    change (g,1) ∈ goursatNamedEqualSign ↔ _
    rw [goursatNamedEqualSignMembership,Equiv.Perm.mem_alternatingGroup]
    simp
  · ext g
    change (1,g) ∈ goursatNamedEqualSign ↔ _
    rw [goursatNamedEqualSignMembership,Equiv.Perm.mem_alternatingGroup]
    simp [eq_comm]
  · intro h
    rw [h,Subgroup.index_top] at idx
    omega

end NamedGraphExamples

end

section

section NamedOpeningGrids

private abbrev GoursatGrid22 := ZMod 2 × ZMod 2
private abbrev GoursatGrid24 := ZMod 2 × ZMod 4

def goursatNamedGrid22 (i : Fin 5) : Finset GoursatGrid22 :=
  ![{(0,0)},{(0,0),(1,0)},{(0,0),(0,1)},Finset.univ,{(0,0),(1,1)}] i

def goursatNamedGrid24 (i : Fin 8) : Finset GoursatGrid24 :=
  ![{(0,0)},{(0,0),(1,0)},{(0,0),(0,2)},{(0,0),(1,2)},
    {(0,0),(0,1),(0,2),(0,3)},{(0,0),(1,1),(0,2),(1,3)},
    {(0,0),(1,0),(0,2),(1,2)},Finset.univ] i

private def goursatGridSubgroup {A : Type*} [AddGroup A] (S : Finset A) (zero : 0 ∈ S)
    (add : ∀ a b, a∈S → b∈S → a+b∈S) (neg : ∀ a, a∈S → -a∈S) : AddSubgroup A where
  carrier := S
  zero_mem' := zero
  add_mem' := fun {a b} => add a b
  neg_mem' := fun {a} => neg a

def goursatNamedGrid22Subgroup (i : Fin 5) : AddSubgroup GoursatGrid22 :=
  goursatGridSubgroup (goursatNamedGrid22 i)
    ((by decide : ∀ j : Fin 5, 0 ∈ goursatNamedGrid22 j) i)
    ((by decide : ∀ j : Fin 5, ∀ a b : GoursatGrid22, a∈goursatNamedGrid22 j →
      b∈goursatNamedGrid22 j → a+b∈goursatNamedGrid22 j) i)
    ((by decide : ∀ j : Fin 5, ∀ a : GoursatGrid22, a∈goursatNamedGrid22 j →
      -a∈goursatNamedGrid22 j) i)

def goursatNamedGrid24Subgroup (i : Fin 8) : AddSubgroup GoursatGrid24 :=
  goursatGridSubgroup (goursatNamedGrid24 i)
    ((by decide : ∀ j : Fin 8, 0 ∈ goursatNamedGrid24 j) i)
    ((by decide : ∀ j : Fin 8, ∀ a b : GoursatGrid24, a∈goursatNamedGrid24 j →
      b∈goursatNamedGrid24 j → a+b∈goursatNamedGrid24 j) i)
    ((by decide : ∀ j : Fin 8, ∀ a : GoursatGrid24, a∈goursatNamedGrid24 j →
      -a∈goursatNamedGrid24 j) i)

private def goursatGridData {A B : Type*} [Zero A] [Zero B] [DecidableEq A] [DecidableEq B]
    (T : Finset (A × B)) : Finset A × Finset A × Finset B × Finset B :=
  (T.image Prod.fst,(T.filter (fun p => p.2=0)).image Prod.fst,
    T.image Prod.snd,(T.filter (fun p => p.1=0)).image Prod.snd)

theorem goursatNamedGrid24TableData :
    List.ofFn (fun i => goursatGridData (goursatNamedGrid24 i)) =
    [({0},{0},{0},{0}), ({0,1},{0,1},{0},{0}), ({0},{0},{0,2},{0,2}),
    ({0,1},{0},{0,2},{0}), ({0},{0},{0,1,2,3},{0,1,2,3}),
    ({0,1},{0},{0,1,2,3},{0,2}), ({0,1},{0,1},{0,2},{0,2}),
    ({0,1},{0,1},{0,1,2,3},{0,1,2,3})] := by decide

theorem goursatNamedGrid22TableData :
    List.ofFn (fun i => goursatGridData (goursatNamedGrid22 i)) =
    [({0},{0},{0},{0}), ({0,1},{0,1},{0},{0}), ({0},{0},{0,1},{0,1}),
    ({0,1},{0,1},{0,1},{0,1}), ({0,1},{0},{0,1},{0})] := by decide

theorem goursatNamedGrid24RowCosets :
    (goursatNamedGrid24 5 |>.filter fun p => p.1=0).image Prod.snd = {0,2} ∧
    (goursatNamedGrid24 5 |>.filter fun p => p.1=1).image Prod.snd = {1,3} ∧
    (goursatNamedGrid24 3 |>.filter fun p => p.1=0).image Prod.snd = {0} ∧
    (goursatNamedGrid24 3 |>.filter fun p => p.1=1).image Prod.snd = {2} := by decide

private theorem goursatGridSubgroupCard {A : Type*} [AddGroup A] (S : Finset A) (zero : 0 ∈ S)
    (add : ∀ a b, a∈S → b∈S → a+b∈S) (neg : ∀ a, a∈S → -a∈S) :
    Nat.card (goursatGridSubgroup S zero add neg)=S.card := by
  let e : goursatGridSubgroup S zero add neg ≃ S :=
    Equiv.subtypeEquivProp (funext fun _ => rfl)
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard S)

theorem goursatNamedGrid24Orders (i : Fin 8) :
    Nat.card (goursatNamedGrid24Subgroup i) = (![1,2,2,2,4,4,4,8] : Fin 8 → ℕ) i ∧
    Nat.card (goursatNamedGrid24Subgroup i) =
      (goursatGridData (goursatNamedGrid24 i)).1.card * (goursatGridData (goursatNamedGrid24 i)).2.2.2.card := by
  have count : Nat.card (goursatNamedGrid24Subgroup i)=(goursatNamedGrid24 i).card :=
    goursatGridSubgroupCard _ _ _ _
  rw [count]
  exact (by decide : ∀ i : Fin 8,
    (goursatNamedGrid24 i).card = (![1,2,2,2,4,4,4,8] : Fin 8 → ℕ) i ∧
    (goursatNamedGrid24 i).card =
      (goursatGridData (goursatNamedGrid24 i)).1.card * (goursatGridData (goursatNamedGrid24 i)).2.2.2.card) i

private theorem goursatNamedGeneratedFromTable {A : Type*} [AddGroup A] [Finite A] (H : AddSubgroup A)
    {x : A} (inH : x∈H) (size : Nat.card H=addOrderOf x) : H=AddSubgroup.zmultiples x :=
  (AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr inH)
    (size.trans (Nat.card_zmultiples x).symm).le).symm

theorem goursatNamedGridCyclicRows :
    goursatNamedGrid22Subgroup 4 = AddSubgroup.zmultiples ((1,1) : GoursatGrid22) ∧
    goursatNamedGrid24Subgroup 3 = AddSubgroup.zmultiples ((1,2) : GoursatGrid24) ∧
    goursatNamedGrid24Subgroup 5 = AddSubgroup.zmultiples ((1,1) : GoursatGrid24) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have oD : addOrderOf ((1,1) : GoursatGrid22)=2 := addOrderOf_eq_prime (by decide) (by decide)
  have oW : addOrderOf ((1,2) : GoursatGrid24)=2 := addOrderOf_eq_prime (by decide) (by decide)
  have oU : addOrderOf ((1,1) : GoursatGrid24)=4 := by
    apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul
    · decide
    · intro p hp dvd
      have ep : p=2 := Nat.prime_eq_prime_of_dvd_pow hp (by decide : Nat.Prime 2) (show p ∣ 2^2 from dvd)
      subst p
      decide
  refine ⟨goursatNamedGeneratedFromTable _ (by change (1,1)∈goursatNamedGrid22 4; decide) ?_,
    goursatNamedGeneratedFromTable _ (by change (1,2)∈goursatNamedGrid24 3; decide) ?_,
    goursatNamedGeneratedFromTable _ (by change (1,1)∈goursatNamedGrid24 5; decide) ?_⟩
  · rw [oD]; exact (goursatGridSubgroupCard _ _ _ _).trans (by decide)
  · rw [oW]; exact (goursatNamedGrid24Orders 3).1
  · rw [oU]; exact (goursatNamedGrid24Orders 5).1

private def goursatNamedAddClosed {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A] (S : Finset A) :
    Bool :=
  decide (0 ∈ S ∧ (∀ a b : A, a∈S → b∈S → a+b∈S) ∧ (∀ a : A, a∈S → -a∈S))

private theorem goursatNamedClosedFromSubgroup {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    (H : AddSubgroup A) : ∃ S : Finset A, (∀ a, a∈S ↔ a∈H) ∧ goursatNamedAddClosed S=true := by
  classical
  let S := Finset.univ.filter (· ∈ H)
  have mem : ∀ a, a∈S ↔ a∈H := by intro a; simp [S]
  exact ⟨S,mem,decide_eq_true ⟨(mem _).mpr H.zero_mem,
    fun a b ha hb => (mem _).mpr (H.add_mem ((mem _).mp ha) ((mem _).mp hb)),
    fun a ha => (mem _).mpr (H.neg_mem ((mem _).mp ha))⟩⟩

private noncomputable def goursatNamedGridCatalog {A : Type*} [AddGroup A] [Fintype A] [DecidableEq A]
    {n : ℕ} (T : Fin n → Finset A) (K : Fin n → AddSubgroup A)
    (same : ∀ (i : Fin n) (a : A), a∈K i ↔ a∈T i)
    (cover : ∀ S : Finset A, goursatNamedAddClosed S=true → ∃ i, S=T i)
    (different : Function.Injective T) : Fin n ≃ AddSubgroup A := by
  apply Equiv.ofBijective K
  constructor
  · intro i j h
    apply different
    ext x
    rw [← same,← same,h]
  · intro H
    obtain ⟨S,mem,h⟩ := goursatNamedClosedFromSubgroup H
    obtain ⟨i,eq⟩ := cover S h
    exact ⟨i,AddSubgroup.ext fun x => (same i x).trans (eq ▸ mem x)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
noncomputable def goursatNamedEightGridSubgroups : Fin 8 ≃ AddSubgroup GoursatGrid24 :=
  goursatNamedGridCatalog goursatNamedGrid24 goursatNamedGrid24Subgroup (fun _ _ => Iff.rfl)
    (by decide) (by decide)

noncomputable def goursatNamedFiveGridSubgroups : Fin 5 ≃ AddSubgroup GoursatGrid22 :=
  goursatNamedGridCatalog goursatNamedGrid22 goursatNamedGrid22Subgroup (fun _ _ => Iff.rfl)
    (by decide) (by decide)

theorem goursatNamedGrid22DiagonalIsProperSubdirect :
    (goursatNamedGrid22Subgroup 4).map (AddMonoidHom.fst _ _)=⊤ ∧
    (goursatNamedGrid22Subgroup 4).map (AddMonoidHom.snd _ _)=⊤ ∧
    goursatNamedGrid22Subgroup 4 ≠ ⊤ := by
  have diagonal (a : ZMod 2) : (a,a) ∈ goursatNamedGrid22Subgroup 4 :=
    (by decide : ∀ a : ZMod 2, (a,a) ∈ goursatNamedGrid22 4) a
  refine ⟨?_,?_,?_⟩
  · exact top_unique fun a _ => ⟨(a,a),diagonal a,rfl⟩
  · exact top_unique fun a _ => ⟨(a,a),diagonal a,rfl⟩
  · intro e
    have mem : ((0,1) : GoursatGrid22) ∈ goursatNamedGrid22Subgroup 4 :=
      e.symm ▸ AddSubgroup.mem_top _
    exact (by decide : ((0,1) : GoursatGrid22) ∉ goursatNamedGrid22 4) mem

end NamedOpeningGrids

end

section

section NamedIntegerExamples

def goursatNamedDifference (n : ℕ) : ℤ × ℤ →+ ZMod n :=
  (Int.castAddHom (ZMod n)).comp (AddMonoidHom.snd ℤ ℤ) -
    (Int.castAddHom (ZMod n)).comp (AddMonoidHom.fst ℤ ℤ)

def goursatNamedCongruentPairs (n : ℕ) : AddSubgroup (ℤ × ℤ) :=
  (goursatNamedDifference n).ker

theorem goursatNamedCongruentPairsMembership (n : ℕ) (p : ℤ × ℤ) :
    p ∈ goursatNamedCongruentPairs n ↔ Int.ModEq n p.1 p.2 := by
  change (p.2 : ZMod n)-(p.1 : ZMod n)=0 ↔ _
  rw [sub_eq_zero,eq_comm, ZMod.intCast_eq_intCast_iff]

theorem goursatNamedCongruentPairsAxes (n : ℕ) :
    (goursatNamedCongruentPairs n).map (AddMonoidHom.fst ℤ ℤ)=⊤ ∧
    (goursatNamedCongruentPairs n).map (AddMonoidHom.snd ℤ ℤ)=⊤ ∧
    (goursatNamedCongruentPairs n).comap (AddMonoidHom.inl ℤ ℤ)=AddSubgroup.zmultiples (n : ℤ) ∧
    (goursatNamedCongruentPairs n).comap (AddMonoidHom.inr ℤ ℤ)=AddSubgroup.zmultiples (n : ℤ) ∧
    (AddSubgroup.zmultiples (n : ℤ)).prod (AddSubgroup.zmultiples (n : ℤ)) ≤
      goursatNamedCongruentPairs n := by
  have axes (x : ℤ) : Int.ModEq n x 0 ↔ x ∈ AddSubgroup.zmultiples (n : ℤ) := by
    rw [Int.modEq_zero_iff_dvd, Int.mem_zmultiples_iff]
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply top_unique
    intro g _
    exact ⟨(g,g),(goursatNamedCongruentPairsMembership n _).mpr Int.ModEq.rfl,rfl⟩
  · apply top_unique
    intro g _
    exact ⟨(g,g),(goursatNamedCongruentPairsMembership n _).mpr Int.ModEq.rfl,rfl⟩
  · ext x
    exact (goursatNamedCongruentPairsMembership n (x,0)).trans (axes x)
  · ext x
    exact (goursatNamedCongruentPairsMembership n (0,x)).trans
      ((show Int.ModEq n 0 x ↔ Int.ModEq n x 0 from ⟨Int.ModEq.symm,Int.ModEq.symm⟩).trans (axes x))
  · intro p hp
    obtain ⟨h1,h2⟩ := AddSubgroup.mem_prod.mp hp
    exact (goursatNamedCongruentPairsMembership n p).mpr
      (((axes p.1).mpr h1).trans ((axes p.2).mpr h2).symm)

theorem goursatNamedCongruentPairsCosetCriterion (n : ℕ) (p : ℤ × ℤ) (r : ℤ) :
    p-(0,r) ∈ goursatNamedCongruentPairs n ↔ Int.ModEq n (p.2-p.1) r := by
  change ((p.2-r : ℤ) : ZMod n)-((p.1-0 : ℤ) : ZMod n)=0 ↔ _
  rw [← ZMod.intCast_eq_intCast_iff, sub_zero, Int.cast_sub, Int.cast_sub, sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

private theorem goursatNamedDifferenceSurjective (n : ℕ) :
    Function.Surjective (goursatNamedDifference n) := by
  intro r
  let a := ZMod.cast r (R := ℤ)
  refine ⟨(0,a),?_⟩
  change (a : ZMod n)-(0 : ℤ)=r
  rw [Int.cast_zero,sub_zero]
  exact ZMod.intCast_zmod_cast r

theorem goursatNamedCongruentPairsIndex (n : ℕ) :
    (goursatNamedCongruentPairs n).index=n := by
  change Nat.card ((ℤ × ℤ) ⧸ (goursatNamedDifference n).ker)=n
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
    (goursatNamedDifferenceSurjective n)).toEquiv).trans (Nat.card_zmod n)

theorem goursatNamedCongruentPairsDistinctResidueRepresentatives (n : ℕ) [NeZero n] :
    (∀ p : ℤ × ℤ, ∃ r : Fin n, p-((0,r.val) : ℤ × ℤ) ∈ goursatNamedCongruentPairs n) ∧
    (∀ i j : Fin n, ((0,i.val) : ℤ × ℤ)-((0,j.val) : ℤ × ℤ) ∈ goursatNamedCongruentPairs n ↔ i=j) := by
  constructor
  · intro p
    let r : ZMod n := ((p.2-p.1 : ℤ) : ZMod n)
    refine ⟨⟨r.val,r.val_lt⟩,(goursatNamedCongruentPairsCosetCriterion n p _).mpr ?_⟩
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa only [Int.cast_natCast] using
      (ZMod.natCast_zmod_val r).symm)
  · intro i j
    rw [goursatNamedCongruentPairsCosetCriterion,sub_zero,← ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_natCast]
    constructor
    · intro h
      apply Fin.ext
      simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using
        congrArg ZMod.val h
    · rintro rfl
      rfl

theorem goursatNamedIntegerQuotientOrdersForceEqualModuli (m n : ℕ)
    (e : (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) ≃+ (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ))) :
    m=n := by
  let modEquiv := (Int.quotientZMultiplesNatEquivZMod m).symm.trans
    (e.trans (Int.quotientZMultiplesNatEquivZMod n))
  exact (Nat.card_zmod m).symm.trans ((Nat.card_congr modEquiv.toEquiv).trans (Nat.card_zmod n))

theorem goursatNamedIntegerBijectionTwoSigns (f : ℤ ≃+ ℤ) :
    (∀ x, f x=x) ∨ ∀ x, f x= -x := by
  let k := f (1 : ℤ)
  have byGenerator (x : ℤ) : f x = x*k := by
    calc
      f x = f (x • (1 : ℤ)) := by simp
      _ = x*k := by rw [map_zsmul]; rfl
  obtain ⟨t,ht⟩ := f.surjective 1
  have product : t*k=1 := (byGenerator t).symm.trans ht
  have sign : k=1 ∨ k= -1 := by
    have d : k ∣ 1 := ⟨t,product.symm.trans (mul_comm t k)⟩
    exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr d)
  rcases sign with ep|ep
  · exact Or.inl (fun x => by rw [byGenerator,ep,mul_one])
  · exact Or.inr (fun x => by rw [byGenerator,ep,mul_neg_one])

end NamedIntegerExamples

end

section

section NamedIntegerClassification

open Arche.Lessons.Homomorphisms.AutOfCyclic

theorem goursatNamedIntegerAxisIsMultiples (N : AddSubgroup ℤ) :
    ∃ n : ℕ, N=AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨g,generates⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (AddSubgroup.isAddCyclic N)
  have every (x : N) : x ∈ AddSubgroup.zmultiples g := generates.symm ▸ AddSubgroup.mem_top x
  have e : N=AddSubgroup.zmultiples g.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (every ⟨x,hx⟩)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k,congrArg Subtype.val hk⟩
    · rintro ⟨k,rfl⟩
      exact N.zsmul_mem g.property k
  exact ⟨g.val.natAbs,e.trans (Int.zmultiples_natAbs g.val).symm⟩

private theorem goursatNamedIntegerQuotientResidue (n : ℕ) (x : ℤ) :
    Int.quotientZMultiplesNatEquivZMod n (QuotientAddGroup.mk' _ x)=(x : ZMod n) := rfl

theorem goursatNamedIntegerSectionsForceNamedForms (L : AddSubgroup (ℤ × ℤ)) {m n : ℕ}
    (theta : (ℤ ⧸ AddSubgroup.zmultiples (m : ℤ)) ≃+ (ℤ ⧸ AddSubgroup.zmultiples (n : ℤ)))
    (membership : ∀ a b : ℤ, (a,b)∈L ↔
      theta (QuotientAddGroup.mk' (AddSubgroup.zmultiples (m : ℤ)) a)=
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) b) :
    m=n ∧
      (m=0 → (∀ a b : ℤ, (a,b)∈L ↔ b=a) ∨ ∀ a b : ℤ, (a,b)∈L ↔ b= -a) ∧
      (0 < m → ∃ u : (ZMod m)ˣ, ∀ a b : ℤ, (a,b)∈L ↔ Int.ModEq m (u.val.val*a) b) := by
  have equal := goursatNamedIntegerQuotientOrdersForceEqualModuli m n theta
  subst n
  let e := Int.quotientZMultiplesNatEquivZMod m
  let f : ZMod m ≃+ ZMod m := e.symm.trans (theta.trans e)
  have actual (a b : ℤ) : (a,b)∈L ↔ f (a : ZMod m)=(b : ZMod m) := by
    have eA := goursatNamedIntegerQuotientResidue m a
    have eB := goursatNamedIntegerQuotientResidue m b
    rw [membership,← eA,← eB]
    change _ = _ ↔ e (theta (e.symm (e (QuotientAddGroup.mk' _ a)))) = e (QuotientAddGroup.mk' _ b)
    rw [e.symm_apply_apply,e.injective.eq_iff]
  refine ⟨rfl,?_,?_⟩
  · intro hm
    subst m
    let f0 : ℤ ≃+ ℤ := f
    have cast0 (x : ℤ) : (Int.cast x : ZMod 0)=x := Int.cast_id
    rcases goursatNamedIntegerBijectionTwoSigns f0 with h|h
    · left
      intro a b
      exact (actual a b).trans (by rw [cast0 a,cast0 b]; change f0 a=b ↔ b=a; rw [h a,eq_comm])
    · right
      intro a b
      exact (actual a b).trans (by rw [cast0 a,cast0 b]; change f0 a=b ↔ b= -a; rw [h a,eq_comm])
  · intro pos
    let : NeZero m := ⟨pos.ne'⟩
    obtain ⟨u,hu⟩ := (openingAutOfCyclicByMultipliers m).surjective f.toMultiplicative
    refine ⟨u,fun a b => (actual a b).trans ?_⟩
    have calcEq := congrArg (fun e : MulAut (Multiplicative (ZMod m)) => (e (Multiplicative.ofAdd (a : ZMod m))).toAdd) hu
    change u.val*(a : ZMod m)=f (a : ZMod m) at calcEq
    rw [← calcEq, ← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast, ZMod.natCast_zmod_val]

end NamedIntegerClassification

end

section

section NamedSectionCatalogue

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Cosets.NormalSubgroups (exercise01NormalSymmetricThree)

def GoursatNamedSection (G : Type*) [Group G] :=
  {u : Subgroup G × Subgroup G // u.2 ≤ u.1 ∧ (u.2.comap u.1.subtype).Normal}

namespace GoursatNamedSection

variable {G : Type*} [Group G]

def ambient (s : GoursatNamedSection G) : Subgroup G := s.val.1
def axis (s : GoursatNamedSection G) : Subgroup G := s.val.2
def relativeAxis (s : GoursatNamedSection G) : Subgroup s.ambient := s.axis.comap s.ambient.subtype

instance relativeNormal (s : GoursatNamedSection G) : s.relativeAxis.Normal := s.property.2

abbrev quotient (s : GoursatNamedSection G) := s.ambient ⧸ s.relativeAxis

theorem relativeNormal_iff (A N : Subgroup G) (le : N ≤ A) :
    (N.comap A.subtype).Normal ↔ ∀ a ∈ A, ∀ n ∈ N, a*n*a⁻¹∈N := by
  constructor
  · intro hn a ha n hx
    exact hn.conj_mem (⟨n,le hx⟩ : A) hx ⟨a,ha⟩
  · intro h
    exact ⟨fun n hn a => h a.val a.property n.val hn⟩

end GoursatNamedSection

private def gS3NamedCarriers (i : Fin 6) : Finset GoursatNamedS3 :=
  ![{1},{1,automorphismsS3t12},{1,automorphismsS3t13},{1,automorphismsS3t23},
    {1,automorphismsS3cycle,automorphismsS3cycle⁻¹},Finset.univ] i

private def gNamedSubgroupFromFinset {G : Type*} [Group G] (S : Finset G) (one : 1∈S)
    (mul : ∀ a b, a∈S → b∈S → a*b∈S) (inv : ∀ a, a∈S → a⁻¹∈S) : Subgroup G where
  carrier := S
  one_mem' := one
  mul_mem' := fun {a b} => mul a b
  inv_mem' := fun {a} => inv a

private theorem gNamedSubgroupFromFinsetCard {G : Type*} [Group G] (S : Finset G) (one : 1∈S)
    (mul : ∀ a b, a∈S → b∈S → a*b∈S) (inv : ∀ a, a∈S → a⁻¹∈S) :
    Nat.card (gNamedSubgroupFromFinset S one mul inv)=S.card :=
  (Nat.card_congr (Equiv.subtypeEquivProp (funext fun _ => rfl) :
    gNamedSubgroupFromFinset S one mul inv ≃ S)).trans (Nat.card_eq_finsetCard S)

private def gS3NamedSubgroups (i : Fin 6) : Subgroup GoursatNamedS3 :=
  gNamedSubgroupFromFinset (gS3NamedCarriers i)
    ((by decide : ∀ j : Fin 6, 1∈gS3NamedCarriers j) i)
    ((by decide : ∀ j : Fin 6, ∀ a b : GoursatNamedS3, a∈gS3NamedCarriers j →
      b∈gS3NamedCarriers j → a*b∈gS3NamedCarriers j) i)
    ((by decide : ∀ j : Fin 6, ∀ a : GoursatNamedS3, a∈gS3NamedCarriers j →
      a⁻¹∈gS3NamedCarriers j) i)

private noncomputable def gS3NamedCatalogue : Fin 6 ≃ Subgroup GoursatNamedS3 := by
  apply Equiv.ofBijective gS3NamedSubgroups
  constructor
  · intro a b eq
    have carriers : gS3NamedCarriers a=gS3NamedCarriers b := by
      ext x
      change x∈gS3NamedSubgroups a ↔ x∈gS3NamedSubgroups b
      rw [eq]
    exact (by decide : ∀ a b, gS3NamedCarriers a=gS3NamedCarriers b → a=b) a b carriers
  · intro H
    obtain ⟨S,listed,carrier,_⟩ := exercise01NormalSymmetricThree H
    change S ∈ ({{1},{1,automorphismsS3t12},{1,automorphismsS3t13},{1,automorphismsS3t23},
      {1,automorphismsS3cycle,automorphismsS3cycle⁻¹},Finset.univ} : Finset (Finset GoursatNamedS3)) at listed
    simp only [Finset.mem_insert,Finset.mem_singleton] at listed
    have choices : ∃ i : Fin 6, S=gS3NamedCarriers i := by
      rcases listed with e|e|e|e|e|e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
      · exact ⟨3,e⟩
      · exact ⟨4,e⟩
      · exact ⟨5,e⟩
    obtain ⟨i,e⟩ := choices
    exact ⟨i,SetLike.coe_injective (by rw [carrier,e]; rfl)⟩

private def gS3NamedValidPair (p : Fin 6 × Fin 6) : Prop :=
  gS3NamedCarriers p.2 ⊆ gS3NamedCarriers p.1 ∧
  ∀ a ∈ gS3NamedCarriers p.1, ∀ n ∈ gS3NamedCarriers p.2, a*n*a⁻¹∈gS3NamedCarriers p.2

private instance (p : Fin 6 × Fin 6) : Decidable (gS3NamedValidPair p) := by
  unfold gS3NamedValidPair
  infer_instance

abbrev GoursatNamedS3SectionLabels := {p : Fin 6 × Fin 6 // gS3NamedValidPair p}

private theorem gS3NamedSectionCondition (p : Fin 6 × Fin 6) :
    gS3NamedValidPair p ↔ gS3NamedSubgroups p.2 ≤ gS3NamedSubgroups p.1 ∧
      ((gS3NamedSubgroups p.2).comap (gS3NamedSubgroups p.1).subtype).Normal := by
  change _ ↔ gS3NamedCarriers p.2 ⊆ gS3NamedCarriers p.1 ∧ _
  constructor
  · rintro ⟨le,normal⟩
    exact ⟨le,
      (GoursatNamedSection.relativeNormal_iff (gS3NamedSubgroups p.1) (gS3NamedSubgroups p.2) le).mpr normal⟩
  · rintro ⟨le,normal⟩
    exact ⟨le,
      (GoursatNamedSection.relativeNormal_iff (gS3NamedSubgroups p.1) (gS3NamedSubgroups p.2) le).mp normal⟩

noncomputable def goursatNamedS3SectionCatalogue :
    GoursatNamedS3SectionLabels ≃ GoursatNamedSection GoursatNamedS3 := by
  let pair := gS3NamedCatalogue.prodCongr gS3NamedCatalogue
  exact pair.subtypeEquiv (fun p => gS3NamedSectionCondition p)

private def gS3NamedQuotientSize (p : Fin 6 × Fin 6) : ℕ :=
  (gS3NamedCarriers p.1).card / (gS3NamedCarriers p.2).card

private theorem goursatNamedSectionQuotientCard {G : Type*} [Group G] [Finite G]
    (s : GoursatNamedSection G) :
    Nat.card s.quotient=Nat.card s.ambient / Nat.card s.axis := by
  let e : s.relativeAxis ≃ s.axis :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,s.property.1 x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, Nat.card_congr e]

theorem goursatNamedS3SectionQuotientSize (p : GoursatNamedS3SectionLabels) :
    Nat.card (goursatNamedS3SectionCatalogue p).quotient = gS3NamedQuotientSize p.val := by
  rw [goursatNamedSectionQuotientCard]
  change Nat.card (gS3NamedSubgroups p.val.1) / Nat.card (gS3NamedSubgroups p.val.2) =
    (gS3NamedCarriers p.val.1).card / (gS3NamedCarriers p.val.2).card
  rw [show Nat.card (gS3NamedSubgroups p.val.1)=(gS3NamedCarriers p.val.1).card from
    gNamedSubgroupFromFinsetCard _ _ _ _,
    show Nat.card (gS3NamedSubgroups p.val.2)=(gS3NamedCarriers p.val.2).card from
      gNamedSubgroupFromFinsetCard _ _ _ _]

theorem goursatNamedS3SectionLists :
    (Finset.univ.filter gS3NamedValidPair).card = 12 ∧
    ((Finset.univ.filter gS3NamedValidPair).filter fun p => gS3NamedQuotientSize p=1) =
      {(0,0),(1,1),(2,2),(3,3),(4,4),(5,5)} ∧
    ((Finset.univ.filter gS3NamedValidPair).filter fun p => gS3NamedQuotientSize p=2) =
      {(1,0),(2,0),(3,0),(5,4)} ∧
    ((Finset.univ.filter gS3NamedValidPair).filter fun p => gS3NamedQuotientSize p=3) = {(4,0)} ∧
    ((Finset.univ.filter gS3NamedValidPair).filter fun p => gS3NamedQuotientSize p=6) = {(5,0)} := by decide

end NamedSectionCatalogue

end

section

section NamedS3SectionCounts

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.AutOfCyclic

private abbrev GoursatNamedC (n : ℕ) := Multiplicative (ZMod n)
private abbrev GoursatNamedQ (p : GoursatNamedS3SectionLabels) :=
  (goursatNamedS3SectionCatalogue p).quotient

private theorem goursatNamedAutSmallCyclicCard :
    Nat.card (MulAut (GoursatNamedC 1))=1 ∧ Nat.card (MulAut (GoursatNamedC 2))=1 ∧
      Nat.card (MulAut (GoursatNamedC 3))=2 := by
  obtain ⟨c1,c2,c3,_⟩ := autOfCyclicNamedUnitsTableCyclic
  exact ⟨(Nat.card_congr (openingAutOfCyclicByMultipliers 1).symm.toEquiv).trans c1.count,
    (Nat.card_congr (openingAutOfCyclicByMultipliers 2).symm.toEquiv).trans c2.count,
    (Nat.card_congr (openingAutOfCyclicByMultipliers 3).symm.toEquiv).trans c3.count⟩

private noncomputable def goursatNamedCyclicCoordinates {Q : Type*} [Group Q] [Finite Q]
    {n : ℕ} (cyc : IsCyclic Q) (size : Nat.card Q=n) : Q ≃* GoursatNamedC n :=
  (zmodCyclicMulEquiv cyc).symm.trans (size ▸ MulEquiv.refl _)

private noncomputable def gS3NamedSectionSmallCyclic (p : GoursatNamedS3SectionLabels)
    {n : ℕ} (size : gS3NamedQuotientSize p.val=n) (small : n=1 ∨ n=2 ∨ n=3) :
    GoursatNamedQ p ≃* GoursatNamedC n := by
  have card : Nat.card (GoursatNamedQ p)=n := (goursatNamedS3SectionQuotientSize p).trans size
  apply goursatNamedCyclicCoordinates _ card
  rcases small with small|small|small
  · exact isCyclic_of_orderOf_eq_card 1 (orderOf_one.trans (card.trans small).symm)
  · let : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact isCyclic_of_prime_card (card.trans small)
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact isCyclic_of_prime_card (card.trans small)

private noncomputable def gS3NamedFullSectionIso (p : GoursatNamedS3SectionLabels)
    (size : gS3NamedQuotientSize p.val=6) : GoursatNamedQ p ≃* GoursatNamedS3 := by
  have lp : p.val=(5,0) :=
    (by decide : ∀ q : Fin 6 × Fin 6, gS3NamedValidPair q →
      gS3NamedQuotientSize q=6 → q=(5,0)) p.val p.property size
  have g : ((goursatNamedS3SectionCatalogue p).ambient : Set GoursatNamedS3)=Set.univ := by
    change (gS3NamedCarriers p.val.1 : Set GoursatNamedS3)=_
    rw [lp]
    exact Finset.coe_univ
  have trivial : (goursatNamedS3SectionCatalogue p).relativeAxis =
      (goursatNamedS3SectionCatalogue p).ambient.subtype.ker := by
    ext x
    change x.val ∈ gS3NamedCarriers p.val.2 ↔ x.val=1
    rw [lp]
    exact Finset.mem_singleton
  have surjective : Function.Surjective (goursatNamedS3SectionCatalogue p).ambient.subtype := by
    intro x
    refine ⟨⟨x,?_⟩,rfl⟩
    change x∈((goursatNamedS3SectionCatalogue p).ambient : Set GoursatNamedS3)
    rw [g]
    exact Set.mem_univ _
  exact (QuotientGroup.quotientMulEquivOfEq trivial).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ surjective)

private def goursatNamedIsoTypesEquiv {A B C : Type*} [Group A] [Group B] [Group C]
    (e : A ≃* C) (f : B ≃* C) : (A ≃* B) ≃ MulAut C where
  toFun g := e.symm.trans (g.trans f)
  invFun g := e.trans (g.trans f.symm)
  left_inv g := MulEquiv.ext (fun x => by simp)
  right_inv g := MulEquiv.ext (fun x => by simp)

private def gS3NamedIsoKinds (p q : GoursatNamedS3SectionLabels) : ℕ :=
  if gS3NamedQuotientSize p.val=gS3NamedQuotientSize q.val then
    match gS3NamedQuotientSize p.val with
    | 1 | 2 => 1
    | 3 => 2
    | 6 => 6
    | _ => 0
  else 0

private theorem gS3NamedIsoCount (p q : GoursatNamedS3SectionLabels) :
    Nat.card (GoursatNamedQ p ≃* GoursatNamedQ q)=gS3NamedIsoKinds p q := by
  unfold gS3NamedIsoKinds
  split_ifs with same
  · have list :
        gS3NamedQuotientSize p.val=1 ∨ gS3NamedQuotientSize p.val=2 ∨
          gS3NamedQuotientSize p.val=3 ∨ gS3NamedQuotientSize p.val=6 :=
      (by decide : ∀ p : Fin 6 × Fin 6, gS3NamedValidPair p →
        gS3NamedQuotientSize p=1 ∨ gS3NamedQuotientSize p=2 ∨
          gS3NamedQuotientSize p=3 ∨ gS3NamedQuotientSize p=6) p.val p.property
    have reduce (n : ℕ) (h : gS3NamedQuotientSize p.val=n) (small : n=1 ∨ n=2 ∨ n=3) :
        Nat.card (GoursatNamedQ p ≃* GoursatNamedQ q) = Nat.card (MulAut (GoursatNamedC n)) :=
      Nat.card_congr (goursatNamedIsoTypesEquiv (gS3NamedSectionSmallCyclic p h small)
        (gS3NamedSectionSmallCyclic q (same.symm.trans h) small))
    rcases list with p1|p2|p3|p6
    · simpa only [p1] using
        (reduce 1 p1 (.inl rfl)).trans goursatNamedAutSmallCyclicCard.1
    · simpa only [p2] using
        (reduce 2 p2 (.inr (.inl rfl))).trans goursatNamedAutSmallCyclicCard.2.1
    · simpa only [p3] using
        (reduce 3 p3 (.inr (.inr rfl))).trans goursatNamedAutSmallCyclicCard.2.2
    · have equiv := goursatNamedIsoTypesEquiv (gS3NamedFullSectionIso p p6)
        (gS3NamedFullSectionIso q (same.symm.trans p6))
      have six := (Nat.card_congr automorphismsS3AllConjugations.symm.toEquiv).trans
        (Nat.card_eq_fintype_card.trans (by decide : Fintype.card GoursatNamedS3=6))
      simpa only [p6] using (Nat.card_congr equiv).trans six
  · have empty : IsEmpty (GoursatNamedQ p ≃* GoursatNamedQ q) :=
      ⟨fun e => same ((goursatNamedS3SectionQuotientSize p).symm.trans
        ((Nat.card_congr e.toEquiv).trans (goursatNamedS3SectionQuotientSize q)))⟩
    exact Nat.card_eq_zero.mpr (Or.inl empty)

private instance (p q : GoursatNamedS3SectionLabels) :
    Finite (GoursatNamedQ p ≃* GoursatNamedQ q) :=
  Finite.of_injective _ DFunLike.coe_injective

abbrev GoursatNamedS3QuintupleLabels :=
  Σ q : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels,
    GoursatNamedQ q.1 ≃* GoursatNamedQ q.2

private def gS3NamedIsoKindsOfSize (n : ℕ)
    (p : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels) :=
  if gS3NamedQuotientSize p.1.val=n then gS3NamedIsoKinds p.1 p.2 else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem goursatNamedS3SixtyQuintuples :
    Nat.card GoursatNamedS3QuintupleLabels=60 ∧
    (∑ p : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels, gS3NamedIsoKindsOfSize 1 p)=36 ∧
    (∑ p : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels, gS3NamedIsoKindsOfSize 2 p)=16 ∧
    (∑ p : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels, gS3NamedIsoKindsOfSize 3 p)=2 ∧
    (∑ p : GoursatNamedS3SectionLabels × GoursatNamedS3SectionLabels, gS3NamedIsoKindsOfSize 6 p)=6 := by
  refine ⟨?_,by decide,by decide,by decide,by decide⟩
  rw [Nat.card_sigma]
  simp only [gS3NamedIsoCount]
  decide

end NamedS3SectionCounts

end

section

section NamedSimpleGroupWitnesses

open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev GoursatNamedA5 := alternatingGroup (Fin 5)
private abbrev GoursatNamedA4 := alternatingGroup (Fin 4)

private theorem goursatNamedA5Card : Nat.card GoursatNamedA5=60 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

private theorem goursatNamedA4Card : Nat.card GoursatNamedA4=12 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

theorem goursatNamedA5QuotientOrders (N : Subgroup GoursatNamedA5) [N.Normal] :
    Nat.card (GoursatNamedA5 ⧸ N)=1 ∨ Nat.card (GoursatNamedA5 ⧸ N)=60 := by
  rcases (simpleExamplesA5MaximalNormalBottom N).1.mp inferInstance with n|n
  · right
    rw [← Subgroup.index_eq_card, n, Subgroup.index_bot,goursatNamedA5Card]
  · left
    rw [← Subgroup.index_eq_card,n,Subgroup.index_top]

theorem goursatNamedA4QuotientOrders (N : Subgroup GoursatNamedA4) [N.Normal] :
    Nat.card (GoursatNamedA4 ⧸ N)=1 ∨ Nat.card (GoursatNamedA4 ⧸ N)=3 ∨
      Nat.card (GoursatNamedA4 ⧸ N)=12 := by
  rcases simpleGroupsEx02Alternating4NormalList N with n|n|n
  · right; right
    rw [← Subgroup.index_eq_card, n, Subgroup.index_bot,goursatNamedA4Card]
  · right; left
    rw [← Subgroup.index_eq_card,n,Subgroup.index_eq_card_div,goursatNamedA4Card,
      alternatingGroup.kleinFour_card_of_card_eq_four (Nat.card_fin 4)]
  · left
    rw [← Subgroup.index_eq_card,n,Subgroup.index_top]

theorem goursatNamedA5A4NoNontrivialCommonQuotient
    (N : Subgroup GoursatNamedA5) [N.Normal] (M : Subgroup GoursatNamedA4) [M.Normal]
    (e : (GoursatNamedA5 ⧸ N) ≃* (GoursatNamedA4 ⧸ M)) : N=⊤ ∧ M=⊤ := by
  have eq := Nat.card_congr e.toEquiv
  have card : Nat.card (GoursatNamedA5 ⧸ N)=1 := by
    rcases goursatNamedA5QuotientOrders N with h|h
    · exact h
    · rcases goursatNamedA4QuotientOrders M with h'|h'|h' <;> omega
  exact ⟨Subgroup.index_eq_one.mp card,Subgroup.index_eq_one.mp (eq.symm.trans card)⟩

private def goursatNamedReverseGraph {A B : Type*} [Group A] [Group B] (f : B →* A) :
    Subgroup (A × B) := (f.prod (MonoidHom.id B)).range

private theorem goursatNamedReverseGraphMembership {A B : Type*} [Group A] [Group B]
    (f : B →* A) (p : A × B) :
    p∈goursatNamedReverseGraph f ↔ f p.2=p.1 := by
  constructor
  · rintro ⟨x,h⟩
    have haveOne := congrArg (fun q : A × B => q.1) h
    have haveTwo := congrArg (fun q : A × B => q.2) h
    change f x=p.1 at haveOne
    change x=p.2 at haveTwo
    exact haveTwo ▸ haveOne
  · intro h
    exact ⟨p.2,Prod.ext h rfl⟩

private theorem goursatNamedReverseGraphEmbedding {A B : Type*} [Group A] [Group B]
    (f : B →* A) (hf : Function.Injective f) :
    (goursatNamedReverseGraph f).map (MonoidHom.fst A B)=f.range ∧
    (goursatNamedReverseGraph f).map (MonoidHom.snd A B)=⊤ ∧
    goursatNamedFirstAxis (goursatNamedReverseGraph f)=⊥ ∧
    goursatNamedSecondAxis (goursatNamedReverseGraph f)=⊥ := by
  refine ⟨?_,?_,?_,?_⟩
  · ext a
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,(goursatNamedReverseGraphMembership f _).mp hp⟩
    · rintro ⟨b,rfl⟩
      exact ⟨(f b,b),(goursatNamedReverseGraphMembership f _).mpr rfl,rfl⟩
  · apply top_unique
    intro b _
    exact ⟨(f b,b),(goursatNamedReverseGraphMembership f _).mpr rfl,rfl⟩
  · ext a
    change (a,1) ∈ goursatNamedReverseGraph f ↔ _
    rw [goursatNamedReverseGraphMembership,Subgroup.mem_bot]
    change f 1=a ↔ a=1
    rw [map_one,eq_comm]
  · ext b
    change (1,b) ∈ goursatNamedReverseGraph f ↔ _
    rw [goursatNamedReverseGraphMembership,Subgroup.mem_bot]
    change f b=1 ↔ b=1
    rw [← map_one f,hf.eq_iff]

noncomputable def goursatNamedA5A4InclusionGraph : Subgroup (GoursatNamedA5 × GoursatNamedA4) :=
  goursatNamedReverseGraph simpleExamplesA5A4Embedding

theorem goursatNamedA5A4InclusionGraphData :
    goursatNamedA5A4InclusionGraph.map (MonoidHom.fst _ _)=simpleExamplesA5A4Embedding.range ∧
    goursatNamedA5A4InclusionGraph.map (MonoidHom.snd _ _)=⊤ ∧
    goursatNamedFirstAxis goursatNamedA5A4InclusionGraph=⊥ ∧
    goursatNamedSecondAxis goursatNamedA5A4InclusionGraph=⊥ ∧
    simpleExamplesA5A4Embedding.range≠⊤ := by
  obtain ⟨h1,h2,h3,h4⟩ := goursatNamedReverseGraphEmbedding simpleExamplesA5A4Embedding
    simpleExamplesA5A4EmbeddingImage.1
  refine ⟨h1,h2,h3,h4,?_⟩
  intro h
  have size := simpleExamplesA5A4EmbeddingImage.2.2.1
  rw [h,Subgroup.card_top,goursatNamedA5Card] at size
  omega

theorem goursatNamedA5Diagonal :
    (goursatNamedGraph (MonoidHom.id GoursatNamedA5)).map (MonoidHom.fst _ _)=⊤ ∧
    (goursatNamedGraph (MonoidHom.id GoursatNamedA5)).map (MonoidHom.snd _ _)=⊤ ∧
    Nat.card (goursatNamedGraph (MonoidHom.id GoursatNamedA5))=60 ∧
    goursatNamedGraph (MonoidHom.id GoursatNamedA5)≠⊤ := by
  obtain ⟨h1,h2,_,_⟩ := goursatNamedGraphProjectionAndAxes (MonoidHom.id GoursatNamedA5)
  rw [MonoidHom.range_eq_top.mpr Function.surjective_id] at h2
  have size : Nat.card (goursatNamedGraph (MonoidHom.id GoursatNamedA5))=60 := by
    exact (Nat.card_congr (MonoidHom.ofInjective
      (f := goursatNamedGraphMap (MonoidHom.id GoursatNamedA5))
      (fun a b e => congrArg (fun x : GoursatNamedA5 × GoursatNamedA5 => x.1) e)).symm.toEquiv).trans
      goursatNamedA5Card
  refine ⟨h1,h2,size,?_⟩
  intro h
  rw [h,Subgroup.card_top,Nat.card_prod,goursatNamedA5Card] at size
  omega

theorem goursatNamedS3QuotientOrders (N : Subgroup GoursatNamedS3) [N.Normal] :
    Nat.card (GoursatNamedS3 ⧸ N)=1 ∨ Nat.card (GoursatNamedS3 ⧸ N)=2 ∨
      Nat.card (GoursatNamedS3 ⧸ N)=6 := by
  rcases (simpleExamplesS3NormalsAndMaximal N).1.mp inferInstance with n|n|n
  · right;right
    rw [← Subgroup.index_eq_card,n,Subgroup.index_bot]
    exact Nat.card_eq_fintype_card.trans (by decide)
  · right;left
    have : simpleExamplesS3Alternating.Normal := n ▸ (inferInstance : N.Normal)
    rw [n]
    exact (Nat.card_congr simpleExamplesS3QuotientC2.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (by decide))
  · left
    rw [← Subgroup.index_eq_card,n,Subgroup.index_top]

private abbrev GoursatNamedA3 := alternatingGroup (Fin 3)
private def goursatNamedA3Cycle : GoursatNamedA3 :=
  ⟨automorphismsS3cycle,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

private theorem goursatNamedA3Card : Nat.card GoursatNamedA3=3 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

private theorem goursatNamedA3CycleGenerates (x : GoursatNamedA3) :
    x ∈ Subgroup.zpowers goursatNamedA3Cycle := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ord : orderOf goursatNamedA3Cycle=3 :=
    orderOf_eq_prime (Subtype.ext (by decide)) (fun e => (by decide :
      automorphismsS3cycle≠1) (congrArg Subtype.val e))
  have generates : Subgroup.zpowers goursatNamedA3Cycle=⊤ :=
    (Subgroup.zpowers goursatNamedA3Cycle).eq_top_of_card_eq
      ((Nat.card_zpowers goursatNamedA3Cycle).trans (ord.trans goursatNamedA3Card.symm))
  exact generates.symm ▸ Subgroup.mem_top x

private noncomputable def goursatNamedC3ToA3 : GoursatNamedC 3 ≃* GoursatNamedA3 :=
  zmodMulEquivOfGenerator goursatNamedA3CycleGenerates goursatNamedA3Card

private noncomputable def goursatNamedC3ToS3 : GoursatNamedC 3 →* GoursatNamedS3 :=
  GoursatNamedA3.subtype.comp goursatNamedC3ToA3.toMonoidHom

private theorem goursatNamedC3ToS3OnOne :
    goursatNamedC3ToS3 (Multiplicative.ofAdd 1)=automorphismsS3cycle := by
  have e := zmodMulEquivOfGenerator_apply_ofAdd_one goursatNamedA3CycleGenerates goursatNamedA3Card
  exact congrArg (fun x : GoursatNamedA3 => x.val) e

private theorem goursatNamedC3ToS3Injective : Function.Injective goursatNamedC3ToS3 :=
  Subtype.val_injective.comp goursatNamedC3ToA3.injective

noncomputable def goursatNamedC3LinkedSubgroup : Subgroup (GoursatNamedS3 × GoursatNamedC 3) :=
  goursatNamedReverseGraph goursatNamedC3ToS3

theorem goursatNamedC3LinkedSubgroupData :
    goursatNamedC3LinkedSubgroup.map (MonoidHom.fst _ _)=alternatingGroup (Fin 3) ∧
    goursatNamedC3LinkedSubgroup.map (MonoidHom.snd _ _)=⊤ ∧
    goursatNamedFirstAxis goursatNamedC3LinkedSubgroup=⊥ ∧
    goursatNamedSecondAxis goursatNamedC3LinkedSubgroup=⊥ ∧
    (∀ N : Subgroup GoursatNamedS3, ∀ _ : N.Normal,
      ¬ Nonempty ((GoursatNamedS3 ⧸ N) ≃* GoursatNamedC 3)) := by
  obtain ⟨a,b,c,d⟩ := goursatNamedReverseGraphEmbedding goursatNamedC3ToS3 goursatNamedC3ToS3Injective
  refine ⟨a.trans ?_,b,c,d,?_⟩
  · unfold goursatNamedC3ToS3
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr goursatNamedC3ToA3.surjective,
      Subgroup.map_top,Subgroup.range_subtype]
  · intro N normal
    rintro ⟨e⟩
    have h := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 3)
    rcases goursatNamedS3QuotientOrders N with h'|h'|h' <;> omega

end NamedSimpleGroupWitnesses

end

section

section NamedFalseNeighbourArguments

variable {G H : Type*} [Group G] [Group H]

theorem goursatNamedNormalProjectionAxisCommutator
    (L : Subgroup (G × H)) [L.Normal] {a : G} {b : H} (pair : (a,b)∈L) (g : G) :
    g*a*g⁻¹*a⁻¹ ∈ goursatNamedFirstAxis L := by
  have conjIn := (inferInstance : L.Normal).conj_mem (a,b) pair (g,1)
  have both := L.mul_mem conjIn (L.inv_mem pair)
  change (g*a*g⁻¹*a⁻¹,1)∈L
  have eq : (((g,1) : G × H)*(a,b)*(g,1)⁻¹)*(a,b)⁻¹ =
      (g*a*g⁻¹*a⁻¹,1) := Prod.ext rfl (by change 1*b*(1 : H)⁻¹*b⁻¹=1; simp)
  exact eq ▸ both

private instance (L : Subgroup (G × H)) [L.Normal] : (goursatNamedFirstAxis L).Normal := by
  unfold goursatNamedFirstAxis
  infer_instance

theorem goursatNamedNormalQuotientProjectionCentral
    (L : Subgroup (G × H)) [L.Normal] {a : G} (inProjection : a∈L.map (MonoidHom.fst G H)) :
    QuotientGroup.mk' (goursatNamedFirstAxis L) a ∈
      Subgroup.center (G ⧸ goursatNamedFirstAxis L) := by
  apply Subgroup.mem_center_iff.mpr
  intro q
  obtain ⟨g,rfl⟩ := (QuotientGroup.mk'_surjective (goursatNamedFirstAxis L)) q
  obtain ⟨⟨a',b⟩,hp,eq⟩ := inProjection
  change a'=a at eq
  subst a'
  let pi := QuotientGroup.mk' (goursatNamedFirstAxis L)
  have one : pi (g*a*g⁻¹*a⁻¹)=1 :=
    (QuotientGroup.eq_one_iff _).mpr (goursatNamedNormalProjectionAxisCommutator L hp g)
  rw [map_mul,map_mul,map_mul,map_inv,map_inv] at one
  change pi g*pi a=pi a*pi g
  have helper (A B : G ⧸ goursatNamedFirstAxis L) (h : A*B*A⁻¹*B⁻¹=1) : A*B=B*A := by
    calc
      A*B = (A*B*A⁻¹*B⁻¹)*(B*A) := by group
      _ = B*A := by rw [h,one_mul]
  exact helper (pi g) (pi a) one

theorem goursatNamedEqualSignIsNotProduct (A B : Subgroup GoursatNamedS3) :
    goursatNamedEqualSign ≠ A.prod B := by
  intro e
  have wholeA : A=⊤ := by
    have h := goursatNamedEqualSignAxesAndOrder.2.1
    rw [e] at h
    apply top_unique
    intro x _
    have present : x∈(A.prod B).map (MonoidHom.fst _ _) := h.symm ▸ Subgroup.mem_top x
    obtain ⟨⟨x',y⟩,xy,eq⟩ := present
    exact (show x'=x from eq) ▸ (Subgroup.mem_prod.mp xy).1
  have wholeB : B=⊤ := by
    have h := goursatNamedEqualSignAxesAndOrder.2.2.1
    rw [e] at h
    apply top_unique
    intro x _
    have present : x∈(A.prod B).map (MonoidHom.snd _ _) := h.symm ▸ Subgroup.mem_top x
    obtain ⟨⟨y,x'⟩,xy,eq⟩ := present
    exact (show x'=x from eq) ▸ (Subgroup.mem_prod.mp xy).2
  exact goursatNamedEqualSignAxesAndOrder.2.2.2.2.2.2 (by rw [e,wholeA,wholeB,Subgroup.top_prod_top])

theorem goursatNamedProjectionOntoWithTrivialFactor
    (L : Subgroup (G × H)) (wholeA : L.map (MonoidHom.fst G H)=⊤)
    (wholeB : L.map (MonoidHom.snd G H)=⊤)
    (small : Subsingleton G ∨ Subsingleton H) : L=⊤ := by
  apply top_unique
  rintro ⟨a,b⟩ _
  rcases small with small|small
  · have hb : b ∈ L.map (MonoidHom.snd G H) := wholeB.symm ▸ Subgroup.mem_top b
    obtain ⟨p,hp,e⟩ := hb
    exact (Prod.ext (Subsingleton.elim p.1 a) (show p.2=b from e) : p=(a,b)) ▸ hp
  · have ha : a ∈ L.map (MonoidHom.fst G H) := wholeA.symm ▸ Subgroup.mem_top a
    obtain ⟨p,hp,e⟩ := ha
    exact (Prod.ext (show p.1=a from e) (Subsingleton.elim p.2 b) : p=(a,b)) ▸ hp

private theorem goursatNamedCardAtLeastTwo {K : Type*} [Group K] [Finite K]
    (h : ¬ Subsingleton K) : 2 ≤ Nat.card K := by
  have nz : 0 < Nat.card K := Nat.card_pos
  by_contra! less
  have eq : Nat.card K=1 := by omega
  exact h (Nat.card_eq_one_iff_unique.mp eq).1

theorem goursatNamedSmallestProperSubdirect [Finite G] [Finite H]
    (L : Subgroup (G × H)) (wholeA : L.map (MonoidHom.fst G H)=⊤)
    (wholeB : L.map (MonoidHom.snd G H)=⊤) (proper : L≠⊤) : 4 ≤ Nat.card (G × H) := by
  rw [Nat.card_prod]
  have a : ¬ Subsingleton G :=
    fun h => proper (goursatNamedProjectionOntoWithTrivialFactor L wholeA wholeB (Or.inl h))
  have b : ¬ Subsingleton H :=
    fun h => proper (goursatNamedProjectionOntoWithTrivialFactor L wholeA wholeB (Or.inr h))
  exact Nat.mul_le_mul (goursatNamedCardAtLeastTwo a) (goursatNamedCardAtLeastTwo b)

end NamedFalseNeighbourArguments

end

section

section NamedSectionCatalogueBridge

variable {G H : Type*} [Group G] [Group H]

private abbrev GoursatRelativeSection (G : Type*) [Group G] :=
  Σ A : Subgroup G, {N : Subgroup A // N.Normal}

private instance (s : GoursatRelativeSection G) : s.2.val.Normal := s.2.property

private abbrev GoursatRelativeSection.quotient (s : GoursatRelativeSection G) :=
  s.1 ⧸ s.2.val

private theorem goursatRelativeAxisRecovers (s : GoursatRelativeSection G) :
    (s.2.val.map s.1.subtype).comap s.1.subtype=s.2.val :=
  Subgroup.comap_map_eq_self_of_injective Subtype.val_injective s.2.val

private def goursatSectionFromRelative (s : GoursatRelativeSection G) : GoursatNamedSection G :=
  ⟨(s.1,s.2.val.map s.1.subtype),
    ⟨fun _ h => by obtain ⟨x,_,rfl⟩ := h; exact x.property,
      (goursatRelativeAxisRecovers s).symm ▸ s.2.property⟩⟩

private def goursatRelativeFromSection (s : GoursatNamedSection G) : GoursatRelativeSection G :=
  ⟨s.ambient,⟨s.relativeAxis,s.property.2⟩⟩

private def goursatRelativeSectionEquiv : GoursatRelativeSection G ≃ GoursatNamedSection G where
  toFun := goursatSectionFromRelative
  invFun := goursatRelativeFromSection
  left_inv s := Sigma.ext rfl (heq_of_eq (Subtype.ext (goursatRelativeAxisRecovers s)))
  right_inv s := Subtype.ext (Prod.ext rfl (by
    change (s.axis.comap s.ambient.subtype).map s.ambient.subtype=s.axis
    rw [Subgroup.map_comap_eq_self]
    rw [Subgroup.range_subtype]
    exact s.property.1))

private def goursatRelativeToAmbientQuotient (s : GoursatRelativeSection G) :
    s.quotient ≃* (goursatRelativeSectionEquiv s).quotient := by
  let : ((s.2.val.map s.1.subtype).comap s.1.subtype).Normal :=
    (goursatRelativeAxisRecovers s).symm ▸ s.2.property
  change (s.1 ⧸ s.2.val) ≃* (s.1 ⧸ (s.2.val.map s.1.subtype).comap s.1.subtype)
  exact QuotientGroup.quotientMulEquivOfEq (goursatRelativeAxisRecovers s).symm

private def goursatDataAsRelativeSections :
    GoursatData G H ≃ Σ q : GoursatRelativeSection G × GoursatRelativeSection H,
      q.1.quotient ≃* q.2.quotient where
  toFun q := ⟨(⟨q.A,⟨q.A0,q.normalA⟩⟩,⟨q.B,⟨q.B0,q.normalB⟩⟩),q.theta⟩
  invFun q :=
    { A := q.1.1.1
      B := q.1.2.1
      A0 := q.1.1.2.val
      B0 := q.1.2.2.val
      normalA := q.1.1.2.property
      normalB := q.1.2.2.property
      theta := q.2 }
  left_inv _ := rfl
  right_inv _ := rfl

private def goursatEquivalenceComposeIso {A B C D : Type*}
    [Group A] [Group B] [Group C] [Group D] (left : A ≃* B) (right : C ≃* D) :
    (A ≃* C) ≃ (B ≃* D) where
  toFun f := left.symm.trans (f.trans right)
  invFun f := left.trans (f.trans right.symm)
  left_inv _ := MulEquiv.ext (fun _ => by simp)
  right_inv _ := MulEquiv.ext (fun _ => by simp)

private def goursatNamedDataByAmbientSections :
    GoursatData G H ≃ Σ q : GoursatNamedSection G × GoursatNamedSection H,
      q.1.quotient ≃* q.2.quotient :=
  goursatDataAsRelativeSections.trans (Equiv.sigmaCongr
    (goursatRelativeSectionEquiv.prodCongr goursatRelativeSectionEquiv)
    (fun p => goursatEquivalenceComposeIso (goursatRelativeToAmbientQuotient p.1)
      (goursatRelativeToAmbientQuotient p.2)))

noncomputable def goursatNamedS3QuintupleCatalogue :
    GoursatData GoursatNamedS3 GoursatNamedS3 ≃ GoursatNamedS3QuintupleLabels :=
  goursatNamedDataByAmbientSections.trans ((Equiv.sigmaCongr
    (goursatNamedS3SectionCatalogue.prodCongr goursatNamedS3SectionCatalogue)
    (fun _ => Equiv.refl _)).symm)

theorem goursatNamedS3DataCount : Nat.card (GoursatData GoursatNamedS3 GoursatNamedS3)=60 :=
  (Nat.card_congr goursatNamedS3QuintupleCatalogue).trans goursatNamedS3SixtyQuintuples.1

theorem goursatNamedS3SubgroupCount : Nat.card (Subgroup (GoursatNamedS3 × GoursatNamedS3))=60 :=
  (Nat.card_congr goursatByPairs).trans goursatNamedS3DataCount

end NamedSectionCatalogueBridge

end

section

section NamedFullProjections

variable {G H : Type*} [Group G] [Group H]

private theorem goursatNamedAxisNormalOfFullAmbient (S : GoursatNamedSection G)
    (full : S.ambient=⊤) : S.axis.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have gIn : g∈S.ambient := full.symm ▸ Subgroup.mem_top g
  exact (GoursatNamedSection.relativeNormal_iff S.ambient S.axis S.property.1).mp
    S.property.2 g gIn n hn

private noncomputable def goursatNamedFullAmbientQuotient
    (S : GoursatNamedSection G) [S.axis.Normal] (full : S.ambient=⊤) :
    S.quotient ≃* (G ⧸ S.axis) := by
  let f := (QuotientGroup.mk' S.axis).comp S.ambient.subtype
  have k : S.relativeAxis=f.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff x.val).symm
  have onto : Function.Surjective f := by
    intro q
    obtain ⟨x,hx⟩ := (QuotientGroup.mk'_surjective S.axis) q
    exact ⟨⟨x,full.symm ▸ Subgroup.mem_top x⟩,hx⟩
  exact (QuotientGroup.quotientMulEquivOfEq k).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

private theorem goursatNamedFullAmbientQuotientOnPairs
    (S : GoursatNamedSection G) [S.axis.Normal] (full : S.ambient=⊤) (x : S.ambient) :
    goursatNamedFullAmbientQuotient S full (QuotientGroup.mk' S.relativeAxis x) =
      QuotientGroup.mk' S.axis x.val := rfl

theorem goursatNamedFullProjectionsQuotientDescription (L : Subgroup (G × H))
    (hA : L.map (MonoidHom.fst G H)=⊤) (hB : L.map (MonoidHom.snd G H)=⊤) :
    ∃ (N : Subgroup G) (M : Subgroup H) (_ : N.Normal) (_ : M.Normal)
      (e : (G ⧸ N) ≃* (H ⧸ M)),
      ∀ a b, (a,b)∈L ↔ e (QuotientGroup.mk' N a)=QuotientGroup.mk' M b := by
  let data := goursatDataByPairs L
  let left : GoursatRelativeSection G := ⟨data.A,⟨data.A0,data.normalA⟩⟩
  let right : GoursatRelativeSection H := ⟨data.B,⟨data.B0,data.normalB⟩⟩
  let A := goursatSectionFromRelative left
  let B := goursatSectionFromRelative right
  have ha : A.ambient=⊤ := hA
  have hb : B.ambient=⊤ := hB
  let : A.axis.Normal := goursatNamedAxisNormalOfFullAmbient A ha
  let : B.axis.Normal := goursatNamedAxisNormalOfFullAmbient B hb
  let eA := goursatNamedFullAmbientQuotient A ha
  let eB := goursatNamedFullAmbientQuotient B hb
  let fA := goursatRelativeToAmbientQuotient left
  let fB := goursatRelativeToAmbientQuotient right
  let theta := fA.symm.trans (data.theta.trans fB)
  refine ⟨A.axis,B.axis,inferInstance,inferInstance,eA.symm.trans (theta.trans eB),?_⟩
  intro a b
  let a' : A.ambient := ⟨a,ha.symm ▸ Subgroup.mem_top a⟩
  let b' : B.ambient := ⟨b,hb.symm ▸ Subgroup.mem_top b⟩
  have eAform := goursatNamedFullAmbientQuotientOnPairs A ha a'
  have eBform : eB (QuotientGroup.mk' B.relativeAxis b')=QuotientGroup.mk' B.axis b :=
    goursatNamedFullAmbientQuotientOnPairs B hb b'
  have formLeft : fA (QuotientGroup.mk' data.A0 a')=QuotientGroup.mk' A.relativeAxis a' := rfl
  have formRight : fB (QuotientGroup.mk' data.B0 b')=QuotientGroup.mk' B.relativeAxis b' := rfl
  have eAL : (eA.symm (QuotientGroup.mk' A.axis a)) = QuotientGroup.mk' A.relativeAxis a' := by
    rw [← eAform]
    exact eA.symm_apply_apply _
  have eBR : (eB.symm (QuotientGroup.mk' B.axis b)) = QuotientGroup.mk' B.relativeAxis b' := by
    rw [← eBform]
    exact eB.symm_apply_apply _
  have core (a : G) (b : H) : (a,b)∈L ↔ (a,b)∈data.subgroup := by rw [subgroupOfGoursatDataByPairs]
  rw [core, GoursatData.mem_subgroup]
  change _ ↔ eB (fB (data.theta (fA.symm (eA.symm (QuotientGroup.mk' A.axis a))))) =
    QuotientGroup.mk' B.axis b
  rw [eAL,← formLeft,fA.symm_apply_apply,← eBform, ← formRight]
  constructor
  · rintro ⟨_,_,h⟩
    exact congrArg eB (congrArg fB h)
  · intro h
    exact ⟨a'.property,b'.property,fB.injective (eB.injective h)⟩

theorem goursatNamedA5A4NoProperSubdirect
    (L : Subgroup (GoursatNamedA5 × GoursatNamedA4))
    (ha : L.map (MonoidHom.fst _ _)=⊤) (hb : L.map (MonoidHom.snd _ _)=⊤) : L=⊤ := by
  obtain ⟨N,M,normA,normB,e,mem⟩ := goursatNamedFullProjectionsQuotientDescription L ha hb
  obtain ⟨eqA,eqB⟩ := goursatNamedA5A4NoNontrivialCommonQuotient N M e
  apply top_unique
  rintro ⟨a,b⟩ _
  apply (mem a b).mpr
  have ea : QuotientGroup.mk' N a=1 := (QuotientGroup.eq_one_iff a).mpr (eqA.symm ▸ Subgroup.mem_top a)
  have eb : QuotientGroup.mk' M b=1 := (QuotientGroup.eq_one_iff b).mpr (eqB.symm ▸ Subgroup.mem_top b)
  rw [ea,eb,map_one]

end NamedFullProjections

end

section

section NamedFullIntegerExamples

private noncomputable def goursatNamedIntegerMultiplicativeQuotient
    (N : Subgroup (Multiplicative ℤ)) [N.Normal] :
    (ℤ ⧸ N.toAddSubgroup) ≃+ Additive ((Multiplicative ℤ) ⧸ N) := by
  let f := (QuotientGroup.mk' N).toAdditive
  have k : N.toAddSubgroup=f.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N:=N) (Multiplicative.ofAdd x)).symm
  have onto : Function.Surjective f := QuotientGroup.mk'_surjective N
  exact (QuotientAddGroup.quotientAddEquivOfEq k).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f onto)

private theorem goursatNamedIntegerMultiplicativeQuotientMk
    (N : Subgroup (Multiplicative ℤ)) [N.Normal] (a : ℤ) :
    goursatNamedIntegerMultiplicativeQuotient N (QuotientAddGroup.mk' N.toAddSubgroup a)
      = QuotientGroup.mk' N (Multiplicative.ofAdd a) := rfl

theorem goursatNamedAllIntegerSubdirectForms (L : AddSubgroup (ℤ × ℤ))
    (ha : L.map (AddMonoidHom.fst ℤ ℤ)=⊤) (hb : L.map (AddMonoidHom.snd ℤ ℤ)=⊤) :
    (∀ a b : ℤ, (a,b)∈L ↔ b=a) ∨ (∀ a b : ℤ, (a,b)∈L ↔ b= -a) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ u : (ZMod n)ˣ,
      ∀ a b : ℤ, (a,b)∈L ↔ Int.ModEq n (u.val.val*a) b := by
  let e := MulEquiv.prodMultiplicative ℤ ℤ
  let S := L.toSubgroup.map e.toMonoidHom
  have membership (a b : ℤ) :
      (Multiplicative.ofAdd a,Multiplicative.ofAdd b) ∈ S ↔ (a,b)∈L := by
    change (Multiplicative.ofAdd a,Multiplicative.ofAdd b) ∈ L.toSubgroup.map e.toMonoidHom ↔ _
    rw [Subgroup.mem_map_equiv]
    rfl
  have first : S.map (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))=⊤ := by
    apply top_unique
    intro x _
    have xIn : x.toAdd ∈ L.map (AddMonoidHom.fst ℤ ℤ) := ha.symm ▸ AddSubgroup.mem_top _
    obtain ⟨p,hp,h⟩ := xIn
    exact ⟨(Multiplicative.ofAdd p.1,Multiplicative.ofAdd p.2),(membership _ _).mpr hp,
      congrArg Multiplicative.ofAdd h⟩
  have second : S.map (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ))=⊤ := by
    apply top_unique
    intro x _
    have xIn : x.toAdd ∈ L.map (AddMonoidHom.snd ℤ ℤ) := hb.symm ▸ AddSubgroup.mem_top _
    obtain ⟨p,hp,h⟩ := xIn
    exact ⟨(Multiplicative.ofAdd p.1,Multiplicative.ofAdd p.2),(membership _ _).mpr hp,
      congrArg Multiplicative.ofAdd h⟩
  obtain ⟨N,M,nN,nM,f,formula⟩ := goursatNamedFullProjectionsQuotientDescription S first second
  let N' : AddSubgroup ℤ := N.toAddSubgroup
  let M' : AddSubgroup ℤ := M.toAddSubgroup
  let e1 := goursatNamedIntegerMultiplicativeQuotient N
  let e2 := goursatNamedIntegerMultiplicativeQuotient M
  let f' : (ℤ ⧸ N') ≃+ (ℤ ⧸ M') := e1.trans (f.toAdditive.trans e2.symm)
  have shape (a b : ℤ) :
      (a,b)∈L ↔ f' (QuotientAddGroup.mk' N' a)=QuotientAddGroup.mk' M' b := by
    rw [← membership]
    have h := formula (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
    rw [h]
    have ea : e1 (QuotientAddGroup.mk' N' a)=QuotientGroup.mk' N (Multiplicative.ofAdd a) :=
      goursatNamedIntegerMultiplicativeQuotientMk N a
    have eb : e2 (QuotientAddGroup.mk' M' b)=QuotientGroup.mk' M (Multiplicative.ofAdd b) :=
      goursatNamedIntegerMultiplicativeQuotientMk M b
    change _ = _ ↔ e2.symm (f.toAdditive (e1 (QuotientAddGroup.mk' N' a)))=QuotientAddGroup.mk' M' b
    rw [ea, ← e2.symm_apply_apply (QuotientAddGroup.mk' M' b),eb]
    exact e2.symm.injective.eq_iff.symm
  obtain ⟨m,eM⟩ := goursatNamedIntegerAxisIsMultiples N'
  obtain ⟨n,eN⟩ := goursatNamedIntegerAxisIsMultiples M'
  let aM := QuotientAddGroup.quotientAddEquivOfEq eM
  let aN := QuotientAddGroup.quotientAddEquivOfEq eN
  let theta := aM.symm.trans (f'.trans aN)
  have thetaShape (a b : ℤ) :
      (a,b)∈L ↔ theta (QuotientAddGroup.mk' (AddSubgroup.zmultiples (m : ℤ)) a)=
        QuotientAddGroup.mk' (AddSubgroup.zmultiples (n : ℤ)) b := by
    rw [shape]
    change _ = _ ↔ aN (f' (aM.symm (QuotientAddGroup.mk' _ a)))=QuotientAddGroup.mk' _ b
    have ea : aM (QuotientAddGroup.mk' N' a)=QuotientAddGroup.mk' _ a := rfl
    have eb : aN (QuotientAddGroup.mk' M' b)=QuotientAddGroup.mk' _ b := rfl
    rw [← ea, aM.symm_apply_apply, ← eb, aN.injective.eq_iff]
  obtain ⟨_,diagonal,unitForm⟩ := goursatNamedIntegerSectionsForceNamedForms L theta thetaShape
  by_cases zero : m=0
  · rcases diagonal zero with good|good
    · exact Or.inl good
    · exact Or.inr (Or.inl good)
  · exact Or.inr (Or.inr ⟨m,Nat.pos_of_ne_zero zero,unitForm (Nat.pos_of_ne_zero zero)⟩)

end NamedFullIntegerExamples

end

section

section DiagonalExercises

open scoped Pointwise RightActions
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev GoursatExerciseC (n : ℕ) := Multiplicative (ZMod n)
private abbrev GoExS3 := Equiv.Perm (Fin 3)
private def goExCGen (n : ℕ) : GoursatExerciseC n := Multiplicative.ofAdd 1

def goursatExerciseDiagonal (G : Type*) [Group G] : Subgroup (G × G) where
  carrier := {x | x.1=x.2}
  one_mem' := rfl
  mul_mem' {_x _y} hx hy := congrArg₂ (· * ·) hx hy
  inv_mem' {_x} hx := congrArg Inv.inv hx

private theorem goExDiagonalMem {G : Type*} [Group G] (x : G × G) :
    x ∈ goursatExerciseDiagonal G ↔ x.1=x.2 := Iff.rfl

private theorem goExFirstFactorMem {G H : Type*} [Group G] [Group H] (x : G × H) :
    x ∈ firstFactor G H ↔ x.2=1 := by simp [firstFactor,Subgroup.mem_prod,Subgroup.mem_bot]

private theorem goExSecondFactorMem {G H : Type*} [Group G] [Group H] (x : G × H) :
    x ∈ secondFactor G H ↔ x.1=1 := by simp [secondFactor,Subgroup.mem_prod,Subgroup.mem_bot]

def goursatEx04DiagonalIso (G : Type*) [Group G] : G ≃* goursatExerciseDiagonal G where
  toFun x := ⟨(x,x),rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.property)
  map_mul' _ _ := rfl

theorem goursatEx04DiagonalAxisIntersections (G : Type*) [Group G] :
    goursatExerciseDiagonal G ⊓ firstFactor G G = ⊥ ∧
      goursatExerciseDiagonal G ⊓ secondFactor G G = ⊥ := by
  constructor
  · apply le_bot_iff.mp
    rintro z ⟨hz,ha⟩
    have right := (goExFirstFactorMem z).mp ha
    exact Subgroup.mem_bot.mpr (Prod.ext (((goExDiagonalMem z).mp hz).trans right) right)
  · apply le_bot_iff.mp
    rintro z ⟨hz,hb⟩
    have left := (goExSecondFactorMem z).mp hb
    exact Subgroup.mem_bot.mpr (Prod.ext left (((goExDiagonalMem z).mp hz).symm.trans left))

theorem goursatEx04PrimeDiagonal (p : ℕ) (prime : p.Prime) :
    Nat.card (goursatExerciseDiagonal (GoursatExerciseC p)) = p ∧
      goursatExerciseDiagonal (GoursatExerciseC p) ≠ ⊥ ∧
      IsPGroup p (GoursatExerciseC p) ∧ Nat.card (GoursatExerciseC p × GoursatExerciseC p)=p*p := by
  let : NeZero p := ⟨prime.ne_zero⟩
  have card : Nat.card (GoursatExerciseC p)=p := Nat.card_zmod p
  have diagonal := (Nat.card_congr (goursatEx04DiagonalIso (GoursatExerciseC p)).toEquiv).symm.trans card
  refine ⟨diagonal,?_ ,?_ ,?_⟩
  · intro eq
    rw [eq,Subgroup.card_bot] at diagonal
    exact prime.ne_one diagonal.symm
  · intro x
    refine ⟨1,?_⟩
    have h := pow_card_eq_one' (x:=x)
    rw [card] at h
    simpa only [pow_one] using h
  · rw [Nat.card_prod,card]

theorem goursatEx04AmbientOrderAtLeastFour {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (L : Subgroup (G × H)) (nontrivial : L≠⊥)
    (left : L ⊓ firstFactor G H=⊥) (right : L ⊓ secondFactor G H=⊥) : 4 ≤ Nat.card (G × H) := by
  have posG : 0 < Nat.card G := Nat.card_pos
  have posH : 0 < Nat.card H := Nat.card_pos
  have nonOneG : Nat.card G≠1 := by
    intro one
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp one).1
    apply nontrivial
    apply le_bot_iff.mp
    intro z hz
    have h : z ∈ L ⊓ secondFactor G H := ⟨hz,(goExSecondFactorMem z).mpr (Subsingleton.elim _ _)⟩
    exact right ▸ h
  have nonOneH : Nat.card H≠1 := by
    intro one
    let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp one).1
    apply nontrivial
    apply le_bot_iff.mp
    intro z hz
    have h : z ∈ L ⊓ firstFactor G H := ⟨hz,(goExFirstFactorMem z).mpr (Subsingleton.elim _ _)⟩
    exact left ▸ h
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (by omega : 2 ≤ Nat.card G) (by omega : 2 ≤ Nat.card H)

theorem goursatEx06DiagonalProjections {G : Type*} [Group G] :
    (goursatExerciseDiagonal G).map (MonoidHom.fst G G) = ⊤ ∧
      (goursatExerciseDiagonal G).map (MonoidHom.snd G G) = ⊤ := by
  constructor
  · exact top_unique fun g _ => ⟨(g,g),rfl,rfl⟩
  · exact top_unique fun g _ => ⟨(g,g),rfl,rfl⟩

theorem goursatEx06DiagonalNotProduct (G : Type*) [Group G] [Nontrivial G] :
    goursatExerciseDiagonal G ≠ ((goursatExerciseDiagonal G).map (MonoidHom.fst G G)).prod
      ((goursatExerciseDiagonal G).map (MonoidHom.snd G G)) := by
  rw [goursatEx06DiagonalProjections.1,goursatEx06DiagonalProjections.2,Subgroup.top_prod_top]
  intro eq
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have h : (g,1) ∈ goursatExerciseDiagonal G := eq.symm ▸ Subgroup.mem_top _
  exact hg ((goExDiagonalMem _).mp h)

theorem goursatEx06NormalNonproductDiagonal :
    (goursatExerciseDiagonal (GoursatExerciseC 2)).Normal ∧
      goursatExerciseDiagonal (GoursatExerciseC 2) ≠
        ((goursatExerciseDiagonal (GoursatExerciseC 2)).map (MonoidHom.fst _ _)).prod
          ((goursatExerciseDiagonal (GoursatExerciseC 2)).map (MonoidHom.snd _ _)) :=
  ⟨inferInstance,goursatEx06DiagonalNotProduct _⟩

theorem goursatEx07LeftCosetEquation {G : Type*} [Group G] (x : G × G) :
    x • (goursatExerciseDiagonal G : Set (G × G)) = {y | y.1*y.2⁻¹=x.1*x.2⁻¹} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change (x.1*z.1)*(x.2*z.2)⁻¹=x.1*x.2⁻¹
    rw [(goExDiagonalMem z).mp hz]
    group
  · intro h
    change y.1*y.2⁻¹=x.1*x.2⁻¹ at h
    have equal : x.1⁻¹*y.1=x.2⁻¹*y.2 := by
      calc
        _ = x.1⁻¹*(y.1*y.2⁻¹)*y.2 := by group
        _ = _ := by rw [h]; group
    exact ⟨(x.1⁻¹*y.1,x.2⁻¹*y.2),equal,Prod.ext (by change x.1*(x.1⁻¹*y.1)=y.1; group)
      (by change x.2*(x.2⁻¹*y.2)=y.2; group)⟩

theorem goursatEx07RightCosetEquation {G : Type*} [Group G] (x : G × G) :
    (goursatExerciseDiagonal G : Set (G × G)) <• x = {y | y.1⁻¹*y.2=x.1⁻¹*x.2} := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    change (z.1*x.1)⁻¹*(z.2*x.2)=x.1⁻¹*x.2
    rw [(goExDiagonalMem z).mp hz]
    group
  · intro h
    change y.1⁻¹*y.2=x.1⁻¹*x.2 at h
    have equal : y.1*x.1⁻¹=y.2*x.2⁻¹ := by
      calc
        _ = y.1*(x.1⁻¹*x.2)*x.2⁻¹ := by group
        _ = _ := by rw [← h]; group
    exact ⟨(y.1*x.1⁻¹,y.2*x.2⁻¹),equal,Prod.ext (by change (y.1*x.1⁻¹)*x.1=y.1; group)
      (by change (y.2*x.2⁻¹)*x.2=y.2; group)⟩

noncomputable def goursatEx07LeftCosetsByRepresentatives (G : Type*) [Group G] :
    G ≃ Set.range (fun x : G × G => x • (goursatExerciseDiagonal G : Set (G × G))) := by
  let f (z : G) : Set.range (fun x : G × G => x • (goursatExerciseDiagonal G : Set (G × G))) :=
    ⟨(z,1) • (goursatExerciseDiagonal G : Set (G × G)),⟨(z,1),rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    have h : (x,1) ∈ (x,(1 : G)) • (goursatExerciseDiagonal G : Set (G × G)) := by
      rw [goursatEx07LeftCosetEquation]
      exact rfl
    have same := congrArg Subtype.val he
    change (x,(1 : G)) • (goursatExerciseDiagonal G : Set (G × G)) =
      (y,(1 : G)) • (goursatExerciseDiagonal G : Set (G × G)) at same
    rw [same,goursatEx07LeftCosetEquation] at h
    change x*1⁻¹=y*1⁻¹ at h
    exact mul_right_cancel h
  · rintro ⟨_,⟨⟨x,y⟩,rfl⟩⟩
    refine ⟨x*y⁻¹,Subtype.ext ?_⟩
    change (x*y⁻¹,(1 : G)) • (goursatExerciseDiagonal G : Set (G × G)) =
      (x,y) • (goursatExerciseDiagonal G : Set (G × G))
    rw [goursatEx07LeftCosetEquation,goursatEx07LeftCosetEquation]
    simp

theorem goursatEx07AllCosetsAgreeIffAbelian (G : Type*) [Group G] :
    (∀ x : G × G, x • (goursatExerciseDiagonal G : Set (G × G)) =
      (goursatExerciseDiagonal G : Set (G × G)) <• x) ↔ ∀ s t : G, s*t=t*s := by
  constructor
  · intro eq s t
    have mem : (s*t,t) ∈ (s,(1 : G)) • (goursatExerciseDiagonal G : Set (G × G)) := by
      exact ⟨(t,t),rfl,Prod.ext rfl (one_mul _)⟩
    rw [eq,goursatEx07RightCosetEquation] at mem
    have h : (s*t)⁻¹*t=s⁻¹*1 := mem
    have inv := congrArg Inv.inv h
    calc
      _ = t*((((s*t)⁻¹)*t)⁻¹) := by group
      _ = _ := by rw [inv]; group
  · intro commute x
    rw [goursatEx07LeftCosetEquation,goursatEx07RightCosetEquation]
    ext y
    change y.1*y.2⁻¹=x.1*x.2⁻¹ ↔ y.1⁻¹*y.2=x.1⁻¹*x.2
    constructor
    · intro h
      have inv := congrArg Inv.inv h
      rw [mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,commute y.2 y.1⁻¹,commute x.2 x.1⁻¹] at inv
      exact inv
    · intro h
      have inv := congrArg Inv.inv h
      rw [mul_inv_rev,inv_inv,mul_inv_rev,inv_inv,commute y.2⁻¹ y.1,commute x.2⁻¹ x.1] at inv
      exact inv

theorem goursatEx07S3LeftCosetNotRight :
    ∀ x : GoExS3 × GoExS3, ((1 : GoExS3),automorphismsS3cycle) •
      (goursatExerciseDiagonal GoExS3 : Set (GoExS3 × GoExS3)) ≠
      (goursatExerciseDiagonal GoExS3 : Set (GoExS3 × GoExS3)) <• x := by
  intro x eq
  have one : ((1 : GoExS3),automorphismsS3cycle) ∈
      ((1 : GoExS3),automorphismsS3cycle) • (goursatExerciseDiagonal GoExS3 : Set (GoExS3 × GoExS3)) := by
    rw [goursatEx07LeftCosetEquation]
    exact rfl
  have two : (automorphismsS3t12,automorphismsS3t13) ∈
      ((1 : GoExS3),automorphismsS3cycle) • (goursatExerciseDiagonal GoExS3 : Set (GoExS3 × GoExS3)) := by
    rw [goursatEx07LeftCosetEquation]
    exact (by decide : automorphismsS3t12*automorphismsS3t13⁻¹=1*automorphismsS3cycle⁻¹)
  rw [eq,goursatEx07RightCosetEquation] at one two
  have oneValue : 1⁻¹*automorphismsS3cycle=x.1⁻¹*x.2 := one
  have twoValue : automorphismsS3t12⁻¹*automorphismsS3t13=x.1⁻¹*x.2 := two
  exact (by decide : 1⁻¹*automorphismsS3cycle≠automorphismsS3t12⁻¹*automorphismsS3t13)
    (oneValue.trans twoValue.symm)

end DiagonalExercises

end

section

section BezoutAndPairsExercises

open scoped Pointwise
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms

variable {G H : Type*} [Group G] [Group H]

private theorem goExBezoutKillsCoordinate {x : G} {y : H} (m n : ℕ) (u v : ℤ)
    (hx : x^m=1) (hy : y^n=1) (h : u*m+v*n=1) :
    (x,y)^(v*n : ℤ)=(x,1) ∧ (x,y)^(u*m : ℤ)=(1,y) := by
  have hx' : x^(m : ℤ)=1 := by simpa only [zpow_natCast] using hx
  have hy' : y^(n : ℤ)=1 := by simpa only [zpow_natCast] using hy
  constructor
  · apply Prod.ext
    · change x ^ (v*n : ℤ) = x
      calc
        _ = x ^ (1-(m : ℤ)*u) := by congr 1; linarith
        _ = _ := by rw [zpow_sub,zpow_mul,hx',one_zpow,zpow_one,inv_one,mul_one]
    · change y ^ (v*n : ℤ) = 1
      rw [mul_comm,zpow_mul,hy',one_zpow]
  · apply Prod.ext
    · change x ^ (u*m : ℤ) = 1
      rw [mul_comm,zpow_mul,hx',one_zpow]
    · change y ^ (u*m : ℤ) = y
      calc
        _ = y ^ (1-(n : ℤ)*v) := by congr 1; linarith
        _ = _ := by rw [zpow_sub,zpow_mul,hy',one_zpow,zpow_one,inv_one,mul_one]

private theorem goExBezoutForCoprime {m n : ℕ} (co : m.Coprime n) :
    ∃ u v : ℤ, u*m+v*n=1 := by
  let a := Int.gcdA (m : ℤ) n
  let b := Int.gcdB (m : ℤ) n
  have eq := Int.gcd_eq_gcd_ab (m : ℤ) n
  rw [Int.gcd_natCast_natCast,co.gcd_eq_one] at eq
  exact ⟨a,b,by simpa only [a,b,mul_comm,Int.natCast_one] using eq.symm⟩

theorem goursatEx05AxisSplittingByBezout (L : Subgroup (G × H)) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (different : p≠q)
    (ordersG : ∀ x : G, ∃ i : ℕ, orderOf x=p^i)
    (ordersH : ∀ y : H, ∃ j : ℕ, orderOf y=q^j) :
    (L : Set (G × H)) = (L ⊓ firstFactor G H : Subgroup (G × H)) *
      (L ⊓ secondFactor G H : Subgroup (G × H)) := by
  have parts (x : G) (y : H) (hxy : (x,y)∈L) : (x,1)∈L ∧ (1,y)∈L := by
    obtain ⟨i,hi⟩ := ordersG x
    obtain ⟨j,hj⟩ := ordersH y
    obtain ⟨u,v,bezout⟩ := goExBezoutForCoprime (Nat.coprime_pow_primes i j hp hq different)
    have powerX := pow_orderOf_eq_one x
    have powerY := pow_orderOf_eq_one y
    rw [hi] at powerX
    rw [hj] at powerY
    have split := goExBezoutKillsCoordinate (p^i) (q^j) u v powerX powerY bezout
    exact ⟨split.1 ▸ L.zpow_mem hxy (v*(q^j : ℕ)),split.2 ▸ L.zpow_mem hxy (u*(p^i : ℕ))⟩
  ext z
  constructor
  · intro hz
    have s := parts z.1 z.2 hz
    exact ⟨(z.1,1),⟨s.1,(goExFirstFactorMem _).mpr rfl⟩,
      (1,z.2),⟨s.2,(goExSecondFactorMem _).mpr rfl⟩,
      Prod.ext (mul_one _) (one_mul _)⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact L.mul_mem hx.1 hy.1

theorem goursatEx05ProjectionsAreAxisProducts (L : Subgroup (G × H))
    (split : (L : Set (G × H)) = (L ⊓ firstFactor G H : Subgroup (G × H)) *
      (L ⊓ secondFactor G H : Subgroup (G × H))) :
    axisA L=⊤ ∧ axisB L=⊤ ∧ L=(projectionA L).prod (projectionB L) := by
  have part (x : G) (y : H) (member : (x,y)∈L) : (x,1)∈L ∧ (1,y)∈L := by
    change (x,y) ∈ (L : Set (G × H)) at member
    rw [split] at member
    obtain ⟨a,ha,b,hb,ab⟩ := member
    have ah := (goExFirstFactorMem a).mp ha.2
    have bh := (goExSecondFactorMem b).mp hb.2
    have eA : a=(x,1) := Prod.ext (by have h := congrArg Prod.fst ab; simpa only [Prod.fst_mul,bh,mul_one] using h) ah
    have eB : b=(1,y) := Prod.ext bh (by have h := congrArg Prod.snd ab; simpa only [Prod.snd_mul,ah,one_mul] using h)
    exact ⟨eA ▸ ha.1,eB ▸ hb.1⟩
  refine ⟨top_unique fun a _ => ?_,top_unique fun b _ => ?_,?_⟩
  · obtain ⟨z,h⟩ := projectA_surjective L a
    have m := (part z.val.1 z.val.2 z.property).1
    have e : z.val.1=a.val := congrArg Subtype.val h
    exact (axisA_mem L _).mpr (e ▸ m)
  · obtain ⟨z,h⟩ := projectB_surjective L b
    have m := (part z.val.1 z.val.2 z.property).2
    have e : z.val.2=b.val := congrArg Subtype.val h
    exact (axisB_mem L _).mpr (e ▸ m)
  · ext z
    constructor
    · intro h
      exact ⟨⟨z,h,rfl⟩,⟨z,h,rfl⟩⟩
    · rintro ⟨⟨x,hx,e₁⟩,⟨y,hy,e₂⟩⟩
      have ha := (part x.1 x.2 hx).1
      have hb := (part y.1 y.2 hy).2
      change x.1=z.1 at e₁
      change y.2=z.2 at e₂
      rw [e₁] at ha
      rw [e₂] at hb
      have m := L.mul_mem ha hb
      convert m using 1
      exact Prod.ext (mul_one _).symm (one_mul _).symm

theorem goursatEx10WellDefinedByAxisMultiplication (L : Subgroup (G × H))
    (a a' : projectionA L) (b b' : projectionB L)
    (ha : (a.val,b.val)∈L) (hb : (a'.val,b'.val)∈L)
    (eq : (a : projectionA L ⧸ axisA L) = a') :
    (b : projectionB L ⧸ axisB L) = b' := by
  have h₁ : a⁻¹*a'∈axisA L := QuotientGroup.eq.mp eq
  have h₂ : (a'.val,b.val)∈L := by
    have product := L.mul_mem ha ((axisA_mem L (a⁻¹*a')).mp h₁)
    convert product using 1
    exact Prod.ext (by change a'.val=a.val*(a.val⁻¹*a'.val); group)
      (by change b.val=b.val*1; group)
  have h₃ : (1,b.val⁻¹*b'.val)∈L := by
    have product := L.mul_mem (L.inv_mem h₂) hb
    convert product using 1
    exact Prod.ext (by change 1=a'.val⁻¹*a'.val; group) rfl
  exact QuotientGroup.eq.mpr ((axisB_mem L _).mpr h₃)

theorem goursatEx10InjectiveByCancelingAxisMultiplication (L : Subgroup (G × H))
    (a a' : projectionA L) (b b' : projectionB L)
    (ha : (a.val,b.val)∈L) (hb : (a'.val,b'.val)∈L)
    (eq : (b : projectionB L ⧸ axisB L) = b') :
    (a : projectionA L ⧸ axisA L) = a' := by
  have h₁ : b⁻¹*b'∈axisB L := QuotientGroup.eq.mp eq
  have h₂ : (1,b.val⁻¹*b'.val)∈L := (axisB_mem L _).mp h₁
  have h₃ := L.mul_mem (L.mul_mem (L.inv_mem ha) hb) (L.inv_mem h₂)
  apply QuotientGroup.eq.mpr
  apply (axisA_mem L _).mpr
  convert h₃ using 1
  exact Prod.ext (by change a.val⁻¹*a'.val=(a.val⁻¹*a'.val)*1⁻¹; group)
    (by change 1=(b.val⁻¹*b'.val)*(b.val⁻¹*b'.val)⁻¹; group)

private noncomputable def goEx10PairedRight (L : Subgroup (G × H)) (a : projectionA L) : projectionB L :=
  projectB L ((projectA_surjective L a).choose)

private theorem goEx10ChosenPair (L : Subgroup (G × H)) (a : projectionA L) :
    (a.val,(goEx10PairedRight L a).val)∈L := by
  have eq : ((projectA_surjective L a).choose : G × H).1=a.val :=
    congrArg Subtype.val (projectA_surjective L a).choose_spec
  change (a.val,((projectA_surjective L a).choose : G × H).2)∈L
  rw [← eq]
  exact (projectA_surjective L a).choose.property

noncomputable def goursatEx10MapByPairedCosets (L : Subgroup (G × H)) :
    projectionA L ⧸ axisA L → projectionB L ⧸ axisB L :=
  Quotient.lift (fun a => (goEx10PairedRight L a : projectionB L ⧸ axisB L))
    (fun a a' h => goursatEx10WellDefinedByAxisMultiplication L a a'
      (goEx10PairedRight L a) (goEx10PairedRight L a') (goEx10ChosenPair L a) (goEx10ChosenPair L a')
      (Quotient.sound h))

theorem goursatEx10MapByPairedCosetsInjective (L : Subgroup (G × H)) :
    Function.Injective (goursatEx10MapByPairedCosets L) := by
  intro x y heq
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (axisA L) x
  obtain ⟨a',rfl⟩ := QuotientGroup.mk'_surjective (axisA L) y
  exact goursatEx10InjectiveByCancelingAxisMultiplication L a a'
    (goEx10PairedRight L a) (goEx10PairedRight L a') (goEx10ChosenPair L a) (goEx10ChosenPair L a') heq

theorem goursatEx10FalseCommutationWitness :
    let a := automorphismsS3cycle
    let a' := a*automorphismsS3t12
    a⁻¹*a'=automorphismsS3t12 ∧ ¬ Commute (a⁻¹*a') a := by
  have equality : automorphismsS3cycle⁻¹*(automorphismsS3cycle*automorphismsS3t12) =
      automorphismsS3t12 := by group
  refine ⟨equality,?_⟩
  rw [equality]
  exact (by decide : automorphismsS3t12*automorphismsS3cycle ≠ automorphismsS3cycle*automorphismsS3t12)

private def goEx10Parity : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def goEx10ParityPairs : AddSubgroup (ZMod 2 × ZMod 4) where
  carrier := {x | x.1=goEx10Parity x.2}
  zero_mem' := (map_zero goEx10Parity).symm
  add_mem' {x y} hx hy := by
    change x.1+y.1=goEx10Parity (x.2+y.2)
    rw [map_add,(show x.1=goEx10Parity x.2 from hx),(show y.1=goEx10Parity y.2 from hy)]
  neg_mem' {x} hx := by
    change -x.1=goEx10Parity (-x.2)
    rw [map_neg,(show x.1=goEx10Parity x.2 from hx)]

theorem goursatEx10FalseGraphWitness :
    ((0,0) : ZMod 2 × ZMod 4)∈goEx10ParityPairs ∧
      ((0,2) : ZMod 2 × ZMod 4)∈goEx10ParityPairs ∧ (0 : ZMod 4)≠2 := by
  change (0 : ZMod 2)=goEx10Parity 0 ∧ (0 : ZMod 2)=goEx10Parity 2 ∧ _
  decide

end BezoutAndPairsExercises

end

section

section ProductCriterionExercises

variable {G H : Type*} [Group G] [Group H]

private theorem goExProductWhenAxesTop (L : Subgroup (G × H))
    (topA : axisA L=⊤) (topB : axisB L=⊤) : L=(projectionA L).prod (projectionB L) := by
  let : Subsingleton (projectionB L ⧸ axisB L) := QuotientGroup.subsingleton_iff.mpr topB
  have trivialA : Subsingleton (projectionA L ⧸ axisA L) := QuotientGroup.subsingleton_iff.mpr topA
  conv_lhs => rw [← subgroupOfGoursatDataByPairs L]
  ext ⟨a,b⟩
  rw [(goursatDataByPairs L).mem_subgroup]
  change (∃ (ha : a ∈ projectionA L) (hb : b ∈ projectionB L),
    goursatCosetIsoByPairs L (QuotientGroup.mk' (axisA L) ⟨a,ha⟩) =
      QuotientGroup.mk' (axisB L) ⟨b,hb⟩) ↔ a∈projectionA L ∧ b∈projectionB L
  exact ⟨fun ⟨ha,hb,_⟩ => ⟨ha,hb⟩,fun ⟨ha,hb⟩ => ⟨ha,hb,Subsingleton.elim _ _⟩⟩

private theorem goExProductWhenLeftAxisTop (L : Subgroup (G × H)) (topA : axisA L=⊤) :
    L=(projectionA L).prod (projectionB L) := by
  let : Subsingleton (projectionA L ⧸ axisA L) := QuotientGroup.subsingleton_iff.mpr topA
  let : Subsingleton (projectionB L ⧸ axisB L) :=
    ⟨fun x y => (goursatCosetIsoByPairs L).symm.injective (Subsingleton.elim _ _)⟩
  exact goExProductWhenAxesTop L topA (QuotientGroup.subsingleton_iff.mp inferInstance)

theorem goursatEx06ProductIffContainsFirstAxis (L : Subgroup (G × H)) :
    L=(projectionA L).prod (projectionB L) ↔
      (projectionA L).prod (⊥ : Subgroup H) ≤ L := by
  constructor
  · intro eq x hx
    have mem : x.2=1 := Subgroup.mem_bot.mp hx.2
    have both : x ∈ (projectionA L).prod (projectionB L) := ⟨hx.1,mem.symm ▸ (projectionB L).one_mem⟩
    exact eq.symm ▸ both
  · intro contain
    apply goExProductWhenLeftAxisTop L
    apply top_unique
    intro a _
    exact (axisA_mem L a).mpr (contain (show (a.val,1) ∈ (projectionA L).prod (⊥ : Subgroup H) from
      ⟨a.property,Subgroup.one_mem _⟩))

theorem goursatEx06ProductIffContainsSecondAxis (L : Subgroup (G × H)) :
    L=(projectionA L).prod (projectionB L) ↔
      (⊥ : Subgroup G).prod (projectionB L) ≤ L := by
  constructor
  · intro eq x hx
    have mem : x.1=1 := Subgroup.mem_bot.mp hx.1
    have both : x ∈ (projectionA L).prod (projectionB L) := ⟨mem.symm ▸ (projectionA L).one_mem,hx.2⟩
    exact eq.symm ▸ both
  · intro contain
    have topB : axisB L=⊤ := top_unique fun b _ =>
      (axisB_mem L b).mpr (contain (show (1,b.val) ∈ (⊥ : Subgroup G).prod (projectionB L) from
        ⟨Subgroup.one_mem _,b.property⟩))
    let : Subsingleton (projectionB L ⧸ axisB L) := QuotientGroup.subsingleton_iff.mpr topB
    let : Subsingleton (projectionA L ⧸ axisA L) :=
      ⟨fun x y => (goursatCosetIsoByPairs L).injective (Subsingleton.elim _ _)⟩
    exact goExProductWhenAxesTop L (QuotientGroup.subsingleton_iff.mp inferInstance) topB

theorem goursatEx06CoprimeByCommonQuotient [Finite G] [Finite H] (L : Subgroup (G × H))
    (co : (Nat.card G).Coprime (Nat.card H)) :
    L=(projectionA L).prod (projectionB L) := by
  have left : Nat.card (projectionA L ⧸ axisA L) ∣ Nat.card G :=
    (axisA L).index_dvd_card.trans (projectionA L).card_subgroup_dvd_card
  have right : Nat.card (projectionB L ⧸ axisB L) ∣ Nat.card H :=
    (axisB L).index_dvd_card.trans (projectionB L).card_subgroup_dvd_card
  have equal := Nat.card_congr (goursatCosetIsoByPairs L).toEquiv
  have both := Nat.dvd_gcd left (equal.symm ▸ right)
  rw [co.gcd_eq_one] at both
  let : Subsingleton (projectionA L ⧸ axisA L) :=
    (Nat.card_eq_one_iff_unique.mp (Nat.dvd_one.mp both)).1
  exact goExProductWhenLeftAxisTop L (QuotientGroup.subsingleton_iff.mp inferInstance)

theorem goursatEx05ProductByEqualQuotientOrders (L : Subgroup (G × H)) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (different : p≠q)
    (ordersG : ∀ x : G, ∃ i : ℕ, orderOf x=p^i)
    (ordersH : ∀ y : H, ∃ j : ℕ, orderOf y=q^j) :
    L=(projectionA L).prod (projectionB L) := by
  let e := goursatCosetIsoByPairs L
  have kill (x : projectionA L ⧸ axisA L) : x=1 := by
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (axisA L) x
    obtain ⟨b,hb⟩ := QuotientGroup.mk'_surjective (axisB L) (e x)
    obtain ⟨i,hi⟩ := ordersG a.val
    obtain ⟨j,hj⟩ := ordersH b.val
    have ia : orderOf a = p^i :=
      (orderOf_injective (projectionA L).subtype (projectionA L).subtype_injective a).symm.trans hi
    have ib : orderOf b = q^j :=
      (orderOf_injective (projectionB L).subtype (projectionB L).subtype_injective b).symm.trans hj
    have ida := orderOf_map_dvd (QuotientGroup.mk' (axisA L)) a
    have idb := orderOf_map_dvd (QuotientGroup.mk' (axisB L)) b
    rw [ha,ia] at ida
    rw [hb,e.orderOf_eq,ib] at idb
    have both := Nat.dvd_gcd ida idb
    rw [(Nat.coprime_pow_primes i j hp hq different).gcd_eq_one] at both
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp both)
  let : Subsingleton (projectionA L ⧸ axisA L) := ⟨fun a b => (kill a).trans (kill b).symm⟩
  exact goExProductWhenLeftAxisTop L (QuotientGroup.subsingleton_iff.mp inferInstance)

end ProductCriterionExercises

end

section

section SymmetricByTwoExercises

open scoped Pointwise
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Cosets.SubgroupProducts

abbrev GoursatExerciseS3ByC2 := GoExS3 × GoursatExerciseC 2

private abbrev GoExW := GoursatExerciseS3ByC2
private abbrev goExTau := automorphismsS3t12
private abbrev goExCycle := automorphismsS3cycle
private abbrev goExTwo := goExCGen 2

private theorem goExS3Card : Nat.card GoExS3=6 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

private theorem goExWCard : Nat.card GoExW=12 := by
  rw [Nat.card_prod,goExS3Card]
  change 6*Nat.card (ZMod 2)=12
  rw [Nat.card_zmod]

private theorem goExCGenOrder (n : ℕ) : orderOf (goExCGen n)=n := ZMod.addOrderOf_one n

private theorem goExCycleOrder : orderOf goExCycle=3 := by
  have div := orderOf_dvd_iff_pow_eq_one.mpr (by decide : goExCycle^3=1)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).resolve_left
    (fun h => (by decide : goExCycle≠1) (orderOf_eq_one_iff.mp h))

private theorem goExTauOrder : orderOf goExTau=2 := by
  have div := orderOf_dvd_iff_pow_eq_one.mpr (by decide : goExTau^2=1)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp div).resolve_left
    (fun h => (by decide : goExTau≠1) (orderOf_eq_one_iff.mp h))

def goursatExS3Alternating : Subgroup GoExS3 := Subgroup.zpowers goExCycle

private theorem goExA3Elements (c : GoExS3) :
    c∈goursatExS3Alternating ↔ ∃ k : Fin 3, goExCycle^k.val=c := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr h)
    refine ⟨⟨k%3,Nat.mod_lt _ (by decide)⟩,?_⟩
    exact (congrArg (fun n => goExCycle^(k%n)) goExCycleOrder.symm).trans
      ((pow_mod_orderOf goExCycle k).trans hk)
  · rintro ⟨k,rfl⟩
    exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _

private def goExMFirst : GoExW := (goExCycle,1)
private def goExMSecond : GoExW := (1,goExTwo)
def goursatEx02GeneratedProduct : Subgroup GoExW := Subgroup.closure {goExMFirst,goExMSecond}

theorem goursatEx02CommutingWords :
    Commute goExMFirst goExMSecond ∧ goExMFirst^3=1 ∧ goExMSecond^2=1 :=
  ⟨(by decide : goExMFirst*goExMSecond=goExMSecond*goExMFirst),by decide,by decide⟩

private theorem goExTwoElementCases : ∀ t : GoursatExerciseC 2, t=1 ∨ t=goExTwo := by decide

theorem goursatEx02SubgroupIsProduct :
    goursatEx02GeneratedProduct = goursatExS3Alternating.prod (⊤ : Subgroup (GoursatExerciseC 2)) := by
  apply le_antisymm
  · unfold goursatEx02GeneratedProduct
    rw [Subgroup.closure_le]
    rintro z (h|h)
    · rw [h]
      exact ⟨Subgroup.mem_zpowers _,Subgroup.mem_top _⟩
    · rw [h]
      exact ⟨Subgroup.one_mem _,Subgroup.mem_top _⟩
  · rintro ⟨x,y⟩ ⟨hx,_⟩
    obtain ⟨i,rfl⟩ := (goExA3Elements _).mp hx
    have memFirst : goExMFirst∈goursatEx02GeneratedProduct := Subgroup.subset_closure (Or.inl rfl)
    have memSecond : goExMSecond∈goursatEx02GeneratedProduct := Subgroup.subset_closure (Or.inr rfl)
    rcases goExTwoElementCases y with rfl|rfl
    · have h := goursatEx02GeneratedProduct.pow_mem memFirst i.val
      convert h using 1
      exact Prod.ext rfl (by change 1=(1 : GoursatExerciseC 2)^i.val; simp)
    · have h := goursatEx02GeneratedProduct.mul_mem (goursatEx02GeneratedProduct.pow_mem memFirst i.val) memSecond
      convert h using 1
      exact Prod.ext (by change goExCycle^i.val=goExCycle^i.val*1; simp)
        (by change goExTwo=(1 : GoursatExerciseC 2)^i.val*goExTwo; simp)

theorem goursatEx02ExactList :
    (goursatEx02GeneratedProduct : Set GoExW) =
      {(1,1),(goExCycle,1),(goExCycle⁻¹,1),(1,goExTwo),(goExCycle,goExTwo),(goExCycle⁻¹,goExTwo)} := by
  rw [goursatEx02SubgroupIsProduct]
  ext ⟨x,y⟩
  change x∈goursatExS3Alternating ∧ y∈(⊤ : Subgroup (GoursatExerciseC 2)) ↔ _
  rw [goExA3Elements]
  have finite : ∀ x : GoExS3, ∀ y : GoursatExerciseC 2,
      (∃ i : Fin 3, goExCycle^i.val=x) ↔
      (x,y)∈({(1,1),(goExCycle,1),(goExCycle⁻¹,1),(1,goExTwo),(goExCycle,goExTwo),(goExCycle⁻¹,goExTwo)} :
        Finset GoExW) := by decide
  simpa only [Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff,
    Subgroup.mem_top,and_true] using finite x y

private theorem goExA3Card : Nat.card goursatExS3Alternating=3 :=
  (Nat.card_zpowers goExCycle).trans goExCycleOrder

theorem goursatEx02PairGeneratesByLcm :
    orderOf ((goExCycle,goExTwo) : GoExW)=6 ∧
      Subgroup.zpowers ((goExCycle,goExTwo) : GoExW)=goursatEx02GeneratedProduct := by
  have ord : orderOf ((goExCycle,goExTwo) : GoExW)=6 := by
    rw [Prod.orderOf_mk,goExCycleOrder,goExCGenOrder]
    decide
  refine ⟨ord,?_⟩
  have pairIn : ((goExCycle,goExTwo) : GoExW) ∈ goursatEx02GeneratedProduct := by
    rw [goursatEx02SubgroupIsProduct]
    exact ⟨Subgroup.mem_zpowers _,Subgroup.mem_top _⟩
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr pairIn)
  rw [Nat.card_zpowers,ord,goursatEx02SubgroupIsProduct,
    Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,goExA3Card,Subgroup.card_top]
  change 3*Nat.card (ZMod 2) ≤ 6
  rw [Nat.card_zmod]

def goursatExS3Sign : GoExS3 →* GoursatExerciseC 2 where
  toFun x := if x.sign=1 then 1 else goExTwo
  map_one' := by decide
  map_mul' := (by decide : ∀ x y : GoExS3,
    (if (x*y).sign=1 then 1 else goExTwo) =
      (if x.sign=1 then 1 else goExTwo)*(if y.sign=1 then 1 else goExTwo))

private def goExGraphHom : GoExS3 →* GoExW := (MonoidHom.id _).prod goursatExS3Sign

def goursatEx03SignGraph : Subgroup GoExW := goExGraphHom.range

def goursatEx03FirstFactor : Subgroup GoExW := firstFactor GoExS3 (GoursatExerciseC 2)

private def goExKFirst : GoExW := (goExTau,goExTwo)
private def goExKSecond : GoExW := (goExCycle,1)
def goursatEx03GeneratedK : Subgroup GoExW := Subgroup.closure {goExKFirst,goExKSecond}

theorem goursatEx03GraphMembership (x : GoExW) :
    x∈goursatEx03SignGraph ↔ goursatExS3Sign x.1=x.2 := by
  constructor
  · rintro ⟨g,rfl⟩
    rfl
  · intro h
    exact ⟨x.1,Prod.ext rfl h⟩

noncomputable def goursatEx03GraphFirstProjectionIso : goursatEx03SignGraph ≃* GoExS3 :=
  (MonoidHom.ofInjective (f:=goExGraphHom) (fun _ _ h => congrArg Prod.fst h)).symm

private theorem goExGraphCard : Nat.card goursatEx03SignGraph=6 :=
  (Nat.card_congr goursatEx03GraphFirstProjectionIso.toEquiv).trans goExS3Card

private theorem goExFirstFactorCard : Nat.card goursatEx03FirstFactor=6 :=
  (Nat.card_congr (firstFactorIso (G:=GoExS3) (H:=GoursatExerciseC 2)).toEquiv).symm.trans goExS3Card

theorem goursatEx03GeneratedSubgroupEqualsSignGraph :
    goursatEx03GeneratedK=goursatEx03SignGraph := by
  have le : goursatEx03GeneratedK ≤ goursatEx03SignGraph := by
    unfold goursatEx03GeneratedK
    rw [Subgroup.closure_le]
    rintro _ (rfl|rfl)
    · exact ⟨goExTau,by decide⟩
    · exact ⟨goExCycle,by decide⟩
  have m1 : goExKFirst∈goursatEx03GeneratedK := Subgroup.subset_closure (Or.inl rfl)
  have m2 : goExKSecond∈goursatEx03GeneratedK := Subgroup.subset_closure (Or.inr rfl)
  let a : goursatEx03GeneratedK := ⟨goExKFirst,m1⟩
  let b : goursatEx03GeneratedK := ⟨goExKSecond,m2⟩
  have a2 : orderOf a=2 := by
    rw [← orderOf_injective goursatEx03GeneratedK.subtype goursatEx03GeneratedK.subtype_injective a]
    change orderOf ((goExTau,goExTwo) : GoExW)=2
    rw [Prod.orderOf_mk,goExTauOrder,goExCGenOrder]
    decide
  have b3 : orderOf b=3 := by
    rw [← orderOf_injective goursatEx03GeneratedK.subtype goursatEx03GeneratedK.subtype_injective b]
    change orderOf ((goExCycle,1) : GoExW)=3
    rw [Prod.orderOf_mk,goExCycleOrder,orderOf_one]
    decide
  have divTwo := orderOf_dvd_natCard a
  have divThree := orderOf_dvd_natCard b
  rw [a2] at divTwo
  rw [b3] at divThree
  have six : 6 ∣ Nat.card goursatEx03GeneratedK := Nat.lcm_dvd divTwo divThree
  exact Subgroup.eq_of_le_of_card_ge le (goExGraphCard ▸ Nat.le_of_dvd Nat.card_pos six)

theorem goursatEx03GraphExactList :
    (goursatEx03GeneratedK : Set GoExW) =
      {(1,1),(goExCycle,1),(goExCycle⁻¹,1),(goExTau,goExTwo),
        (automorphismsS3t13,goExTwo),(automorphismsS3t23,goExTwo)} := by
  rw [goursatEx03GeneratedSubgroupEqualsSignGraph]
  ext x
  change x∈goursatEx03SignGraph ↔ _
  rw [goursatEx03GraphMembership]
  have finite : ∀ x : GoExW, goursatExS3Sign x.1=x.2 ↔
    x∈({(1,1),(goExCycle,1),(goExCycle⁻¹,1),(goExTau,goExTwo),
        (automorphismsS3t13,goExTwo),(automorphismsS3t23,goExTwo)} : Finset GoExW) := by decide
  simpa only [Finset.mem_insert,Finset.mem_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] using finite x

private theorem goExSignKernelIffA3 (x : GoExS3) : goursatExS3Sign x=1 ↔ x∈goursatExS3Alternating := by
  rw [goExA3Elements]
  exact (by decide : ∀ x : GoExS3, goursatExS3Sign x=1 ↔ ∃ k : Fin 3, goExCycle^k.val=x) x

theorem goursatEx03Intersection :
    goursatEx03FirstFactor ⊓ goursatEx03SignGraph =
      goursatExS3Alternating.prod (⊥ : Subgroup (GoursatExerciseC 2)) := by
  ext ⟨x,y⟩
  change (x,y)∈goursatEx03FirstFactor ∧ (x,y)∈goursatEx03SignGraph ↔
    x∈goursatExS3Alternating ∧ y∈(⊥ : Subgroup (GoursatExerciseC 2))
  rw [goursatEx03FirstFactor,goExFirstFactorMem,goursatEx03GraphMembership,Subgroup.mem_bot]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨(goExSignKernelIffA3 _).mp h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,(goExSignKernelIffA3 _).mpr h⟩

private theorem goExIntersectionCard : Nat.card (goursatEx03FirstFactor ⊓ goursatEx03SignGraph : Subgroup GoExW)=3 := by
  rw [goursatEx03Intersection,Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,
    goExA3Card,Subgroup.card_bot]

theorem goursatEx03ProductBySizes :
    ((goursatEx03FirstFactor : Set GoExW) * (goursatEx03SignGraph : Set GoExW)).ncard = 12 ∧
      (goursatEx03FirstFactor : Set GoExW) * (goursatEx03SignGraph : Set GoExW) = Set.univ := by
  constructor
  · rw [(productCountByMultiplicationFibres goursatEx03FirstFactor goursatEx03SignGraph).2,
      goExFirstFactorCard,goExGraphCard,goExIntersectionCard]
  · apply (factorisationIffCount _ _).mpr
    rw [goExFirstFactorCard,goExGraphCard,goExWCard,goExIntersectionCard]

private theorem goExS3CentreTrivial : Subgroup.center GoExS3=⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have central := Subgroup.mem_center_iff.mp hx
  have two : ∀ x : GoExS3, (goExTau*x=x*goExTau ∧ goExCycle*x=x*goExCycle) → x=1 := by decide
  exact Subgroup.mem_bot.mpr (two x ⟨central _,central _⟩)

private theorem goExCentrelessFromIso {G : Type*} [Group G] (e : G ≃* GoExS3) :
    Subgroup.center G=⊥ := by
  apply le_bot_iff.mp
  intro x hx
  have h : e x∈Subgroup.center GoExS3 := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨g,rfl⟩ := e.surjective y
    rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx g]
  rw [goExS3CentreTrivial] at h
  exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp h).trans (map_one e).symm))

theorem goursatEx03CentresOfFactorsAndProduct :
    Subgroup.center goursatEx03FirstFactor=⊥ ∧ Subgroup.center goursatEx03SignGraph=⊥ ∧
    Subgroup.center GoExW=secondFactor GoExS3 (GoursatExerciseC 2) ∧ Subgroup.center GoExW≠⊥ := by
  refine ⟨goExCentrelessFromIso firstFactorIso.symm,goExCentrelessFromIso goursatEx03GraphFirstProjectionIso,?_,?_⟩
  · rw [centreByTestingTheFactors,goExS3CentreTrivial,Subgroup.center_eq_top]
    rfl
  · intro eq
    have h : (1,goExTwo)∈Subgroup.center GoExW :=
      Subgroup.mem_center_iff.mpr (fun x => Prod.ext ((mul_one _).trans (one_mul _).symm) (mul_comm _ _))
    exact (by decide : goExTwo≠1) (congrArg Prod.snd (Subgroup.mem_bot.mp (eq ▸ h)))

theorem goursatEx03NormalFactorsDoNotMeetTrivially :
    goursatEx03FirstFactor.Normal ∧ goursatEx03SignGraph.Normal ∧
      goursatEx03FirstFactor ⊓ goursatEx03SignGraph≠⊥ := by
  have li := goursatEx03FirstFactor.card_mul_index
  have ri := goursatEx03SignGraph.card_mul_index
  rw [goExFirstFactorCard,goExWCard] at li
  rw [goExGraphCard,goExWCard] at ri
  refine ⟨Subgroup.normal_of_index_eq_two (by omega),Subgroup.normal_of_index_eq_two (by omega),?_⟩
  intro eq
  have h := goExIntersectionCard
  rw [eq,Subgroup.card_bot] at h
  omega

end SymmetricByTwoExercises

end

section

section OrderSixCatalogue

open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Products.ProductHomomorphisms

private theorem goExOrderThreeSubgroup (K : Subgroup GoExS3) (card : Nat.card K=3) :
    K = goursatExS3Alternating := by
  apply Subgroup.eq_of_le_of_card_ge ?_ (goExA3Card.trans card.symm).le
  intro x hx
  let a : K := ⟨x,hx⟩
  have third := pow_card_eq_one' (x:=a)
  rw [card] at third
  have hk : x^3=1 := congrArg Subtype.val third
  have list : ∀ x : GoExS3, x^3=1 ↔ ∃ k : Fin 3, goExCycle^k.val=x := by decide
  exact (goExA3Elements x).mpr ((list x).mp hk)

private theorem goExRightProjectionFullIfAxisCardTwo (L : Subgroup GoExW)
    (axis : Nat.card (axisB L)=2) : projectionB L=⊤ ∧ axisB L=⊤ := by
  have lower : 2 ≤ Nat.card (projectionB L) := by
    have h := Nat.card_le_card_of_injective (axisB L).subtype (axisB L).subtype_injective
    rwa [axis] at h
  have upper : Nat.card (projectionB L) ≤ 2 :=
    Nat.le_of_dvd (by decide : 0<2) ((projectionB L).card_subgroup_dvd_card.trans (Nat.card_zmod 2).dvd)
  have size := le_antisymm upper lower
  exact ⟨(Subgroup.card_eq_iff_eq_top _).mp (size.trans (Nat.card_zmod 2).symm),
    (Subgroup.card_eq_iff_eq_top _).mp (axis.trans size.symm)⟩

private theorem goExUniqueRightIfAxisBottom (L : Subgroup GoExW) (axis : axisB L=⊥)
    (x : GoExS3) (y z : GoursatExerciseC 2) (hy : (x,y)∈L) (hz : (x,z)∈L) : y=z := by
  let b : projectionB L := ⟨y,⟨(x,y),hy,rfl⟩⟩
  let b' : projectionB L := ⟨z,⟨(x,z),hz,rfl⟩⟩
  have h : b⁻¹*b' ∈ axisB L := by
    apply (axisB_mem L _).mpr
    have product := L.mul_mem (L.inv_mem hy) hz
    convert product using 1
    exact Prod.ext (by change 1=x⁻¹*x; group) rfl
  rw [axis] at h
  have eq := congrArg Subtype.val (Subgroup.mem_bot.mp h)
  change y⁻¹*z=1 at eq
  exact inv_mul_eq_one.mp eq

private theorem goExOrderSixGraphPaired (L : Subgroup GoExW) (full : projectionA L=⊤)
    (x : GoExS3) : ∃ y : GoursatExerciseC 2, (x,y)∈L := by
  have mem : x∈projectionA L := full.symm ▸ Subgroup.mem_top _
  obtain ⟨⟨a,b⟩,h,e⟩ := mem
  change a=x at e
  exact ⟨b,e ▸ h⟩

private noncomputable def goExOrderSixGraphHom (L : Subgroup GoExW) (full : projectionA L=⊤)
    (axis : axisB L=⊥) : GoExS3 →* GoursatExerciseC 2 where
  toFun x := (goExOrderSixGraphPaired L full x).choose
  map_one' := goExUniqueRightIfAxisBottom L axis 1 _ _ (goExOrderSixGraphPaired L full 1).choose_spec L.one_mem
  map_mul' x y := goExUniqueRightIfAxisBottom L axis (x*y) _ _
    (goExOrderSixGraphPaired L full (x*y)).choose_spec
    (L.mul_mem (goExOrderSixGraphPaired L full x).choose_spec (goExOrderSixGraphPaired L full y).choose_spec)

private theorem goExOrderSixGraphHomMembership (L : Subgroup GoExW) (full : projectionA L=⊤)
    (axis : axisB L=⊥) (x : GoExS3) (y : GoursatExerciseC 2) :
    (x,y)∈L ↔ goExOrderSixGraphHom L full axis x=y := by
  have h : (x,goExOrderSixGraphHom L full axis x)∈L := (goExOrderSixGraphPaired L full x).choose_spec
  exact ⟨fun m => goExUniqueRightIfAxisBottom L axis _ _ _ h m, fun e => e ▸ h⟩

private theorem goExSubgroupOrderSixAbelianCard : Nat.card goursatEx02GeneratedProduct=6 := by
  rw [goursatEx02SubgroupIsProduct,Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv,Nat.card_prod,
    goExA3Card,Subgroup.card_top]
  change 3*Nat.card (ZMod 2)=6
  rw [Nat.card_zmod]

theorem goursatEx03ExactlyThreeSubgroupsOfOrderSix (L : Subgroup GoExW) :
    Nat.card L=6 ↔ L=goursatEx03FirstFactor ∨ L=goursatEx03SignGraph ∨ L=goursatEx02GeneratedProduct := by
  constructor
  · intro order6
    have size := (goursatOrderByProjectionFibres L).1
    rw [order6] at size
    have div : Nat.card (axisB L) ∣ 2 :=
      ((axisB L).card_subgroup_dvd_card.trans (projectionB L).card_subgroup_dvd_card).trans (Nat.card_zmod 2).dvd
    rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp div with axial|axial
    · have axis : axisB L=⊥ := (axisB L).eq_bot_of_card_eq axial
      have proj : projectionA L=⊤ := (Subgroup.card_eq_iff_eq_top _).mp
        ((by simpa only [axial,mul_one] using size.symm : Nat.card (projectionA L)=6).trans goExS3Card.symm)
      let f := goExOrderSixGraphHom L proj axis
      have graphs : f=1 ∨ f=goursatExS3Sign := productHomsEx02S3MapsTrivialOrSign f
      rcases graphs with h|h
      · left
        ext ⟨x,y⟩
        rw [goExOrderSixGraphHomMembership L proj axis]
        change f x=y ↔ (x,y)∈firstFactor _ _
        rw [h,goExFirstFactorMem]
        exact eq_comm
      · right
        left
        ext ⟨x,y⟩
        rw [goExOrderSixGraphHomMembership L proj axis,goursatEx03GraphMembership]
        change f x=y ↔ goursatExS3Sign x=y
        rw [h]
    · right
      right
      have ⟨projB,axisB⟩ := goExRightProjectionFullIfAxisCardTwo L axial
      have contains : (⊥ : Subgroup GoExS3).prod (projectionB L) ≤ L := by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        have eq : x=1 := Subgroup.mem_bot.mp hx
        rw [eq]
        exact (axisB_mem L ⟨y,hy⟩).mp (axisB.symm ▸ Subgroup.mem_top _)
      have projA : projectionA L=goursatExS3Alternating := by
        apply goExOrderThreeSubgroup
        rw [axial] at size
        omega
      rw [(goursatEx06ProductIffContainsSecondAxis L).mpr contains,projA,projB,goursatEx02SubgroupIsProduct]
  · rintro (rfl|rfl|rfl)
    · exact goExFirstFactorCard
    · exact goExGraphCard
    · exact goExSubgroupOrderSixAbelianCard

theorem goursatEx03NoFurtherCentrelessSubgroupOfOrderSix (L : Subgroup GoExW)
    (order6 : Nat.card L=6) (centreless : Subgroup.center L=⊥) :
    L=goursatEx03FirstFactor ∨ L=goursatEx03SignGraph := by
  rcases (goursatEx03ExactlyThreeSubgroupsOfOrderSix L).mp order6 with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · subst L
    obtain ⟨_,gen⟩ := goursatEx02PairGeneratesByLcm
    let e : Subgroup.zpowers ((goExCycle,goExTwo) : GoExW) ≃* goursatEx02GeneratedProduct :=
      MulEquiv.subgroupCongr gen
    let : IsCyclic goursatEx02GeneratedProduct := isCyclic_of_surjective e e.surjective
    let : IsMulCommutative goursatEx02GeneratedProduct := IsCyclic.isMulCommutative
    have centerFull : Subgroup.center goursatEx02GeneratedProduct=⊤ := Subgroup.center_eq_top
    have eq : (⊤ : Subgroup goursatEx02GeneratedProduct)=⊥ := centerFull.symm.trans centreless
    have card := congrArg (fun K : Subgroup goursatEx02GeneratedProduct => Nat.card K) eq
    rw [Subgroup.card_top,Subgroup.card_bot,goExSubgroupOrderSixAbelianCard] at card
    contradiction

end OrderSixCatalogue

end

section

section SmallSectionPairCounts

open scoped BigOperators
open Arche.Lessons.Homomorphisms.AutOfCyclic

private theorem goExCyclicResidueCard (p : ℕ) : Nat.card (GoursatExerciseC p)=p := Nat.card_zmod p

private theorem goExPrimeSubgroupCases (p : ℕ) [Fact p.Prime] (L : Subgroup (GoursatExerciseC p)) :
    L=⊥ ∨ L=⊤ := by
  let : Fact (Nat.Prime (Nat.card (GoursatExerciseC p))) :=
    ⟨(goExCyclicResidueCard p).symm ▸ (Fact.out (p:=p.Prime))⟩
  exact L.eq_bot_or_eq_top_of_prime_card

private def goExPrimeSectionPair (p : ℕ) (i : Fin 3) :
    Subgroup (GoursatExerciseC p) × Subgroup (GoursatExerciseC p) :=
  ![(⊥,⊥),(⊤,⊥),(⊤,⊤)] i

private def goExPrimeSection (p : ℕ) (i : Fin 3) : GoursatNamedSection (GoursatExerciseC p) := by
  refine ⟨goExPrimeSectionPair p i,?_⟩
  fin_cases i
  · exact ⟨le_rfl,Subgroup.Normal.comap inferInstance _⟩
  · exact ⟨bot_le,Subgroup.Normal.comap inferInstance _⟩
  · exact ⟨le_rfl,Subgroup.Normal.comap inferInstance _⟩

private noncomputable def goExPrimeSectionCatalogue (p : ℕ) [Fact p.Prime] :
    Fin 3 ≃ GoursatNamedSection (GoursatExerciseC p) := by
  have ne : (⊥ : Subgroup (GoursatExerciseC p))≠⊤ := by
    intro h
    have e := congrArg (fun K : Subgroup (GoursatExerciseC p) => Nat.card K) h
    rw [Subgroup.card_bot,Subgroup.card_top,goExCyclicResidueCard] at e
    exact (Fact.out (p:=p.Prime)).ne_one e.symm
  apply Equiv.ofBijective (goExPrimeSection p)
  constructor
  · intro i j h
    have a := congrArg (fun s : GoursatNamedSection (GoursatExerciseC p) => s.val.1) h
    have b := congrArg (fun s : GoursatNamedSection (GoursatExerciseC p) => s.val.2) h
    change (goExPrimeSectionPair p i).1 = (goExPrimeSectionPair p j).1 at a
    change (goExPrimeSectionPair p i).2 = (goExPrimeSectionPair p j).2 at b
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne a)
      | exact False.elim (ne a.symm)
      | exact False.elim (ne b)
      | exact False.elim (ne b.symm)
  · intro s
    obtain ⟨⟨A,N⟩,le,normal⟩ := s
    rcases goExPrimeSubgroupCases p A with rfl|rfl
    · have h : N=⊥ := le_bot_iff.mp le
      subst N
      exact ⟨0,rfl⟩
    · rcases goExPrimeSubgroupCases p N with rfl|rfl
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩

private def goExPrimeSectionSize (p : ℕ) (i : Fin 3) : ℕ := ![1,p,1] i

private theorem goExPrimeSectionCard (p : ℕ) [Fact p.Prime] (i : Fin 3) :
    Nat.card (goExPrimeSectionCatalogue p i).quotient = goExPrimeSectionSize p i := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  rw [goursatNamedSectionQuotientCard]
  fin_cases i
  · change Nat.card (⊥ : Subgroup (GoursatExerciseC p)) / Nat.card (⊥ : Subgroup (GoursatExerciseC p)) = 1
    rw [Subgroup.card_bot]
  · change Nat.card (⊤ : Subgroup (GoursatExerciseC p)) / Nat.card (⊥ : Subgroup (GoursatExerciseC p)) = p
    rw [Subgroup.card_top,Subgroup.card_bot,goExCyclicResidueCard,Nat.div_one]
  · change Nat.card (⊤ : Subgroup (GoursatExerciseC p)) / Nat.card (⊤ : Subgroup (GoursatExerciseC p)) = 1
    rw [Subgroup.card_top,goExCyclicResidueCard,Nat.div_self (Fact.out (p:=p.Prime)).pos]

private theorem goExSmallIsCyclic (X : Type*) [Group X] [Finite X]
    (p : ℕ) [Fact p.Prime] (sizes : Nat.card X=1 ∨ Nat.card X=p) : IsCyclic X := by
  rcases sizes with one|prime
  · exact isCyclic_of_orderOf_eq_card 1 (orderOf_one.trans one.symm)
  · exact isCyclic_of_prime_card prime

private theorem goExSmallMatchingIsoCount {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (p : ℕ) [Fact p.Prime] (small : Nat.card B=1 ∨ Nat.card B=p) :
    Nat.card (A ≃* B) = if Nat.card A=Nat.card B then (Nat.card B).totient else 0 := by
  by_cases same : Nat.card A=Nat.card B
  · let : IsCyclic B := goExSmallIsCyclic B p small
    let : IsCyclic A := goExSmallIsCyclic A p (same.symm ▸ small)
    let e := mulEquivOfCyclicCardEq same
    have countIso := Nat.card_congr (goursatNamedIsoTypesEquiv e (MulEquiv.refl B))
    let : CommGroup B := IsCyclic.commGroup
    obtain ⟨b,hb⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic B from inferInstance)
    have order := orderOf_eq_card_of_zpowers_eq_top hb
    have aut := cyclicAutomorphismCount b hb (order ▸ Nat.card_pos)
    rw [countIso,aut,order,ite_eq_left same]
  · let : IsEmpty (A ≃* B) := ⟨fun iso => same (Nat.card_congr iso.toEquiv)⟩
    exact (Nat.card_eq_zero.mpr (Or.inl inferInstance)).trans (ite_eq_right same).symm

private theorem goExPrimeSectionSizeCases (p : ℕ) (i : Fin 3) :
    goExPrimeSectionSize p i=1 ∨ goExPrimeSectionSize p i=p := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem goExCountWithPrimeSecond {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι]
    (catalogue : ι ≃ GoursatNamedSection G) (sizes : ι → ℕ)
    (card : ∀ i, Nat.card (catalogue i).quotient = sizes i) :
    Nat.card (Subgroup (G × GoursatExerciseC p)) =
      ∑ i : ι × Fin 3, if sizes i.1 = goExPrimeSectionSize p i.2 then
        (goExPrimeSectionSize p i.2).totient else 0 := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let r := goExPrimeSectionCatalogue p
  let e : Subgroup (G × GoursatExerciseC p) ≃
      Σ i : ι × Fin 3, (catalogue i.1).quotient ≃* (r i.2).quotient :=
    goursatByPairs.trans (goursatNamedDataByAmbientSections.trans
      ((Equiv.sigmaCongr (catalogue.prodCongr r) (fun _ => Equiv.refl _)).symm))
  let : ∀ i : ι × Fin 3, Finite ((catalogue i.1).quotient ≃* (r i.2).quotient) :=
    fun _ => Finite.of_injective _ DFunLike.coe_injective
  rw [Nat.card_congr e,Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have small := goExPrimeSectionSizeCases p i.2
  have goal := goExSmallMatchingIsoCount (A:=(catalogue i.1).quotient) (B:=(r i.2).quotient) p
    ((goExPrimeSectionCard p i.2).symm ▸ small)
  rwa [card,goExPrimeSectionCard] at goal

theorem goursatEx01And09CountFromFourProductsAndTwoGraphs :
    Nat.card (Subgroup (GoursatExerciseC 3 × GoursatExerciseC 3)) = 4+2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [goExCountWithPrimeSecond 3 (Fin 3) (goExPrimeSectionCatalogue 3)
    (goExPrimeSectionSize 3) (goExPrimeSectionCard 3)]
  decide

private theorem goExProjectOfProduct {G H : Type*} [Group G] [Group H] (A : Subgroup G)
    (B : Subgroup H) :
    projectionA (A.prod B) = A ∧ projectionB (A.prod B) = B := by
  constructor
  · ext x
    constructor
    · rintro ⟨z,h,rfl⟩
      exact h.1
    · intro h
      exact ⟨(x,1),⟨h,B.one_mem⟩,rfl⟩
  · ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      exact h.2
    · intro h
      exact ⟨(1,y),⟨A.one_mem,h⟩,rfl⟩

private def goExProductSubgroupsEquiv (G H : Type*) [Group G] [Group H] :
    {L : Subgroup (G × H) // L=(projectionA L).prod (projectionB L)} ≃ Subgroup G × Subgroup H where
  toFun L := (projectionA L.val,projectionB L.val)
  invFun A := ⟨A.1.prod A.2,by rw [(goExProjectOfProduct A.1 A.2).1,(goExProjectOfProduct A.1 A.2).2]⟩
  left_inv L := Subtype.ext L.property.symm
  right_inv A := Prod.ext (goExProjectOfProduct A.1 A.2).1 (goExProjectOfProduct A.1 A.2).2

private noncomputable def goExPrimeSubgroups (p : ℕ) [Fact p.Prime] :
    Bool ≃ Subgroup (GoursatExerciseC p) := by
  let f (b : Bool) : Subgroup (GoursatExerciseC p) := if b then ⊤ else ⊥
  have ne : (⊥ : Subgroup (GoursatExerciseC p))≠⊤ := by
    intro h
    have e := congrArg (fun K : Subgroup (GoursatExerciseC p) => Nat.card K) h
    rw [Subgroup.card_bot,Subgroup.card_top,goExCyclicResidueCard] at e
    exact (Fact.out (p:=p.Prime)).ne_one e.symm
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    cases a <;> cases b <;> first | rfl | exact False.elim (ne h) | exact False.elim (ne h.symm)
  · intro X
    rcases goExPrimeSubgroupCases p X with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩

private theorem goExS3ByPrimeProducts (p : ℕ) [Fact p.Prime] :
    Nat.card {L : Subgroup (GoExS3 × GoursatExerciseC p) //
      L=(projectionA L).prod (projectionB L)}=12 := by
  rw [Nat.card_congr (goExProductSubgroupsEquiv GoExS3 (GoursatExerciseC p)),Nat.card_prod,
    ← Nat.card_congr gS3NamedCatalogue,← Nat.card_congr (goExPrimeSubgroups p)]
  simp [Nat.card_eq_fintype_card]

private theorem goExS3ByPrimeNonproducts (p : ℕ) [Fact p.Prime] :
    Nat.card {L : Subgroup (GoExS3 × GoursatExerciseC p) //
      L≠(projectionA L).prod (projectionB L)} =
      Nat.card (Subgroup (GoExS3 × GoursatExerciseC p))-12 := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let : Fintype (Subgroup (GoExS3 × GoursatExerciseC p)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card,goExS3ByPrimeProducts]

theorem goursatEx08S3ByC2AndC3Counts :
    Nat.card (Subgroup (GoExS3 × GoursatExerciseC 2))=16 ∧
    Nat.card {L : Subgroup (GoExS3 × GoursatExerciseC 2) //
      L≠(projectionA L).prod (projectionB L)}=4 ∧
    Nat.card (Subgroup (GoExS3 × GoursatExerciseC 3))=14 ∧
    Nat.card {L : Subgroup (GoExS3 × GoursatExerciseC 3) //
      L≠(projectionA L).prod (projectionB L)}=2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have a : Nat.card (Subgroup (GoExS3 × GoursatExerciseC 2))=16 := by
    rw [goExCountWithPrimeSecond 2 GoursatNamedS3SectionLabels goursatNamedS3SectionCatalogue
      (fun i => gS3NamedQuotientSize i.val) goursatNamedS3SectionQuotientSize]
    decide
  have b : Nat.card (Subgroup (GoExS3 × GoursatExerciseC 3))=14 := by
    rw [goExCountWithPrimeSecond 3 GoursatNamedS3SectionLabels goursatNamedS3SectionCatalogue
      (fun i => gS3NamedQuotientSize i.val) goursatNamedS3SectionQuotientSize]
    decide
  exact ⟨a,by rw [goExS3ByPrimeNonproducts,a],b,by rw [goExS3ByPrimeNonproducts,b]⟩

end SmallSectionPairCounts

end

section

section TernaryPlaneCatalogue

private abbrev GoExC3 := GoursatExerciseC 3
private abbrev GoExC3Sq := GoExC3 × GoExC3
private abbrev goExThree := goExCGen 3

private def goExC3Inv : GoExC3 →* GoExC3 where
  toFun := Inv.inv
  map_one' := inv_one
  map_mul' x y := (mul_inv_rev x y).trans (mul_comm _ _)

def goursatEx01Tables (i : Fin 6) : Subgroup GoExC3Sq :=
  ![(⊥ : Subgroup GoExC3).prod ⊥,(⊤ : Subgroup GoExC3).prod ⊥,(⊥ : Subgroup GoExC3).prod ⊤,
    goursatNamedGraph (MonoidHom.id GoExC3),goursatNamedGraph goExC3Inv,
    (⊤ : Subgroup GoExC3).prod ⊤] i

private def goExTernaryCarriers (i : Fin 6) : Finset GoExC3Sq :=
  ![{(1,1)},{(1,1),(goExThree,1),(goExThree⁻¹,1)},{(1,1),(1,goExThree),(1,goExThree⁻¹)},
    {(1,1),(goExThree,goExThree),(goExThree⁻¹,goExThree⁻¹)},
    {(1,1),(goExThree,goExThree⁻¹),(goExThree⁻¹,goExThree)},Finset.univ] i

theorem goursatEx01ExactCarriers (i : Fin 6) (x : GoExC3Sq) :
    x ∈ goursatEx01Tables i ↔ x ∈ goExTernaryCarriers i := by
  have membership : ∀ x : GoExC3Sq,
      ((x.1=1 ∧ x.2=1 ↔ x∈goExTernaryCarriers 0) ∧
       (x.2=1 ↔ x∈goExTernaryCarriers 1) ∧
       (x.1=1 ↔ x∈goExTernaryCarriers 2) ∧
       (x.1=x.2 ↔ x∈goExTernaryCarriers 3) ∧
       (x.1⁻¹=x.2 ↔ x∈goExTernaryCarriers 4) ∧ x∈goExTernaryCarriers 5) := by decide
  have h := membership x
  fin_cases i
  · change x∈(⊥ : Subgroup GoExC3).prod ⊥ ↔ _
    rw [Subgroup.mem_prod,Subgroup.mem_bot,Subgroup.mem_bot]
    exact h.1
  · change x∈(⊤ : Subgroup GoExC3).prod ⊥ ↔ _
    rw [Subgroup.mem_prod,Subgroup.mem_bot]
    exact (and_iff_right (Subgroup.mem_top x.1)).trans h.2.1
  · change x∈(⊥ : Subgroup GoExC3).prod ⊤ ↔ _
    rw [Subgroup.mem_prod,Subgroup.mem_bot]
    exact (and_iff_left (Subgroup.mem_top x.2)).trans h.2.2.1
  · change x∈goursatNamedGraph (MonoidHom.id GoExC3) ↔ _
    rw [goursatNamedGraphMembership]
    exact h.2.2.2.1
  · change x∈goursatNamedGraph goExC3Inv ↔ _
    rw [goursatNamedGraphMembership]
    exact h.2.2.2.2.1
  · change x∈(⊤ : Subgroup GoExC3).prod ⊤ ↔ _
    rw [Subgroup.top_prod_top]
    exact ⟨fun _ => h.2.2.2.2.2,fun _ => Subgroup.mem_top _⟩

noncomputable def goursatEx01CompleteSixRows : Fin 6 ≃ Subgroup GoExC3Sq := by
  classical
  let : Fintype (Subgroup GoExC3Sq) := Fintype.ofFinite _
  have inj : Function.Injective goursatEx01Tables := by
    intro i j he
    have same : goExTernaryCarriers i=goExTernaryCarriers j := by
      ext x
      rw [← goursatEx01ExactCarriers,← goursatEx01ExactCarriers,he]
    exact (by decide : ∀ i j : Fin 6, goExTernaryCarriers i=goExTernaryCarriers j → i=j) i j same
  have size : Fintype.card (Fin 6) = Fintype.card (Subgroup GoExC3Sq) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,goursatEx01And09CountFromFourProductsAndTwoGraphs]
  exact Equiv.ofBijective goursatEx01Tables ⟨inj,inj.surjective_of_finite (Fintype.equivOfCardEq size)⟩

private def goExTernaryTableEntries (i : Fin 6) : Subgroup GoExC3 × Subgroup GoExC3 ×
    Subgroup GoExC3 × Subgroup GoExC3 :=
  ![(⊥,⊥,⊥,⊥),(⊤,⊤,⊥,⊥),(⊥,⊥,⊤,⊤),(⊤,⊥,⊤,⊥),(⊤,⊥,⊤,⊥),(⊤,⊤,⊤,⊤)] i

private theorem goExAxesOfProduct {G H : Type*} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H) :
    goursatNamedFirstAxis (A.prod B)=A ∧ goursatNamedSecondAxis (A.prod B)=B := by
  constructor
  · ext a
    change a∈A ∧ (1 : H)∈B ↔ a∈A
    exact and_iff_left B.one_mem
  · ext b
    change (1 : G)∈A ∧ b∈B ↔ b∈B
    exact and_iff_right A.one_mem

private theorem goExEntriesForProduct (A B : Subgroup GoExC3) :
    (projectionA (A.prod B),goursatNamedFirstAxis (A.prod B),projectionB (A.prod B),
      goursatNamedSecondAxis (A.prod B)) = (A,A,B,B) :=
  Prod.ext (goExProjectOfProduct A B).1 (Prod.ext (goExAxesOfProduct A B).1
    (Prod.ext (goExProjectOfProduct A B).2 (goExAxesOfProduct A B).2))

private theorem goExEntriesForAutomorphism (f : GoExC3 →* GoExC3) (bij : Function.Bijective f) :
    (projectionA (goursatNamedGraph f),goursatNamedFirstAxis (goursatNamedGraph f),
      projectionB (goursatNamedGraph f),goursatNamedSecondAxis (goursatNamedGraph f)) = (⊤,⊥,⊤,⊥) := by
  obtain ⟨a,b,c,d⟩ := goursatNamedGraphProjectionAndAxes f
  change ((goursatNamedGraph f).map (MonoidHom.fst _ _),goursatNamedFirstAxis (goursatNamedGraph f),
      (goursatNamedGraph f).map (MonoidHom.snd _ _),goursatNamedSecondAxis (goursatNamedGraph f)) = _
  rw [a,b,c,d,(MonoidHom.ker_eq_bot_iff _).mpr bij.1,MonoidHom.range_eq_top.mpr bij.2]

theorem goursatEx01ProjectionsAndAxes (i : Fin 6) :
    (projectionA (goursatEx01Tables i),goursatNamedFirstAxis (goursatEx01Tables i),
      projectionB (goursatEx01Tables i),goursatNamedSecondAxis (goursatEx01Tables i)) =
      goExTernaryTableEntries i := by
  fin_cases i
  · exact goExEntriesForProduct ⊥ ⊥
  · exact goExEntriesForProduct ⊤ ⊥
  · exact goExEntriesForProduct ⊥ ⊤
  · exact goExEntriesForAutomorphism (MonoidHom.id _) Function.bijective_id
  · exact goExEntriesForAutomorphism goExC3Inv ⟨inv_injective,inv_surjective⟩
  · exact goExEntriesForProduct ⊤ ⊤

theorem goursatEx01NontrivialCosetMaps (x : GoExC3) :
    let f := goursatEx01Tables 3
    let g := goursatEx01Tables 4
    (∃ h : (x,x)∈f, goursatCosetIsoByPairs f (quotientA f ⟨(x,x),h⟩) =
      quotientB f ⟨(x,x),h⟩) ∧
    (∃ h : (x,x⁻¹)∈g, goursatCosetIsoByPairs g (quotientA g ⟨(x,x⁻¹),h⟩) =
      quotientB g ⟨(x,x⁻¹),h⟩) := by
  have h : (x,x)∈goursatEx01Tables 3 := (goursatNamedGraphMembership (MonoidHom.id _) _).mpr rfl
  have k : (x,x⁻¹)∈goursatEx01Tables 4 := (goursatNamedGraphMembership goExC3Inv _).mpr rfl
  exact ⟨⟨h,goursatCosetIsoByPairs_apply _ _⟩,⟨k,goursatCosetIsoByPairs_apply _ _⟩⟩

theorem goursatEx09SameSectionsDifferentGraphs :
    goExTernaryTableEntries 3=goExTernaryTableEntries 4 ∧
      goursatEx01Tables 3≠goursatEx01Tables 4 ∧
      Nat.card (MulAut GoExC3)=2 := by
  refine ⟨rfl,?_ ,goursatNamedAutSmallCyclicCard.2.2⟩
  exact fun h => (by decide : (3 : Fin 6)≠4) (goursatEx01CompleteSixRows.injective h)

end TernaryPlaneCatalogue

end

section

section SymmetricProductsCatalogue

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Products.DirectProduct

theorem goursatEx06EqualSignNonabelianWitness :
    goursatNamedEqualSign.Normal ∧
    goursatNamedEqualSign ≠ (projectionA goursatNamedEqualSign).prod (projectionB goursatNamedEqualSign) ∧
    ¬ ∀ g h : GoExS3, g*h=h*g := by
  obtain ⟨normal,pA,pB,_,_,_,proper⟩ := goursatNamedEqualSignAxesAndOrder
  refine ⟨normal,?_,?_⟩
  · change goursatNamedEqualSign ≠
      (goursatNamedEqualSign.map (MonoidHom.fst _ _)).prod (goursatNamedEqualSign.map (MonoidHom.snd _ _))
    rw [pA,pB,Subgroup.top_prod_top]
    exact proper
  · intro aby
    exact (by decide : automorphismsS3t12*automorphismsS3t13 ≠
      automorphismsS3t13*automorphismsS3t12) (aby _ _)

theorem goursatEx02ProjectionAndAxes :
    projectionA goursatEx02GeneratedProduct=goursatExS3Alternating ∧
    goursatNamedFirstAxis goursatEx02GeneratedProduct=goursatExS3Alternating ∧
    projectionB goursatEx02GeneratedProduct=⊤ ∧ goursatNamedSecondAxis goursatEx02GeneratedProduct=⊤ := by
  rw [goursatEx02SubgroupIsProduct]
  exact ⟨(goExProjectOfProduct _ _).1,(goExAxesOfProduct _ _).1,
    (goExProjectOfProduct _ _).2,(goExAxesOfProduct _ _).2⟩

private theorem goExFinitePowerMembership {G : Type*} [Group G] [Finite G] {d : ℕ} (a : G)
    (size : orderOf a=d) (pos : 0<d) (x : G) :
    x∈Subgroup.zpowers a ↔ ∃ k : Fin d, a^k.val=x := by
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hx)
    exact ⟨⟨k%d,Nat.mod_lt _ pos⟩,
      (congrArg (fun n => a^(k%n)) size.symm).trans ((pow_mod_orderOf a k).trans hk)⟩
  · rintro ⟨k,rfl⟩
    exact (Subgroup.zpowers a).pow_mem (Subgroup.mem_zpowers a) _

private theorem goExNonproductFromAxisMissing {G H : Type*} [Group G] [Group H]
    (L : Subgroup (G × H)) (a : G) (b : H) (yes : (a,b)∈L) (no : (a,1)∉L) :
    L≠(projectionA L).prod (projectionB L) := by
  intro eq
  have product : (a,1)∈(projectionA L).prod (projectionB L) :=
    ⟨⟨(a,b),yes,rfl⟩,Subgroup.one_mem _⟩
  exact no (eq.symm ▸ product)

private def goExTwistedOrderTwoGenerator (i : Fin 3) : GoExW :=
  (![automorphismsS3t12,automorphismsS3t13,automorphismsS3t23] i,goExTwo)

private theorem goExTwistedOrderTwoOrder (i : Fin 3) : orderOf (goExTwistedOrderTwoGenerator i)=2 := by
  have square : ∀ i : Fin 3, goExTwistedOrderTwoGenerator i ^ 2 = 1 := by decide
  have diff : ∀ i : Fin 3, goExTwistedOrderTwoGenerator i ≠ 1 := by decide
  have div := orderOf_dvd_iff_pow_eq_one.mpr (square i)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp div).resolve_left (fun h => diff i (orderOf_eq_one_iff.mp h))

def goursatEx08C2NonproductRows (i : Fin 4) : Subgroup GoExW :=
  Fin.lastCases goursatEx03SignGraph (fun j => Subgroup.zpowers (goExTwistedOrderTwoGenerator j)) i

private def goExTwistedC2Carriers (i : Fin 4) : Finset GoExW :=
  ![{1,(automorphismsS3t12,goExTwo)},{1,(automorphismsS3t13,goExTwo)},{1,(automorphismsS3t23,goExTwo)},
    {(1,1),(goExCycle,1),(goExCycle⁻¹,1),(automorphismsS3t12,goExTwo),
      (automorphismsS3t13,goExTwo),(automorphismsS3t23,goExTwo)}] i

private theorem goExTwistedC2Membership (i : Fin 4) (x : GoExW) :
    x∈goursatEx08C2NonproductRows i ↔ x∈goExTwistedC2Carriers i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change x∈goursatEx03SignGraph ↔ x∈goExTwistedC2Carriers (Fin.last 3)
    rw [goursatEx03GraphMembership]
    exact (by decide : ∀ x : GoExW, goursatExS3Sign x.1=x.2 ↔ x∈goExTwistedC2Carriers (Fin.last 3)) x
  · rw [goursatEx08C2NonproductRows,Fin.lastCases_castSucc]
    rw [goExFinitePowerMembership _ (goExTwistedOrderTwoOrder j) (by decide)]
    exact (by decide : ∀ (j : Fin 3) (x : GoExW),
      (∃ k : Fin 2, goExTwistedOrderTwoGenerator j ^ k.val = x) ↔ x∈goExTwistedC2Carriers j.castSucc) j x

private theorem goExTwistedC2RowsNonproducts (i : Fin 4) :
    goursatEx08C2NonproductRows i ≠
      (projectionA (goursatEx08C2NonproductRows i)).prod (projectionB (goursatEx08C2NonproductRows i)) := by
  let t (i : Fin 4) : GoExS3 :=
    ![automorphismsS3t12,automorphismsS3t13,automorphismsS3t23,automorphismsS3t12] i
  apply goExNonproductFromAxisMissing _ (t i) goExTwo
  · rw [goExTwistedC2Membership]
    exact (by decide : ∀ i : Fin 4, (t i,goExTwo)∈goExTwistedC2Carriers i) i
  · rw [goExTwistedC2Membership]
    exact (by decide : ∀ i : Fin 4, (t i,1)∉goExTwistedC2Carriers i) i

private abbrev GoExW3 := GoExS3 × GoExC3

private def goExTwistedOrderThreeGenerator (i : Fin 2) : GoExW3 :=
  (goExCycle, ![goExThree,goExThree^2] i)

private theorem goExTwistedOrderThreeOrder (i : Fin 2) : orderOf (goExTwistedOrderThreeGenerator i)=3 := by
  have cube : ∀ i : Fin 2, goExTwistedOrderThreeGenerator i ^ 3 = 1 := by decide
  have diff : ∀ i : Fin 2, goExTwistedOrderThreeGenerator i ≠ 1 := by decide
  have div := orderOf_dvd_iff_pow_eq_one.mpr (cube i)
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).resolve_left (fun h => diff i (orderOf_eq_one_iff.mp h))

def goursatEx08C3NonproductRows (i : Fin 2) : Subgroup GoExW3 :=
  Subgroup.zpowers (goExTwistedOrderThreeGenerator i)

private def goExTwistedC3Carriers (i : Fin 2) : Finset GoExW3 :=
  ![{1,(goExCycle,goExThree),(goExCycle⁻¹,goExThree⁻¹)},
    {1,(goExCycle,goExThree^2),(goExCycle⁻¹,goExThree)}] i

private theorem goExTwistedC3Membership (i : Fin 2) (x : GoExW3) :
    x∈goursatEx08C3NonproductRows i ↔ x∈goExTwistedC3Carriers i := by
  rw [goursatEx08C3NonproductRows,goExFinitePowerMembership _ (goExTwistedOrderThreeOrder i) (by decide)]
  exact (by decide : ∀ (i : Fin 2) (x : GoExW3),
      (∃ k : Fin 3, goExTwistedOrderThreeGenerator i ^ k.val = x) ↔ x∈goExTwistedC3Carriers i) i x

private theorem goExTwistedC3RowsNonproducts (i : Fin 2) :
    goursatEx08C3NonproductRows i ≠
      (projectionA (goursatEx08C3NonproductRows i)).prod (projectionB (goursatEx08C3NonproductRows i)) := by
  apply goExNonproductFromAxisMissing _ goExCycle (goExTwistedOrderThreeGenerator i).2
  · exact Subgroup.mem_zpowers _
  · rw [goExTwistedC3Membership]
    exact (by decide : ∀ i : Fin 2, (goExCycle,1)∉goExTwistedC3Carriers i) i

private noncomputable def goExCatalogueByCard {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    {k : ℕ} (rows : Fin k → Subgroup (G × H)) (representatives : Fin k → Finset (G × H))
    (exact : ∀ i x, x∈rows i ↔ x∈representatives i) (distinct : Function.Injective representatives)
    (np : ∀ i, rows i≠(projectionA (rows i)).prod (projectionB (rows i)))
    (card : Nat.card {L : Subgroup (G × H) // L≠(projectionA L).prod (projectionB L)}=k) :
    Fin k ≃ {L : Subgroup (G × H) // L≠(projectionA L).prod (projectionB L)} := by
  classical
  let X := {L : Subgroup (G × H) // L≠(projectionA L).prod (projectionB L)}
  let f (i : Fin k) : X := ⟨rows i,np i⟩
  let : Fintype X := Fintype.ofFinite _
  have inj : Function.Injective f := by
    intro i j h
    apply distinct
    ext x
    rw [← exact,← exact,show rows i=rows j from congrArg Subtype.val h]
  have size : Fintype.card (Fin k) = Fintype.card X := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact card.symm
  exact Equiv.ofBijective f ⟨inj,inj.surjective_of_finite (Fintype.equivOfCardEq size)⟩

noncomputable def goursatEx08AllC2Nonproducts :
    Fin 4 ≃ {L : Subgroup GoExW // L≠(projectionA L).prod (projectionB L)} :=
  goExCatalogueByCard goursatEx08C2NonproductRows goExTwistedC2Carriers goExTwistedC2Membership
    (by intro i j h; exact (by decide : ∀ i j : Fin 4, goExTwistedC2Carriers i=goExTwistedC2Carriers j → i=j) i j h)
    goExTwistedC2RowsNonproducts goursatEx08S3ByC2AndC3Counts.2.1

noncomputable def goursatEx08AllC3Nonproducts :
    Fin 2 ≃ {L : Subgroup GoExW3 // L≠(projectionA L).prod (projectionB L)} :=
  goExCatalogueByCard goursatEx08C3NonproductRows goExTwistedC3Carriers goExTwistedC3Membership
    (by intro i j h; exact (by decide : ∀ i j : Fin 2, goExTwistedC3Carriers i=goExTwistedC3Carriers j → i=j) i j h)
    goExTwistedC3RowsNonproducts goursatEx08S3ByC2AndC3Counts.2.2.2

theorem goursatEx08HexagonHasSixteenSubgroups :
    Nat.card (Subgroup (DihedralGroup 6))=16 :=
  (Nat.card_congr directProductHexagonIso.mapSubgroup.toEquiv).trans goursatEx08S3ByC2AndC3Counts.1

end SymmetricProductsCatalogue

end

section

section Exercise12NormalSubgroups

open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Homomorphisms.Automorphisms

private theorem goursatExercise12S3AlternatingSame :
    simpleExamplesS3Alternating = alternatingGroup (Fin 3) := by
  ext x
  change x ∈ ({1,automorphismsS3cycle,automorphismsS3cycle⁻¹} : Finset GoursatNamedS3) ↔ _
  rw [Equiv.Perm.mem_alternatingGroup]
  exact (by decide : ∀ x : GoursatNamedS3,
    x ∈ ({1,automorphismsS3cycle,automorphismsS3cycle⁻¹} : Finset GoursatNamedS3) ↔
      Equiv.Perm.sign x=1) x

private theorem goursatExercise12S3NormalList (K : Subgroup GoursatNamedS3) :
    K.Normal ↔ K=⊥ ∨ K=alternatingGroup (Fin 3) ∨ K=⊤ := by
  simpa only [goursatExercise12S3AlternatingSame] using (simpleExamplesS3NormalsAndMaximal K).1

private theorem goursatExercise12S3NormalSections (s : GoursatNamedSection GoursatNamedS3)
    (hA : s.ambient.Normal) (hN : s.axis.Normal) :
    (Nat.card s.quotient=1 ∧ s.ambient=s.axis) ∨
    (Nat.card s.quotient=2 ∧ s.ambient=⊤ ∧ s.axis=alternatingGroup (Fin 3)) ∨
    (Nat.card s.quotient=3 ∧ s.ambient=alternatingGroup (Fin 3) ∧ s.axis=⊥) ∨
    (Nat.card s.quotient=6 ∧ s.ambient=⊤ ∧ s.axis=⊥) := by
  have sizeS3 : Nat.card GoursatNamedS3=6 := Nat.card_eq_fintype_card.trans (by decide)
  have sizeA3 : Nat.card (alternatingGroup (Fin 3))=3 := goursatNamedA3Card
  have le : Nat.card s.axis ≤ Nat.card s.ambient :=
    Nat.card_le_card_of_injective (Subgroup.inclusion s.property.1) (Subgroup.inclusion_injective _)
  have card := goursatNamedSectionQuotientCard s
  rcases (goursatExercise12S3NormalList s.ambient).mp hA with a|a|a <;>
    rcases (goursatExercise12S3NormalList s.axis).mp hN with n|n|n <;>
    rw [a,n] at le card <;>
    simp only [Subgroup.card_bot, Subgroup.card_top,sizeA3,sizeS3] at le card
  · exact Or.inl ⟨card,a.trans n.symm⟩
  · omega
  · omega
  · exact Or.inr (Or.inr (Or.inl ⟨card,a,n⟩))
  · exact Or.inl ⟨card,a.trans n.symm⟩
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨card,a,n⟩))
  · exact Or.inr (Or.inl ⟨card,a,n⟩)
  · exact Or.inl ⟨card,a.trans n.symm⟩

private theorem goursatExercise12AxisProduct (Q : GoursatData GoursatNamedS3 GoursatNamedS3)
    (qa : Q.A0=⊤) (qb : Q.B0=⊤) : Q.subgroup=Q.A.prod Q.B := by
  ext p
  rcases p with ⟨a,b⟩
  rw [Q.mem_subgroup,Subgroup.mem_prod]
  constructor
  · rintro ⟨ha,hb,_⟩
    exact ⟨ha,hb⟩
  · rintro ⟨ha,hb⟩
    have eA : QuotientGroup.mk' Q.A0 ⟨a,ha⟩=1 :=
      (QuotientGroup.eq_one_iff _).mpr (qa.symm ▸ Subgroup.mem_top _)
    have eB : QuotientGroup.mk' Q.B0 ⟨b,hb⟩=1 :=
      (QuotientGroup.eq_one_iff _).mpr (qb.symm ▸ Subgroup.mem_top _)
    exact ⟨ha,hb,by rw [eA,eB,map_one]⟩

private theorem goursatExercise12SameNonidentityOfCardTwo {K : Type*} [Group K] [Finite K]
    (card : Nat.card K=2) (x y : K) : x=y ↔ (x=1 ↔ y=1) := by
  let e : K ≃ Fin 2 := (Finite.equivFin K).trans (finCongr card)
  have p := (by decide : ∀ a b c : Fin 2, a=b ↔ (a=c ↔ b=c)) (e x) (e y) (e 1)
  exact e.injective.eq_iff.symm.trans (p.trans (iff_congr e.injective.eq_iff e.injective.eq_iff))

private theorem goursatExercise12UncoupledBottomAxis (L : Subgroup (GoursatNamedS3 × GoursatNamedS3))
    [L.Normal] (axis : goursatNamedFirstAxis L=⊥) : L.map (MonoidHom.fst _ _)=⊥ := by
  apply le_bot_iff.mp
  intro a ha
  obtain ⟨⟨a',b⟩,hp,e⟩ := ha
  change a'=a at e
  subst a'
  have central : a∈Subgroup.center GoursatNamedS3 := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have comm := goursatNamedNormalProjectionAxisCommutator L hp g
    rw [axis,Subgroup.mem_bot] at comm
    calc
      g*a=(g*a*g⁻¹*a⁻¹)*(a*g) := by group
      _=a*g := by rw [comm,one_mul]
  rwa [automorphismsS3CentreTrivial] at central

set_option maxHeartbeats 1300000 in
private theorem goursatExercise12EqualSignFromFullAxis
    (L : Subgroup (GoursatNamedS3 × GoursatNamedS3))
    (pA : L.map (MonoidHom.fst _ _)=⊤) (pB : L.map (MonoidHom.snd _ _)=⊤)
    (axisA : goursatNamedFirstAxis L=alternatingGroup (Fin 3))
    (axisB : goursatNamedSecondAxis L=alternatingGroup (Fin 3)) : L=goursatNamedEqualSign := by
  obtain ⟨N,M,nN,nM,e,formula⟩ := goursatNamedFullProjectionsQuotientDescription L pA pB
  have nA : N=goursatNamedFirstAxis L := by
    ext x
    change x∈N ↔ (x,1) ∈ L
    rw [formula, map_one, ← e.map_one, e.injective.eq_iff]
    exact (QuotientGroup.eq_one_iff x).symm
  have nB : M=goursatNamedSecondAxis L := by
    ext x
    change x∈M ↔ (1,x) ∈ L
    rw [formula, map_one, map_one, eq_comm]
    exact (QuotientGroup.eq_one_iff x).symm
  have msize : Nat.card (GoursatNamedS3 ⧸ M)=2 := by
    rw [← Subgroup.index_eq_card,nB,axisB]
    exact alternatingGroup.index_eq_two
  ext p
  obtain ⟨x,y⟩ := p
  rw [formula,goursatNamedEqualSignMembership,goursatExercise12SameNonidentityOfCardTwo msize]
  have hx : e (QuotientGroup.mk' N x)=1 ↔ x∈N := by
    rw [← e.map_one, e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff x
  have hy : QuotientGroup.mk' M y=1 ↔ y∈M := QuotientGroup.eq_one_iff y
  rw [hx,hy,nA,nB,axisA,axisB]
  change ((Equiv.Perm.sign x=1) ↔ (Equiv.Perm.sign y=1)) ↔ Equiv.Perm.sign x=Equiv.Perm.sign y
  exact (goursatExercise12SameNonidentityOfCardTwo
    (K:=ℤˣ) (Nat.card_eq_fintype_card.trans (by decide)) _ _).symm

set_option maxHeartbeats 2600000 in
theorem goursatExercise12S3NormalClassification (L : Subgroup (GoursatNamedS3 × GoursatNamedS3)) :
    L.Normal ↔ (∃ (A B : Subgroup GoursatNamedS3), A.Normal ∧ B.Normal ∧ L=A.prod B) ∨
      L=goursatNamedEqualSign := by
  constructor
  · intro hn
    let Q := goursatDataByPairs L
    let s := goursatSectionFromRelative (⟨Q.A,⟨Q.A0,Q.normalA⟩⟩ : GoursatRelativeSection GoursatNamedS3)
    let t := goursatSectionFromRelative (⟨Q.B,⟨Q.B0,Q.normalB⟩⟩ : GoursatRelativeSection GoursatNamedS3)
    have LQ : Q.subgroup=L := subgroupOfGoursatDataByPairs L
    have nsA : s.ambient.Normal := hn.map (MonoidHom.fst _ _) (fun x => ⟨(x,1),rfl⟩)
    have ntA : t.ambient.Normal := hn.map (MonoidHom.snd _ _) (fun x => ⟨(1,x),rfl⟩)
    have sa : s.axis=goursatNamedFirstAxis L := by
      ext x
      change x∈Q.A0.map Q.A.subtype ↔ (x,1)∈L
      rw [← LQ]
      constructor
      · rintro ⟨a,h,rfl⟩
        exact (Q.axisFirstMembership a).mpr h
      · intro h
        obtain ⟨hx,_,_⟩ := (Q.mem_subgroup x 1).mp h
        exact ⟨⟨x,hx⟩,(Q.axisFirstMembership _).mp h,rfl⟩
    have ta : t.axis=goursatNamedSecondAxis L := by
      ext x
      change x∈Q.B0.map Q.B.subtype ↔ (1,x)∈L
      rw [← LQ]
      constructor
      · rintro ⟨a,h,rfl⟩
        exact (Q.axisSecondMembership a).mpr h
      · intro h
        obtain ⟨_,hx,_⟩ := (Q.mem_subgroup 1 x).mp h
        exact ⟨⟨x,hx⟩,(Q.axisSecondMembership _).mp h,rfl⟩
    have nsN : s.axis.Normal := sa.symm ▸ (inferInstance : (goursatNamedFirstAxis L).Normal)
    have ntN : t.axis.Normal := by
      rw [ta,goursatNamedSecondAxis]
      infer_instance
    let eS := goursatRelativeToAmbientQuotient
      (⟨Q.A,⟨Q.A0,Q.normalA⟩⟩ : GoursatRelativeSection GoursatNamedS3)
    let eT := goursatRelativeToAmbientQuotient
      (⟨Q.B,⟨Q.B0,Q.normalB⟩⟩ : GoursatRelativeSection GoursatNamedS3)
    have equal : Nat.card s.quotient=Nat.card t.quotient :=
      Nat.card_congr (eS.symm.trans (Q.theta.trans eT)).toEquiv
    have left := goursatExercise12S3NormalSections s nsA nsN
    have right := goursatExercise12S3NormalSections t ntA ntN
    rcases left with ⟨l,le⟩|⟨l,la,ln⟩|⟨l,la,ln⟩|⟨l,la,ln⟩ <;>
      rcases right with ⟨r,re⟩|⟨r,ra,rn⟩|⟨r,ra,rn⟩|⟨r,ra,rn⟩ <;>
      try omega
    · left
      have axis (A : Subgroup GoursatNamedS3) (N : Subgroup A) (eq : A=N.map A.subtype) : N=⊤ := by
        ext x
        constructor
        · intro _; trivial
        · intro _
          have mem : x.val ∈ N.map A.subtype := eq ▸ x.property
          exact (Subgroup.mem_map_iff_mem A.subtype_injective).mp mem
      exact ⟨Q.A,Q.B,nsA,ntA,LQ.symm.trans
        (goursatExercise12AxisProduct Q (axis _ _ le) (axis _ _ re))⟩
    · right
      exact goursatExercise12EqualSignFromFullAxis L la ra (sa.symm.trans ln) (ta.symm.trans rn)
    · have eq := goursatExercise12UncoupledBottomAxis L (sa.symm.trans ln)
      have card := congrArg (fun A : Subgroup GoursatNamedS3 => Nat.card A) (la.symm.trans eq)
      rw [goursatNamedA3Card,Subgroup.card_bot] at card
      omega
    · have eq := goursatExercise12UncoupledBottomAxis L (sa.symm.trans ln)
      have card := congrArg (fun A : Subgroup GoursatNamedS3 => Nat.card A) (la.symm.trans eq)
      rw [Subgroup.card_top,Subgroup.card_bot,
        show Nat.card GoursatNamedS3=6 from Nat.card_eq_fintype_card.trans (by decide)] at card
      omega
  · rintro (⟨A,B,hA,hB,rfl⟩|rfl)
    · infer_instance
    · exact goursatNamedEqualSignAxesAndOrder.1

private theorem goursatExercise12RectangleInjective {G H : Type*} [Group G] [Group H]
    {A A' : Subgroup G} {B B' : Subgroup H} (e : A.prod B=A'.prod B') : A=A' ∧ B=B' := by
  constructor
  · ext a
    have test (X : Subgroup G) (Y : Subgroup H) : (a,1)∈X.prod Y ↔ a∈X :=
      ⟨fun h => (Subgroup.mem_prod.mp h).1,fun h => Subgroup.mem_prod.mpr ⟨h,Y.one_mem⟩⟩
    rw [← test A B, ← test A' B',e]
  · ext b
    have test (X : Subgroup G) (Y : Subgroup H) : (1,b)∈X.prod Y ↔ b∈Y :=
      ⟨fun h => (Subgroup.mem_prod.mp h).2,fun h => Subgroup.mem_prod.mpr ⟨X.one_mem,h⟩⟩
    rw [← test A B, ← test A' B',e]

private abbrev GoursatExercise12S3Normals := {N : Subgroup GoursatNamedS3 // N.Normal}

private def goursatExercise12S3NormalLabels (i : Fin 3) : Subgroup GoursatNamedS3 :=
  ![⊥,alternatingGroup (Fin 3),⊤] i

private noncomputable def goursatExercise12S3NormalEquiv : Fin 3 ≃ GoursatExercise12S3Normals := by
  let f (i : Fin 3) : GoursatExercise12S3Normals := ⟨goursatExercise12S3NormalLabels i,by
    fin_cases i
    · exact (inferInstance : (⊥ : Subgroup GoursatNamedS3).Normal)
    · exact (inferInstance : (alternatingGroup (Fin 3)).Normal)
    · exact (inferInstance : (⊤ : Subgroup GoursatNamedS3).Normal)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k e
    have sizes (i : Fin 3) : Nat.card (f i).val = (![1,3,6] : Fin 3 → ℕ) i := by
      fin_cases i
      · exact Subgroup.card_bot
      · exact goursatNamedA3Card
      · exact Subgroup.card_top.trans (Nat.card_eq_fintype_card.trans (by decide))
    have equal := congrArg (fun q : GoursatExercise12S3Normals => Nat.card q.val) e
    rw [sizes,sizes] at equal
    exact (by decide : Function.Injective (![1,3,6] : Fin 3 → ℕ)) equal
  · intro N
    rcases (goursatExercise12S3NormalList N.val).mp N.property with h|h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · exact ⟨2,Subtype.ext h.symm⟩

private abbrev GoursatExercise12ProductNormals :=
  {L : Subgroup (GoursatNamedS3 × GoursatNamedS3) // L.Normal}

private def goursatExercise12ProductsAndEqualSign :
    Option (GoursatExercise12S3Normals × GoursatExercise12S3Normals) → GoursatExercise12ProductNormals
  | none => ⟨goursatNamedEqualSign,goursatNamedEqualSignAxesAndOrder.1⟩
  | some (A,B) => ⟨A.val.prod B.val, by let _ := A.property; let _ := B.property; infer_instance⟩

private noncomputable def goursatExercise12S3SquareNormalEquiv :
    Option (GoursatExercise12S3Normals × GoursatExercise12S3Normals) ≃ GoursatExercise12ProductNormals := by
  apply Equiv.ofBijective goursatExercise12ProductsAndEqualSign
  constructor
  · intro a b eq
    have eq' := congrArg Subtype.val eq
    rcases a with _|⟨u,v⟩ <;> rcases b with _|⟨c,d⟩
    · rfl
    · exact False.elim (goursatNamedEqualSignIsNotProduct c.val d.val eq')
    · exact False.elim (goursatNamedEqualSignIsNotProduct u.val v.val eq'.symm)
    · obtain ⟨l,r⟩ := goursatExercise12RectangleInjective eq'
      exact congrArg some (Prod.ext (Subtype.ext l) (Subtype.ext r))
  · intro L
    rcases (goursatExercise12S3NormalClassification L.val).mp L.property with h|h
    · obtain ⟨A,B,hA,hB,e⟩ := h
      exact ⟨some (⟨A,hA⟩,⟨B,hB⟩),Subtype.ext e.symm⟩
    · exact ⟨none,Subtype.ext h.symm⟩

theorem goursatExercise12S3SquareHasTenNormals : Nat.card GoursatExercise12ProductNormals=10 := by
  have three : Nat.card GoursatExercise12S3Normals=3 :=
    (Nat.card_congr goursatExercise12S3NormalEquiv).symm.trans (Nat.card_fin 3)
  rw [← Nat.card_congr goursatExercise12S3SquareNormalEquiv, Nat.card_congr (Equiv.optionEquivSumPUnit.{0} _), Nat.card_sum, Nat.card_prod,three,Nat.card_unique]

private theorem goursatExercise12A5Normals (A : Subgroup GoursatNamedA5) :
    A.Normal ↔ A=⊥ ∨ A=⊤ :=
  (simpleExamplesA5MaximalNormalBottom A).1

private theorem goursatExercise12A5DoesNotCommute :
    ¬ ∀ a b : GoursatNamedA5, a*b=b*a := by
  intro comm
  let e : (GoursatNamedA5 ⧸ (⊥ : Subgroup GoursatNamedA5)) ≃* GoursatNamedA5 :=
    QuotientGroup.quotientBot
  exact simpleGroupsExercise10A5SimpleNonabelianQuotient.2.2.2 (fun a b =>
    e.injective (by simpa only [map_mul] using comm (e a) (e b)))

private abbrev GoursatExercise12A5Normals := {L : Subgroup GoursatNamedA5 // L.Normal}

private noncomputable def goursatExercise12A5NormalEquiv : Bool ≃ GoursatExercise12A5Normals := by
  let f (b : Bool) : GoursatExercise12A5Normals :=
    if b then ⟨⊤,inferInstance⟩ else ⟨⊥,inferInstance⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    have ne : (⊥ : Subgroup GoursatNamedA5)≠⊤ := by
      intro e
      have c := congrArg (fun A : Subgroup GoursatNamedA5 => Nat.card A) e
      rw [Subgroup.card_top,Subgroup.card_bot,goursatNamedA5Card] at c
      omega
    cases a <;> cases b
    · rfl
    · exact False.elim (ne (congrArg Subtype.val h))
    · exact False.elim (ne (congrArg Subtype.val h).symm)
    · rfl
  · intro N
    rcases (goursatExercise12A5Normals N.val).mp N.property with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩

private abbrev GoursatExercise12A5SquareNormals :=
  {L : Subgroup (GoursatNamedA5 × GoursatNamedA5) // L.Normal}

private noncomputable def goursatExercise12A5CountFromNormalProducts
    (classify : ∀ L : Subgroup (GoursatNamedA5 × GoursatNamedA5), L.Normal →
      ∃ (A B : Subgroup GoursatNamedA5), A.Normal ∧ B.Normal ∧ L=A.prod B) :
    (GoursatExercise12A5Normals × GoursatExercise12A5Normals) ≃ GoursatExercise12A5SquareNormals := by
  let f (p : GoursatExercise12A5Normals × GoursatExercise12A5Normals) :
      GoursatExercise12A5SquareNormals :=
    ⟨p.1.val.prod p.2.val,by let _ := p.1.property; let _ := p.2.property; infer_instance⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    obtain ⟨u,v⟩ := goursatExercise12RectangleInjective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext u) (Subtype.ext v)
  · intro L
    obtain ⟨A,B,a,b,h⟩ := classify L.val L.property
    exact ⟨(⟨A,a⟩,⟨B,b⟩),Subtype.ext h.symm⟩

theorem goursatExercise12A5SquareFourNormalSubgroups
    (L : Subgroup (GoursatNamedA5 × GoursatNamedA5)) :
    L.Normal ↔ L=⊥ ∨
      L=(⊤ : Subgroup GoursatNamedA5).prod (⊥ : Subgroup GoursatNamedA5) ∨
      L=(⊥ : Subgroup GoursatNamedA5).prod (⊤ : Subgroup GoursatNamedA5) ∨ L=⊤ := by
  let : IsSimpleGroup GoursatNamedA5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have nc : ¬ IsMulCommutative GoursatNamedA5 := by
    intro h
    exact goursatExercise12A5DoesNotCommute (fun _ _ => mul_comm _ _)
  exact nonabelianSimpleProductNormalSubgroups nc nc L

theorem goursatExercise12A5SquareHasFourNormals : Nat.card GoursatExercise12A5SquareNormals=4 := by
  have two : Nat.card GoursatExercise12A5Normals=2 :=
    (Nat.card_congr goursatExercise12A5NormalEquiv).symm.trans (Nat.card_eq_fintype_card.trans (by decide))
  have products (L : Subgroup (GoursatNamedA5 × GoursatNamedA5)) (h : L.Normal) :
      ∃ (A B : Subgroup GoursatNamedA5), A.Normal ∧ B.Normal ∧ L=A.prod B := by
    rcases (goursatExercise12A5SquareFourNormalSubgroups L).mp h with rfl|e|e|rfl
    · exact ⟨⊥,⊥,inferInstance,inferInstance,Subgroup.bot_prod_bot.symm⟩
    · exact ⟨⊤,⊥,inferInstance,inferInstance,e⟩
    · exact ⟨⊥,⊤,inferInstance,inferInstance,e⟩
    · exact ⟨⊤,⊤,inferInstance,inferInstance,Subgroup.top_prod_top.symm⟩
  rw [← Nat.card_congr (goursatExercise12A5CountFromNormalProducts products), Nat.card_prod, two]

end Exercise12NormalSubgroups

end

section

section CongruentPairsClosure
open Subgroup

variable {G : Type*} [Group G]

/-- Insert the conjugate of the first difference before the second difference. -/
theorem exercise11MissingMultiplication (N : Subgroup G) [N.Normal]
    {g h g' h' : G} (one : g⁻¹*h ∈ N) (two : g'⁻¹*h' ∈ N) :
    (g*g')⁻¹*(h*h') ∈ N := by
  have conj := (inferInstance : N.Normal).conj_mem _ one g'⁻¹
  have alg : (g*g')⁻¹*(h*h') = (g'⁻¹*(g⁻¹*h)*(g'⁻¹)⁻¹)*(g'⁻¹*h') := by group
  rw [alg]
  exact N.mul_mem conj two

def exercise11CongruentSubgroup (N : Subgroup G) [N.Normal] : Subgroup (G × G) where
  carrier := {x | x.1⁻¹*x.2 ∈ N}
  one_mem' := by change (1 : G)⁻¹*1 ∈ N; simp
  mul_mem' := fun {x y} hx hy => exercise11MissingMultiplication N hx hy
  inv_mem' := fun {x} hx => by
    change x.1⁻¹⁻¹ * x.2⁻¹ ∈ N
    rw [inv_inv]
    have e : x.1*x.2⁻¹ = x.1*(x.1⁻¹*x.2)⁻¹*x.1⁻¹ := by group
    rw [e]
    exact (inferInstance : N.Normal).conj_mem _ (N.inv_mem hx) x.1

theorem exercise11ContainsDiagonal (N : Subgroup G) [N.Normal] (g : G) :
    (g,g) ∈ exercise11CongruentSubgroup N := by
  change g⁻¹*g ∈ N
  rw [inv_mul_cancel]
  exact N.one_mem

private def gs11RawPairs (N : Subgroup G) := {x : G × G // x.1⁻¹*x.2 ∈ N}

private def gs11PairsByFirst (N : Subgroup G) : G × N ≃ gs11RawPairs N where
  toFun x := ⟨(x.1,x.1*x.2),by simp [SetLike.coe_mem]⟩
  invFun x := ⟨x.val.1,⟨x.val.1⁻¹*x.val.2,x.property⟩⟩
  left_inv x := Prod.ext rfl (Subtype.ext (by simp))
  right_inv x := Subtype.ext (Prod.ext rfl (by simp))

private abbrev Gs11S3 := Equiv.Perm (Fin 3)
private def gs11t : Gs11S3 := Equiv.swap 0 1
private def gs11s : Gs11S3 := Equiv.swap 0 2
private def gs11wo : Gs11S3 := Equiv.swap 1 2

private def gs11NonNormalPair : Finset Gs11S3 := {1,gs11t}
private def gs11N : Subgroup Gs11S3 where
  carrier := gs11NonNormalPair
  one_mem' := by decide
  mul_mem' := fun {a b} => (by decide : ∀ a b, a ∈ gs11NonNormalPair →
    b ∈ gs11NonNormalPair → a*b ∈ gs11NonNormalPair) a b
  inv_mem' := fun {a} => (by decide : ∀ a, a ∈ gs11NonNormalPair → a⁻¹ ∈ gs11NonNormalPair) a

theorem exercise11NonNormalWitness :
    Nat.card (gs11RawPairs gs11N) = 12 ∧ ¬ gs11N.Normal ∧
      (∀ g h : Gs11S3, g⁻¹*h ∈ gs11N ↔ h=g ∨ h=g*gs11t) ∧
      (1 : Gs11S3)⁻¹*gs11t ∈ gs11N ∧ gs11s⁻¹*gs11s ∈ gs11N ∧
      gs11s⁻¹*(gs11t*gs11s) = gs11wo ∧ gs11wo ∉ gs11N := by
  have nc : Nat.card gs11N=2 := by
    change Nat.card ↥(gs11NonNormalPair : Set Gs11S3) = 2
    rw [Nat.card_coe_set_eq,Set.ncard_coe_finset]
    decide
  have sc : Nat.card Gs11S3=6 := Nat.card_eq_fintype_card.trans (by decide)
  refine ⟨?_,?_,?_,?_,?_,by decide,?_⟩
  · rw [← Nat.card_congr (gs11PairsByFirst gs11N),Nat.card_prod,nc,sc]
  · intro hn
    have m := hn.conj_mem gs11t (show gs11t ∈ gs11NonNormalPair by decide) gs11s
    exact (by decide : gs11s*gs11t*gs11s⁻¹ ∉ gs11NonNormalPair) m
  · exact (by decide : ∀ g h : Gs11S3, g⁻¹*h ∈ gs11NonNormalPair ↔ h=g ∨ h=g*gs11t)
  · change (1 : Gs11S3)⁻¹*gs11t ∈ gs11NonNormalPair
    decide
  · change gs11s⁻¹*gs11s ∈ gs11NonNormalPair
    decide
  · change gs11wo ∉ gs11NonNormalPair
    decide

end CongruentPairsClosure

end

section

section ConcreteSubdirectProducts
open Subgroup

variable {G H Q : Type*} [Group G] [Group H] [Group Q]

private def gs13Equalizer (a : G →* Q) (b : H →* Q) : Subgroup (G × H) where
  carrier := {x | a x.1=b x.2}
  one_mem' := by change a 1=b 1; simp
  mul_mem' := by
    intro x y hx hy
    change a (x.1*y.1)=b (x.2*y.2)
    change a x.1=b x.2 at hx
    change a y.1=b y.2 at hy
    rw [map_mul,map_mul,hx,hy]
  inv_mem' := by
    intro x hx
    change a x.1=b x.2 at hx
    change a x.1⁻¹=b x.2⁻¹
    rw [map_inv,map_inv,hx]

private def gs13First (a : G →* Q) (b : H →* Q) : gs13Equalizer a b →* G :=
  (MonoidHom.fst G H).comp (gs13Equalizer a b).subtype

private theorem gs13BothOnto (a : G →* Q) (b : H →* Q)
    (as : Function.Surjective a) (bs : Function.Surjective b) :
    Function.Surjective (gs13First a b) ∧
      Function.Surjective ((MonoidHom.snd G H).comp (gs13Equalizer a b).subtype) := by
  constructor
  · intro g
    obtain ⟨h,hh⟩ := bs (a g)
    exact ⟨⟨(g,h),hh.symm⟩,rfl⟩
  · intro h
    obtain ⟨g,gg⟩ := as (b h)
    exact ⟨⟨(g,h),gg⟩,rfl⟩

private def gs13KernelSecond (a : G →* Q) (b : H →* Q) :
    b.ker ≃* (gs13First a b).ker where
  toFun h := ⟨⟨(1,h.val),by change a 1=b h.val; rw [map_one]; exact h.property.symm⟩,rfl⟩
  invFun x := ⟨x.val.val.2,by
    have e : x.val.val.1=1 := x.property
    have h : a x.val.val.1=b x.val.val.2 := x.val.property
    rw [e,map_one] at h
    exact h.symm⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext (show 1=x.val.val.1 from x.property.symm) rfl))
  map_mul' x y := Subtype.ext (Subtype.ext (Prod.ext (one_mul 1).symm rfl))

private theorem gs13Size (a : G →* Q) (b : H →* Q)
    (as : Function.Surjective a) (bs : Function.Surjective b) :
    Nat.card (gs13Equalizer a b) * Nat.card Q = Nat.card G*Nat.card H := by
  have e := card_ker_mul_card_of_surjective (f := gs13First a b) (gs13BothOnto a b as bs).1
  rw [← Nat.card_congr (gs13KernelSecond a b).toEquiv] at e
  calc
    _ = (Nat.card b.ker * Nat.card G) * Nat.card Q := congrArg (· * Nat.card Q) e.symm
    _ = Nat.card G * (Nat.card b.ker * Nat.card Q) := by ac_rfl
    _ = _ := by rw [card_ker_mul_card_of_surjective bs]

private abbrev Gs13C (n : ℕ) := Multiplicative (ZMod n)
private def gs13Parity : Gs13C 4 →* Gs13C 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem gs13ParityOnto : Function.Surjective gs13Parity := by
  intro x
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x.toAdd
  have ax : (Multiplicative.ofAdd (a : ZMod 2) : Gs13C 2) = x := congrArg Multiplicative.ofAdd ha
  refine ⟨Multiplicative.ofAdd (a : ZMod 4),?_⟩
  rw [← ax]
  exact congrArg Multiplicative.ofAdd (map_intCast (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) a)

private theorem gs13C4Size : Nat.card (Gs13C 4) = 4 := Nat.card_zmod 4
private theorem gs13C2Size : Nat.card (Gs13C 2) = 2 := Nat.card_zmod 2

theorem exercise13CyclicFourFibreProducts :
    let P := gs13Equalizer gs13Parity gs13Parity
    let D := gs13Equalizer (MonoidHom.id (Gs13C 4)) (MonoidHom.id (Gs13C 4))
    Nat.card P = 8 ∧ Nat.card D = 4 ∧
      Function.Surjective (gs13First gs13Parity gs13Parity) ∧
      Function.Surjective ((MonoidHom.snd (Gs13C 4) (Gs13C 4)).comp P.subtype) ∧
      Function.Surjective (gs13First (MonoidHom.id (Gs13C 4)) (MonoidHom.id (Gs13C 4))) ∧
      Function.Surjective ((MonoidHom.snd (Gs13C 4) (Gs13C 4)).comp D.subtype) ∧
      (∀ a b : Gs13C 4, (a,b) ∈ P ↔ a.toAdd.val % 2 = b.toAdd.val % 2) ∧
      (∀ a b : Gs13C 4, (a,b) ∈ D ↔ a=b) ∧
      (∀ a : Gs13C 4, a ∈ gs13Parity.ker ↔ a.toAdd = 0 ∨ a.toAdd = 2) := by
  intro P D
  have ps := gs13Size gs13Parity gs13Parity gs13ParityOnto gs13ParityOnto
  have ids : Function.Surjective (MonoidHom.id (Gs13C 4)) := fun x => ⟨x,rfl⟩
  have ds := gs13Size (MonoidHom.id (Gs13C 4)) (MonoidHom.id (Gs13C 4)) ids ids
  rw [gs13C4Size,gs13C2Size] at ps
  rw [gs13C4Size] at ds
  have pc : Nat.card P = 8 := by change Nat.card (gs13Equalizer gs13Parity gs13Parity)=8; omega
  have dc : Nat.card D = 4 := by
    change Nat.card (gs13Equalizer (MonoidHom.id (Gs13C 4)) (MonoidHom.id (Gs13C 4)))=4
    omega
  obtain ⟨pl,pr⟩ := gs13BothOnto gs13Parity gs13Parity gs13ParityOnto gs13ParityOnto
  obtain ⟨dl,dr⟩ := gs13BothOnto (MonoidHom.id (Gs13C 4)) (MonoidHom.id (Gs13C 4)) ids ids
  refine ⟨pc,dc,pl,pr,dl,dr,?_,fun _ _ => Iff.rfl,?_⟩
  · intro a b
    change gs13Parity a=gs13Parity b ↔ _
    exact (by decide : ∀ a b : Gs13C 4, gs13Parity a=gs13Parity b ↔ a.toAdd.val%2=b.toAdd.val%2) a b
  · intro a
    change gs13Parity a=1 ↔ _
    exact (by decide : ∀ a : Gs13C 4, gs13Parity a=1 ↔ a.toAdd=0 ∨ a.toAdd=2) a

theorem exercise13CyclicFourNoSubdirectTwo (L : Subgroup (Gs13C 4 × Gs13C 4))
    (onto : Function.Surjective ((MonoidHom.fst _ _).comp L.subtype)) : 4 ≤ Nat.card L :=
  by
    have e := Nat.card_le_card_of_surjective ((MonoidHom.fst _ _).comp L.subtype) onto
    rwa [gs13C4Size] at e

private abbrev Gs13Q := QuaternionGroup 2
private abbrev gs13QuaternionCenter := center Gs13Q
private def gs13Minus : Gs13Q := QuaternionGroup.a 2
private abbrev gs13Proj := QuotientGroup.mk' gs13QuaternionCenter

private theorem gs13QCenterElements (x : Gs13Q) : x ∈ gs13QuaternionCenter ↔ x=1 ∨ x=gs13Minus := by
  rw [mem_center_iff]
  exact (by decide : ∀ x : Gs13Q, (∀ y : Gs13Q, y*x=x*y) ↔ x=1 ∨ x=gs13Minus) x

theorem exercise13QuaternionFibreProduct :
    let P := gs13Equalizer gs13Proj gs13Proj
    Nat.card (Gs13Q ⧸ gs13QuaternionCenter) = 4 ∧ Nat.card P=16 ∧
      Function.Surjective (gs13First gs13Proj gs13Proj) ∧
      Function.Surjective ((MonoidHom.snd Gs13Q Gs13Q).comp P.subtype) ∧
      (∀ a b : Gs13Q, (a,b) ∈ P ↔ b=a ∨ b=a*gs13Minus) := by
  intro P
  have qc : Nat.card Gs13Q=8 := Nat.card_eq_fintype_card.trans (QuaternionGroup.card.trans rfl)
  let S : Finset Gs13Q := {1,gs13Minus}
  have eq : (gs13QuaternionCenter : Set Gs13Q) = S := by
    ext x
    rw [SetLike.mem_coe,gs13QCenterElements]
    simp [S]
  have zc : Nat.card gs13QuaternionCenter=2 := by
    change Nat.card ↥(gs13QuaternionCenter : Set Gs13Q)=2
    rw [Nat.card_coe_set_eq,eq,Set.ncard_coe_finset]
    decide
  have qsize : Nat.card (Gs13Q ⧸ gs13QuaternionCenter)=4 := by
    have ct := gs13QuaternionCenter.card_mul_index
    change Nat.card gs13QuaternionCenter * Nat.card (Gs13Q ⧸ gs13QuaternionCenter) = Nat.card Gs13Q at ct
    rw [zc,qc] at ct
    omega
  have ps := gs13Size gs13Proj gs13Proj (QuotientGroup.mk'_surjective _) (QuotientGroup.mk'_surjective _)
  rw [qsize,qc] at ps
  have pc : Nat.card P=16 := by change Nat.card (gs13Equalizer gs13Proj gs13Proj)=16; omega
  obtain ⟨l,r⟩ := gs13BothOnto gs13Proj gs13Proj (QuotientGroup.mk'_surjective _) (QuotientGroup.mk'_surjective _)
  refine ⟨qsize,pc,l,r,?_⟩
  intro a b
  change ((a : Gs13Q) : Gs13Q ⧸ gs13QuaternionCenter) = b ↔ _
  rw [QuotientGroup.eq,gs13QCenterElements,inv_mul_eq_one]
  constructor
  · rintro (e|e)
    · exact Or.inl e.symm
    · have h := congrArg (fun x => a*x) e
      rw [← mul_assoc,mul_inv_cancel,one_mul] at h
      exact Or.inr h
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by group)

end ConcreteSubdirectProducts

end

section

section ProperSubdirectExercise
open Subgroup
open Arche.Lessons.Homomorphisms.SimpleGroups

variable {G H : Type*} [Group G] [Group H]

theorem exercise14ProperSubdirectIff :
    (∃ L : Subgroup (G × H), projectionA L=⊤ ∧ projectionB L=⊤ ∧ L≠⊤) ↔
      ∃ (M : Subgroup G) (N : Subgroup H) (_ : M.Normal) (_ : N.Normal),
        M≠⊤ ∧ Nonempty ((G ⧸ M) ≃* (H ⧸ N)) := by
  constructor
  · rintro ⟨L,ha,hb,hp⟩
    obtain ⟨M,N,nM,nN,e,mem⟩ := goursatNamedFullProjectionsQuotientDescription L ha hb
    refine ⟨M,N,nM,nN,?_,⟨e⟩⟩
    intro full
    have a1 (a : G) : QuotientGroup.mk' M a=1 :=
      (QuotientGroup.eq_one_iff a).mpr (full.symm ▸ mem_top a)
    have trivial (u : G ⧸ M) : u=1 := by
      obtain ⟨a,rfl⟩ := (QuotientGroup.mk'_surjective M) u
      exact a1 a
    have b1 (b : H) : QuotientGroup.mk' N b=1 := by
      obtain ⟨u,hu⟩ := e.surjective (QuotientGroup.mk' N b)
      rw [← hu,trivial u,map_one]
    apply hp
    apply top_unique
    rintro ⟨a,b⟩ _
    exact (mem a b).mpr (by rw [a1,b1,map_one])
  · rintro ⟨M,N,nM,nN,hp,⟨e⟩⟩
    let a := e.toMonoidHom.comp (QuotientGroup.mk' M)
    let b := QuotientGroup.mk' N
    let L := gs13Equalizer a b
    have as : Function.Surjective a := e.surjective.comp (QuotientGroup.mk'_surjective M)
    have bs : Function.Surjective b := QuotientGroup.mk'_surjective N
    obtain ⟨pa,pb⟩ := gs13BothOnto a b as bs
    refine ⟨L,?_,?_,?_⟩
    · apply top_unique
      intro g _
      obtain ⟨x,hx⟩ := pa g
      exact ⟨x.val,x.property,hx⟩
    · apply top_unique
      intro h _
      obtain ⟨x,hx⟩ := pb h
      exact ⟨x.val,x.property,hx⟩
    · intro full
      apply hp
      apply top_unique
      intro x _
      have hx : (x,(1 : H)) ∈ L := full.symm ▸ mem_top _
      change a x=b 1 at hx
      rw [map_one] at hx
      have ex : e (QuotientGroup.mk' M x)=e 1 := hx.trans e.map_one.symm
      exact (QuotientGroup.eq_one_iff x).mp (e.injective ex)

private abbrev Gs14S4 := Equiv.Perm (Fin 4)

theorem exercise14S4QuotientOrders (N : Subgroup Gs14S4) [N.Normal] :
    Nat.card (Gs14S4 ⧸ N)=1 ∨ Nat.card (Gs14S4 ⧸ N)=2 ∨
      Nat.card (Gs14S4 ⧸ N)=6 ∨ Nat.card (Gs14S4 ⧸ N)=24 := by
  rcases (simpleExamplesS4NormalList N).mp inferInstance with n|n|n|n
  · right;right;right
    rw [← Subgroup.index_eq_card,n,Subgroup.index_bot]
    exact Nat.card_eq_fintype_card.trans (by decide)
  · right;right;left
    let : simpleExamplesS4Klein.Normal := n ▸ (inferInstance : N.Normal)
    rw [n]
    exact (Nat.card_congr simpleExamplesS4KleinQuotient.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (by decide))
  · right;left
    have normal := ‹N.Normal›
    subst N
    let := normal
    exact (Nat.card_congr simpleExamplesS4AlternatingQuotient.toEquiv).trans (Nat.card_zmod 2)
  · left
    rw [← Subgroup.index_eq_card,n,Subgroup.index_top]

private theorem gs14C3QuotientOrder (N : Subgroup (Gs13C 3)) [N.Normal] :
    Nat.card (Gs13C 3 ⧸ N)=1 ∨ Nat.card (Gs13C 3 ⧸ N)=3 := by
  have div := N.index_dvd_card
  change _ ∣ Nat.card (Gs13C 3) at div
  rw [show Nat.card (Gs13C 3)=3 from Nat.card_zmod 3] at div
  exact (Nat.dvd_prime Nat.prime_three).mp div

private theorem gs14IndexOneImpliesTop (N : Subgroup G) [N.Normal]
    (card : Nat.card (G ⧸ N)=1) : N=⊤ :=
  Subgroup.index_eq_one.mp card

theorem exercise14S3C3AndS4C3NoProperSubdirect :
    (∀ L : Subgroup (GoursatNamedS3 × Gs13C 3), projectionA L=⊤ → projectionB L=⊤ → L=⊤) ∧
      (∀ L : Subgroup (Gs14S4 × Gs13C 3), projectionA L=⊤ → projectionB L=⊤ → L=⊤) := by
  constructor
  · intro L a b
    by_contra hp
    obtain ⟨M,N,nM,nN,hM,⟨e⟩⟩ := exercise14ProperSubdirectIff.mp ⟨L,a,b,hp⟩
    have same := Nat.card_congr e.toEquiv
    have left := goursatNamedS3QuotientOrders M
    have right := gs14C3QuotientOrder N
    exact hM (gs14IndexOneImpliesTop M (by omega))
  · intro L a b
    by_contra hp
    obtain ⟨M,N,nM,nN,hM,⟨e⟩⟩ := exercise14ProperSubdirectIff.mp ⟨L,a,b,hp⟩
    have same := Nat.card_congr e.toEquiv
    have left := exercise14S4QuotientOrders M
    have right := gs14C3QuotientOrder N
    exact hM (gs14IndexOneImpliesTop M (by omega))

theorem exercise14A5AutomorphismGraphs (e : MulAut GoursatNamedA5) :
    projectionA (goursatNamedGraph e.toMonoidHom)=⊤ ∧
      projectionB (goursatNamedGraph e.toMonoidHom)=⊤ ∧
      goursatNamedGraph e.toMonoidHom≠⊤ := by
  obtain ⟨a,b,_,_⟩ := goursatNamedGraphProjectionAndAxes e.toMonoidHom
  refine ⟨a,b.trans (MonoidHom.range_eq_top.mpr e.surjective),?_⟩
  intro full
  have diag := goursatNamedA5Diagonal.2.2.2
  apply diag
  apply top_unique
  rintro ⟨x,y⟩ _
  have mem : (x,e y) ∈ goursatNamedGraph e.toMonoidHom := full.symm ▸ mem_top _
  have eq := (goursatNamedGraphMembership e.toMonoidHom _).mp mem
  have xy : x=y := e.injective eq
  exact (goursatNamedGraphMembership (MonoidHom.id _) _).mpr xy

end ProperSubdirectExercise

end

section

section CyclicQuotientCounts
open Subgroup
open scoped BigOperators
open Arche.Lessons.Homomorphisms.MapsFromCyclic
open Arche.Lessons.Homomorphisms.AutOfCyclic

private abbrev Gs17Normals (G : Type*) [Group G] := {N : Subgroup G // N.Normal}

private instance gs17NormalProperty {G : Type*} [Group G] (N : Gs17Normals G) : N.val.Normal :=
  N.property

private instance gs17EveryCyclicSubgroupNormal (G : Type*) [Group G] [IsCyclic G]
    (N : Subgroup G) : N.Normal := by
  let : IsMulCommutative G := IsCyclic.isMulCommutative
  infer_instance

private noncomputable def gs17ByCardinal (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Subgroup G ≃ (Nat.card G).divisors := by
  let f : Subgroup G → (Nat.card G).divisors := fun N =>
    ⟨Nat.card N,Nat.mem_divisors.mpr ⟨N.card_subgroup_dvd_card,Nat.card_pos.ne'⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro A B e
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (congrArg Subtype.val e)
  · rintro ⟨a,ma⟩
    obtain ⟨N,hN,_⟩ := cyclicHasUniqueSubgroupOfDivisorOrder (H := G) (Nat.mem_divisors.mp ma).1
    exact ⟨N,Subtype.ext hN⟩

private noncomputable def gs17ByIndex (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Gs17Normals G ≃ (Nat.card G).divisors := by
  let f : Gs17Normals G → (Nat.card G).divisors := fun N =>
    ⟨N.val.index,Nat.mem_divisors.mpr ⟨N.val.index_dvd_card,Nat.card_pos.ne'⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro A B e
    exact Subtype.ext (IsCyclic.subgroup_eq_iff_index_eq.mpr (congrArg Subtype.val e))
  · rintro ⟨d,hd⟩
    have dD := (Nat.mem_divisors.mp hd).1
    have divD : Nat.card G / d ∣ Nat.card G := Nat.div_dvd_of_dvd dD
    obtain ⟨N,cardN,_⟩ := cyclicHasUniqueSubgroupOfDivisorOrder (H := G) divD
    have eq := N.card_mul_index
    have idx : N.index=d :=
      Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos divD Nat.card_pos)
        ((congrArg (· * N.index) cardN.symm).trans (eq.trans (Nat.div_mul_cancel dD).symm))
    exact ⟨⟨N,inferInstance⟩,Subtype.ext idx⟩

private noncomputable def gs17IsoAsAutomorphisms {A B : Type*} [Group A] [Group B] (i : A ≃* B) :
    (A ≃* B) ≃ MulAut A where
  toFun x := x.trans i.symm
  invFun x := x.trans i
  left_inv x := by ext a; simp
  right_inv x := by ext a; simp

private theorem gs17CountIso {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    [IsCyclic A] [IsCyclic B] :
    Nat.card (A ≃* B) = if Nat.card A = Nat.card B then (Nat.card A).totient else 0 := by
  by_cases same : Nat.card A = Nat.card B
  · let i := mulEquivOfCyclicCardEq same
    have tr := Nat.card_congr (gs17IsoAsAutomorphisms i)
    let : CommGroup A := IsCyclic.commGroup
    obtain ⟨a,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (show IsCyclic A from inferInstance)
    have ord : orderOf a = Nat.card A := by
      rw [← Nat.card_zpowers,gen,Subgroup.card_top]
    have ac := cyclicAutomorphismCount a gen (by rw [ord]; exact Nat.card_pos)
    rw [tr,ac,ord,ite_eq_left same]
  · have empty : IsEmpty (A ≃* B) := ⟨fun i => same (Nat.card_congr i.toEquiv)⟩
    rw [ite_eq_right same]
    exact Nat.card_eq_zero.mpr (Or.inl empty)

/-- The weighted section-pair sum can track the order of the subgroup via the axis size. -/
private theorem gs17SectionSum {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    [IsCyclic A] [IsCyclic B] [Fintype (Gs17Normals A)] [Fintype (Gs17Normals B)]
    (w : ℕ → ℕ) :
    (∑ N : Gs17Normals A, ∑ M : Gs17Normals B,
      w (Nat.card M.val) * Nat.card (A ⧸ N.val ≃* B ⧸ M.val)) =
    ∑ d ∈ (Nat.card A).gcd (Nat.card B) |>.divisors, w (Nat.card B / d) * d.totient := by
  classical
  let a := Nat.card A
  let b := Nat.card B
  have item (N : Gs17Normals A) (M : Gs17Normals B) :
      w (Nat.card M.val) * Nat.card (A ⧸ N.val ≃* B ⧸ M.val) =
      if N.val.index = M.val.index then w (b / M.val.index) * N.val.index.totient else 0 := by
    let : IsCyclic (A ⧸ N.val) := isCyclic_of_surjective (QuotientGroup.mk' N.val) (QuotientGroup.mk'_surjective _)
    let : IsCyclic (B ⧸ M.val) := isCyclic_of_surjective (QuotientGroup.mk' M.val) (QuotientGroup.mk'_surjective _)
    rw [gs17CountIso]
    change w (Nat.card M.val) * (if N.val.index = M.val.index then N.val.index.totient else 0) = _
    by_cases idx : N.val.index = M.val.index
    · have h := M.val.card_mul_index
      have pos : 0 < M.val.index := Nat.pos_of_ne_zero M.val.index_ne_zero_of_finite
      have eq : Nat.card M.val = b / M.val.index := by
        change Nat.card M.val = Nat.card B / M.val.index
        rw [← h,Nat.mul_div_cancel _ pos]
      rw [ite_eq_left idx,ite_eq_left idx,eq]
    · rw [ite_eq_right idx,ite_eq_right idx,mul_zero]
  let g (d : a.divisors) (t : b.divisors) : ℕ :=
    if d.val=t.val then w (b/t.val)*d.val.totient else 0
  have row (N : Gs17Normals A) :
      (∑ M : Gs17Normals B,w (Nat.card M.val) * Nat.card (A ⧸ N.val ≃* B ⧸ M.val)) =
      ∑ t : b.divisors,g (gs17ByIndex A N) t :=
    Fintype.sum_equiv (gs17ByIndex B) _ _ (item N)
  have both :
      (∑ N : Gs17Normals A, ∑ M : Gs17Normals B,
        w (Nat.card M.val) * Nat.card (A ⧸ N.val ≃* B ⧸ M.val)) =
      ∑ d : a.divisors, ∑ t : b.divisors, g d t :=
    Fintype.sum_equiv (gs17ByIndex A) _ _ row
  rw [both]
  have ones (d : a.divisors) :
      (∑ t : b.divisors,g d t) = if d.val ∈ b.divisors then w (b/d.val)*d.val.totient else 0 := by
    change (∑ t : b.divisors, if d.val=t.val then w (b/t.val)*d.val.totient else 0) = _
    rw [← Finset.sum_subtype b.divisors (fun _ => Iff.rfl)
      (fun t => if d.val=t then w (b/t)*d.val.totient else 0),Finset.sum_ite_eq]
  simp_rw [ones]
  rw [← Finset.sum_subtype a.divisors (fun _ => Iff.rfl)
    (fun d => if d ∈ b.divisors then w (b/d)*d.totient else 0),← Finset.sum_filter]
  have same : a.divisors.filter (· ∈ b.divisors) = (a.gcd b).divisors := by
    ext d
    have a0 : a ≠ 0 := Nat.card_pos.ne'
    have b0 : b ≠ 0 := Nat.card_pos.ne'
    have g0 : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left a0
    simp only [Finset.mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,g0⟩,fun h => ⟨⟨h.1.1,a0⟩,⟨h.1.2,b0⟩⟩⟩
  rw [same]

end CyclicQuotientCounts

end

section

section CyclicGoursatCountFormula
open Subgroup
open scoped BigOperators

private abbrev Gs17Shape (G H : Type*) [Group G] [Group H] :=
  Σ A : Subgroup G, Σ B : Subgroup H, Σ N : Gs17Normals A, Σ M : Gs17Normals B, A ⧸ N.val ≃* B ⧸ M.val

private noncomputable abbrev gs17ShapeSize {G H : Type*} [Group G] [Group H] (d : Gs17Shape G H) : ℕ :=
  Nat.card d.1 * Nat.card d.2.2.2.1.val

private theorem gs17CardFilterSigma {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Finite (β a)]
    (p : (Σ a, β a) → Prop) :
    Nat.card {x : Sigma β // p x} = ∑ a : α, Nat.card {x : β a // p ⟨a,x⟩} := by
  let e : {x : Sigma β // p x} ≃ Σ a : α, {x : β a // p ⟨a,x⟩} :=
    { toFun := fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩
      invFun := fun x => ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_sigma]

private theorem gs17CardFilterConstant (X : Type*) (P : Prop) [Decidable P] :
    Nat.card {_x : X // P} = (if P then 1 else 0) * Nat.card X := by
  by_cases h : P
  · have e : {x : X // P} ≃ X :=
      ⟨Subtype.val,fun x => ⟨x,h⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e,ite_eq_left h,one_mul]
  · have zero : IsEmpty {x : X // P} := ⟨fun x => h x.property⟩
    rw [ite_eq_right h,zero_mul]
    exact Nat.card_eq_zero.mpr (Or.inl zero)

private local instance gs17FiniteIsos {A B : Type*} [Group A] [Group B] [Finite A] [Finite B] :
    Finite (A ≃* B) :=
  Finite.of_injective MulEquiv.toEquiv (fun _ _ h => MulEquiv.ext (fun x => congrArg (fun e : A ≃ B => e x) h))

private theorem gs17CyclicWeightedCount {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsCyclic G] [IsCyclic H]
    (e : Subgroup (G × H) ≃ Gs17Shape G H) (exactSize : ∀ L : Subgroup (G × H), Nat.card L = gs17ShapeSize (e L))
    (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {L : Subgroup (G × H) // P (Nat.card L)} =
      ∑ a ∈ (Nat.card G).divisors, ∑ b ∈ (Nat.card H).divisors, ∑ d ∈ (a.gcd b).divisors,
        (if P (a*(b/d)) then 1 else 0) * d.totient := by
  classical
  let : Fintype (Subgroup G) := Fintype.ofFinite _
  let : Fintype (Subgroup H) := Fintype.ofFinite _
  let : ∀ A : Subgroup G, Fintype (Gs17Normals A) := fun A => Fintype.ofFinite _
  let : ∀ B : Subgroup H, Fintype (Gs17Normals B) := fun B => Fintype.ofFinite _
  have reindex : {L : Subgroup (G × H) // P (Nat.card L)} ≃
      {s : Gs17Shape G H // P (gs17ShapeSize s)} := e.subtypeEquiv (fun L => by rw [exactSize])
  rw [Nat.card_congr reindex]
  simp_rw [gs17CardFilterSigma]
  have terms (A : Subgroup G) (B : Subgroup H) :
      (∑ N : Gs17Normals A, ∑ M : Gs17Normals B,
        Nat.card {x : A ⧸ N.val ≃* B ⧸ M.val // P (Nat.card A * Nat.card M.val)}) =
      ∑ d ∈ ((Nat.card A).gcd (Nat.card B)).divisors,
        (if P (Nat.card A * (Nat.card B/d)) then 1 else 0)*d.totient := by
    simp_rw [gs17CardFilterConstant]
    exact gs17SectionSum (A := A) (B := B) (fun u => if P (Nat.card A*u) then 1 else 0)
  change (∑ A : Subgroup G, ∑ B : Subgroup H, ∑ N : Gs17Normals A, ∑ M : Gs17Normals B,
    Nat.card {x : A ⧸ N.val ≃* B ⧸ M.val // P (Nat.card A * Nat.card M.val)}) = _
  simp_rw [terms]
  have row (A : Subgroup G) :
      (∑ B : Subgroup H, ∑ d ∈ ((Nat.card A).gcd (Nat.card B)).divisors,
        (if P (Nat.card A*(Nat.card B/d)) then 1 else 0)*d.totient) =
      ∑ b ∈ (Nat.card H).divisors, ∑ d ∈ ((Nat.card A).gcd b).divisors,
        (if P (Nat.card A*(b/d)) then 1 else 0)*d.totient := by
    rw [Finset.sum_subtype (Nat.card H).divisors (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv (gs17ByCardinal H) _ _ (fun _ => rfl)
  simp_rw [row]
  rw [Finset.sum_subtype (Nat.card G).divisors (fun _ => Iff.rfl)]
  exact Fintype.sum_equiv (gs17ByCardinal G) _ _ (fun _ => rfl)

private theorem gs17CyclicTotal {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsCyclic G] [IsCyclic H]
    (e : Subgroup (G × H) ≃ Gs17Shape G H) (exactSize : ∀ L : Subgroup (G × H), Nat.card L = gs17ShapeSize (e L)) :
    Nat.card (Subgroup (G × H)) =
      ∑ a ∈ (Nat.card G).divisors, ∑ b ∈ (Nat.card H).divisors, a.gcd b := by
  let eTop : {L : Subgroup (G × H) // True} ≃ Subgroup (G × H) :=
    ⟨Subtype.val,fun L => ⟨L,True.intro⟩,fun _ => rfl,fun _ => rfl⟩
  have eq := gs17CyclicWeightedCount e exactSize (fun _ => True)
  change Nat.card {L : Subgroup (G × H) // True} = _ at eq
  rw [Nat.card_congr eTop] at eq
  simp only [ite_true,one_mul,Nat.sum_totient] at eq
  exact eq

end CyclicGoursatCountFormula

end

section

section PrimeSquareSubgroupArithmetic
open scoped BigOperators

private theorem gs16DivisorsPrime (p : ℕ) (hp : p.Prime) : p.divisors = {1,p} := by
  ext d
  simp only [Nat.mem_divisors,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun h => (Nat.dvd_prime hp).mp h.1,fun h => ⟨(Nat.dvd_prime hp).mpr h,hp.ne_zero⟩⟩

private theorem gs16DivisorsPrimeSquare (p : ℕ) (hp : p.Prime) : (p^2).divisors = {1,p,p^2} := by
  ext d
  simp only [Nat.mem_divisors,Finset.mem_insert,Finset.mem_singleton]
  have p2 : p^2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  constructor
  · intro h
    obtain ⟨k,lk,rfl⟩ := (Nat.dvd_prime_pow hp).mp h.1
    have choices : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases choices with rfl|rfl|rfl
    · exact Or.inl (pow_zero p)
    · exact Or.inr (Or.inl (pow_one p))
    · exact Or.inr (Or.inr rfl)
  · intro h
    refine ⟨(Nat.dvd_prime_pow hp).mpr ?_,p2⟩
    rcases h with e|e|e
    · exact ⟨0,by decide,e.trans (pow_zero p).symm⟩
    · exact ⟨1,by decide,e.trans (pow_one p).symm⟩
    · exact ⟨2,by decide,e⟩

private theorem gs16OrderTable (p : ℕ) (hp : p.Prime) (P : ℕ → Prop) [DecidablePred P] :
    (∑ a ∈ p.divisors, ∑ b ∈ (p^2).divisors, ∑ d ∈ (a.gcd b).divisors,
      (if P (a*(b/d)) then 1 else 0)*d.totient) =
      (if P 1 then 1 else 0) + (if P p then p+1 else 0) +
      (if P (p^2) then p+1 else 0) + (if P (p^3) then 1 else 0) := by
  have lp : p < p^2 := by rw [pow_two]; nlinarith [hp.one_lt]
  have np1 : (1 : ℕ) ≠ p := hp.ne_one.symm
  have nq1 : (1 : ℕ) ≠ p^2 := (hp.one_lt.trans lp).ne
  have npq : p ≠ p^2 := lp.ne
  have not1 : 1 ∉ ({p,p^2} : Finset ℕ) := by simp [np1,nq1]
  have notP : p ∉ ({p^2} : Finset ℕ) := Finset.notMem_singleton.mpr npq
  have qdiv : p ∣ p^2 := dvd_pow_self p (by decide)
  have pd : p^2/p=p := by rw [pow_two,Nat.mul_div_cancel _ hp.pos]
  have tot := Nat.totient_prime hp
  have not1p : 1 ∉ ({p} : Finset ℕ) := Finset.notMem_singleton.mpr np1
  rw [gs16DivisorsPrime p hp,Finset.sum_insert not1p]
  simp only [Finset.sum_singleton, gs16DivisorsPrimeSquare p hp, Finset.sum_insert not1,Finset.sum_insert not1p,
    Finset.sum_insert notP,Nat.gcd_one_left,Nat.gcd_one_right,
    Nat.gcd_self,Nat.gcd_eq_left qdiv,gs16DivisorsPrime p hp,Nat.divisors_one,Nat.totient_one,
    Nat.div_one,Nat.div_self hp.pos,pd,one_mul,mul_one,tot,← pow_two,show p*(p^2)=p^3 by ring]
  have h := hp.one_lt
  by_cases a : P 1 <;> by_cases b : P p <;> by_cases c : P (p^2) <;> by_cases d : P (p^3) <;>
    simp [a,b,c,d] <;> omega

private theorem gs17CountPrimeDiagonalArithmetic (p : ℕ) (hp : p.Prime) :
    (∑ a ∈ p.divisors, ∑ b ∈ p.divisors, a.gcd b) = p+3 := by
  have not1 : 1 ∉ ({p} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hp.ne_one.symm
  simp only [gs16DivisorsPrime p hp,Finset.sum_insert not1,Finset.sum_singleton,
    Nat.gcd_one_left,Nat.gcd_one_right,Nat.gcd_self]
  omega

end PrimeSquareSubgroupArithmetic

end

section

section CyclicGoursatExercises
open Subgroup
open scoped BigOperators

private def gs17ShapeEquiv (G H : Type*) [Group G] [Group H] :
    GoursatData G H ≃ Gs17Shape G H where
  toFun D := ⟨D.A,D.B,⟨D.A0,D.normalA⟩,⟨D.B0,D.normalB⟩,D.theta⟩
  invFun := fun ⟨A,B,⟨N,nN⟩,⟨M,nM⟩,e⟩ => ⟨A,B,N,M,nN,nM,e⟩
  left_inv := fun ⟨_,_,_,_,_,_,_⟩ => rfl
  right_inv := fun ⟨_,_,⟨_,_⟩,⟨_,_⟩,_⟩ => rfl

private theorem gs17GoursatDataSize {G H : Type*} [Group G] [Group H]
    (D : GoursatData G H) : Nat.card D.subgroup = Nat.card D.A * Nat.card D.B0 := by
  let a := D.theta.toMonoidHom.comp (QuotientGroup.mk' D.A0)
  let b := QuotientGroup.mk' D.B0
  have as : Function.Surjective a := D.theta.surjective.comp (QuotientGroup.mk'_surjective _)
  have bs : Function.Surjective b := QuotientGroup.mk'_surjective _
  let incl := D.A.subtype.prodMap D.B.subtype
  have inj : Function.Injective incl := fun _ _ he =>
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have lift : D.pairSubgroup ≃* D.subgroup := D.pairSubgroup.equivMapOfInjective incl inj
  have eqSub : D.pairSubgroup = gs13Equalizer a b := by ext x; rfl
  have card := card_ker_mul_card_of_surjective (f := gs13First a b) (gs13BothOnto a b as bs).1
  rw [← Nat.card_congr (gs13KernelSecond a b).toEquiv] at card
  change Nat.card (QuotientGroup.mk' D.B0).ker * Nat.card D.A = _ at card
  rw [QuotientGroup.ker_mk',mul_comm,← eqSub,Nat.card_congr lift.toEquiv] at card
  exact card.symm

private noncomputable def gs17GoursatShape (G H : Type*) [Group G] [Group H] :
    Subgroup (G × H) ≃ Gs17Shape G H :=
  goursatByPairs.trans (gs17ShapeEquiv G H)

private theorem gs17GoursatShapeSize {G H : Type*} [Group G] [Group H] (L : Subgroup (G × H)) :
    Nat.card L = gs17ShapeSize (gs17GoursatShape G H L) := by
  have h := gs17GoursatDataSize (goursatByPairs L)
  change Nat.card (goursatByPairs.symm (goursatByPairs L)) = _ at h
  rwa [Equiv.symm_apply_apply] at h

theorem exercise17CyclicProductSubgroupCount {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsCyclic G] [IsCyclic H] : Nat.card (Subgroup (G × H)) =
      ∑ a ∈ (Nat.card G).divisors, ∑ b ∈ (Nat.card H).divisors, a.gcd b :=
  gs17CyclicTotal (gs17GoursatShape G H) gs17GoursatShapeSize

private abbrev Gs17C (m : ℕ) := Multiplicative (ZMod m)

theorem exercise17ConcreteCyclicProductCount (m n : ℕ) [NeZero m] [NeZero n] :
    Nat.card (Subgroup (Gs17C m × Gs17C n)) = ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, a.gcd b := by
  have gm : Nat.card (Gs17C m)=m := Nat.card_zmod m
  have gn : Nat.card (Gs17C n)=n := Nat.card_zmod n
  simpa only [gm,gn] using (exercise17CyclicProductSubgroupCount (G := Gs17C m) (H := Gs17C n))

theorem exercise17PrimeDiagonalAndSmall (p : ℕ) (hp : p.Prime) :
    Nat.card (Subgroup (Gs17C p × Gs17C p))=p+3 ∧
      Nat.card (Subgroup (Gs17C 2 × Gs17C 4))=8 ∧
      Nat.card (Subgroup (Gs17C 4 × Gs17C 4))=15 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [exercise17ConcreteCyclicProductCount,exercise17ConcreteCyclicProductCount,exercise17ConcreteCyclicProductCount,
      gs17CountPrimeDiagonalArithmetic p hp]
  exact ⟨rfl,by decide,by decide⟩

theorem exercise16PrimeSquareOrderProfile (p : ℕ) (hp : p.Prime) (P : ℕ → Prop) [DecidablePred P] :
    Nat.card {L : Subgroup (Gs17C p × Gs17C (p^2)) // P (Nat.card L)} =
      (if P 1 then 1 else 0) + (if P p then p+1 else 0) +
      (if P (p^2) then p+1 else 0) + (if P (p^3) then 1 else 0) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have gp : Nat.card (Gs17C p)=p := Nat.card_zmod p
  have gq : Nat.card (Gs17C (p^2))=p^2 := Nat.card_zmod (p^2)
  rw [gs17CyclicWeightedCount (gs17GoursatShape (Gs17C p) (Gs17C (p^2))) gs17GoursatShapeSize P,
    gp,gq,gs16OrderTable p hp]

theorem exercise16PrimeSquareCounts (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.card {L : Subgroup (Gs17C p × Gs17C (p^2)) // Nat.card L = p^k} =
      if k = 0 ∨ k = 3 then 1 else if k = 1 ∨ k = 2 then p+1 else 0 := by
  rw [exercise16PrimeSquareOrderProfile p hp (· = p^k)]
  have inj : Function.Injective (p^· : ℕ → ℕ) :=
    StrictMono.injective (pow_right_strictMono₀ hp.one_lt)
  have eq (a : ℕ) : p^a=p^k ↔ a=k := inj.eq_iff
  have e0 : 1=p^k ↔ 0=k := by simpa only [pow_zero] using eq 0
  have e1 : p=p^k ↔ 1=k := by simpa only [pow_one] using eq 1
  simp only [e0,e1,eq 2,eq 3]
  rcases k with _|_|_|_|k <;> simp

theorem exercise16PrimeSquareTotal (p : ℕ) (hp : p.Prime) :
    Nat.card (Subgroup (Gs17C p × Gs17C (p^2))) = 2*p+4 := by
  let e : {L : Subgroup (Gs17C p × Gs17C (p^2)) // True} ≃ Subgroup (Gs17C p × Gs17C (p^2)) :=
    ⟨Subtype.val,fun L => ⟨L,True.intro⟩,fun _ => rfl,fun _ => rfl⟩
  have h := exercise16PrimeSquareOrderProfile p hp (fun _ => True)
  change Nat.card {L : Subgroup (Gs17C p × Gs17C (p^2)) // True} = _ at h
  rw [Nat.card_congr e] at h
  simp only [ite_true] at h
  omega

end CyclicGoursatExercises

end

section

section ConjugatingSections
open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

variable {G H : Type*} [Group G] [Group H]

private abbrev gs18MapA (D : GoursatData G H) (α : MulAut G) := α.subgroupMap D.A
private abbrev gs18MapB (D : GoursatData G H) (β : MulAut H) := β.subgroupMap D.B
private abbrev gs18MapA0 (D : GoursatData G H) (α : MulAut G) := D.A0.map (gs18MapA D α).toMonoidHom
private abbrev gs18MapB0 (D : GoursatData G H) (β : MulAut H) := D.B0.map (gs18MapB D β).toMonoidHom

private local instance gs18MapA0Normal (D : GoursatData G H) (α : MulAut G) : (gs18MapA0 D α).Normal :=
  D.normalA.map _ (gs18MapA D α).surjective

private local instance gs18MapB0Normal (D : GoursatData G H) (β : MulAut H) : (gs18MapB0 D β).Normal :=
  D.normalB.map _ (gs18MapB D β).surjective

/-- Transport the two axis subgroups and conjugate the quotient isomorphism by the induced maps. -/
def exercise18TransportData (D : GoursatData G H) (α : MulAut G) (β : MulAut H) : GoursatData G H := by
  let a := QuotientGroup.congr D.A0 (gs18MapA0 D α) (gs18MapA D α) rfl
  let b := QuotientGroup.congr D.B0 (gs18MapB0 D β) (gs18MapB D β) rfl
  refine ⟨D.A.map α.toMonoidHom, D.B.map β.toMonoidHom,
    gs18MapA0 D α, gs18MapB0 D β, gs18MapA0Normal D α, gs18MapB0Normal D β, ?_⟩
  exact (show (↥(D.A.map α.toMonoidHom) ⧸ gs18MapA0 D α) ≃*
    (↥(D.B.map β.toMonoidHom) ⧸ gs18MapB0 D β) from (a.symm.trans D.theta).trans b)

private theorem gs18TransportPair (D : GoursatData G H) (α : MulAut G) (β : MulAut H)
    (a : D.A) (b : D.B) :
    (exercise18TransportData D α β).theta
        (QuotientGroup.mk' (gs18MapA0 D α) (gs18MapA D α a)) =
      QuotientGroup.mk' (gs18MapB0 D β) (gs18MapB D β b) ↔
      D.theta (QuotientGroup.mk' D.A0 a) = QuotientGroup.mk' D.B0 b := by
  let qa := QuotientGroup.congr D.A0 (gs18MapA0 D α) (gs18MapA D α) rfl
  let qb := QuotientGroup.congr D.B0 (gs18MapB0 D β) (gs18MapB D β) rfl
  change qb (D.theta (qa.symm (QuotientGroup.mk' (gs18MapA0 D α) (gs18MapA D α a)))) =
    QuotientGroup.mk' (gs18MapB0 D β) (gs18MapB D β b) ↔ _
  rw [← QuotientGroup.congr_mk' D.A0 (gs18MapA0 D α) (gs18MapA D α) rfl a,
      ← QuotientGroup.congr_mk' D.B0 (gs18MapB0 D β) (gs18MapB D β) rfl b]
  change qb (D.theta (qa.symm (qa (QuotientGroup.mk' D.A0 a)))) = qb (QuotientGroup.mk' D.B0 b) ↔ _
  rw [MulEquiv.symm_apply_apply]
  exact qb.injective.eq_iff

theorem exercise18TransportSubgroup (D : GoursatData G H) (α : MulAut G) (β : MulAut H) :
    D.subgroup.map (α.prodCongr β).toMonoidHom = (exercise18TransportData D α β).subgroup := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨a,b⟩,hx,he⟩
    obtain ⟨ha,hb,c⟩ := (D.mem_subgroup a b).mp hx
    change (α a,β b)=(x,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ((exercise18TransportData D α β).mem_subgroup _ _).mpr
      ⟨(gs18MapA D α ⟨a,ha⟩).property,(gs18MapB D β ⟨b,hb⟩).property,
        (gs18TransportPair D α β ⟨a,ha⟩ ⟨b,hb⟩).mpr c⟩
  · intro hx
    obtain ⟨mx,my,e⟩ := ((exercise18TransportData D α β).mem_subgroup x y).mp hx
    obtain ⟨a,ha⟩ := (gs18MapA D α).surjective ⟨x,mx⟩
    obtain ⟨b,hb⟩ := (gs18MapB D β).surjective ⟨y,my⟩
    have e' : (exercise18TransportData D α β).theta
          (QuotientGroup.mk' (gs18MapA0 D α) (gs18MapA D α a)) =
        QuotientGroup.mk' (gs18MapB0 D β) (gs18MapB D β b) := by
      rwa [ha,hb]
    exact ⟨(a.val,b.val),(D.mem_subgroup _ _).mpr
      ⟨a.property,b.property,(gs18TransportPair D α β a b).mp e'⟩,
      Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)⟩

theorem exercise18ConjugateSubgroup (D : GoursatData G H) (x : G) (y : H) :
    D.subgroup.map (conjugationAutomorphism (x,y)).toMonoidHom =
      (exercise18TransportData D (conjugationAutomorphism x) (conjugationAutomorphism y)).subgroup := by
  have coord : conjugationAutomorphism (x,y) =
      (conjugationAutomorphism x).prodCongr (conjugationAutomorphism y) := by
    ext ⟨a,b⟩ <;> rfl
  rw [coord,exercise18TransportSubgroup]

theorem exercise18ConjugateIffTransport (D E : GoursatData G H) :
    (∃ x : G, ∃ y : H, D.subgroup.map (conjugationAutomorphism (x,y)).toMonoidHom = E.subgroup) ↔
      ∃ x : G, ∃ y : H, exercise18TransportData D (conjugationAutomorphism x) (conjugationAutomorphism y) = E := by
  constructor
  · rintro ⟨x,y,h⟩
    rw [exercise18ConjugateSubgroup] at h
    exact ⟨x,y,GoursatData.subgroup_injective h⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,(exercise18ConjugateSubgroup D x y).trans (congrArg GoursatData.subgroup h)⟩

end ConjugatingSections

end

section

section ConjugateGraphs
open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

variable {G : Type*} [Group G]

private abbrev gs18Diagonal (G : Type*) [Group G] := (MonoidHom.id G).graph

theorem exercise18GraphOfConjugation (z : G) :
    (gs18Diagonal G).map (conjugationAutomorphism ((1 : G),z)).toMonoidHom =
      (conjugationAutomorphism z).toMonoidHom.graph := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨⟨g,h⟩,m,e⟩
    change g=h at m
    subst h
    change ((1 : G)*g*1⁻¹,z*g*z⁻¹) = (a,b) at e
    simp only [one_mul,inv_one,mul_one] at e
    exact (Prod.mk.inj e).1 ▸ (Prod.mk.inj e).2
  · intro m
    change z*a*z⁻¹=b at m
    refine ⟨(a,a),rfl,?_⟩
    change ((1 : G)*a*1⁻¹,z*a*z⁻¹) = (a,b)
    exact Prod.ext (by simp) m

private abbrev Gs18S3 := Equiv.Perm (Fin 3)

theorem exercise18AllS3GraphsConjugate :
    ∀ f : MulAut Gs18S3, ∃ z : Gs18S3,
      (gs18Diagonal Gs18S3).map (conjugationAutomorphism ((1 : Gs18S3),z)).toMonoidHom =
        f.toMonoidHom.graph := by
  intro f
  obtain ⟨z,hz⟩ := automorphismsS3CountByAction.2.2 f
  change conjugationAutomorphism z=f at hz
  exact ⟨z,hz ▸ exercise18GraphOfConjugation z⟩

private abbrev gs18A3 := alternatingGroup (Fin 3)
private def gs18Swap : Gs18S3 := Equiv.swap 0 1

private def gs18AltDiagonal : Subgroup (Gs18S3 × Gs18S3) :=
  (gs18A3.subtype.prod gs18A3.subtype).range

theorem exercise18AltDiagonalInverted :
    (gs18AltDiagonal : Set (Gs18S3 × Gs18S3)) =
      {p | ∃ c ∈ gs18A3, p = (c,c)} ∧
    ((gs18AltDiagonal.map (conjugationAutomorphism (gs18Swap,(1 : Gs18S3))).toMonoidHom) :
      Set (Gs18S3 × Gs18S3)) = {p | ∃ c ∈ gs18A3, p = (c,c⁻¹)} := by
  have inv (c : gs18A3) : gs18Swap * (c : Gs18S3) * gs18Swap⁻¹ = (c : Gs18S3)⁻¹ :=
    (by decide : ∀ c : gs18A3, gs18Swap * (c : Gs18S3) * gs18Swap⁻¹ = (c : Gs18S3)⁻¹) c
  constructor
  · ext p
    exact ⟨fun ⟨c,e⟩ => ⟨c,c.property,e.symm⟩,fun ⟨c,hc,e⟩ => ⟨⟨c,hc⟩,e.symm⟩⟩
  · ext p
    constructor
    · rintro ⟨x,⟨c,rfl⟩,rfl⟩
      refine ⟨(c : Gs18S3)⁻¹,gs18A3.inv_mem c.property,?_⟩
      change (gs18Swap*(c : Gs18S3)*gs18Swap⁻¹,(1 : Gs18S3)*c*1⁻¹) = _
      rw [inv,inv_inv]
      simp
    · rintro ⟨c,hc,rfl⟩
      refine ⟨(c⁻¹,c⁻¹),⟨⟨c⁻¹,gs18A3.inv_mem hc⟩,rfl⟩,?_⟩
      change (gs18Swap*c⁻¹*gs18Swap⁻¹,(1 : Gs18S3)*c⁻¹*1⁻¹) = _
      rw [inv ⟨c⁻¹,gs18A3.inv_mem hc⟩,inv_inv]
      simp

theorem exercise18DiagonalNormalizer (x y : G) :
    (x,y) ∈ normalizer (gs18Diagonal G) ↔ x⁻¹*y ∈ center G := by
  rw [mem_normalizer_iff,mem_center_iff]
  constructor
  · intro h g
    have d := (h (g,g)).mp (show (g,g) ∈ gs18Diagonal G from rfl)
    change x*g*x⁻¹=y*g*y⁻¹ at d
    calc
      g*(x⁻¹*y) = x⁻¹*(x*g*x⁻¹)*y := by group
      _ = x⁻¹*(y*g*y⁻¹)*y := by rw [d]
      _ = (x⁻¹*y)*g := by group
  · intro h
    rintro ⟨a,b⟩
    change a=b ↔ x*a*x⁻¹ = y*b*y⁻¹
    have s : x*b*x⁻¹=y*b*y⁻¹ := by
      calc
        x*b*x⁻¹ = x*(b*(x⁻¹*y))*y⁻¹ := by group
        _ = x*((x⁻¹*y)*b)*y⁻¹ := by rw [h b]
        _ = y*b*y⁻¹ := by group
    constructor
    · rintro rfl
      exact s
    · intro d
      have c := congrArg (fun z => x⁻¹*z*x) (d.trans s.symm)
      calc
        a = x⁻¹*(x*a*x⁻¹)*x := by group
        _ = x⁻¹*(x*b*x⁻¹)*x := c
        _ = b := by group

theorem exercise18CentrelessDiagonalNormalizerIndex [Finite G] (trivial : center G = ⊥) :
    (normalizer (gs18Diagonal G : Set (G × G))).index = Nat.card G := by
  have e : normalizer (gs18Diagonal G : Set (G × G)) = gs18Diagonal G := by
    ext ⟨x,y⟩
    rw [exercise18DiagonalNormalizer,trivial,mem_bot,inv_mul_eq_one]
    rfl
  rw [e]
  let d : G ≃ (gs18Diagonal G) :=
    ⟨fun g => ⟨(g,g),rfl⟩,fun x => x.val.1,fun _ => rfl,
      fun x => Subtype.ext (Prod.ext rfl x.property)⟩
  have cd := (gs18Diagonal G).card_mul_index
  rw [← Nat.card_congr d,Nat.card_prod] at cd
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos cd

end ConjugateGraphs

end

section

section ConjugacyClassesS3
open Subgroup
open Arche.Lessons.Homomorphisms.Automorphisms

private abbrev Gs18ClassS3 := GoursatNamedS3
private abbrev Gs18Pair := Gs18ClassS3 × Gs18ClassS3

-- The four summands specify common quotient orders 1, 2, 3 and 6.
private abbrev Gs18Label := (Fin 6 × Fin 6) ⊕ (Fin 4 × Fin 4) ⊕ Fin 2 ⊕ Gs18ClassS3
private abbrev Gs18Class := (Fin 4 × Fin 4) ⊕ (Fin 2 × Fin 2) ⊕ Fin 1 ⊕ Fin 1

private def gs18Q2Projection (i : Fin 4) : Fin 6 := ![1,2,3,5] i
private def gs18Q2Axis (i : Fin 4) : Fin 6 := ![0,0,0,4] i

private def gs18Carrier : Gs18Label → Finset Gs18Pair
  | .inl (i,j) => (gS3NamedCarriers i).product (gS3NamedCarriers j)
  | .inr (.inl (i,j)) =>
      ((gS3NamedCarriers (gs18Q2Projection i)).product
        (gS3NamedCarriers (gs18Q2Projection j))).filter fun (x,y) =>
          x ∈ gS3NamedCarriers (gs18Q2Axis i) ↔ y ∈ gS3NamedCarriers (gs18Q2Axis j)
  | .inr (.inr (.inl ε)) => ((gS3NamedCarriers 4).product (gS3NamedCarriers 4)).filter
      fun (x,y) => y = if ε=0 then x else x⁻¹
  | .inr (.inr (.inr z)) => Finset.univ.image fun x => (x,z*x*z⁻¹)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem gs18CarrierClosed :
    (∀ i, 1 ∈ gs18Carrier i) ∧
    (∀ i, ∀ x ∈ gs18Carrier i, ∀ y ∈ gs18Carrier i, x*y ∈ gs18Carrier i) ∧
    (∀ i, ∀ x ∈ gs18Carrier i, x⁻¹ ∈ gs18Carrier i) := by
  refine ⟨?_,?_,?_⟩
  · decide
  · decide
  · decide

private def gs18Group (i : Gs18Label) : Subgroup Gs18Pair :=
  gNamedSubgroupFromFinset (gs18Carrier i) (gs18CarrierClosed.1 i)
    (fun x y hx hy => gs18CarrierClosed.2.1 i x hx y hy) (gs18CarrierClosed.2.2 i)

private def gs18SmallProjectionClass (i : Fin 6) : Fin 4 := ![0,1,1,1,2,3] i
private def gs18SmallProjectionRep (i : Fin 4) : Fin 6 := ![0,1,4,5] i
private def gs18Q2Class (i : Fin 4) : Fin 2 := ![0,0,0,1] i
private def gs18Q2Rep (i : Fin 2) : Fin 4 := ![0,3] i

private def gs18Class : Gs18Label → Gs18Class
  | .inl (i,j) => .inl (gs18SmallProjectionClass i,gs18SmallProjectionClass j)
  | .inr (.inl (i,j)) => .inr (.inl (gs18Q2Class i,gs18Q2Class j))
  | .inr (.inr (.inl _)) => .inr (.inr (.inl 0))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr 0))

private def gs18Representative : Gs18Class → Gs18Label
  | .inl (i,j) => .inl (gs18SmallProjectionRep i,gs18SmallProjectionRep j)
  | .inr (.inl (i,j)) => .inr (.inl (gs18Q2Rep i,gs18Q2Rep j))
  | .inr (.inr (.inl _)) => .inr (.inr (.inl 0))
  | .inr (.inr (.inr _)) => .inr (.inr (.inr 1))

private theorem gs18ClassRep (i : Gs18Class) : gs18Class (gs18Representative i)=i :=
  (by decide : ∀ i, gs18Class (gs18Representative i)=i) i

private def gs18ConjImage (z : Gs18Pair) (S : Finset Gs18Pair) : Finset Gs18Pair :=
  S.image fun x => z*x*z⁻¹

private def gs18Signature (S : Finset Gs18Pair) : ℕ × ℕ × ℕ × ℕ :=
  ( (S.image Prod.fst).card, (S.image Prod.snd).card,
    ((S.filter fun x => x.2=1).image Prod.fst).card,
    ((S.filter fun x => x.1=1).image Prod.snd).card )

private def gs18ConjRelation (L K : Subgroup Gs18Pair) : Prop :=
  ∃ z : Gs18Pair, L.map (conjugationAutomorphism z).toMonoidHom=K

private def gs18Setoid : Setoid (Subgroup Gs18Pair) where
  r := gs18ConjRelation
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro L
      exact ⟨1,by ext p; simp [conjugationAutomorphism]⟩
    · rintro L K ⟨z,rfl⟩
      refine ⟨z⁻¹,?_⟩
      rw [Subgroup.map_map]
      have id : ((conjugationAutomorphism z⁻¹).toMonoidHom.comp
          (conjugationAutomorphism z).toMonoidHom) = MonoidHom.id _ := by
        ext p : 1
        change z⁻¹*(z*p*z⁻¹)*z=p
        group
      rw [id,map_id]
    · rintro L K J ⟨z,rfl⟩ ⟨w,rfl⟩
      refine ⟨w*z,?_⟩
      rw [Subgroup.map_map]
      congr 1

private theorem gs18GroupRelIff (i j : Gs18Label) :
    gs18ConjRelation (gs18Group i) (gs18Group j) ↔
      ∃ z : Gs18Pair, gs18ConjImage z (gs18Carrier i)=gs18Carrier j := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    ext x
    rw [gs18ConjImage,Finset.mem_image]
    change x ∈ (gs18Group i).map (conjugationAutomorphism z).toMonoidHom ↔ x ∈ gs18Group j
    rw [h]
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    ext x
    change (∃ y, y ∈ gs18Carrier i ∧ z*y*z⁻¹=x) ↔ x ∈ gs18Carrier j
    rw [← h,gs18ConjImage,Finset.mem_image]


private theorem gs18ConjCoordinates (x y : Gs18ClassS3) (S : Finset Gs18Pair) :
    (gs18ConjImage (x,y) S).image Prod.fst = (S.image Prod.fst).image (fun a => x*a*x⁻¹) ∧
    (gs18ConjImage (x,y) S).image Prod.snd = (S.image Prod.snd).image (fun b => y*b*y⁻¹) ∧
    (((gs18ConjImage (x,y) S).filter fun z => z.2=1).image Prod.fst) =
      ((S.filter fun z => z.2=1).image Prod.fst).image (fun a => x*a*x⁻¹) ∧
    (((gs18ConjImage (x,y) S).filter fun z => z.1=1).image Prod.snd) =
      ((S.filter fun z => z.1=1).image Prod.snd).image (fun b => y*b*y⁻¹) := by
  have conjOne (a b : Gs18ClassS3) : a*b*a⁻¹=1 ↔ b=1 := by
    change conjugationAutomorphism a b=1 ↔ b=1
    refine ⟨fun h => (conjugationAutomorphism a).injective (h.trans (map_one _).symm), ?_⟩
    intro h
    subst b
    exact map_one (conjugationAutomorphism a)
  unfold gs18ConjImage
  refine ⟨?_,?_,?_,?_⟩
  · rw [Finset.image_image,Finset.image_image]
    rfl
  · rw [Finset.image_image,Finset.image_image]
    rfl
  · ext a
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,⟨⟨⟨p,q⟩,hp,e⟩,hq⟩,ha⟩
      subst z
      exact ⟨p,⟨(p,q),⟨hp,(conjOne y q).mp hq⟩,rfl⟩,ha⟩
    · rintro ⟨a',⟨⟨p,q⟩,⟨hp,hq⟩,e⟩,ha⟩
      subst a'
      exact ⟨(x*p*x⁻¹,y*q*y⁻¹),⟨⟨(p,q),hp,rfl⟩,(conjOne y q).mpr hq⟩,ha⟩
  · ext b
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,⟨⟨⟨p,q⟩,hp,e⟩,hq⟩,hb⟩
      subst z
      exact ⟨q,⟨(p,q),⟨hp,(conjOne x p).mp hq⟩,rfl⟩,hb⟩
    · rintro ⟨b',⟨⟨p,q⟩,⟨hp,hq⟩,e⟩,hb⟩
      subst b'
      exact ⟨(x*p*x⁻¹,y*q*y⁻¹),⟨⟨(p,q),hp,rfl⟩,(conjOne x p).mpr hq⟩,hb⟩

private theorem gs18SignatureInvariant (z : Gs18Pair) (S : Finset Gs18Pair) :
    gs18Signature (gs18ConjImage z S)=gs18Signature S := by
  obtain ⟨x,y⟩ := z
  obtain ⟨a,b,c,d⟩ := gs18ConjCoordinates x y S
  unfold gs18Signature
  rw [a,b,c,d]
  have ix : Function.Injective (fun a => x*a*x⁻¹) := (conjugationAutomorphism x).injective
  have iy : Function.Injective (fun b => y*b*y⁻¹) := (conjugationAutomorphism y).injective
  simp only [Finset.card_image_of_injective _ ix,Finset.card_image_of_injective _ iy]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem gs18LabelCarrierInjective : Function.Injective gs18Carrier := by
  have distinct : (Finset.univ.image gs18Carrier).card = Fintype.card Gs18Label := by decide
  have h : Set.InjOn gs18Carrier ↑(Finset.univ : Finset Gs18Label) :=
    Finset.injOn_of_card_image_eq (by rw [Finset.card_univ]; exact distinct)
  exact fun a b e => h (Finset.mem_univ a) (Finset.mem_univ b) e

private theorem gs18AllLabels : Function.Surjective gs18Group := by
  have ij : Function.Injective gs18Group := by
    intro i j h
    apply gs18LabelCarrierInjective
    ext x
    change x ∈ gs18Group i ↔ x ∈ gs18Group j
    rw [h]
  have card : Nat.card Gs18Label = Nat.card (Subgroup Gs18Pair) := by
    rw [goursatNamedS3SubgroupCount,Nat.card_eq_fintype_card]
    decide
  let : Fintype (Subgroup Gs18Pair) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  exact ij.surjective_of_finite (Fintype.equivOfCardEq card)

private def gs18AmbientOrderClass (n : ℕ) : Fin 4 :=
  if n=1 then 0 else if n=2 then 1 else if n=3 then 2 else 3

private def gs18DecodeSignature (s : ℕ × ℕ × ℕ × ℕ) : Gs18Class :=
  let (a,b,u,_) := s
  if a=u then .inl (gs18AmbientOrderClass a,gs18AmbientOrderClass b)
  else if a=3 then .inr (.inr (.inl 0))
  else if a=6 ∧ u=1 then .inr (.inr (.inr 0))
  else .inr (.inl (if a=2 then 0 else 1,if b=2 then 0 else 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem gs18ClassSignature (i j : Gs18Label) :
    gs18Signature (gs18Carrier i)=gs18Signature (gs18Carrier j) → gs18Class i=gs18Class j := by
  have decode (i : Gs18Label) : gs18DecodeSignature (gs18Signature (gs18Carrier i))=gs18Class i :=
    (by decide : ∀ i, gs18DecodeSignature (gs18Signature (gs18Carrier i))=gs18Class i) i
  intro e
  rw [← decode i,← decode j,e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem gs18RepresentativeConjugate (i : Gs18Label) :
    gs18ConjRelation (gs18Group i) (gs18Group (gs18Representative (gs18Class i))) := by
  apply (gs18GroupRelIff _ _).mpr
  exact (by decide : ∀ i, ∃ z, gs18ConjImage z (gs18Carrier i)=
    gs18Carrier (gs18Representative (gs18Class i))) i

/-- The four classes of common quotient contribute 16, 4, 1, and 1 conjugacy classes. -/
theorem exercise18S3ProductConjugacyClasses :
    Nat.card (Quotient gs18Setoid) = 22 := by
  let f : Gs18Class → Quotient gs18Setoid := fun c =>
    Quotient.mk _ (gs18Group (gs18Representative c))
  have inject : Function.Injective f := by
    intro c d h
    have r := Quotient.exact h
    obtain ⟨z,hz⟩ := (gs18GroupRelIff _ _).mp r
    have sig := gs18SignatureInvariant z (gs18Carrier (gs18Representative c))
    rw [hz] at sig
    have t := gs18ClassSignature _ _ sig.symm
    rwa [gs18ClassRep,gs18ClassRep] at t
  have surject : Function.Surjective f := by
    intro q
    obtain ⟨L,rfl⟩ := Quotient.exists_rep q
    obtain ⟨i,rfl⟩ := gs18AllLabels L
    exact ⟨gs18Class i, (Quotient.sound (gs18RepresentativeConjugate i)).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inject,surject⟩),Nat.card_eq_fintype_card]
  decide


private def gs18Q2FibreClassSize (i : Fin 2) : ℕ := if i=0 then 3 else 1

theorem exercise18OrderTwoClassSizes (i j : Fin 2) :
    (Finset.univ.filter fun k => gs18Class k = .inr (.inl (i,j))).card =
      gs18Q2FibreClassSize i * gs18Q2FibreClassSize j :=
  (by decide : ∀ i j : Fin 2,
    (Finset.univ.filter fun k => gs18Class k = .inr (.inl (i,j))).card =
      gs18Q2FibreClassSize i * gs18Q2FibreClassSize j) i j

private theorem gs18FullProjectionsByCarriers (i : Gs18Label) :
    projectionA (gs18Group i)=⊤ ∧ projectionB (gs18Group i)=⊤ ↔
      (gs18Carrier i).image Prod.fst=Finset.univ ∧ (gs18Carrier i).image Prod.snd=Finset.univ := by
  have a (x : Gs18ClassS3) : x ∈ projectionA (gs18Group i) ↔ x ∈ (gs18Carrier i).image Prod.fst :=
    Finset.mem_image.symm
  have b (x : Gs18ClassS3) : x ∈ projectionB (gs18Group i) ↔ x ∈ (gs18Carrier i).image Prod.snd :=
    Finset.mem_image.symm
  constructor
  · intro h
    exact ⟨Finset.eq_univ_of_forall (fun x => (a x).mp (h.1.symm ▸ mem_top x)),
      Finset.eq_univ_of_forall (fun x => (b x).mp (h.2.symm ▸ mem_top x))⟩
  · intro h
    exact ⟨top_unique fun x _ => (a x).mpr (h.1.symm ▸ Finset.mem_univ x),
      top_unique fun x _ => (b x).mpr (h.2.symm ▸ Finset.mem_univ x)⟩

private def gs18IsSubdirect : Gs18Label → Bool
  | .inl (i,j) => (i == 5) && (j == 5)
  | .inr (.inl (i,j)) => (i == 3) && (j == 3)
  | .inr (.inr (.inl _)) => false
  | .inr (.inr (.inr _)) => true

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem gs18SubdirectLabel (i : Gs18Label) :
    ((gs18Carrier i).image Prod.fst = Finset.univ ∧ (gs18Carrier i).image Prod.snd = Finset.univ) ↔
      i=.inl (5,5) ∨ i=.inr (.inl (3,3)) ∨ ∃ z, i=.inr (.inr (.inr z)) := by
  have table : ((gs18Carrier i).image Prod.fst = Finset.univ ∧
      (gs18Carrier i).image Prod.snd = Finset.univ) ↔ gs18IsSubdirect i=true :=
    (by decide : ∀ i : Gs18Label,
      ((gs18Carrier i).image Prod.fst = Finset.univ ∧ (gs18Carrier i).image Prod.snd = Finset.univ) ↔
      gs18IsSubdirect i=true) i
  rw [table]
  rcases i with ⟨i,j⟩|⟨i,j⟩|i|z <;> simp [gs18IsSubdirect]

/-- The subdirect products are the whole product, the equal-sign subgroup, and the six graphs. -/
theorem exercise18S3SubdirectFamily (L : Subgroup Gs18Pair) :
    projectionA L=⊤ ∧ projectionB L=⊤ ↔
      L=⊤ ∨ L=goursatNamedEqualSign ∨
        ∃ z : Gs18ClassS3, L=goursatNamedGraph (conjugationAutomorphism z).toMonoidHom := by
  have full : gs18Group (.inl (5,5))=⊤ := by
    ext x
    change x∈gs18Carrier _ ↔ x∈(⊤ : Subgroup Gs18Pair)
    simp [gs18Carrier,gS3NamedCarriers]
  have equalSign : gs18Group (.inr (.inl (3,3))) = goursatNamedEqualSign := by
    ext x
    rw [goursatNamedEqualSignMembership]
    change x∈gs18Carrier (.inr (.inl (3,3))) ↔ Equiv.Perm.sign x.1=Equiv.Perm.sign x.2
    exact (by decide : ∀ x : Gs18Pair,
      x∈gs18Carrier (.inr (.inl (3,3))) ↔ Equiv.Perm.sign x.1=Equiv.Perm.sign x.2) x
  have graph (z : Gs18ClassS3) :
      gs18Group (.inr (.inr (.inr z)))=goursatNamedGraph (conjugationAutomorphism z).toMonoidHom := by
    ext x
    rw [goursatNamedGraphMembership]
    change x∈Finset.univ.image (fun g : Gs18ClassS3 => (g,z*g*z⁻¹)) ↔ z*x.1*z⁻¹=x.2
    rcases x with ⟨a,b⟩
    simp [Prod.mk.injEq]
  constructor
  · obtain ⟨i,rfl⟩ := gs18AllLabels L
    intro h
    rcases (gs18SubdirectLabel i).mp ((gs18FullProjectionsByCarriers i).mp h) with e|e|⟨z,e⟩
    · exact Or.inl (e ▸ full)
    · exact Or.inr (Or.inl (e ▸ equalSign))
    · exact Or.inr (Or.inr ⟨z,e ▸ graph z⟩)
  · rintro (rfl|rfl|⟨z,rfl⟩)
    · rw [← full,gs18FullProjectionsByCarriers,gs18SubdirectLabel]
      exact Or.inl rfl
    · rw [← equalSign,gs18FullProjectionsByCarriers,gs18SubdirectLabel]
      exact Or.inr (Or.inl rfl)
    · rw [← graph,gs18FullProjectionsByCarriers,gs18SubdirectLabel]
      exact Or.inr (Or.inr ⟨z,rfl⟩)

end ConjugacyClassesS3

end

section

section GoursatButterfly
open Subgroup

variable {G : Type*} [Group G]

private abbrev gs19ToA (A B : Subgroup G) : ↥(A ⊓ B) →* A :=
  inclusion inf_le_left
private abbrev gs19ToB (A B : Subgroup G) : ↥(A ⊓ B) →* B :=
  inclusion inf_le_right

private def gs19Image (A B : Subgroup G) (N : Subgroup A) (M : Subgroup B)
    [N.Normal] [M.Normal] : Subgroup ((A ⧸ N) × (B ⧸ M)) :=
  (((QuotientGroup.mk' N).comp (gs19ToA A B)).prod
    ((QuotientGroup.mk' M).comp (gs19ToB A B))).range

private theorem gs19Coordinates (A B : Subgroup G) (N : Subgroup A) (M : Subgroup B)
    [N.Normal] [M.Normal] :
    let L := gs19Image A B N M
    projectionA L = (gs19ToA A B).range.map (QuotientGroup.mk' N) ∧
    projectionB L = (gs19ToB A B).range.map (QuotientGroup.mk' M) ∧
    (axisA L).map (projectionA L).subtype =
      ((M.comap (gs19ToB A B)).map (gs19ToA A B)).map (QuotientGroup.mk' N) ∧
    (axisB L).map (projectionB L).subtype =
      ((N.comap (gs19ToA A B)).map (gs19ToB A B)).map (QuotientGroup.mk' M) := by
  intro L
  let a := (QuotientGroup.mk' N).comp (gs19ToA A B)
  let b := (QuotientGroup.mk' M).comp (gs19ToB A B)
  have pm (x : A ⧸ N) (y : B ⧸ M) : (x,y) ∈ L ↔ ∃ z, a z=x ∧ b z=y := by
    change (∃ z, (a z,b z)=(x,y)) ↔ _
    simp only [Prod.mk.injEq]
  have aq (x : A ⧸ N) : x ∈ projectionA L ↔ ∃ z, a z=x := by
    constructor
    · rintro ⟨⟨x',y⟩,h,rfl⟩
      obtain ⟨z,e,_⟩ := (pm x' y).mp h
      exact ⟨z,e⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(a z,b z),(pm _ _).mpr ⟨z,rfl,rfl⟩,rfl⟩
  have bq (y : B ⧸ M) : y ∈ projectionB L ↔ ∃ z, b z=y := by
    constructor
    · rintro ⟨⟨x,y'⟩,h,rfl⟩
      obtain ⟨z,_,e⟩ := (pm x y').mp h
      exact ⟨z,e⟩
    · rintro ⟨z,rfl⟩
      exact ⟨(a z,b z),(pm _ _).mpr ⟨z,rfl,rfl⟩,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    rw [aq]
    exact ⟨fun ⟨z,e⟩ => ⟨gs19ToA A B z,⟨z,rfl⟩,e⟩,
      fun ⟨_,⟨z,rfl⟩,e⟩ => ⟨z,e⟩⟩
  · ext y
    rw [bq]
    exact ⟨fun ⟨z,e⟩ => ⟨gs19ToB A B z,⟨z,rfl⟩,e⟩,
      fun ⟨_,⟨z,rfl⟩,e⟩ => ⟨z,e⟩⟩
  · ext x
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨z,e,ez⟩ := (pm x.val 1).mp ((axisA_mem L x).mp h)
      have mz : gs19ToB A B z ∈ M := (QuotientGroup.eq_one_iff _).mp ez
      exact ⟨gs19ToA A B z,⟨z,mz,rfl⟩,e⟩
    · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
      have ez : b z=1 := (QuotientGroup.eq_one_iff _).mpr h
      exact ⟨⟨a z,(aq _).mpr ⟨z,rfl⟩⟩,(pm _ _).mpr ⟨z,rfl,ez⟩,rfl⟩
  · ext y
    constructor
    · rintro ⟨y,h,rfl⟩
      obtain ⟨z,ez,e⟩ := (pm 1 y.val).mp ((axisB_mem L y).mp h)
      have nz : gs19ToA A B z ∈ N := (QuotientGroup.eq_one_iff _).mp ez
      exact ⟨gs19ToB A B z,⟨z,nz,rfl⟩,e⟩
    · rintro ⟨_,⟨z,h,rfl⟩,rfl⟩
      have ez : a z=1 := (QuotientGroup.eq_one_iff _).mpr h
      exact ⟨⟨b z,(bq _).mpr ⟨z,rfl⟩⟩,(pm _ _).mpr ⟨z,ez,rfl⟩,rfl⟩

private abbrev gs19Lift {U Q : Type*} [Group U] [Group Q] (q : U →* Q) (P : Subgroup Q) :=
  P.comap q

private abbrev gs19Restrict {U Q : Type*} [Group U] [Group Q] (q : U →* Q) (P : Subgroup Q) :
    gs19Lift q P →* P := (q.comp (gs19Lift q P).subtype).codRestrict P fun x => x.property

private theorem gs19RestrictSurjective {U Q : Type*} [Group U] [Group Q] (q : U →* Q)
    (hq : Function.Surjective q) (P : Subgroup Q) : Function.Surjective (gs19Restrict q P) := by
  intro x
  obtain ⟨a,ha⟩ := hq x.val
  have mem : a ∈ gs19Lift q P := by change q a ∈ P; rw [ha]; exact x.property
  exact ⟨⟨a,mem⟩,Subtype.ext ha⟩

private theorem gs19MapPreimageSup {U : Type*} [Group U] (N D : Subgroup U) [N.Normal] :
    (D.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = D ⊔ N := by
  rw [comap_map_eq,QuotientGroup.ker_mk']

private theorem gs19RelativePullback {U Q : Type*} [Group U] [Group Q]
    (q : U →* Q) (P : Subgroup Q) (K : Subgroup P) :
    K.comap (gs19Restrict q P) = ((K.map P.subtype).comap q).comap (gs19Lift q P).subtype := by
  ext x
  change gs19Restrict q P x ∈ K ↔ ∃ y : P, y ∈ K ∧ y.val=q x.val
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨y,hy,he⟩ => (Subtype.ext he : y=gs19Restrict q P x) ▸ hy⟩

private noncomputable def gs19PullbackQuotient {U Q : Type*} [Group U] [Group Q]
    (q : U →* Q) (hq : Function.Surjective q) (P : Subgroup Q) (K : Subgroup P) [K.Normal] :
    (gs19Lift q P ⧸ K.comap (gs19Restrict q P)) ≃* (P ⧸ K) := by
  let f := (QuotientGroup.mk' K).comp (gs19Restrict q P)
  have fs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective K).comp (gs19RestrictSurjective q hq P)
  have ker : f.ker = K.comap (gs19Restrict q P) := by
    ext x
    exact QuotientGroup.eq_one_iff _
  exact (QuotientGroup.congr (K.comap (gs19Restrict q P)) f.ker (MulEquiv.refl _) (by
      change (K.comap (gs19Restrict q P)).map (MonoidHom.id _) = f.ker
      rw [map_id,ker])).trans (QuotientGroup.quotientKerEquivOfSurjective f fs)

theorem exercise19ButterflyByGoursat (A B : Subgroup G) (N : Subgroup A) (M : Subgroup B)
    [N.Normal] [M.Normal] :
    let left := (gs19ToA A B).range ⊔ N
    let right := (gs19ToB A B).range ⊔ M
    let leftAxis := ((M.comap (gs19ToB A B)).map (gs19ToA A B)) ⊔ N
    let rightAxis := ((N.comap (gs19ToA A B)).map (gs19ToB A B)) ⊔ M
    ∃ (_ : (leftAxis.comap left.subtype).Normal) (_ : (rightAxis.comap right.subtype).Normal),
      Nonempty ((left ⧸ leftAxis.comap left.subtype) ≃* (right ⧸ rightAxis.comap right.subtype)) := by
  intro left right leftAxis rightAxis
  let L := gs19Image A B N M
  let qa := QuotientGroup.mk' N
  let qb := QuotientGroup.mk' M
  let PA := gs19Lift qa (projectionA L)
  let PB := gs19Lift qb (projectionB L)
  let KA := (axisA L).comap (gs19Restrict qa (projectionA L))
  let KB := (axisB L).comap (gs19Restrict qb (projectionB L))
  have iso : Nonempty ((PA ⧸ KA) ≃* (PB ⧸ KB)) :=
    ⟨(gs19PullbackQuotient qa (QuotientGroup.mk'_surjective _) _ _).trans
      ((goursatDataByPairs L).theta.trans
        (gs19PullbackQuotient qb (QuotientGroup.mk'_surjective _) _ _).symm)⟩
  have nA : KA.Normal := inferInstance
  have nB : KB.Normal := inferInstance
  obtain ⟨ha,hb,hka,hkb⟩ := gs19Coordinates A B N M
  have pa : PA=left := by
    change (projectionA L).comap qa=_
    rw [ha,gs19MapPreimageSup]
  have pb : PB=right := by
    change (projectionB L).comap qb=_
    rw [hb,gs19MapPreimageSup]
  have ka : ((axisA L).map (projectionA L).subtype).comap qa=leftAxis := by
    rw [hka,gs19MapPreimageSup]
  have kb : ((axisB L).map (projectionB L).subtype).comap qb=rightAxis := by
    rw [hkb,gs19MapPreimageSup]
  have result : ∃ (_ : (leftAxis.comap PA.subtype).Normal) (_ : (rightAxis.comap PB.subtype).Normal),
      Nonempty ((PA ⧸ leftAxis.comap PA.subtype) ≃* (PB ⧸ rightAxis.comap PB.subtype)) := by
    have eA : KA=leftAxis.comap PA.subtype := (gs19RelativePullback qa _ _).trans
      (congrArg (fun S : Subgroup A => S.comap PA.subtype) ka)
    have eB : KB=rightAxis.comap PB.subtype := (gs19RelativePullback qb _ _).trans
      (congrArg (fun S : Subgroup B => S.comap PB.subtype) kb)
    let nA' : (leftAxis.comap PA.subtype).Normal := eA ▸ nA
    let nB' : (rightAxis.comap PB.subtype).Normal := eB ▸ nB
    have a : (PA ⧸ KA) ≃* (PA ⧸ leftAxis.comap PA.subtype) :=
      QuotientGroup.congr _ _ (MulEquiv.refl _) (by change KA.map (MonoidHom.id _) = _; rwa [map_id])
    have b : (PB ⧸ KB) ≃* (PB ⧸ rightAxis.comap PB.subtype) :=
      QuotientGroup.congr _ _ (MulEquiv.refl _) (by change KB.map (MonoidHom.id _) = _; rwa [map_id])
    exact ⟨nA',nB',⟨a.symm.trans (iso.some.trans b)⟩⟩
  rw [pa,pb] at result
  exact result

end GoursatButterfly

end

section

section WhenSubgroupIsGraph
open Subgroup
open Arche.Lessons.Homomorphisms.MapsFromCyclic
open Arche.Lessons.Products.DirectProduct

variable {G H : Type*} [Group G] [Group H]

/-- A trivial second axis gives injectivity. Equal finite sizes then give full projection. -/
theorem exercise20FiniteGraph [Finite G] (L : Subgroup (G × H))
    (e : L ≃* G) (eq : L ⊓ secondFactor G H = ⊥) :
    ∃ f : G →* H, L = f.graph := by
  let p := (MonoidHom.fst G H).comp L.subtype
  have axes (y : H) (hy : ((1 : G),y) ∈ L) : y=1 := by
    have mem : ((1 : G),y) ∈ L ⊓ secondFactor G H := ⟨hy,⟨mem_bot.mpr rfl,mem_top _⟩⟩
    rw [eq] at mem
    exact congrArg Prod.snd (mem_bot.mp mem)
  have inj : Function.Injective p := by
    apply p.ker_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    rintro ⟨⟨x,y⟩,xy⟩ h
    change x=1 at h
    subst x
    exact mem_bot.mpr (Subtype.ext (Prod.ext rfl (axes y xy)))
  have count : Nat.card p.range = Nat.card G :=
    (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans (Nat.card_congr e.toEquiv)
  have surj := MonoidHom.range_eq_top.mp (Subgroup.eq_top_of_card_eq p.range count)
  apply (subgroupOfProductIsGraphIff L).mpr
  exact ⟨fun x => by obtain ⟨⟨⟨a,b⟩,m⟩,e⟩ := surj x; exact ⟨b,e ▸ m⟩,axes⟩

private abbrev Gs20C2 := Multiplicative (ZMod 2)
private abbrev Gs20Klein := Gs20C2 × Gs20C2

theorem exercise20CyclicTwoVertical :
    Nonempty (secondFactor Gs20C2 Gs20C2 ≃* Gs20C2) ∧
    ¬ ∃ f : Gs20C2 →* Gs20C2, secondFactor Gs20C2 Gs20C2 = f.graph := by
  refine ⟨⟨secondFactorIso.symm⟩,?_⟩
  intro gr
  obtain ⟨b,hb⟩ := ((subgroupOfProductIsGraphIff _).mp gr).1 (Multiplicative.ofAdd 1)
  exact (by decide : (Multiplicative.ofAdd 1 : Gs20C2) ≠ 1) (mem_bot.mp hb.1)

theorem exercise20SmallerProductsOnlyGraphs [Finite G] [Finite H] (L : Subgroup (G × H))
    (e : L ≃* G) (small : Nat.card (G × H) < 4) : ∃ f : G →* H, L = f.graph := by
  have oneG : 0 < Nat.card G := Nat.card_pos
  have oneH : 0 < Nat.card H := Nat.card_pos
  rw [Nat.card_prod] at small
  have cases : Nat.card G=1 ∨ Nat.card H=1 := by
    by_contra x
    push Not at x
    have b := Nat.mul_le_mul (show 2 ≤ Nat.card G by omega) (show 2 ≤ Nat.card H by omega)
    omega
  rcases cases with trivialG|trivialH
  · let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp trivialG).1
    let : Subsingleton L := e.injective.subsingleton
    apply (subgroupOfProductIsGraphIff _).mpr
    refine ⟨fun x => ⟨1,by rw [Subsingleton.elim x 1]; exact L.one_mem⟩,?_⟩
    intro y hy
    exact congrArg (fun z : L => (z : G × H).2) (Subsingleton.elim ⟨(1,y),hy⟩ (1 : L))
  · let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp trivialH).1
    apply exercise20FiniteGraph L e
    apply eq_bot_iff.mpr
    intro x h
    exact mem_bot.mpr (Prod.ext (mem_bot.mp h.2.1) (Subsingleton.elim _ _))

private abbrev gs20Horizontal := firstFactor Gs20C2 Gs20C2

theorem exercise20KleinProperNontrivialProjection :
    let L := gs20Horizontal.prod (⊤ : Subgroup Gs20C2)
    Nonempty (L ≃* Gs20Klein) ∧
      L.map (MonoidHom.fst Gs20Klein Gs20C2) = gs20Horizontal ∧
      gs20Horizontal ≠ ⊥ ∧ gs20Horizontal ≠ ⊤ ∧
      ¬ ∃ f : Gs20Klein →* Gs20C2, L = f.graph := by
  intro L
  let t := (Subgroup.prodEquiv gs20Horizontal (⊤ : Subgroup Gs20C2)).trans
    ((firstFactorIso (G := Gs20C2) (H := Gs20C2)).symm.prodCongr Subgroup.topEquiv)
  have projection : L.map (MonoidHom.fst Gs20Klein Gs20C2) = gs20Horizontal := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy.1,fun hx => ⟨(x,1),⟨hx,mem_top _⟩,rfl⟩⟩
  have one : ((Multiplicative.ofAdd 1 : Gs20C2),(1 : Gs20C2)) ∈ gs20Horizontal :=
    ⟨mem_top _,mem_bot.mpr rfl⟩
  have excluded : ((1 : Gs20C2),(Multiplicative.ofAdd 1 : Gs20C2)) ∉ gs20Horizontal :=
    fun h => (by decide : (Multiplicative.ofAdd 1 : Gs20C2) ≠ 1) (mem_bot.mp h.2)
  refine ⟨⟨t⟩,projection,?_,?_,?_⟩
  · intro h
    rw [h] at one
    exact (by decide : ((Multiplicative.ofAdd 1 : Gs20C2), (1 : Gs20C2)) ≠ 1) (mem_bot.mp one)
  · intro h
    apply excluded
    rw [h]
    exact mem_top _
  · intro h
    obtain ⟨b,hb⟩ := ((subgroupOfProductIsGraphIff L).mp h).1 (1,Multiplicative.ofAdd 1)
    exact excluded hb.1

private def gs20DoubleAdd : ℤ →+ ℤ where
  toFun x := 2*x
  map_zero' := by simp
  map_add' _ _ := by ring

private abbrev Gs20Z := Multiplicative ℤ
private abbrev gs20Double : Gs20Z →* Gs20Z := gs20DoubleAdd.toMultiplicative
private abbrev gs20Even : Subgroup Gs20Z := gs20Double.range

theorem exercise20InfiniteCounterexample :
    let L := gs20Even.prod (⊤ : Subgroup PUnit)
    Nonempty (L ≃* Gs20Z) ∧
      L ⊓ secondFactor Gs20Z PUnit = ⊥ ∧
      L.map (MonoidHom.fst Gs20Z PUnit) = gs20Even ∧
      ¬ ∃ f : Gs20Z →* PUnit, L = f.graph := by
  intro L
  have inj : Function.Injective gs20Double := by
    intro a b eq
    have h := congrArg Multiplicative.toAdd eq
    change 2*a.toAdd=2*b.toAdd at h
    exact congrArg Multiplicative.ofAdd (by omega : a.toAdd=b.toAdd)
  have no : (Multiplicative.ofAdd (1 : ℤ) : Gs20Z) ∉ gs20Even := by
    rintro ⟨x,e⟩
    have e' := congrArg Multiplicative.toAdd e
    change 2*x.toAdd=1 at e'
    omega
  let : Unique (⊤ : Subgroup PUnit) := ⟨⟨1⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  have t := (Subgroup.prodEquiv gs20Even (⊤ : Subgroup PUnit)).trans
    (MulEquiv.prodUnique.trans (MonoidHom.ofInjective inj).symm)
  refine ⟨⟨t⟩,?_,?_,?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    exact mem_bot.mpr (Prod.ext (mem_bot.mp hx.2.1) (Subsingleton.elim _ _))
  · ext x
    exact ⟨fun ⟨y,hy,e⟩ => e ▸ hy.1,fun hx => ⟨(x,1),⟨hx,mem_top _⟩,rfl⟩⟩
  · intro gr
    obtain ⟨b,hb⟩ := ((subgroupOfProductIsGraphIff L).mp gr).1 (Multiplicative.ofAdd 1)
    exact no hb.1

end WhenSubgroupIsGraph

end

section

open scoped BigOperators
open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Homomorphisms.Isomorphisms
open Arche.Lessons.Homomorphisms.Automorphisms

section ExerciseFifteen

private abbrev E15D := DihedralGroup 4
private abbrev E15Q := QuaternionGroup 2

private def e15D (i : Fin 6) : Subgroup E15D :=
  ![⊥,simpleExamplesD4Centre,simpleExamplesD4Maxim 0,simpleExamplesD4Maxim 1,
    simpleExamplesD4Maxim 2,⊤] i

private def e15Q (i : Fin 6) : Subgroup E15Q :=
  ![⊥,simpleExamplesQuaternionCentre,simpleExamplesQuaternionMaxim 0,simpleExamplesQuaternionMaxim 1,
    simpleExamplesQuaternionMaxim 2,⊤] i

private def e15AxisSize : Fin 6 → ℕ := ![1,2,4,4,4,8]
private def e15QuotientSize : Fin 6 → ℕ := ![8,4,2,2,2,1]

private theorem e15Dnormal (i : Fin 6) : (e15D i).Normal := by
  apply (simpleExamplesD4NormalLattice _).1.mpr
  fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) |
    exact .inr (.inr (.inl ⟨0,rfl⟩)) | exact .inr (.inr (.inl ⟨1,rfl⟩)) |
    exact .inr (.inr (.inl ⟨2,rfl⟩)) | exact .inr (.inr (.inr rfl))

private abbrev e15Ddatum (i : Fin 6) : NormalAxisChoices E15D := ⟨e15D i,e15Dnormal i⟩
private abbrev e15Qdatum (i : Fin 6) : NormalAxisChoices E15Q :=
  ⟨e15Q i,(simpleExamplesQuaternionNormalLattice _).1⟩

private def e15Dcarrier : Fin 6 → Finset E15D :=
  let r : E15D := DihedralGroup.r 1
  let s : E15D := DihedralGroup.sr 0
  ![{1},{1,r^2},{1,r,r^2,r^3},{1,r^2,s,r^2*s},{1,r^2,r*s,r^3*s},Finset.univ]

private def e15Qcarrier : Fin 6 → Finset E15Q :=
  let z : E15Q := QuaternionGroup.a 2
  let i : E15Q := QuaternionGroup.a 1
  let j : E15Q := QuaternionGroup.xa 0
  let k := i*j
  ![{1},{1,z},{1,z,i,z*i},{1,z,j,z*j},{1,z,k,z*k},Finset.univ]

private theorem e15Dcarrier_spec (i : Fin 6) (x : E15D) : x ∈ e15Dcarrier i ↔ x ∈ e15D i := by
  fin_cases i
  · change x ∈ ({1} : Finset E15D) ↔ x ∈ (⊥ : Subgroup E15D)
    rw [Finset.mem_singleton, Subgroup.mem_bot]
  · rfl
  · rfl
  · rfl
  · rfl
  · change x ∈ (Finset.univ : Finset E15D) ↔ x ∈ (⊤ : Subgroup E15D)
    simp

private theorem e15Qcarrier_spec (i : Fin 6) (x : E15Q) : x ∈ e15Qcarrier i ↔ x ∈ e15Q i := by
  fin_cases i
  · change x ∈ ({1} : Finset E15Q) ↔ x ∈ (⊥ : Subgroup E15Q)
    rw [Finset.mem_singleton, Subgroup.mem_bot]
  · rfl
  · rfl
  · rfl
  · rfl
  · change x ∈ (Finset.univ : Finset E15Q) ↔ x ∈ (⊤ : Subgroup E15Q)
    simp

local instance e15DnormalInstance (i : Fin 6) : (e15D i).Normal := e15Dnormal i
local instance e15QnormalInstance (i : Fin 6) : (e15Q i).Normal :=
  (simpleExamplesQuaternionNormalLattice _).1

private theorem e15Dcard : Nat.card E15D = 8 := Nat.card_eq_fintype_card.trans (by decide)
private theorem e15Qcard : Nat.card E15Q = 8 := Nat.card_eq_fintype_card.trans (by decide)

private theorem e15DSize (i : Fin 6) : Nat.card (e15D i) = e15AxisSize i := by
  have eq : (e15D i : Set E15D) = e15Dcarrier i := Set.ext (fun x => (e15Dcarrier_spec i x).symm)
  change Nat.card (e15D i : Set E15D) = _
  rw [eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact (by decide : ∀ i, (e15Dcarrier i).card = e15AxisSize i) i

private theorem e15QSize (i : Fin 6) : Nat.card (e15Q i) = e15AxisSize i := by
  have eq : (e15Q i : Set E15Q) = e15Qcarrier i := Set.ext (fun x => (e15Qcarrier_spec i x).symm)
  change Nat.card (e15Q i : Set E15Q) = _
  rw [eq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact (by decide : ∀ i, (e15Qcarrier i).card = e15AxisSize i) i

private noncomputable def e15DChoices : Fin 6 ≃ NormalAxisChoices E15D := by
  apply Equiv.ofBijective e15Ddatum
  constructor
  · intro i j h
    apply (by decide : Function.Injective e15Dcarrier)
    exact Finset.ext fun x => (e15Dcarrier_spec i x).trans
      ((SetLike.ext_iff.mp (congrArg Subtype.val h) x).trans ((e15Dcarrier_spec j x).symm))
  · intro H
    rcases (simpleExamplesD4NormalLattice H.val).1.mp H.property with h|h|⟨j,h⟩|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · fin_cases j
      · exact ⟨2,Subtype.ext h.symm⟩
      · exact ⟨3,Subtype.ext h.symm⟩
      · exact ⟨4,Subtype.ext h.symm⟩
    · exact ⟨5,Subtype.ext h.symm⟩

private noncomputable def e15QChoices : Fin 6 ≃ NormalAxisChoices E15Q := by
  apply Equiv.ofBijective e15Qdatum
  constructor
  · intro i j h
    apply (by decide : Function.Injective e15Qcarrier)
    exact Finset.ext fun x => (e15Qcarrier_spec i x).trans
      ((SetLike.ext_iff.mp (congrArg Subtype.val h) x).trans ((e15Qcarrier_spec j x).symm))
  · intro H
    rcases (simpleExamplesQuaternionNormalLattice H.val).2.1 with h|h|⟨j,h⟩|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
    · fin_cases j
      · exact ⟨2,Subtype.ext h.symm⟩
      · exact ⟨3,Subtype.ext h.symm⟩
      · exact ⟨4,Subtype.ext h.symm⟩
    · exact ⟨5,Subtype.ext h.symm⟩

private theorem e15DquotientCard (i : Fin 6) :
    Nat.card (E15D ⧸ (e15Ddatum i).val) = e15QuotientSize i := by
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, e15DSize, e15Dcard]
  exact (by decide : ∀ i, 8 / e15AxisSize i = e15QuotientSize i) i

private theorem e15QquotientCard (i : Fin 6) :
    Nat.card (E15Q ⧸ (e15Qdatum i).val) = e15QuotientSize i := by
  rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, e15QSize, e15Qcard]
  exact (by decide : ∀ i, 8 / e15AxisSize i = e15QuotientSize i) i

private def isomorphismsViaChosenIso {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    (X ≃* Y) ≃ MulAut X where
  toFun f := f.trans e.symm
  invFun f := f.trans e
  left_inv f := MulEquiv.ext (fun x => e.apply_symm_apply (f x))
  right_inv f := MulEquiv.ext (fun x => e.symm_apply_apply (f x))

private theorem noIsomorphismsForDifferentSizes {X Y : Type*} [Group X] [Group Y]
    (ne : Nat.card X ≠ Nat.card Y) : Nat.card (X ≃* Y) = 0 := by
  let : IsEmpty (X ≃* Y) := ⟨fun e => ne (Nat.card_congr e.toEquiv)⟩
  exact by simp

private theorem singleIsomorphismForSizeOne {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (hx : Nat.card X = 1) (hy : Nat.card Y = 1) : Nat.card (X ≃* Y) = 1 := by
  have sx : Subsingleton X := (Finite.card_le_one_iff_subsingleton (α := X)).mp hx.le
  have sy : Subsingleton Y := (Finite.card_le_one_iff_subsingleton (α := Y)).mp hy.le
  let e : X ≃* Y :=
    { toFun := fun _ => 1
      invFun := fun _ => 1
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
  let : Subsingleton (X ≃* Y) := ⟨fun _ _ => MulEquiv.ext (fun _ => Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton e

private theorem singleIsomorphismForSizeTwo {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (hx : Nat.card X = 2) (hy : Nat.card Y = 2) : Nat.card (X ≃* Y) = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : IsCyclic X := isCyclic_of_prime_card hx
  rw [Nat.card_congr (isomorphismsViaChosenIso (mulEquivOfPrimeCardEq hx hy)), IsCyclic.card_mulAut X, hx]
  decide

private theorem e15KleinD : IsKleinFour (E15D ⧸ (e15Ddatum 1).val) := by
  refine ⟨e15DquotientCard 1, ?_⟩
  have squares : ∀ x : E15D, x ^ 2 ∈ e15D 1 := by
    intro x
    exact (e15Dcarrier_spec 1 _).mp ((by decide : ∀ x : E15D, x ^ 2 ∈ e15Dcarrier 1) x)
  have all (x : E15D ⧸ (e15Ddatum 1).val) : x ^ 2 = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (e15Ddatum 1).val x
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact squares a
  have divides := Monoid.exponent_dvd_of_forall_pow_eq_one all
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp divides with one | two
  · have ss : Subsingleton (E15D ⧸ (e15Ddatum 1).val) := Monoid.exp_eq_one_iff.mp one
    exact False.elim (by have h := e15DquotientCard 1; rw [Nat.card_of_subsingleton 1] at h; contradiction)
  · exact two

private theorem e15KleinQ : IsKleinFour (E15Q ⧸ (e15Qdatum 1).val) := by
  refine ⟨e15QquotientCard 1, ?_⟩
  have squares : ∀ x : E15Q, x ^ 2 ∈ e15Q 1 := by
    intro x
    exact (e15Qcarrier_spec 1 _).mp ((by decide : ∀ x : E15Q, x ^ 2 ∈ e15Qcarrier 1) x)
  have all (x : E15Q ⧸ (e15Qdatum 1).val) : x ^ 2 = 1 := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (e15Qdatum 1).val x
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact squares a
  have divides := Monoid.exponent_dvd_of_forall_pow_eq_one all
  rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp divides with one | two
  · have ss : Subsingleton (E15Q ⧸ (e15Qdatum 1).val) := Monoid.exp_eq_one_iff.mp one
    exact False.elim (by have h := e15QquotientCard 1; rw [Nat.card_of_subsingleton 1] at h; contradiction)
  · exact two

theorem goursatExercise15CentreQuotientIsomorphismCount :
    Nat.card ((E15D ⧸ (e15Ddatum 1).val) ≃* (E15Q ⧸ (e15Qdatum 1).val)) = 6 := by
  let := e15KleinD
  let := e15KleinQ
  let e : (E15D ⧸ (e15Ddatum 1).val) ≃* (E15Q ⧸ (e15Qdatum 1).val) := IsKleinFour.nonempty_mulEquiv.some
  let f : (E15D ⧸ (e15Ddatum 1).val) ≃* AutomorphismsV4 := IsKleinFour.nonempty_mulEquiv.some
  rw [Nat.card_congr (isomorphismsViaChosenIso e), Nat.card_congr (MulAut.congr f).toEquiv,
    Nat.card_congr automorphismsV4ByTable.toEquiv, Nat.card_perm, Nat.card_fin]
  rfl

private theorem e15FullQuotientNoIso :
    Nat.card ((E15D ⧸ (e15Ddatum 0).val) ≃* (E15Q ⧸ (e15Qdatum 0).val)) = 0 := by
  let : IsEmpty ((E15D ⧸ (e15Ddatum 0).val) ≃* (E15Q ⧸ (e15Qdatum 0).val)) :=
    ⟨fun e => isomorphismsFiniteGroupsApartByInvolutions.2.2.2.2.2
      ⟨QuotientGroup.quotientBot.symm.trans (e.trans QuotientGroup.quotientBot)⟩⟩
  exact by simp

private def e15Expected (i j : Fin 6) : ℕ :=
  if e15QuotientSize i = e15QuotientSize j then
    if e15QuotientSize j = 4 then 6 else if e15QuotientSize j = 8 then 0 else 1
  else 0

private theorem e15IsoCount (i j : Fin 6) :
    Nat.card ((E15D ⧸ (e15Ddatum i).val) ≃* (E15Q ⧸ (e15Qdatum j).val)) = e15Expected i j := by
  rcases eq_or_ne (e15QuotientSize i) (e15QuotientSize j) with same | different
  · have possibilities : e15QuotientSize j = 1 ∨ e15QuotientSize j = 2 ∨
        e15QuotientSize j = 4 ∨ e15QuotientSize j = 8 := (by decide : ∀ t, e15QuotientSize t = 1 ∨ e15QuotientSize t = 2 ∨ e15QuotientSize t = 4 ∨ e15QuotientSize t = 8) j
    rcases possibilities with one | two | four | eight
    · have h := singleIsomorphismForSizeOne ((e15DquotientCard i).trans (same.trans one)) ((e15QquotientCard j).trans one)
      rw [e15Expected, ite_eq_left same, one]; exact h
    · have h := singleIsomorphismForSizeTwo ((e15DquotientCard i).trans (same.trans two)) ((e15QquotientCard j).trans two)
      rw [e15Expected, ite_eq_left same, two]; exact h
    · have hi : i = 1 := (by decide : ∀ i, e15QuotientSize i = 4 → i = 1) i (same.trans four)
      have hj : j = 1 := (by decide : ∀ j, e15QuotientSize j = 4 → j = 1) j four
      subst i; subst j
      exact goursatExercise15CentreQuotientIsomorphismCount
    · have hi : i = 0 := (by decide : ∀ i, e15QuotientSize i = 8 → i = 0) i (same.trans eight)
      have hj : j = 0 := (by decide : ∀ j, e15QuotientSize j = 8 → j = 0) j eight
      subst i; subst j
      exact e15FullQuotientNoIso
  · have ne : Nat.card (E15D ⧸ (e15Ddatum i).val) ≠ Nat.card (E15Q ⧸ (e15Qdatum j).val) := by
      intro equality
      exact different ((e15DquotientCard i).symm.trans (equality.trans (e15QquotientCard j)))
    rw [e15Expected, ite_eq_right different]
    exact noIsomorphismsForDifferentSizes ne


private abbrev E15QuotientMatches (j : Fin 6) :=
  Σ i : Fin 6, (E15D ⧸ (e15Ddatum i).val) ≃* (E15Q ⧸ (e15Qdatum j).val)

private noncomputable def e15SubdirectByAxisIndices :
    (Σ j : Fin 6, E15QuotientMatches j) ≃
      {L : Subgroup (E15D × E15Q) // GoursatSubdirect L} :=
  (Equiv.sigmaCongrRight (fun _ => Equiv.sigmaCongrLeft e15DChoices)).trans
    ((Equiv.sigmaCongrLeft e15QChoices).trans subdirectChoicesEquiv.symm)

private theorem e15SubdirectByAxisIndices_size (x : Σ j : Fin 6, E15QuotientMatches j) :
    Nat.card (e15SubdirectByAxisIndices x).val = 8 * e15AxisSize x.1 := by
  let c : SubdirectChoices E15D E15Q := ⟨e15Qdatum x.1, e15Ddatum x.2.1, x.2.2⟩
  change Nat.card (subdirectGroupOfChoices c) = _
  rw [subdirectGroupOfChoices_card, e15Dcard]
  exact congrArg (8 * ·) (e15QSize x.1)

private theorem e15RowCount (j : Fin 6) :
    Nat.card (E15QuotientMatches j) = ∑ i : Fin 6, e15Expected i j := by
  let : ∀ i : Fin 6, Finite ((E15D ⧸ (e15Ddatum i).val) ≃* (E15Q ⧸ (e15Qdatum j).val)) :=
    fun _ => FunLike.finite _
  rw [Nat.card_sigma]
  exact Finset.sum_congr rfl fun i _ => e15IsoCount i j

private theorem e15WeightedCount (k : ℕ) :
    Nat.card { L : {L : Subgroup (E15D × E15Q) // GoursatSubdirect L} // Nat.card L.val = k } =
      ∑ j ∈ Finset.univ.filter (fun j => 8 * e15AxisSize j = k), ∑ i : Fin 6, e15Expected i j := by
  classical
  let profile := Equiv.subtypeEquiv
    (p := fun x : Σ j : Fin 6, E15QuotientMatches j => 8 * e15AxisSize x.1 = k)
    (q := fun L : {L : Subgroup (E15D × E15Q) // GoursatSubdirect L} => Nat.card L.val = k)
    e15SubdirectByAxisIndices (fun x => by rw [e15SubdirectByAxisIndices_size])
  let e := profile.symm.trans (Equiv.subtypeSigmaEquiv E15QuotientMatches (fun j => 8 * e15AxisSize j = k))
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [e15RowCount]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j => 8 * e15AxisSize j = k))
    (fun j => by simp) (fun j => ∑ i : Fin 6, e15Expected i j)).symm

theorem goursatExercise15OrderDistribution (k : ℕ) :
    Nat.card { L : {L : Subgroup (E15D × E15Q) // GoursatSubdirect L} // Nat.card L.val = k } =
      if k = 64 then 1 else if k = 32 then 9 else if k = 16 then 6 else 0 := by
  rw [e15WeightedCount]
  by_cases h64 : k = 64
  · subst k; decide
  by_cases h32 : k = 32
  · subst k; decide
  by_cases h16 : k = 16
  · subst k; decide
  by_cases h8 : k = 8
  · subst k; decide
  have empty : Finset.univ.filter (fun j => 8 * e15AxisSize j = k) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j h
    have equality := (Finset.mem_filter.mp h).2
    have options : 8 * e15AxisSize j = 64 ∨ 8 * e15AxisSize j = 32 ∨
      8 * e15AxisSize j = 16 ∨ 8 * e15AxisSize j = 8 := (by decide : ∀ t, 8 * e15AxisSize t = 64 ∨ 8 * e15AxisSize t = 32 ∨ 8 * e15AxisSize t = 16 ∨ 8 * e15AxisSize t = 8) j
    rcases options with a|a|a|a
    exacts [h64 (equality.symm.trans a), h32 (equality.symm.trans a),
      h16 (equality.symm.trans a), h8 (equality.symm.trans a)]
  simp [empty,h64,h32,h16]

theorem goursatExercise15Total :
    Nat.card {L : Subgroup (E15D × E15Q) // GoursatSubdirect L} = 16 := by
  rw [← Nat.card_congr e15SubdirectByAxisIndices, Nat.card_sigma]
  simp_rw [e15RowCount]
  decide

end ExerciseFifteen

end

end Arche.Lessons.Products.Goursat
