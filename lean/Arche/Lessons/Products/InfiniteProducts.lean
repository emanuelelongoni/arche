import Mathlib
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.ChineseRemainder
import Arche.Lessons.Homomorphisms.FirstIsomorphism
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.MapsFromCyclic
import Arche.Lessons.Homomorphisms.Isomorphisms

namespace Arche.Lessons.Products.InfiniteProducts

section

section CoordinateGroups

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

theorem familyGroupAxioms (f g h : ∀ i, G i) :
    (f * g) * h = f * (g * h) ∧ (1 : ∀ i, G i) * f = f ∧ f * f⁻¹ = 1 := by
  exact ⟨funext (fun i => mul_assoc (f i) (g i) (h i)),
    funext (fun i => one_mul (f i)), funext (fun i => mul_inv_cancel (f i))⟩

def familyProjection (i : I) : (∀ j, G j) →* G i := Pi.evalMonoidHom G i

def familyCoordinate [DecidableEq I] (i : I) : G i →* (∀ j, G j) :=
  MonoidHom.mulSingle G i

theorem familyProjectionOfCoordinate [DecidableEq I] (i : I) :
    (familyProjection G i).comp (familyCoordinate G i) = MonoidHom.id _ :=
  MonoidHom.ext (fun x => Pi.mulSingle_eq_same i x)

theorem familyCoordinateInjective [DecidableEq I] (i : I) :
    Function.Injective (familyCoordinate G i) := by
  intro x y heq
  have atI := congrArg (familyProjection G i) heq
  simpa only [familyProjection, familyCoordinate, MonoidHom.coe_mulSingle,
    Pi.evalMonoidHom_apply, Pi.mulSingle_eq_same] using atI

def familySupport (f : ∀ i, G i) : Set I := {i | f i ≠ 1}

theorem familySupportIdentity : familySupport G 1 = ∅ := by
  ext i
  simp [familySupport]

theorem familySupportMul (f g : ∀ i, G i) :
    familySupport G (f*g) ⊆ familySupport G f ∪ familySupport G g := by
  intro i hi
  by_contra outside
  change ¬ (f i ≠ 1 ∨ g i ≠ 1) at outside
  push Not at outside
  exact hi (by change f i * g i = 1; rw [outside.1, outside.2, one_mul])

theorem familySupportInv (f : ∀ i, G i) : familySupport G f⁻¹ = familySupport G f := by
  ext i
  exact not_congr inv_eq_one

theorem familySupportConj (f h : ∀ i, G i) :
    familySupport G (h*f*h⁻¹) = familySupport G f := by
  ext i
  change h i * f i * (h i)⁻¹ ≠ 1 ↔ f i ≠ 1
  apply not_congr
  exact (mul_inv_eq_iff_eq_mul.trans (by rw [one_mul]; exact mul_eq_left))

def finiteSupportSubgroup : Subgroup (∀ i, G i) where
  carrier := {f | (familySupport G f).Finite}
  one_mem' := by
    change (familySupport G 1).Finite
    rw [familySupportIdentity]
    exact Set.finite_empty
  mul_mem' {f g} hf hg := (hf.union hg).subset (familySupportMul G f g)
  inv_mem' {f} hf := by
    change (familySupport G f⁻¹).Finite
    rw [familySupportInv]
    exact hf

instance finiteSupportSubgroupNormal : (finiteSupportSubgroup G).Normal where
  conj_mem f hf h := by
    change (familySupport G (h*f*h⁻¹)).Finite
    rw [familySupportConj]
    exact hf

theorem familySupportCoordinate [DecidableEq I] (i : I) (x : G i) :
    familySupport G (familyCoordinate G i x) ⊆ {i} := by
  intro j hj
  by_contra notEq
  exact hj (Pi.mulSingle_eq_of_ne notEq x)

def familySumCoordinate [DecidableEq I] (i : I) : G i →* finiteSupportSubgroup G :=
  (familyCoordinate G i).codRestrict (finiteSupportSubgroup G)
    (fun x => (Set.finite_singleton i).subset (familySupportCoordinate G i x))

def familySumProjection (i : I) : (finiteSupportSubgroup G) →* G i :=
  (familyProjection G i).comp (finiteSupportSubgroup G).subtype

theorem familySumCoordinateInjective [DecidableEq I] (i : I) :
    Function.Injective (familySumCoordinate G i) :=
  fun _ _ h => familyCoordinateInjective G i (congrArg Subtype.val h)

theorem familySumProjectionOfCoordinate [DecidableEq I] (i : I) :
    (familySumProjection G i).comp (familySumCoordinate G i) = MonoidHom.id _ :=
  familyProjectionOfCoordinate G i

private theorem coordinateValuesCommute [DecidableEq I] (f : ∀ i, G i) :
    Pairwise (fun i j => Commute (familyCoordinate G i (f i)) (familyCoordinate G j (f j))) := by
  intro i j ne
  funext k
  by_cases same : k = i
  · subst k
    simp [familyCoordinate, Pi.mulSingle_eq_of_ne ne]
  · simp [familyCoordinate, Pi.mulSingle_eq_of_ne same]

theorem familyProductOverFiniteSupport [DecidableEq I] (f : ∀ i, G i) (s : Finset I)
    (support : familySupport G f ⊆ s) :
    s.noncommProd (fun i => familyCoordinate G i (f i))
      (fun _ _ _ _ ne => coordinateValuesCommute G f ne) = f := by
  classical
  let values := fun i => familyCoordinate G i (f i)
  have hc : (s : Set I).Pairwise (fun i j => Commute (values i) (values j)) :=
    fun _ _ _ _ ne => coordinateValuesCommute G f ne
  funext i
  let eval := familyProjection G i
  change eval (s.noncommProd values hc) = f i
  rw [Finset.map_noncommProd]
  let terms := fun j => eval (values j)
  let comm : (s : Set I).Pairwise (fun i j => Commute (terms i) (terms j)) :=
    fun _ hi _ hj ne => (hc hi hj ne).map eval
  change s.noncommProd terms comm = f i
  have isolated (j : I) (ne : j ≠ i) : terms j = 1 :=
    Pi.mulSingle_eq_of_ne ne.symm _
  by_cases si : i ∈ s
  · rw [← Finset.mul_noncommProd_erase s si terms comm]
    have eq := Finset.noncommProd_eq_pow_card (s.erase i) terms
      (comm.mono fun _ hx => Finset.mem_of_mem_erase hx) 1
      (fun j hj => isolated j (Finset.ne_of_mem_erase hj))
    rw [eq, one_pow, mul_one]
    exact Pi.mulSingle_eq_same _ _
  · rw [Finset.noncommProd_eq_pow_card s terms comm 1
      (fun j hj => isolated j (fun hi => si (hi ▸ hj))), one_pow]
    by_contra h
    exact si (support (Ne.symm h))

theorem finiteSupport_iff_closure_coordinateRanges [DecidableEq I] :
    finiteSupportSubgroup G = Subgroup.closure (⋃ i, ((familyCoordinate G i).range : Set (∀ j, G j))) := by
  let K := Subgroup.closure (⋃ i, ((familyCoordinate G i).range : Set (∀ j, G j)))
  apply le_antisymm
  · intro f hf
    have supp : (familySupport G f).Finite := hf
    classical
    let s := supp.toFinset
    have eq := familyProductOverFiniteSupport G f s (fun i hi => (supp.mem_toFinset).mpr hi)
    rw [← eq]
    exact Subgroup.noncommProd_mem _ _ (fun i _ =>
      Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨i, Set.mem_range_self _⟩))
  · apply (Subgroup.closure_le (K := finiteSupportSubgroup G)).mpr
    intro f hf
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hf
    exact (familySumCoordinate G i x).property

theorem finiteSupportEqualsProductExactlyWhenFewNontrivial :
    finiteSupportSubgroup G = ⊤ ↔ {i | Nontrivial (G i)}.Finite := by
  classical
  constructor
  · intro top
    let f (i : I) : G i := if h : Nontrivial (G i) then
      let _ := h
      (exists_ne (1 : G i)).choose
      else 1
    have support : familySupport G f = {i | Nontrivial (G i)} := by
      ext i
      change f i ≠ 1 ↔ Nontrivial (G i)
      by_cases h : Nontrivial (G i)
      · have : Nontrivial (G i) := h
        rw [show f i = (exists_ne (1 : G i)).choose by simp [f,h]]
        exact ⟨fun _ => h, fun _ => (exists_ne (1 : G i)).choose_spec⟩
      · simp [f,h]
    have fin : f ∈ finiteSupportSubgroup G := top.symm ▸ Subgroup.mem_top _
    exact support ▸ (show (familySupport G f).Finite from fin)
  · intro fin
    apply (Subgroup.eq_top_iff' _).mpr
    intro f
    apply fin.subset
    intro i hi
    exact ⟨⟨f i, 1, hi⟩⟩

end CoordinateGroups

section ProductUniversalProperty

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)] {K : Type*} [Group K]

def mapsIntoFamilyProduct :
    (K →* (∀ i, G i)) ≃ (∀ i, K →* G i) where
  toFun f i := (familyProjection G i).comp f
  invFun a := MonoidHom.pi a
  left_inv _ := MonoidHom.ext (fun _ => rfl)
  right_inv _ := funext (fun _ => MonoidHom.ext (fun _ => rfl))

theorem familyProductMapLandsInSum (a : ∀ i, K →* G i) :
    (MonoidHom.pi a).range ≤ finiteSupportSubgroup G ↔ ∀ k : K, {i | a i k ≠ 1}.Finite :=
  ⟨fun h k => h (Set.mem_range_self k), fun h x hx => by
    obtain ⟨k,rfl⟩ := hx
    exact h k⟩

theorem noAllProjectionMapIntoProperSum
    (infinitelyMany : ¬ {i | Nontrivial (G i)}.Finite) :
    ¬ ∃ f : (∀ i, G i) →* finiteSupportSubgroup G,
      ∀ i, (familySumProjection G i).comp f = familyProjection G i := by
  rintro ⟨f, coord⟩
  apply infinitelyMany
  apply (finiteSupportEqualsProductExactlyWhenFewNontrivial G).mp
  apply (Subgroup.eq_top_iff' _).mpr
  intro x
  have same : (f x).val = x := funext (fun i => congrArg (fun h : (∀ j, G j) →* G i => h x) (coord i))
  exact same ▸ (f x).property


end ProductUniversalProperty

section CompatibleProduct

universe familyProductU

variable {I : Type familyProductU} (G : I → Type familyProductU) [∀ i, Group (G i)]

def CompatibleFamilyProduct {W : Type familyProductU} [Group W] (q : ∀ i, W →* G i) : Prop :=
  ∀ (T : Type familyProductU) [Group T] (a : ∀ i, T →* G i),
    ∃! h : T →* W, ∀ i, (q i).comp h = a i

theorem familyProductUniversal {T : Type*} [Group T] (a : ∀ i, T →* G i) :
    ∃! f : T →* (∀ i, G i), ∀ i, (familyProjection G i).comp f = a i := by
  refine ⟨MonoidHom.pi a,fun _ => rfl,fun f same => ?_⟩
  apply MonoidHom.ext
  intro t
  exact funext (fun i => congrArg (fun h : T →* G i => h t) (same i))

theorem familyProductUniqueUpToCompatibleIso {W : Type familyProductU} [Group W] (q : ∀ i, W →* G i)
    (universal : CompatibleFamilyProduct G q) :
    ∃! e : W ≃* (∀ i, G i), ∀ i, (familyProjection G i).comp e.toMonoidHom = q i := by
  obtain ⟨toProd,hProd,onlyProd⟩ := familyProductUniversal G q
  obtain ⟨toW,hW,onlyW⟩ := universal (∀ i, G i) (familyProjection G)
  have bothProd : toProd.comp toW = MonoidHom.id _ := by
    obtain ⟨m,_,uniq⟩ := familyProductUniversal G (familyProjection G)
    refine (uniq _ (fun i => ?_)).trans ((uniq _ (fun _ => rfl)).symm)
    rw [← MonoidHom.comp_assoc, hProd, hW]
  have bothW : toW.comp toProd = MonoidHom.id _ := by
    obtain ⟨m,_,uniq⟩ := universal W q
    refine (uniq _ (fun i => ?_)).trans ((uniq _ (fun _ => rfl)).symm)
    rw [← MonoidHom.comp_assoc, hW, hProd]
  let e : W ≃* (∀ i, G i) :=
    { toProd with
      invFun := toW
      left_inv := fun w => congrArg (fun h : W →* W => h w) bothW
      right_inv := fun x => congrArg (fun h : (∀ i, G i) →* (∀ i, G i) => h x) bothProd }
  exact ⟨e,hProd,fun f hf => MulEquiv.ext
    (fun x => congrArg (fun h : W →* (∀ i, G i) => h x) (onlyProd f.toMonoidHom hf))⟩

end CompatibleProduct

end

section

open scoped BigOperators

section MultiplicativeUniversal

variable {I : Type*} [DecidableEq I] (G : I → Type*) [∀ i, Group (G i)] {K : Type*} [Group K]

def FamilyImagesCommute (a : ∀ i, G i →* K) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ (x : G i) (y : G j), Commute (a i x) (a j y)

theorem familySumCoordinateCommutes {i j : I} (ne : i ≠ j) (x : G i) (y : G j) :
    Commute (familySumCoordinate G i x) (familySumCoordinate G j y) := by
  apply Subtype.ext
  funext k
  by_cases same : k = i
  · subst k
    simp [familySumCoordinate, familyCoordinate, Pi.mulSingle_eq_of_ne ne]
  · simp [familySumCoordinate, familyCoordinate, Pi.mulSingle_eq_of_ne same]

theorem familySumProductOverFiniteSupport (f : finiteSupportSubgroup G) (s : Finset I)
    (support : familySupport G f.val ⊆ s) :
    s.noncommProd (fun i => familySumCoordinate G i (f.val i))
      (fun _ _ _ _ ne => familySumCoordinateCommutes G ne _ _) = f := by
  apply Subtype.ext
  change (finiteSupportSubgroup G).subtype _ = _
  exact (Finset.map_noncommProd s (fun i => familySumCoordinate G i (f.val i))
    (fun _ _ _ _ ne => familySumCoordinateCommutes G ne _ _) (finiteSupportSubgroup G).subtype).trans
      (familyProductOverFiniteSupport G f.val s support)

def restrictSumMap (f : finiteSupportSubgroup G →* K) (i : I) : G i →* K :=
  f.comp (familySumCoordinate G i)

theorem restrictedSumMapImagesCommute (f : finiteSupportSubgroup G →* K) :
    FamilyImagesCommute G (restrictSumMap G f) :=
  fun _ _ ne x y => (familySumCoordinateCommutes G ne x y).map f

theorem sumMapAgreesWithCoordinateProduct (f : finiteSupportSubgroup G →* K)
    (x : finiteSupportSubgroup G) (s : Finset I) (hs : familySupport G x.val ⊆ s) :
    f x = s.noncommProd (fun i => restrictSumMap G f i (x.val i))
      (fun _ _ _ _ ne => restrictedSumMapImagesCommute G f ne _ _) := by
  exact (congrArg f (familySumProductOverFiniteSupport G x s hs).symm).trans
    (Finset.map_noncommProd s (fun i => familySumCoordinate G i (x.val i))
      (fun _ _ _ _ ne => familySumCoordinateCommutes G ne _ _) f)

theorem sumMapUniqueFromCoordinates (f g : finiteSupportSubgroup G →* K)
    (equal : ∀ i, restrictSumMap G f i = restrictSumMap G g i) : f = g := by
  classical
  apply MonoidHom.ext
  intro x
  have spec : (familySupport G x.val).Finite := x.property
  let s := spec.toFinset
  have hs : familySupport G x.val ⊆ s := fun i hi => spec.mem_toFinset.mpr hi
  rw [sumMapAgreesWithCoordinateProduct G f x s hs, sumMapAgreesWithCoordinateProduct G g x s hs]
  apply Finset.noncommProd_congr rfl
  intro i _
  exact congrArg (fun h : G i →* K => h (x.val i)) (equal i)

noncomputable def supportFinset (x : finiteSupportSubgroup G) : Finset I :=
  x.property.toFinset

omit [DecidableEq I] in
theorem mem_supportFinset (x : finiteSupportSubgroup G) (i : I) :
    i ∈ supportFinset G x ↔ x.val i ≠ 1 := x.property.mem_toFinset

noncomputable def sumCoordinateProduct (a : ∀ i, G i →* K) (commute : FamilyImagesCommute G a)
    (x : finiteSupportSubgroup G) : K :=
  (supportFinset G x).noncommProd (fun i => a i (x.val i)) (fun _ _ _ _ ne => commute ne _ _)

theorem sumCoordinateProductEnlargeSupport (a : ∀ i, G i →* K) (commute : FamilyImagesCommute G a)
    (x : finiteSupportSubgroup G) (s : Finset I) (inside : supportFinset G x ⊆ s) :
    sumCoordinateProduct G a commute x =
      s.noncommProd (fun i => a i (x.val i)) (fun _ _ _ _ ne => commute ne _ _) := by
  let t := supportFinset G x
  let factors := fun i => a i (x.val i)
  have hc : (s : Set I).Pairwise (fun i j => Commute (factors i) (factors j)) :=
    fun _ _ _ _ ne => commute ne _ _
  have split : t ∪ (s \ t) = s := Finset.union_sdiff_of_subset inside
  have disjoint : Disjoint t (s \ t) := Finset.disjoint_sdiff
  let diff := s \ t
  change t ∪ diff = s at split
  change Disjoint t diff at disjoint
  have cdiff : (diff : Set I).Pairwise (fun i j => Commute (factors i) (factors j)) :=
    fun _ _ _ _ ne => commute ne _ _
  have allOnes : diff.noncommProd factors cdiff = 1 := by
    refine (Finset.noncommProd_eq_pow_card diff factors cdiff 1 (fun i hi => ?_)).trans (one_pow _)
    have no : i ∉ t := (Finset.mem_sdiff.mp hi).2
    have id : x.val i = 1 := by
      by_contra ne
      exact no ((mem_supportFinset G x i).mpr ne)
    change a i (x.val i) = 1
    rw [id, map_one]
  change t.noncommProd factors _ = s.noncommProd factors hc
  have divided := Finset.noncommProd_union_of_disjoint disjoint factors
    (fun _ _ _ _ ne => commute ne _ _)
  have joined : (t ∪ diff).noncommProd factors (fun _ _ _ _ ne => commute ne _ _) =
      s.noncommProd factors hc :=
    Finset.noncommProd_congr split (fun _ _ => rfl) _
  exact (by rw [allOnes, mul_one] :
    t.noncommProd factors (fun _ _ _ _ ne => commute ne _ _) =
      t.noncommProd factors (fun _ _ _ _ ne => commute ne _ _) * diff.noncommProd factors cdiff).trans
    (divided.symm.trans joined)

/-- On the union of the two supports, move each factor from the second tuple past factors
    from different coordinates of the first tuple. -/
noncomputable def liftFromSumByCommutingImages (a : ∀ i, G i →* K)
    (commute : FamilyImagesCommute G a) : finiteSupportSubgroup G →* K where
  toFun := sumCoordinateProduct G a commute
  map_one' := by
    change sumCoordinateProduct G a commute 1 = 1
    rw [sumCoordinateProductEnlargeSupport G a commute 1 ∅ ?_]
    · simp
    · intro i hx
      exact ((mem_supportFinset G 1 i).mp hx rfl).elim
  map_mul' x y := by
    let s := supportFinset G x ∪ supportFinset G y
    have lhs : supportFinset G (x*y) ⊆ s := by
      intro i hi
      have m := familySupportMul G x.val y.val ((mem_supportFinset G (x*y) i).mp hi)
      exact Finset.mem_union.mpr (m.imp (mem_supportFinset G x i).mpr (mem_supportFinset G y i).mpr)
    change sumCoordinateProduct G a commute (x*y) =
      sumCoordinateProduct G a commute x * sumCoordinateProduct G a commute y
    rw [sumCoordinateProductEnlargeSupport G a commute (x*y) s lhs,
      sumCoordinateProductEnlargeSupport G a commute x s Finset.subset_union_left,
      sumCoordinateProductEnlargeSupport G a commute y s Finset.subset_union_right]
    have split := Finset.noncommProd_mul_distrib (s := s)
      (fun i => a i (x.val i)) (fun i => a i (y.val i))
      (fun _ _ _ _ ne => commute ne _ _) (fun _ _ _ _ ne => commute ne _ _)
      (fun _ _ _ _ ne => commute ne _ _)
    refine Eq.trans ?_ split
    apply Finset.noncommProd_congr rfl
    intro i _
    exact map_mul (a i) (x.val i) (y.val i)

theorem liftFromSumOnCoordinates (a : ∀ i, G i →* K) (commute : FamilyImagesCommute G a) (i : I) :
    restrictSumMap G (liftFromSumByCommutingImages G a commute) i = a i := by
  apply MonoidHom.ext
  intro x
  change sumCoordinateProduct G a commute (familySumCoordinate G i x) = a i x
  have hs : supportFinset G (familySumCoordinate G i x) ⊆ {i} := by
    intro j hj
    exact Finset.mem_singleton.mpr (familySupportCoordinate G i x ((mem_supportFinset G _ j).mp hj))
  rw [sumCoordinateProductEnlargeSupport G a commute _ {i} hs, Finset.noncommProd_singleton]
  change a i (Pi.mulSingle i x i) = a i x
  rw [Pi.mulSingle_eq_same]

noncomputable def homsOutOfFamilySum :
    (finiteSupportSubgroup G →* K) ≃ {a : ∀ i, G i →* K // FamilyImagesCommute G a} where
  toFun f := ⟨restrictSumMap G f, restrictedSumMapImagesCommute G f⟩
  invFun a := liftFromSumByCommutingImages G a.val a.property
  left_inv f := sumMapUniqueFromCoordinates G _ f (liftFromSumOnCoordinates G _ _)
  right_inv a := Subtype.ext (funext (liftFromSumOnCoordinates G a.val a.property))


/-- Consecutive commuting entries can be swapped, so every permutation of a pairwise
    commuting list gives the same product. -/
theorem commutingFamilyProductOrderFree {V : Type*} [Monoid V] {l r : List V}
    (order : l.Perm r) (commute : l.Pairwise Commute) : l.prod = r.prod :=
  order.prod_eq' commute

end MultiplicativeUniversal

end

section

open scoped BigOperators

section AbelianCoproduct

variable {I : Type*} [DecidableEq I] (A : I → Type*) [∀ i, AddCommGroup (A i)]
    (B : Type*) [AddCommGroup B]

abbrev AdditiveFamilySum := Additive (finiteSupportSubgroup (fun i => Multiplicative (A i)))

def additiveSumCoordinate (i : I) : A i →+ AdditiveFamilySum A :=
  MonoidHom.toAdditive (familySumCoordinate (fun i => Multiplicative (A i)) i)

def additiveSumRestrictions (f : AdditiveFamilySum A →+ B) (i : I) : A i →+ B :=
  f.comp (additiveSumCoordinate A i)

noncomputable def additiveSumLift (a : ∀ i, A i →+ B) : AdditiveFamilySum A →+ B :=
  MonoidHom.toAdditive (liftFromSumByCommutingImages (fun i => Multiplicative (A i))
    (fun i => (a i).toMultiplicative) (fun _ _ _ _ _ => Commute.all _ _))

theorem additiveSumLiftIsFiniteSum (a : ∀ i, A i →+ B) (x : AdditiveFamilySum A) :
    additiveSumLift A B a x =
      ∑ i ∈ supportFinset (fun i => Multiplicative (A i)) x.toMul, a i (x.toMul.val i).toAdd := by
  change (sumCoordinateProduct (fun i => Multiplicative (A i))
    (fun i => (a i).toMultiplicative) (fun _ _ _ _ _ => Commute.all _ _) x.toMul).toAdd = _
  unfold sumCoordinateProduct
  rw [Finset.noncommProd_eq_prod]
  rfl

theorem additiveSumEquationOnCoordinates (a : ∀ i, A i →+ B) (i : I) :
    additiveSumRestrictions A B (additiveSumLift A B a) i = a i := by
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun f : Multiplicative (A i) →* Multiplicative B => (f (Multiplicative.ofAdd x)).toAdd)
    (liftFromSumOnCoordinates (fun i => Multiplicative (A i)) (fun i => (a i).toMultiplicative)
      (fun _ _ _ _ _ => Commute.all _ _) i)

theorem additiveSumUniqueFromCoordinates (f g : AdditiveFamilySum A →+ B)
    (agreement : ∀ i, additiveSumRestrictions A B f i = additiveSumRestrictions A B g i) : f = g := by
  apply (MonoidHom.toAdditive (α := finiteSupportSubgroup (fun i => Multiplicative (A i)))
    (β := Multiplicative B)).symm.injective
  apply sumMapUniqueFromCoordinates (fun i => Multiplicative (A i))
  intro i
  exact congrArg AddMonoidHom.toMultiplicative (agreement i)

noncomputable def additiveFamilyCoproductAsAddEquiv :
    (AdditiveFamilySum A →+ B) ≃+ (∀ i, A i →+ B) where
  toFun := additiveSumRestrictions A B
  invFun := additiveSumLift A B
  left_inv f := additiveSumUniqueFromCoordinates A B _ f
    (additiveSumEquationOnCoordinates A B (additiveSumRestrictions A B f))
  right_inv a := funext (additiveSumEquationOnCoordinates A B a)
  map_add' _ _ := funext (fun _ => AddMonoidHom.ext (fun _ => rfl))

theorem additiveProductMapNotDeterminedByCoordinates
    (infinitelyMany : ¬ {i | Nontrivial (A i)}.Finite) :
    let M := fun i => Multiplicative (A i)
    let T := (∀ i, M i) ⧸ finiteSupportSubgroup M
    ∃ (f g : Additive (∀ i, M i) →+ Additive T), f ≠ g ∧
      ∀ i, f.comp (MonoidHom.toAdditive (familyCoordinate M i)) =
        g.comp (MonoidHom.toAdditive (familyCoordinate M i)) := by
  dsimp only
  let M := fun i => Multiplicative (A i)
  let q := QuotientGroup.mk' (finiteSupportSubgroup M)
  refine ⟨MonoidHom.toAdditive q,0,fun h => ?_,fun i => ?_⟩
  · have full : finiteSupportSubgroup M = ⊤ := by
      rw [← QuotientGroup.ker_mk' (finiteSupportSubgroup M)]
      apply (Subgroup.eq_top_iff' _).mpr
      intro x
      exact MonoidHom.mem_ker.mpr (congrArg (fun t : Additive (∀ i, M i) →+ Additive
        ((∀ i, M i) ⧸ finiteSupportSubgroup M) => t (Additive.ofMul x)) h)
    exact infinitelyMany ((finiteSupportEqualsProductExactlyWhenFewNontrivial M).mp full)
  · apply AddMonoidHom.ext
    intro x
    change q (familyCoordinate M i (Multiplicative.ofAdd x)) = 1
    rw [← MonoidHom.mem_ker]
    change familyCoordinate M i (Multiplicative.ofAdd x) ∈ (QuotientGroup.mk' (finiteSupportSubgroup M)).ker
    rw [QuotientGroup.ker_mk']
    exact (familySumCoordinate M i (Multiplicative.ofAdd x)).property

end AbelianCoproduct

end

section

open Arche.Lessons.Products.InternalDirectProduct

section FinitaryIndependence

variable {I : Type*} {G : Type*} [Group G] (H : I → Subgroup G)

def finiteFamilyJoin (s : Finset I) : Subgroup G := ⨆ i : s, H i.val

theorem finiteFamilyJoin_mono {s t : Finset I} (h : s ⊆ t) :
    finiteFamilyJoin H s ≤ finiteFamilyJoin H t :=
  iSup_le (fun i => le_iSup_of_le (⟨i.val,h i.property⟩ : t) le_rfl)

theorem eachGeneratedElementUsesFiniteIndices (g : G) (hg : g ∈ ⨆ i, H i) :
    ∃ s : Finset I, g ∈ finiteFamilyJoin H s := by
  classical
  rw [Subgroup.iSup_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨{i},Subgroup.mem_iSup_of_mem (⟨i,Finset.mem_singleton_self _⟩ : ({i} : Finset I)) hi⟩
  | one => exact ⟨∅, Subgroup.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t,(finiteFamilyJoin H (s ∪ t)).mul_mem
      (finiteFamilyJoin_mono H Finset.subset_union_left hs)
      (finiteFamilyJoin_mono H Finset.subset_union_right ht)⟩
  | inv x _ hx =>
    obtain ⟨s,hs⟩ := hx
    exact ⟨s,(finiteFamilyJoin H s).inv_mem hs⟩

private theorem finiteFamilyJoin_le_others (s : Finset I) (j : I) (outside : j ∉ s) :
    finiteFamilyJoin H s ≤ othersJoin H j :=
  iSup_le fun i => factorLeOthersJoin H (fun he => outside (he ▸ i.property))

theorem independenceByFiniteSubfamilies :
    IndependentFactors H ↔ ∀ (s : Finset I) j, j ∉ s → H j ⊓ finiteFamilyJoin H s = ⊥ := by
  constructor
  · intro independent s j outside
    apply le_antisymm _ bot_le
    rw [← independent j]
    exact inf_le_inf_left _ (finiteFamilyJoin_le_others H s j outside)
  · intro fin j
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    classical
    let H' := fun i : {i // i ≠ j} => H i.val
    obtain ⟨s,hs⟩ := eachGeneratedElementUsesFiniteIndices H' x hx.2
    let t := s.image Subtype.val
    have jNotIn : j ∉ t := by
      intro hj
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hj
      exact i.property hi
    have le : finiteFamilyJoin H' s ≤ finiteFamilyJoin H t := by
      apply iSup_le
      intro i
      exact le_iSup_of_le (⟨i.val.val, Finset.mem_image_of_mem _ i.property⟩ : t) le_rfl
    have mem : x ∈ H j ⊓ finiteFamilyJoin H t := ⟨hx.1,le hs⟩
    rw [fin t j jNotIn] at mem
    exact Subgroup.mem_bot.mp mem

end FinitaryIndependence

section InternalRecognition

variable {I : Type*} [DecidableEq I] {G : Type*} [Group G] (H : I → Subgroup G)

def InternalSumCommutes : Prop := FamilyImagesCommute (fun i => H i) (fun i => (H i).subtype)

omit [DecidableEq I] in
theorem internalSumCommutesFromNAndI (normals : ∀ i, (H i).Normal)
    (independent : IndependentFactors H) : InternalSumCommutes H :=
  fun _ _ ne x y => independentNormalFamilyCommutes H normals independent ne _ x.property _ y.property

noncomputable def internalSumMultiplication (commute : InternalSumCommutes H) :
    finiteSupportSubgroup (fun i => H i) →* G :=
  liftFromSumByCommutingImages (fun i => H i) (fun i => (H i).subtype) commute

theorem internalSumMultiplicationCoordinates (commute : InternalSumCommutes H) (i : I) :
    (internalSumMultiplication H commute).comp (familySumCoordinate (fun i => H i) i) = (H i).subtype :=
  liftFromSumOnCoordinates (fun i => H i) (fun i => (H i).subtype) commute i

theorem internalSumMultiplicationOnFiniteSet (commute : InternalSumCommutes H)
    (x : finiteSupportSubgroup (fun i => H i)) (s : Finset I)
    (hs : supportFinset (fun i => H i) x ⊆ s) :
    internalSumMultiplication H commute x = (s.toList.map (fun i => (x.val i : G))).prod := by
  change sumCoordinateProduct (fun i => H i) (fun i => (H i).subtype) commute x = _
  have full := sumCoordinateProductEnlargeSupport (fun i => H i) (fun i => (H i).subtype) commute x s hs
  refine full.trans ?_
  simp only [Finset.noncommProd, ← Finset.coe_toList, Multiset.map_coe, Multiset.noncommProd_coe,
    Subgroup.coe_subtype]

theorem internalSumRangeIsGenerated (commute : InternalSumCommutes H) :
    (internalSumMultiplication H commute).range = ⨆ i, H i := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    let s := supportFinset (fun i => H i) x
    rw [internalSumMultiplicationOnFiniteSet H commute x s (fun _ hx => hx)]
    apply listProductsInSubgroup
    intro g hg
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact Subgroup.mem_iSup_of_mem i (x.val i).property
  · apply iSup_le
    intro i g hg
    exact ⟨familySumCoordinate (fun j => H j) i ⟨g,hg⟩,
      congrArg (fun f : H i →* G => f ⟨g,hg⟩) (internalSumMultiplicationCoordinates H commute i)⟩

/-- Proof B, reduce a cancelling product to the nonidentity factors on its support. -/
theorem internalSumMultiplicationInjectiveByCollecting (commute : InternalSumCommutes H)
    (independent : IndependentFactors H) : Function.Injective (internalSumMultiplication H commute) := by
  let μ := internalSumMultiplication H commute
  apply μ.ker_eq_bot_iff.mp
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  let s := supportFinset (fun i => H i) x
  have product := MonoidHom.mem_ker.mp hx
  change internalSumMultiplication H commute x = 1 at product
  rw [internalSumMultiplicationOnFiniteSet H commute x s (fun _ hx' => hx')] at product
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ s
  · exact independentOrderedProductKernelTrivial H independent s.toList s.nodup_toList x.val
      product i (Finset.mem_toList.mpr hi)
  · by_contra nonOne
    exact hi ((mem_supportFinset (fun i => H i) x i).mpr nonOne)

noncomputable def internalSumIsoByCollecting (normals : ∀ i, (H i).Normal)
    (generates : ⨆ i, H i = ⊤) (independent : IndependentFactors H) :
    finiteSupportSubgroup (fun i => H i) ≃* G :=
  let commute := internalSumCommutesFromNAndI H normals independent
  MulEquiv.ofBijective (internalSumMultiplication H commute)
    ⟨internalSumMultiplicationInjectiveByCollecting H commute independent,
      MonoidHom.range_eq_top.mp ((internalSumRangeIsGenerated H commute).trans generates)⟩

/-- The two expressions are padded by identity coordinates, then compared by cancelling
    the coordinatewise products of one expression and the inverse of the other. -/
theorem equalReducedExpressionsByCollecting (commute : InternalSumCommutes H)
    (independent : IndependentFactors H) (x y : finiteSupportSubgroup (fun i => H i))
    (same : internalSumMultiplication H commute x = internalSumMultiplication H commute y) :
    x = y := by
  let μ := internalSumMultiplication H commute
  have differences : μ (x * y⁻¹) = 1 := by rw [map_mul, map_inv, show μ x = μ y from same, mul_inv_cancel]
  have equality := internalSumMultiplicationInjectiveByCollecting H commute independent (differences.trans μ.map_one.symm)
  exact mul_inv_eq_one.mp equality

theorem reducedExpressionsAreUniqueByCollecting (normals : ∀ i, (H i).Normal)
    (generates : ⨆ i, H i = ⊤) (independent : IndependentFactors H) (g : G) :
    ∃! x : finiteSupportSubgroup (fun i => H i),
      internalSumMultiplication H (internalSumCommutesFromNAndI H normals independent) x = g := by
  let μ := internalSumIsoByCollecting H normals generates independent
  exact ⟨μ.symm g, μ.apply_symm_apply g, fun _ h => μ.injective
    (h.trans (μ.apply_symm_apply g).symm)⟩

end InternalRecognition

end

section

open Arche.Lessons.Products.InternalDirectProduct

section FinitePieces

variable {I : Type*} [DecidableEq I] {G : Type*} [Group G] (H : I → Subgroup G)

private abbrev FinitePieceIndex (s : Finset I) := {i : I // i ∈ s.toList}

omit [DecidableEq I] in
private theorem finitePieceFactorLe (s : Finset I) (i : FinitePieceIndex s) :
    H i.val ≤ finiteFamilyJoin H s := le_iSup_of_le (⟨i.val,Finset.mem_toList.mp i.property⟩ : s) le_rfl

private abbrev finitePieceFactor (s : Finset I) (i : FinitePieceIndex s) :
    Subgroup (finiteFamilyJoin H s) := (H i.val).subgroupOf (finiteFamilyJoin H s)

omit [DecidableEq I] in
private theorem finitePieceIndependence (s : Finset I) (independent : IndependentFactors H) :
    IndependentFactors (finitePieceFactor H s) := by
  intro i
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  have other : othersJoin (finitePieceFactor H s) i ≤
      (othersJoin H i.val).comap (finiteFamilyJoin H s).subtype := by
    apply iSup_le
    intro j y hy
    exact factorLeOthersJoin H (fun he => j.property (Subtype.ext he)) hy
  have mem : x.val ∈ H i.val ⊓ othersJoin H i.val := ⟨hx.1, other hx.2⟩
  rw [independent i.val] at mem
  exact Subtype.ext (Subgroup.mem_bot.mp mem)

omit [DecidableEq I] in
private theorem finitePieceGenerates (s : Finset I) : ⨆ i, finitePieceFactor H s i = ⊤ := by
  apply Subgroup.map_injective (f := (finiteFamilyJoin H s).subtype) Subtype.val_injective
  rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
  apply le_antisymm
  · apply iSup_le
    exact fun i x hx => by obtain ⟨y,_,rfl⟩ := hx; exact y.property
  · apply iSup_le
    intro i x hx
    let j : FinitePieceIndex s := ⟨i.val,Finset.mem_toList.mpr i.property⟩
    exact Subgroup.mem_iSup_of_mem j
      ⟨⟨x,Subgroup.mem_iSup_of_mem i hx⟩,hx,rfl⟩

/-- Proof A. Apply the finite recognition theorem inside the join of the chosen factors. -/
noncomputable def internalFinitePieceIso (s : Finset I) (normals : ∀ i, (H i).Normal)
    (independent : IndependentFactors H) : (∀ i : FinitePieceIndex s, H i.val) ≃* finiteFamilyJoin H s := by
  let piece := finitePieceFactor H s
  have normal (i : FinitePieceIndex s) : (piece i).Normal :=
    (normals i.val).comap _
  let enumerate := s.toList.attach
  let iso := orderedFamilyIsoByIndependence piece normal (finitePieceIndependence H s independent)
    enumerate (List.nodup_attach.mpr s.nodup_toList) (List.mem_attach s.toList)
    (finitePieceGenerates H s)
  let replace := MulEquiv.piCongrRight (fun i => (Subgroup.subgroupOfEquivOfLe (finitePieceFactorLe H s i)).symm)
  exact replace.trans iso

omit [DecidableEq I] in
theorem internalFinitePieceIsoFormula (s : Finset I) (normals : ∀ i, (H i).Normal)
    (independent : IndependentFactors H) (f : ∀ i, H i) :
    (internalFinitePieceIso H s normals independent (fun i => f i.val) : G) =
      (s.toList.map (fun i => (f i : G))).prod := by
  unfold internalFinitePieceIso orderedFamilyIsoByIndependence
  change (finiteFamilyJoin H s).subtype
    (s.toList.attach.map (fun i : FinitePieceIndex s =>
      (⟨(f i.val : G), finitePieceFactorLe H s i (f i.val).property⟩ : finiteFamilyJoin H s))).prod = _
  rw [map_list_prod, List.map_map]
  change (s.toList.attach.map (fun i : FinitePieceIndex s => (f i.val : G))).prod = _
  have mapped : s.toList.attach.map (fun i : FinitePieceIndex s => (f i.val : G)) =
      s.toList.map (fun i => (f i : G)) := by
    rw [show (fun i : FinitePieceIndex s => (f i.val : G)) = (fun i => (f i : G)) ∘ Subtype.val from rfl,
      ← List.map_map, List.attach_map_subtype_val]
  rw [mapped]

theorem internalSumAgreesWithFinitePiece (s : Finset I) (normals : ∀ i, (H i).Normal)
    (independent : IndependentFactors H) (x : finiteSupportSubgroup (fun i => H i))
    (inside : supportFinset (fun i => H i) x ⊆ s) :
    internalSumMultiplication H (internalSumCommutesFromNAndI H normals independent) x =
      (internalFinitePieceIso H s normals independent (fun i => x.val i.val) : G) := by
  rw [internalSumMultiplicationOnFiniteSet H _ x s inside, internalFinitePieceIsoFormula]

theorem internalSumInjectiveByFinitePiece (normals : ∀ i, (H i).Normal)
    (independent : IndependentFactors H) :
    Function.Injective (internalSumMultiplication H (internalSumCommutesFromNAndI H normals independent)) := by
  intro x y heq
  let s := supportFinset (fun i => H i) x ∪ supportFinset (fun i => H i) y
  rw [internalSumAgreesWithFinitePiece H s normals independent x Finset.subset_union_left,
    internalSumAgreesWithFinitePiece H s normals independent y Finset.subset_union_right] at heq
  have coordinates := (internalFinitePieceIso H s normals independent).injective (Subtype.ext heq)
  apply Subtype.ext
  funext i
  by_cases h : i ∈ s
  · exact congrFun coordinates (⟨i,Finset.mem_toList.mpr h⟩ : FinitePieceIndex s)
  · have x0 : x.val i = 1 := by
      by_contra xne
      exact h (Finset.mem_union.mpr (Or.inl ((mem_supportFinset _ x i).mpr xne)))
    have y0 : y.val i = 1 := by
      by_contra yne
      exact h (Finset.mem_union.mpr (Or.inr ((mem_supportFinset _ y i).mpr yne)))
    exact x0.trans y0.symm

theorem internalSumSurjectiveByFinitePiece (normals : ∀ i, (H i).Normal)
    (generates : ⨆ i, H i = ⊤) (independent : IndependentFactors H) :
    Function.Surjective (internalSumMultiplication H (internalSumCommutesFromNAndI H normals independent)) := by
  classical
  intro g
  obtain ⟨s,hs⟩ := eachGeneratedElementUsesFiniteIndices H g (generates.symm ▸ Subgroup.mem_top g)
  obtain ⟨x,hx⟩ := (internalFinitePieceIso H s normals independent).surjective ⟨g,hs⟩
  let total (i : I) : H i := if h : i ∈ s.toList then x ⟨i,h⟩ else 1
  have inside : familySupport (fun i => H i) total ⊆ s := by
    intro i hi
    by_contra outside
    exact hi (dite_eq_right (fun hs' => outside (Finset.mem_toList.mp hs')))
  let z : finiteSupportSubgroup (fun i => H i) := ⟨total,s.finite_toSet.subset inside⟩
  refine ⟨z,?_⟩
  rw [internalSumAgreesWithFinitePiece H s normals independent z (fun i hi =>
    inside ((mem_supportFinset (fun i => H i) z i).mp hi))]
  have exactValues : (fun i : FinitePieceIndex s => z.val i.val) = x := funext (fun i => dite_eq_left i.property)
  rw [exactValues, hx]

noncomputable def internalSumIsoByFinitePieces (normals : ∀ i, (H i).Normal)
    (generates : ⨆ i, H i = ⊤) (independent : IndependentFactors H) :
    finiteSupportSubgroup (fun i => H i) ≃* G :=
  MulEquiv.ofBijective (internalSumMultiplication H (internalSumCommutesFromNAndI H normals independent))
    ⟨internalSumInjectiveByFinitePiece H normals independent,
      internalSumSurjectiveByFinitePiece H normals generates independent⟩


/-- If reduced expressions are unique, the list of nonidentity coordinates in each
    expression is its actual support. Their generated subgroup is the whole group. -/
theorem internalSumRecogniseFromUniqueReducedExpressions (commute : InternalSumCommutes H)
    (unique : ∀ g : G, ∃! x : finiteSupportSubgroup (fun i => H i),
      internalSumMultiplication H commute x = g) :
    (∀ i, (H i).Normal) ∧ (⨆ i, H i = ⊤) ∧ IndependentFactors H := by
  have onto : Function.Surjective (internalSumMultiplication H commute) :=
    fun g => (unique g).exists
  have inj : Function.Injective (internalSumMultiplication H commute) := by
    intro x y heq
    obtain ⟨z,hz,hunique⟩ := unique (internalSumMultiplication H commute x)
    exact (hunique x rfl).trans (hunique y heq.symm).symm
  let μ := MulEquiv.ofBijective (internalSumMultiplication H commute) ⟨inj,onto⟩
  have generates : ⨆ i, H i = ⊤ :=
    (internalSumRangeIsGenerated H commute).symm.trans (MonoidHom.range_eq_top.mpr onto)
  refine ⟨fun j => ?_,generates, fun j => ?_⟩
  · apply (Subgroup.normalizer_eq_top_iff (H := H j)).mp
    rw [← top_le_iff, ← generates]
    apply iSup_le
    intro i
    apply Subgroup.le_normalizer_iff.mpr
    intro g hg x hx
    by_cases h : i = j
    · subst i
      exact (H j).mul_mem ((H j).mul_mem hg hx) ((H j).inv_mem hg)
    · have move : g*x = x*g := (commute h ⟨g,hg⟩ ⟨x,hx⟩).eq
      rwa [move,mul_assoc,mul_inv_cancel,mul_one]
  · let coordinate := (familySumProjection (fun i => H i) j).comp μ.symm.toMonoidHom
    have representation (i : I) (x : H i) :
        μ.symm x.val = familySumCoordinate (fun i => H i) i x := by
      apply μ.injective
      rw [μ.apply_symm_apply]
      exact (congrArg (fun f : H i →* G => f x) (internalSumMultiplicationCoordinates H commute i)).symm
    have rest : othersJoin H j ≤ coordinate.ker := by
      apply iSup_le
      intro i g hg
      apply MonoidHom.mem_ker.mpr
      change (μ.symm g).val j = 1
      rw [representation i.val ⟨g,hg⟩]
      exact Pi.mulSingle_eq_of_ne (M := fun i => H i) i.property.symm _
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro g hg
    have disappears := MonoidHom.mem_ker.mp (rest hg.2)
    change (μ.symm g).val j = 1 at disappears
    rw [representation j ⟨g,hg.1⟩] at disappears
    change Pi.mulSingle (M := fun i => H i) j ⟨g,hg.1⟩ j = 1 at disappears
    rw [Pi.mulSingle_eq_same] at disappears
    exact congrArg Subtype.val disappears

end FinitePieces

end

section

section DiagonalEnumeration

def diagonalRowsStart : ℕ → ℕ
  | 0 => 0
  | n+1 => diagonalRowsStart n + (n+1)

/-- Row d consists of (0,d), (1,d-1), ..., (d,0). -/
def diagonalPair : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
      let p := diagonalPair n
      if p.2 = 0 then (0,p.1+1) else (p.1+1,p.2-1)

private theorem diagonalPairAdvance (n a b : ℕ) (point : diagonalPair n = (a,b)) :
    ∀ k ≤ b, diagonalPair (n+k) = (a+k,b-k) := by
  intro k
  induction k with
  | zero => intro _; simpa only [add_zero, Nat.sub_zero] using point
  | succ k ih =>
    intro hk
    have previous := ih (by omega)
    rw [Nat.add_succ, diagonalPair, previous]
    rw [ite_eq_right (by omega : b-k ≠ 0)]
    exact Prod.ext rfl (by omega)

theorem diagonalPairRowStart (d : ℕ) : diagonalPair (diagonalRowsStart d) = (0,d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have last := diagonalPairAdvance (diagonalRowsStart d) 0 d ih d le_rfl
    simp only [zero_add, Nat.sub_self] at last
    rw [diagonalRowsStart, Nat.add_succ, diagonalPair, last]
    rfl

theorem diagonalPair_surjective : Function.Surjective diagonalPair := by
  rintro ⟨a,b⟩
  refine ⟨diagonalRowsStart (a+b)+a, ?_⟩
  have within := diagonalPairAdvance (diagonalRowsStart (a+b)) 0 (a+b)
    (diagonalPairRowStart (a+b)) a (by omega)
  simpa only [zero_add, Nat.add_sub_cancel_left] using within

def diagonalFiniteTuple : (n : ℕ) → ℕ → (Fin n → ℕ)
  | 0, _ => Fin.elim0
  | 1, k => fun _ => k
  | n+2, k =>
      let p := diagonalPair k
      Fin.snoc (diagonalFiniteTuple (n+1) p.1) p.2

theorem diagonalFiniteTuple_surjective : ∀ n : ℕ, Function.Surjective (diagonalFiniteTuple n)
  | 0 => fun x => ⟨0,funext (fun i => Fin.elim0 i)⟩
  | 1 => fun x => ⟨x 0, funext (fun i => congrArg x (Subsingleton.elim 0 i))⟩
  | n+2 => fun x => by
      obtain ⟨a,ha⟩ := diagonalFiniteTuple_surjective (n+1) (fun i => x i.castSucc)
      obtain ⟨k,hk⟩ := diagonalPair_surjective (a,x (Fin.last (n+1)))
      refine ⟨k, ?_⟩
      change Fin.snoc (diagonalFiniteTuple (n+1) (diagonalPair k).1) (diagonalPair k).2 = x
      rw [hk]
      change Fin.snoc (diagonalFiniteTuple (n+1) a) (x (Fin.last (n+1))) = x
      rw [ha]
      exact Fin.snoc_init_self x

end DiagonalEnumeration

section Countability

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)] (e : ℕ ≃ I)

include e in
theorem familyProductUncountableByDiagonal (nontrivial : ∀ i, Nontrivial (G i)) :
    ¬ Countable (∀ i, G i) := by
  classical
  intro countable
  let _ := countable
  obtain ⟨lists, listed⟩ := exists_surjective_nat (∀ i, G i)
  let a (i : I) : G i :=
    let _ := nontrivial i
    (exists_ne (1 : G i)).choose
  have aNe (i : I) : a i ≠ 1 :=
    let _ := nontrivial i
    (exists_ne (1 : G i)).choose_spec
  let d (i : I) : G i := if lists (e.symm i) i ≠ 1 then 1 else a i
  obtain ⟨n, hn⟩ := listed d
  have on := congrFun hn (e n)
  change lists n (e n) = (if lists (e.symm (e n)) (e n) ≠ 1 then 1 else a (e n)) at on
  rw [e.symm_apply_apply] at on
  by_cases near : lists n (e n) = 1
  · rw [near, ite_eq_right (not_not_intro rfl)] at on
    exact aNe _ on.symm
  · rw [ite_eq_left near] at on
    exact near on

def FamiliesOnFirstIndices (n : ℕ) :=
  { f : ∀ i, G i // ∀ i, ¬ e.symm i < n → f i = 1 }

private noncomputable def extendFromFirstIndices (n : ℕ) (x : ∀ i : Fin n, G (e i)) :
    FamiliesOnFirstIndices G e n := by
  classical
  refine ⟨fun i => if h : e.symm i < n then
      e.apply_symm_apply i ▸ x ⟨e.symm i,h⟩ else 1, fun i h => dite_eq_right h⟩

omit [∀ i, Group (G i)] in
private theorem familyApplyTransport (f : ∀ i, G i) {a b : I} (h : a = b) :
    h ▸ f a = f b := by subst b; rfl

omit [∀ i, Group (G i)] in
private theorem finiteFamilyApplyTransport {n : ℕ} (f : ∀ i : Fin n, G (e i))
    {a b : Fin n} (h : a = b) (hi : e a = e b) : hi ▸ f a = f b := by
  subst b
  rfl

noncomputable def familiesOnFirstIndicesEquiv (n : ℕ) :
    FamiliesOnFirstIndices G e n ≃ (∀ i : Fin n, G (e i)) where
  toFun x i := x.val (e i)
  invFun := extendFromFirstIndices G e n
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : e.symm j < n
    · obtain ⟨k,rfl⟩ := e.surjective j
      have hk : k < n := by simpa only [e.symm_apply_apply] using hj
      change (extendFromFirstIndices G e n (fun i => x.val (e i))).val (e k) = x.val (e k)
      change (if h : e.symm (e k) < n then
        e.apply_symm_apply (e k) ▸ x.val (e (⟨e.symm (e k),h⟩ : Fin n)) else 1) = _
      rw [dite_eq_left hj]
      exact familyApplyTransport G x.val (e.apply_symm_apply (e k))
    · change (extendFromFirstIndices G e n (fun i => x.val (e i))).val j = x.val j
      simp only [extendFromFirstIndices, dite_eq_right hj, x.property j hj]
  right_inv x := by
    funext i
    change (extendFromFirstIndices G e n x).val (e i) = x i
    have h : e.symm (e i.val) < n := (e.symm_apply_apply i.val).symm ▸ i.isLt
    change (if h : e.symm (e i.val) < n then
      e.apply_symm_apply (e i.val) ▸ x ⟨e.symm (e i.val),h⟩ else 1) = x i
    rw [dite_eq_left h]
    exact finiteFamilyApplyTransport G e x (Fin.ext (e.symm_apply_apply i.val)) _

theorem finiteFamiliesFitInInitialSegment (x : finiteSupportSubgroup G) :
    ∃ n, ∀ i, ¬ e.symm i < n → x.val i = 1 := by
  obtain ⟨limit,h⟩ := (x.property.image e.symm).bddAbove
  refine ⟨limit+1, fun i outside => ?_⟩
  by_contra ne
  exact outside (Nat.lt_succ_of_le (h (Set.mem_image_of_mem e.symm ne)))

private def initialSegmentInSum (n : ℕ) (f : FamiliesOnFirstIndices G e n) : finiteSupportSubgroup G :=
  ⟨f.val, ((Set.finite_range (fun i : Fin n => e i)).subset (by
    intro i hi
    have h : e.symm i < n := by
      by_contra outside
      exact hi (f.property i outside)
    exact ⟨⟨e.symm i,h⟩,e.apply_symm_apply i⟩))⟩

include e in
theorem familySumCountableByListings (countable : ∀ i, Countable (G i)) :
    Countable (finiteSupportSubgroup G) := by
  classical
  have listable (i : I) : ∃ f : ℕ → G i, Function.Surjective f :=
    let _ := countable i
    exists_surjective_nat _
  choose lists surj using listable
  let row (n k : ℕ) : FamiliesOnFirstIndices G e n :=
    (familiesOnFirstIndicesEquiv G e n).symm (fun i => lists (e i) (diagonalFiniteTuple n k i))
  have rowSurj (n : ℕ) : Function.Surjective (row n) := by
    intro f
    choose choices equation using (fun i : Fin n => surj (e i) (f.val (e i)))
    obtain ⟨k, hk⟩ := diagonalFiniteTuple_surjective n choices
    refine ⟨k, ?_⟩
    apply (familiesOnFirstIndicesEquiv G e n).injective
    change (familiesOnFirstIndicesEquiv G e n) ((familiesOnFirstIndicesEquiv G e n).symm _) = _
    rw [Equiv.apply_symm_apply]
    funext i
    rw [hk]
    exact equation i
  let all (k : ℕ) : finiteSupportSubgroup G :=
    initialSegmentInSum G e (diagonalPair k).1 (row (diagonalPair k).1 (diagonalPair k).2)
  apply Function.Surjective.countable (f := all)
  intro x
  obtain ⟨n, cutoff⟩ := finiteFamiliesFitInInitialSegment G e x
  obtain ⟨k,found⟩ := rowSurj n ⟨x.val,cutoff⟩
  obtain ⟨c,hc⟩ := diagonalPair_surjective (n,k)
  refine ⟨c, ?_⟩
  change initialSegmentInSum G e (diagonalPair c).1 (row (diagonalPair c).1 (diagonalPair c).2) = x
  rw [hc]
  change initialSegmentInSum G e n (row n k) = x
  rw [found]
  rfl

include e in
theorem countableSumNotIsomorphicToUncountableProduct (nontrivial : ∀ i, Nontrivial (G i))
    (countable : ∀ i, Countable (G i)) :
    ¬ Nonempty (finiteSupportSubgroup G ≃* (∀ i, G i)) := by
  rintro ⟨iso⟩
  let _ := familySumCountableByListings G e countable
  exact familyProductUncountableByDiagonal G e nontrivial iso.surjective.countable

end Countability

end

section

section NamedBinarySequenceOpening

open scoped BigOperators symmDiff

abbrev InfiniteNamedBinaryProduct := ℕ → ZMod 2
abbrev InfiniteNamedBinaryFinsupp := ℕ →₀ ZMod 2

def infiniteNamedBinaryPlaces (x : InfiniteNamedBinaryProduct) : Set ℕ := {i | x i≠0}

noncomputable def infiniteNamedBinaryAsSet : InfiniteNamedBinaryProduct ≃ Set ℕ where
  toFun := infiniteNamedBinaryPlaces
  invFun S := fun i => by classical exact if i∈S then 1 else 0
  left_inv x := by
    classical
    funext i
    change (if i∈infiniteNamedBinaryPlaces x then (1 : ZMod 2) else 0)=x i
    by_cases h : x i=0
    · have h' : i∉infiniteNamedBinaryPlaces x := fun e => e h
      rw [ite_eq_right h',h]
    · have h' : i∈infiniteNamedBinaryPlaces x := h
      rw [ite_eq_left h']
      exact ((by decide : ∀ a : ZMod 2, a≠0 → a=1) (x i) h).symm
  right_inv S := by
    classical
    ext i
    change (if i∈S then (1 : ZMod 2) else 0)≠0 ↔ i∈S
    by_cases h : i∈S <;> simp [h]

theorem infiniteNamedBinaryAdditionSymmetricDifference (x y : InfiniteNamedBinaryProduct) :
    infiniteNamedBinaryAsSet (x+y) = infiniteNamedBinaryAsSet x ∆ infiniteNamedBinaryAsSet y := by
  ext i
  rw [Set.mem_symmDiff]
  change x i + y i ≠ 0 ↔ (x i≠0 ∧ ¬ y i≠0) ∨ (y i≠0 ∧ ¬ x i≠0)
  exact (by decide : ∀ a b : ZMod 2,
    a+b≠0 ↔ (a≠0 ∧ ¬ b≠0) ∨ (b≠0 ∧ ¬ a≠0)) (x i) (y i)

theorem infiniteNamedBinaryDoubleZero (x : InfiniteNamedBinaryProduct) : x+x=0 := by
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (x i)

def infiniteNamedBinaryDiagonal (s : ℕ → InfiniteNamedBinaryProduct) : InfiniteNamedBinaryProduct :=
  fun i => 1-s i i

theorem infiniteNamedBinaryDiagonalDiffers (s : ℕ → InfiniteNamedBinaryProduct) (i : ℕ) :
    infiniteNamedBinaryDiagonal s i ≠ s i i :=
  (by decide : ∀ a : ZMod 2, 1-a≠a) (s i i)

theorem infiniteNamedBinaryProductNotCountable : ¬ Countable InfiniteNamedBinaryProduct := by
  intro countable
  obtain ⟨s,onto⟩ := exists_surjective_nat InfiniteNamedBinaryProduct
  obtain ⟨i,e⟩ := onto (infiniteNamedBinaryDiagonal s)
  exact infiniteNamedBinaryDiagonalDiffers s i (congrFun e.symm i)

def infiniteNamedBinaryFiniteSupport : AddSubgroup InfiniteNamedBinaryProduct where
  carrier := {x | (infiniteNamedBinaryPlaces x).Finite}
  zero_mem' := by change {i : ℕ | (0 : ZMod 2)≠0}.Finite; simp
  add_mem' := by
    intro x y hx hy
    refine (hx.union hy).subset ?_
    intro i hi
    change x i+y i≠0 at hi
    change x i≠0 ∨ y i≠0
    by_contra! h
    exact hi (by rw [h.1,h.2,zero_add])
  neg_mem' := by
    intro x hx
    refine hx.subset ?_
    intro i hi
    change -x i≠0 at hi
    exact fun h => hi (h.symm ▸ neg_zero)

private noncomputable def infiniteNamedBinaryFiniteIndicator (S : Finset ℕ) : InfiniteNamedBinaryFinsupp :=
  Finsupp.onFinset S (fun i => if i∈S then 1 else 0) (by
    intro i h
    by_cases hi : i∈S
    · exact hi
    · rw [ite_eq_right hi] at h
      exact False.elim (h rfl))

private theorem infiniteNamedBinaryFiniteIndicatorSupport (S : Finset ℕ) :
    (infiniteNamedBinaryFiniteIndicator S).support=S := by
  ext i
  rw [Finsupp.mem_support_iff]
  change (if i∈S then (1 : ZMod 2) else 0)≠0 ↔ i∈S
  by_cases h : i∈S <;> simp [h]

noncomputable def infiniteNamedBinaryFinsuppAsFinset : InfiniteNamedBinaryFinsupp ≃ Finset ℕ where
  toFun := Finsupp.support
  invFun := infiniteNamedBinaryFiniteIndicator
  left_inv x := by
    ext i
    change (if i∈x.support then (1 : ZMod 2) else 0)=x i
    by_cases h : i∈x.support
    · rw [ite_eq_left h]
      exact ((by decide : ∀ a : ZMod 2, a≠0 → a=1) (x i) (Finsupp.mem_support_iff.mp h)).symm
    · rw [ite_eq_right h,Finsupp.notMem_support_iff.mp h]
  right_inv := infiniteNamedBinaryFiniteIndicatorSupport

noncomputable def infiniteNamedBinaryFinsuppEquiv :
    InfiniteNamedBinaryFinsupp ≃+ infiniteNamedBinaryFiniteSupport := by
  let f : InfiniteNamedBinaryFinsupp →+ infiniteNamedBinaryFiniteSupport :=
    (Finsupp.coeFnAddHom (M:=ZMod 2)).codRestrict infiniteNamedBinaryFiniteSupport (fun x => by
      change {i | x i≠0}.Finite
      have eq : {i | x i≠0}=(x.support : Set ℕ) := by ext i; simp
      rw [eq]
      exact x.support.finite_toSet)
  refine AddEquiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    exact Finsupp.ext (fun i => congrArg (fun z : infiniteNamedBinaryFiniteSupport => z.val i) h)
  · intro x
    classical
    let hs : (infiniteNamedBinaryPlaces x.val).Finite := x.property
    let a := Finsupp.onFinset hs.toFinset x.val (by
      intro i hi
      exact hs.mem_toFinset.mpr hi)
    exact ⟨a,Subtype.ext rfl⟩

private def infiniteNamedBinaryInteger (S : Finset ℕ) : ℕ :=
  ∑ i ∈ S, 2^i

private theorem infiniteNamedBinaryIntegerBits (S : Finset ℕ) :
    Nat.bitIndices (infiniteNamedBinaryInteger S) = S.sort := by
  have sorted : (S.sort).SortedLT :=
    (List.sortedLT_iff_nodup_and_sortedLE).mpr ⟨S.sort_nodup _,(S.pairwise_sort (· ≤ ·)).sortedLE⟩
  have measure : ((S.sort).map (fun i => 2^i)).sum = infiniteNamedBinaryInteger S := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe,Finset.sort_eq]
    rfl
  rw [← measure]
  exact Nat.bitIndices_sum_map_two_pow sorted

noncomputable def infiniteNamedBinaryCode : Finset ℕ ≃ ℕ where
  toFun := infiniteNamedBinaryInteger
  invFun n := n.bitIndices.toFinset
  left_inv S := by
    change (Nat.bitIndices (infiniteNamedBinaryInteger S)).toFinset=S
    rw [infiniteNamedBinaryIntegerBits,Finset.sort_toFinset]
  right_inv n := by
    change infiniteNamedBinaryInteger n.bitIndices.toFinset=n
    have form : (((n.bitIndices.toFinset).sort).map (fun i => 2^i)).sum =
        infiniteNamedBinaryInteger n.bitIndices.toFinset := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe,Finset.sort_eq]
      rfl
    rw [← form,Nat.bitIndices_sorted.sort_toFinset,Nat.sum_map_two_pow_bitIndices]

theorem infiniteNamedBinaryCodeExamples :
    infiniteNamedBinaryCode {0,2}=5 ∧ infiniteNamedBinaryCode {3}=8 := by decide

private theorem infiniteNamedBitCode (S : Finset ℕ) (i : ℕ) :
    (infiniteNamedBinaryCode S).testBit i = true ↔ i∈S := by
  rw [← Nat.mem_bitIndices]
  change i∈Nat.bitIndices (infiniteNamedBinaryInteger S) ↔ _
  rw [infiniteNamedBinaryIntegerBits]
  exact Finset.mem_sort _

theorem infiniteNamedBinaryCodeAddsByXor (x y : InfiniteNamedBinaryFinsupp) :
    infiniteNamedBinaryCode (x+y).support =
      (infiniteNamedBinaryCode x.support ^^^ infiniteNamedBinaryCode y.support) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have bit (w : InfiniteNamedBinaryFinsupp) :
      (infiniteNamedBinaryCode w.support).testBit i = decide (w i≠0) := by
    apply Bool.eq_iff_iff.mpr
    rw [infiniteNamedBitCode,Finsupp.mem_support_iff]
    simp
  rw [Nat.testBit_xor,bit,bit,bit]
  rw [Finsupp.add_apply]
  exact (by decide : ∀ a b : ZMod 2, decide (a+b≠0)=xor (decide (a≠0)) (decide (b≠0))) (x i) (y i)

theorem infiniteNamedBinaryDirectSumCountable : Countable infiniteNamedBinaryFiniteSupport :=
  (infiniteNamedBinaryFinsuppEquiv.symm.toEquiv.trans
    (infiniteNamedBinaryFinsuppAsFinset.trans infiniteNamedBinaryCode)).injective.countable

theorem infiniteNamedBinaryNoProductSumBijection :
    ¬ Nonempty (InfiniteNamedBinaryProduct ≃ infiniteNamedBinaryFiniteSupport) := by
  rintro ⟨e⟩
  let : Countable infiniteNamedBinaryFiniteSupport := infiniteNamedBinaryDirectSumCountable
  exact infiniteNamedBinaryProductNotCountable e.injective.countable

theorem infiniteNamedBinaryNoProductSumIso :
    ¬ Nonempty (InfiniteNamedBinaryProduct ≃+ infiniteNamedBinaryFiniteSupport) :=
  fun ⟨e⟩ => infiniteNamedBinaryNoProductSumBijection ⟨e.toEquiv⟩

def infiniteNamedBinaryCoordinate (i : ℕ) : InfiniteNamedBinaryProduct :=
  fun j => if i=j then 1 else 0

theorem infiniteNamedBinaryCoordinateHasFiniteSupport (i : ℕ) :
    infiniteNamedBinaryCoordinate i ∈ infiniteNamedBinaryFiniteSupport := by
  apply (Set.finite_singleton i).subset
  intro j hj
  change (if i=j then (1 : ZMod 2) else 0)≠0 at hj
  exact (by simpa using hj : i=j).symm

theorem infiniteNamedBinaryFiniteSum (x : InfiniteNamedBinaryFinsupp) :
    (fun i => x i) = ∑ i ∈ x.support, infiniteNamedBinaryCoordinate i := by
  classical
  funext j
  rw [Finset.sum_apply]
  by_cases h : j∈x.support
  · rw [Finset.sum_eq_single j]
    · have nonzero := Finsupp.mem_support_iff.mp h
      simpa [infiniteNamedBinaryCoordinate] using
        (by decide : ∀ a : ZMod 2, a≠0 → a=1) (x j) nonzero
    · intro i _ ne
      simp [infiniteNamedBinaryCoordinate,ne]
    · exact fun nh => False.elim (nh h)
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp h
    · intro i hi
      have ne : i≠j := fun e => h (e ▸ hi)
      simp [infiniteNamedBinaryCoordinate,ne]

theorem infiniteNamedBinaryGeneratedExactlyFiniteSupport :
    AddSubgroup.closure (Set.range infiniteNamedBinaryCoordinate) = infiniteNamedBinaryFiniteSupport := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact infiniteNamedBinaryCoordinateHasFiniteSupport i
  · intro x hx
    obtain ⟨a,ea⟩ := infiniteNamedBinaryFinsuppEquiv.surjective ⟨x,hx⟩
    have e : (fun i => a i)=x := congrArg Subtype.val ea
    rw [← e,infiniteNamedBinaryFiniteSum]
    exact (AddSubgroup.closure _).sum_mem fun i _ =>
      AddSubgroup.subset_closure ⟨i,rfl⟩

theorem infiniteNamedBinaryConstantOutsideSum :
    (fun _ : ℕ => (1 : ZMod 2)) ∉ infiniteNamedBinaryFiniteSupport := by
  intro h
  have all : infiniteNamedBinaryPlaces (fun _ => (1 : ZMod 2))=Set.univ := by
    ext i
    simp [infiniteNamedBinaryPlaces]
  change (infiniteNamedBinaryPlaces (fun _ => (1 : ZMod 2))).Finite at h
  rw [all] at h
  exact Set.infinite_univ h

theorem infiniteNamedFiniteCoordinatesProductCard (n : ℕ) :
    Nonempty ((Fin n →₀ ZMod 2) ≃+ (Fin n → ZMod 2)) ∧
      Nat.card (Fin n → ZMod 2)=2^n :=
  ⟨⟨Finsupp.addEquivFunOnFinite⟩,by simp⟩

theorem infiniteNamedBinaryQuotientInvisibleOnCoordinates :
    (∀ i, QuotientAddGroup.mk' infiniteNamedBinaryFiniteSupport (infiniteNamedBinaryCoordinate i)=0) ∧
    QuotientAddGroup.mk' infiniteNamedBinaryFiniteSupport ≠ 0 := by
  constructor
  · intro i
    exact (QuotientAddGroup.eq_zero_iff _).mpr (infiniteNamedBinaryCoordinateHasFiniteSupport i)
  · intro eq
    have q := congrArg (fun f : InfiniteNamedBinaryProduct →+ (_ ⧸ infiniteNamedBinaryFiniteSupport) =>
      f (fun _ : ℕ => (1 : ZMod 2))) eq
    exact infiniteNamedBinaryConstantOutsideSum ((QuotientAddGroup.eq_zero_iff _).mp q)

end NamedBinarySequenceOpening

end

section

section NamedFunctionAndSupportExamples

private abbrev InfiniteNamedS3 := Equiv.Perm (Fin 3)

def infiniteNamedTwoFunctionsToProduct :
    (Fin 2 → InfiniteNamedS3) ≃* InfiniteNamedS3 × InfiniteNamedS3 where
  toFun f := (f 0,f 1)
  invFun p := ![p.1,p.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem infiniteNamedTwoFunctionsCount :
    Nat.card (Fin 2 → InfiniteNamedS3)=36 := by
  have six : Nat.card InfiniteNamedS3=6 := Nat.card_eq_fintype_card.trans (by decide)
  rw [Nat.card_congr infiniteNamedTwoFunctionsToProduct.toEquiv,Nat.card_prod,six]

def infiniteNamedContinuousFunctions : AddSubgroup (ℝ → ℝ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_const
  add_mem' := fun hf hg => Continuous.add hf hg
  neg_mem' := fun hf => Continuous.neg hf

theorem infiniteNamedContinuousClosed (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    f+g ∈ infiniteNamedContinuousFunctions ∧ -f ∈ infiniteNamedContinuousFunctions :=
  ⟨hf.add hg,hf.neg⟩

theorem infiniteNamedEmptyFunctionsTrivial {G : Type*} [Group G] :
    Nat.card (Empty → G)=1 := Nat.card_unique

private def infiniteNamedIntVector : Fin 4 → ℤ := ![0,4,5,0]

theorem infiniteNamedIntVectorSupport :
    Function.support infiniteNamedIntVector=({1,2} : Set (Fin 4)) := by
  ext i
  exact (by decide : ∀ i : Fin 4, infiniteNamedIntVector i≠0 ↔ i=1 ∨ i=2) i

private def infiniteNamedPositiveRational (i : ℕ) : ℚˣ :=
  Units.mk0 (i+1 : ℚ) (by positivity)

def infiniteNamedRationalEvenCoordinates (i : ℕ) : ℚˣ :=
  if Even (i+1) then infiniteNamedPositiveRational i else 1

def infiniteNamedRationalSparseCoordinates (i : ℕ) : ℚˣ :=
  if i=2 then Units.mk0 (2 : ℚ) (by decide) else
  if i=4 then Units.mk0 (3 : ℚ) (by decide) else 1

theorem infiniteNamedRationalEvenSupport :
    Function.mulSupport infiniteNamedRationalEvenCoordinates = {i | Even (i+1)} := by
  ext i
  change infiniteNamedRationalEvenCoordinates i≠1 ↔ Even (i+1)
  unfold infiniteNamedRationalEvenCoordinates
  by_cases even : Even (i+1)
  · rw [ite_eq_left even]
    refine ⟨fun _ => even, fun _ e => ?_⟩
    have rational : (i+1 : ℚ)=1 := congrArg (fun x : ℚˣ => x.val) e
    have realNat : i+1=1 := by exact_mod_cast rational
    rw [realNat] at even
    exact (by decide : ¬ Even (1 : ℕ)) even
  · rw [ite_eq_right even]
    exact iff_of_false (fun h => h rfl) even

theorem infiniteNamedRationalEvenSupportInfinite :
    (Function.mulSupport infiniteNamedRationalEvenCoordinates).Infinite := by
  rw [infiniteNamedRationalEvenSupport]
  apply Set.Infinite.mono (s:=Set.range (fun n : ℕ => 2*n+1))
  · rintro _ ⟨n,rfl⟩
    exact ⟨n+1,by change 2*n+1+1=(n+1)+(n+1); omega⟩
  · exact Set.infinite_range_of_injective (fun a b h => by omega)

theorem infiniteNamedRationalSparseSupport :
    Function.mulSupport infiniteNamedRationalSparseCoordinates = ({2,4} : Set ℕ) := by
  ext i
  change infiniteNamedRationalSparseCoordinates i≠1 ↔ i=2 ∨ i=4
  by_cases h : i=2
  · subst i; decide
  · by_cases h' : i=4
    · subst i; decide
    · simp [infiniteNamedRationalSparseCoordinates,h,h']

theorem infiniteNamedRationalSparseInverse :
    Function.mulSupport (infiniteNamedRationalSparseCoordinates⁻¹) = ({2,4} : Set ℕ) ∧
    ((infiniteNamedRationalSparseCoordinates⁻¹) 2).val = (1/2 : ℚ) ∧
    ((infiniteNamedRationalSparseCoordinates⁻¹) 4).val = (1/3 : ℚ) := by
  refine ⟨?_,?_,?_⟩
  · rw [← infiniteNamedRationalSparseSupport]
    ext i
    change (infiniteNamedRationalSparseCoordinates i)⁻¹≠1 ↔ infiniteNamedRationalSparseCoordinates i≠1
    simp
  · change (2 : ℚ)⁻¹=1/2
    exact (one_div _).symm
  · change (3 : ℚ)⁻¹=1/3
    exact (one_div _).symm


theorem infiniteNamedRationalProductSupportAndPrefix :
    Function.mulSupport (infiniteNamedRationalEvenCoordinates*infiniteNamedRationalSparseCoordinates)
      = {i | Even (i+1)} ∪ ({2,4} : Set ℕ) ∧
    List.ofFn (fun j : Fin 8 =>
      ((infiniteNamedRationalEvenCoordinates*infiniteNamedRationalSparseCoordinates) j.val).val) =
        ([1,2,2,4,3,6,1,8] : List ℚ) := by
  refine ⟨?_,?_⟩
  · ext i
    change infiniteNamedRationalEvenCoordinates i * infiniteNamedRationalSparseCoordinates i≠1 ↔
      Even (i+1) ∨ (i=2 ∨ i=4)
    by_cases h : i=2
    · subst i
      have h' : ¬ Even (2+1 : ℕ) := by decide
      rw [infiniteNamedRationalEvenCoordinates,ite_eq_right h',one_mul]
      norm_num [infiniteNamedRationalSparseCoordinates, Units.ext_iff]
    · by_cases h' : i=4
      · subst i
        have h'' : ¬ Even (4+1 : ℕ) := by decide
        rw [infiniteNamedRationalEvenCoordinates,ite_eq_right h'',one_mul]
        norm_num [infiniteNamedRationalSparseCoordinates, Units.ext_iff]
      · have sparse : infiniteNamedRationalSparseCoordinates i=1 := by
          simp [infiniteNamedRationalSparseCoordinates,h,h']
        have even : infiniteNamedRationalEvenCoordinates i≠1 ↔ Even (i+1) :=
          Set.ext_iff.mp infiniteNamedRationalEvenSupport i
        simpa only [sparse,mul_one,h,h',or_false] using even
  · simp +decide [List.ofFn_succ, infiniteNamedRationalEvenCoordinates,
      infiniteNamedRationalSparseCoordinates,infiniteNamedPositiveRational,Pi.mul_apply]
    norm_num

noncomputable def infiniteNamedIntPowerSeries :
    (ℕ → ℤ) ≃+ PowerSeries ℤ where
  toFun := PowerSeries.mk
  invFun s := fun i => PowerSeries.coeff i s
  left_inv _ := funext (fun _ => PowerSeries.coeff_mk _ _)
  right_inv _ := PowerSeries.ext (fun i => PowerSeries.coeff_mk i _)
  map_add' _ _ := PowerSeries.ext (fun i => by simp)

noncomputable def infiniteNamedIntPolynomials : Polynomial ℤ ≃+ (ℕ →₀ ℤ) :=
  AddMonoidAlgebra.coeffAddEquiv

theorem infiniteNamedFormalSeriesPolynomialImage (c : ℕ → ℤ) :
    (∃ p : Polynomial ℤ, ∀ n, p.coeff n=PowerSeries.coeff n (infiniteNamedIntPowerSeries c)) ↔
      (Function.support c).Finite := by
  constructor
  · rintro ⟨p,hp⟩
    have equal : Function.support c=((infiniteNamedIntPolynomials p).support : Set ℕ) := by
      ext i
      change c i≠0 ↔ i∈(infiniteNamedIntPolynomials p).support
      rw [Finsupp.mem_support_iff]
      change c i≠0 ↔ p.coeff i≠0
      rw [hp,show PowerSeries.coeff i (infiniteNamedIntPowerSeries c)=c i from PowerSeries.coeff_mk _ _]
    rw [equal]
    exact (infiniteNamedIntPolynomials p).support.finite_toSet
  · intro finite
    classical
    let a := Finsupp.onFinset finite.toFinset c (fun _ h => finite.mem_toFinset.mpr h)
    refine ⟨infiniteNamedIntPolynomials.symm a,?_⟩
    intro n
    change a n=PowerSeries.coeff n (PowerSeries.mk c)
    rw [PowerSeries.coeff_mk]
    rfl

theorem infiniteNamedPolynomialsAndSeriesCardinalities :
    Countable (Polynomial ℤ) ∧ ¬ Countable (PowerSeries ℤ) := by
  refine ⟨infiniteNamedIntPolynomials.injective.countable,?_⟩
  intro cs
  let f (x : InfiniteNamedBinaryProduct) (i : ℕ) : ℤ := (x i).val
  have inj : Function.Injective f := by
    intro x y h
    funext i
    apply ZMod.val_injective 2
    have e := congrFun h i
    change ((x i).val : ℤ)=((y i).val : ℤ) at e
    exact_mod_cast e
  exact infiniteNamedBinaryProductNotCountable (infiniteNamedIntPowerSeries.injective.comp inj).countable

theorem infiniteNamedSquareIsNotCoordinatewiseForSeries :
    PowerSeries.coeff 2 ((PowerSeries.X : PowerSeries ℤ)^2) = 1 ∧
    ((PowerSeries.coeff 2 (PowerSeries.X : PowerSeries ℤ))^2) = 0 := by
  exact ⟨PowerSeries.coeff_X_pow_self 2,by rw [PowerSeries.coeff_X]; decide⟩

end NamedFunctionAndSupportExamples

end

section

section NamedFinitaryAndFalseExamples

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.MapsFromCyclic

def infiniteNamedMovedPoints (f : Equiv.Perm ℕ) : Set ℕ := {i | f i≠i}

def infiniteNamedFinitaryPermutations : Subgroup (Equiv.Perm ℕ) where
  carrier := {f | (infiniteNamedMovedPoints f).Finite}
  one_mem' := by change {i : ℕ | i≠i}.Finite; simp
  mul_mem' := by
    intro f g hf hg
    refine (hf.union hg).subset ?_
    intro i hi
    change f (g i)≠i at hi
    change f i≠i ∨ g i≠i
    by_contra! h
    exact hi (by rw [h.2,h.1])
  inv_mem' := by
    intro f hf
    refine hf.subset ?_
    intro i hi
    change f.symm i≠i at hi
    change f i≠i
    intro eq
    exact hi (f.injective ((f.apply_symm_apply i).trans eq.symm))

def infiniteNamedPrefixPermutations (n : ℕ) : Subgroup infiniteNamedFinitaryPermutations where
  carrier := {g | ∀ i≥n, g.val i=i}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg i hi
    change f.val (g.val i)=i
    rw [hg i hi,hf i hi]
  inv_mem' := by
    intro f hf i hi
    exact f.val.injective ((f.val.apply_symm_apply i).trans (hf i hi).symm)

theorem infiniteNamedFinitaryPermutationHasBound (g : infiniteNamedFinitaryPermutations) :
    ∃ n : ℕ, g ∈ infiniteNamedPrefixPermutations n := by
  classical
  let finite : (infiniteNamedMovedPoints g.val).Finite := g.property
  refine ⟨finite.toFinset.sup id + 1,?_⟩
  intro i hi
  by_contra h
  have inside : i ∈ finite.toFinset := finite.mem_toFinset.mpr h
  have le : i ≤ finite.toFinset.sup id := Finset.le_sup (f:=id) inside
  omega

theorem infiniteNamedPrefixFamilyGenerates :
    (⨆ n : ℕ, infiniteNamedPrefixPermutations n) = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨n,h⟩ := infiniteNamedFinitaryPermutationHasBound g
  exact le_iSup infiniteNamedPrefixPermutations n h

private def infiniteNamedFinitarySwap (a b : ℕ) : infiniteNamedFinitaryPermutations :=
  ⟨Equiv.swap a b,by
    apply ((Set.finite_singleton b).insert a).subset
    intro i hi
    change Equiv.swap a b i≠i at hi
    change i=a ∨ i=b
    by_contra! cases
    exact hi (Equiv.swap_apply_of_ne_of_ne cases.1 cases.2)⟩

private theorem infiniteNamedFirstSwapInPrefix (n : ℕ) (large : 2≤n) :
    infiniteNamedFinitarySwap 0 1 ∈ infiniteNamedPrefixPermutations n := by
  intro i hi
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

theorem infiniteNamedPrefixTwoContainedInThree :
    infiniteNamedPrefixPermutations 2 ≤ infiniteNamedPrefixPermutations 3 ∧
    infiniteNamedPrefixPermutations 2 ⊓
      (⨆ m : {m : ℕ // m≠2}, infiniteNamedPrefixPermutations m.val) =
        infiniteNamedPrefixPermutations 2 ∧ infiniteNamedPrefixPermutations 2≠⊥ := by
  have incl : infiniteNamedPrefixPermutations 2 ≤ infiniteNamedPrefixPermutations 3 :=
    fun _ h _ i => h _ (by omega)
  refine ⟨incl,inf_eq_left.mpr (incl.trans (le_iSup (fun m : {m : ℕ // m≠2} => infiniteNamedPrefixPermutations m.val) ⟨3,by decide⟩)),?_⟩
  intro e
  have member := infiniteNamedFirstSwapInPrefix 2 (by decide)
  rw [e,Subgroup.mem_bot] at member
  exact (by decide : (1 : ℕ)≠0)
    (congrArg (fun f : infiniteNamedFinitaryPermutations => f.val 0) member)

theorem infiniteNamedFinitaryPrefixesNotNormal (n : ℕ) (large : 2≤n) :
    ¬ (infiniteNamedPrefixPermutations n).Normal := by
  intro normal
  let a := infiniteNamedFinitarySwap 0 1
  let b := infiniteNamedFinitarySwap 1 n
  have conjugated :=
    normal.conj_mem a (infiniteNamedFirstSwapInPrefix n large) b n le_rfl
  change Equiv.swap 1 n (Equiv.swap 0 1 ((Equiv.swap 1 n).symm n))=n at conjugated
  have distinct : (1 : ℕ) ≠ n := by omega
  rw [Equiv.symm_swap,Equiv.swap_apply_right,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : ℕ)≠1) (by omega : (0 : ℕ)≠n)] at conjugated
  omega

theorem infiniteNamedNoncommutingReducedExpressions {G : Type*} [Group G]
    (H K : Subgroup G) [H.Normal] (h : H) (l : K) (hn : h.val≠1) (_ : l.val≠1) :
    ∃ h' : H, h'.val≠1 ∧ h.val*l.val=l.val*h'.val ∧
      (h'=h ↔ Commute h.val l.val) := by
  let h' : H := ⟨l.val⁻¹*h.val*l.val,
    by simpa only [inv_inv] using (inferInstance : H.Normal).conj_mem h.val h.property l.val⁻¹⟩
  have swap : h.val*l.val=l.val*h'.val := by
    change h.val*l.val=l.val*(l.val⁻¹*h.val*l.val)
    group
  have ne : h'.val≠1 := by
    intro e
    rw [e,mul_one] at swap
    exact hn (mul_right_cancel (swap.trans (one_mul _).symm))
  refine ⟨h',ne,swap,?_⟩
  constructor
  · intro e
    exact swap.trans (congrArg (fun z : H => l.val*z.val) e)
  · intro hcomm
    exact Subtype.ext (mul_left_cancel (swap.symm.trans hcomm.eq))

theorem infiniteNamedS3OrderFreeExpressions :
    automorphismsS3cycle*automorphismsS3t12=automorphismsS3t13 ∧
      automorphismsS3t12*automorphismsS3cycle⁻¹=automorphismsS3t13 ∧
      automorphismsS3cycle≠automorphismsS3cycle⁻¹ := by decide

private abbrev InfiniteNamedC (n : ℕ) := Multiplicative (ZMod n)
private def infiniteNamedCyclicGen (n : ℕ) : InfiniteNamedC n := Multiplicative.ofAdd 1

private theorem infiniteNamedCyclicGenOrder (n : ℕ) :
    orderOf (infiniteNamedCyclicGen n)=n :=
  (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one n)

private theorem infiniteNamedCyclicGenSpans (n : ℕ) [NeZero n] :
    Subgroup.zpowers (infiniteNamedCyclicGen n)=⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers,infiniteNamedCyclicGenOrder]
  exact (Nat.card_zmod n).symm

theorem infiniteNamedS3ObstructsCoproduct :
    (∃ f : InfiniteNamedC 3 →* InfiniteNamedS3, f (infiniteNamedCyclicGen 3)=automorphismsS3cycle) ∧
    (∃ f : InfiniteNamedC 2 →* InfiniteNamedS3, f (infiniteNamedCyclicGen 2)=automorphismsS3t12) ∧
    automorphismsS3cycle*automorphismsS3t12=automorphismsS3t13 ∧
    automorphismsS3t12*automorphismsS3cycle=automorphismsS3t23 ∧
    ¬ ∃ f : InfiniteNamedC 3 × InfiniteNamedC 2 →* InfiniteNamedS3,
      f (infiniteNamedCyclicGen 3,1)=automorphismsS3cycle ∧
      f (1,infiniteNamedCyclicGen 2)=automorphismsS3t12 := by
  have build (n : ℕ) [NeZero n] (y : InfiniteNamedS3) (kill : y^n=1) :
      ∃ f : InfiniteNamedC n →* InfiniteNamedS3, f (infiniteNamedCyclicGen n)=y := by
    let e := generatorImageEquiv (H:=InfiniteNamedS3) (infiniteNamedCyclicGen n) (infiniteNamedCyclicGenSpans n)
    have w : y ^ orderOf (infiniteNamedCyclicGen n)=1 := by rwa [infiniteNamedCyclicGenOrder]
    let q := e.symm ⟨y,w⟩
    exact ⟨q,congrArg Subtype.val (e.apply_symm_apply ⟨y,w⟩)⟩
  refine ⟨build 3 _ (by decide),build 2 _ (by decide),by decide,by decide,?_⟩
  rintro ⟨f,ha,hb⟩
  have eq :
      ((infiniteNamedCyclicGen 3,1) : InfiniteNamedC 3 × InfiniteNamedC 2) *
          (1,infiniteNamedCyclicGen 2) =
        (1,infiniteNamedCyclicGen 2) * (infiniteNamedCyclicGen 3,1) := by decide
  have consequence := congrArg f eq
  rw [map_mul,map_mul,ha,hb] at consequence
  exact (by decide : automorphismsS3cycle*automorphismsS3t12 ≠
    automorphismsS3t12*automorphismsS3cycle) consequence

theorem infiniteNamedCyclicCoproductObstruction :
    ¬ ∃ f : InfiniteNamedC 3 × InfiniteNamedC 2 →* InfiniteNamedS3,
      f (infiniteNamedCyclicGen 3,1)=automorphismsS3cycle ∧
      f (1,infiniteNamedCyclicGen 2)=automorphismsS3t12 := by
  rintro ⟨f,cycle,swap⟩
  have g : (Subgroup.closure ({automorphismsS3cycle,automorphismsS3t12} : Set InfiniteNamedS3))=⊤ := by
    let C := Subgroup.closure ({automorphismsS3cycle,automorphismsS3t12} : Set InfiniteNamedS3)
    have hc : automorphismsS3cycle∈C := Subgroup.subset_closure (Or.inl rfl)
    have hs : automorphismsS3t12∈C := Subgroup.subset_closure (Or.inr rfl)
    apply top_unique
    intro x _
    have options : x=1 ∨ x=automorphismsS3cycle ∨ x=automorphismsS3cycle^2 ∨
        x=automorphismsS3t12 ∨ x=automorphismsS3t12*automorphismsS3cycle ∨
        x=automorphismsS3t12*automorphismsS3cycle^2 :=
      (by decide : ∀ x : InfiniteNamedS3, x=1 ∨ x=automorphismsS3cycle ∨ x=automorphismsS3cycle^2 ∨
        x=automorphismsS3t12 ∨ x=automorphismsS3t12*automorphismsS3cycle ∨
        x=automorphismsS3t12*automorphismsS3cycle^2) x
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl
    · exact C.one_mem
    · exact hc
    · exact C.pow_mem hc _
    · exact hs
    · exact C.mul_mem hs hc
    · exact C.mul_mem hs (C.pow_mem hc _)
  have fSurj : Function.Surjective f := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← g]
    apply (Subgroup.closure_le _).mpr
    rintro _ (rfl|rfl)
    · exact ⟨_,cycle⟩
    · exact ⟨_,swap⟩
  let e : InfiniteNamedC 6 ≃* (InfiniteNamedC 3 × InfiniteNamedC 2) :=
    ((ZMod.chineseRemainder (m:=3) (n:=2) (by decide)).toAddEquiv.toMultiplicative).trans
      (MulEquiv.prodMultiplicative _ _)
  let : IsCyclic (InfiniteNamedC 3 × InfiniteNamedC 2) := e.isCyclic.mp inferInstance
  have cyclic : IsCyclic InfiniteNamedS3 := isCyclic_of_surjective f fSurj
  obtain ⟨x, order⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp cyclic
  rw [show Nat.card InfiniteNamedS3=6 from Nat.card_eq_fintype_card.trans (by decide)] at order
  rcases (by decide : ∀ x : InfiniteNamedS3, x^2=1 ∨ x^3=1) x with two|three
  · have d : 6 ∣ 2 := order ▸ orderOf_dvd_iff_pow_eq_one.mpr two
    exact (by decide : ¬ (6 : ℕ) ∣ 2) d
  · have d : 6 ∣ 3 := order ▸ orderOf_dvd_iff_pow_eq_one.mpr three
    exact (by decide : ¬ (6 : ℕ) ∣ 3) d

def infiniteNamedAllResidueGenerators : ∀ i : ℕ, ZMod (i+1) :=
  fun _ => 1

theorem infiniteNamedInfiniteOrderProductOfFiniteCoordinates :
    (∀ i : ℕ, ∀ x : ZMod (i+1), IsOfFinAddOrder x) ∧
      (∀ m : ℕ, 0 < m → m • infiniteNamedAllResidueGenerators≠0) ∧
      addOrderOf infiniteNamedAllResidueGenerators=0 := by
  have nonzero (m : ℕ) (pos : 0 < m) :
      m • infiniteNamedAllResidueGenerators≠0 := by
    intro eq
    have h := congrFun eq m
    change m • (1 : ZMod (m+1))=0 at h
    rw [nsmul_eq_mul,mul_one] at h
    exact (by omega : m≠0) (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h) (by omega))
  exact ⟨fun _ x => isOfFinAddOrder_of_finite x,nonzero,addOrderOf_eq_zero_iff'.mpr nonzero⟩

end NamedFinitaryAndFalseExamples

end

section

section NamedRootsOfUnity

open Arche.Lessons.Products.ChineseRemainder
open Arche.Lessons.Homomorphisms.FirstIsomorphism
open scoped BigOperators DirectSum

abbrev InfiniteNamedPrimes := {p : ℕ // p.Prime}

private theorem infiniteNamedEnlargePrimePower {A : Type*} [Group A] (p : ℕ)
    (x : A) {a b : ℕ} (h : a≤b) (hx : x^(p^a)=1) : x^(p^b)=1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans (pow_dvd_pow p h))

def infiniteNamedPrimePart {A : Type*} [CommGroup A] (p : InfiniteNamedPrimes) :
    Subgroup (CommGroup.torsion A) where
  carrier := {x | ∃ a : ℕ, x^(p.val^a)=1}
  one_mem' := ⟨0,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rw [mul_pow,infiniteNamedEnlargePrimePower p.val x (le_max_left a b) ha,
      infiniteNamedEnlargePrimePower p.val y (le_max_right a b) hb,one_mul]
  inv_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨a,by rw [inv_pow,ha,inv_one]⟩

theorem infiniteNamedPrimePartOrders {A : Type*} [CommGroup A]
    (p : InfiniteNamedPrimes) (x : CommGroup.torsion A) :
    x∈infiniteNamedPrimePart p ↔ ∃ a : ℕ, orderOf x=p.val^a := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,h⟩ := (Nat.dvd_prime_pow p.property).mp (orderOf_dvd_iff_pow_eq_one.mpr ha)
    exact ⟨b,h⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,ha ▸ pow_orderOf_eq_one x⟩

private def infiniteNamedCoprimeKilled {A : Type*} [CommGroup A] (p : ℕ) :
    Subgroup (CommGroup.torsion A) where
  carrier := {x | ∃ m : ℕ, m.Coprime p ∧ x^m=1}
  one_mem' := ⟨1,Nat.coprime_one_left p,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,ha.mul_left hb,?_⟩
    rw [mul_pow,pow_mul,hx,one_pow,Nat.mul_comm a b,pow_mul,hy,one_pow,one_mul]
  inv_mem' := by
    rintro x ⟨a,ha,hx⟩
    exact ⟨a,ha,by rw [inv_pow,hx,inv_one]⟩

private theorem infiniteNamedPrimePartDisjointCoprimeKilled {A : Type*} [CommGroup A]
    (q : InfiniteNamedPrimes) :
    Disjoint (infiniteNamedPrimePart (A:=A) q) (infiniteNamedCoprimeKilled q.val) := by
  apply disjoint_iff_inf_le.mpr
  intro x hx
  obtain ⟨a,hx₁⟩ := hx.1
  obtain ⟨m,co,hx₂⟩ := hx.2
  have d := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hx₂)
    (orderOf_dvd_iff_pow_eq_one.mpr hx₁)
  rw [(co.pow_right a).gcd_eq_one] at d
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.dvd_one.mp d))

private theorem infiniteNamedDistinctPrimePartKilled {A : Type*} [CommGroup A]
    (p q : InfiniteNamedPrimes) (different : p≠q) :
    infiniteNamedPrimePart (A:=A) p ≤ infiniteNamedCoprimeKilled q.val := by
  intro x hx
  obtain ⟨a,kills⟩ := hx
  have ne : p.val≠q.val := fun e => different (Subtype.ext e)
  exact ⟨p.val^a, ((Nat.coprime_primes p.property q.property).mpr ne).pow_left a,kills⟩

theorem infiniteNamedPrimePartsFiniteIndependence {A : Type*} [CommGroup A]
    (F : Finset InfiniteNamedPrimes) (q : InfiniteNamedPrimes) (outside : q∉F) :
    infiniteNamedPrimePart (A:=A) q ⊓ (⨆ p : F, infiniteNamedPrimePart p.val)=⊥ := by
  have coprime : (⨆ p : F, infiniteNamedPrimePart (A:=A) p.val) ≤
      infiniteNamedCoprimeKilled q.val := by
    apply iSup_le
    intro p
    exact infiniteNamedDistinctPrimePartKilled p.val q (fun e => outside (e ▸ p.property))
  exact ((infiniteNamedPrimePartDisjointCoprimeKilled q).mono_right coprime).eq_bot

theorem infiniteNamedPrimePartsIndependent {A : Type*} [CommGroup A] :
    iSupIndep (fun q : InfiniteNamedPrimes => infiniteNamedPrimePart (A:=A) q) := by
  apply iSupIndep_def.mpr
  intro q
  exact (infiniteNamedPrimePartDisjointCoprimeKilled q).mono_right
    (iSup_le fun p => iSup_le fun h => infiniteNamedDistinctPrimePartKilled p q h)

theorem infiniteNamedPrimePartsNormal {A : Type*} [CommGroup A] (p : InfiniteNamedPrimes) :
    (infiniteNamedPrimePart (A:=A) p).Normal := inferInstance

private theorem infiniteNamedSingleCyclicCoordinateKilled {ι : Type*} [DecidableEq ι]
    (d : ι → ℕ) (u : ∀ i, ZMod (d i)) (i : ι) :
    (Multiplicative.ofAdd (Pi.single (M:=fun k => ZMod (d k)) i (u i))) ^ (d i) =
      (1 : Multiplicative (∀ i, ZMod (d i))) := by
  apply Multiplicative.toAdd.injective
  change (d i) • Pi.single (M:=fun k => ZMod (d k)) i (u i) = 0
  funext j
  by_cases eq : j=i
  · subst j
    rw [Pi.smul_apply,Pi.single_eq_same,nsmul_eq_mul,ZMod.natCast_self,zero_mul,Pi.zero_apply]
  · rw [Pi.smul_apply,Pi.single_eq_of_ne eq,Pi.zero_apply,nsmul_zero]

private theorem infiniteNamedSingleCyclicProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (u : ∀ i, ZMod (d i)) :
    (∏ i : ι, Multiplicative.ofAdd (Pi.single (M:=fun k => ZMod (d k)) i (u i))) =
      (Multiplicative.ofAdd u : Multiplicative (∀ i, ZMod (d i))) := by
  apply Multiplicative.toAdd.injective
  change (∑ i : ι, Pi.single (M:=fun k => ZMod (d k)) i (u i))=u
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j,Pi.single_eq_same]
  · intro i _ ne
    exact Pi.single_eq_of_ne ne.symm _
  · simp

theorem infiniteNamedRootPrimeComponentsByCRT {A : Type*} [CommGroup A] (x : CommGroup.torsion A) :
    ∃ ys : (orderOf x).primeFactors → CommGroup.torsion A,
      (∀ i, ys i ∈ infiniteNamedPrimePart ⟨i.val,Nat.prime_of_mem_primeFactors i.property⟩) ∧
      (∏ i, ys i)=x ∧ ∀ i, ys i∈Subgroup.zpowers x := by
  let n := orderOf x
  have finite : IsOfFinOrder x :=
    (Subtype.val_injective.isOfFinOrder_iff (f:=(CommGroup.torsion A).subtype)).mp x.property
  have hn : n≠0 := (orderOf_pos_iff.mpr finite).ne'
  let F := n.primeFactors
  let d (i : F) := i.val ^ n.factorization i.val
  have product : (∏ i : F, d i)=n := by
    change (∏ i : F, i.val ^ n.factorization i.val)=n
    calc
      _ = ∏ j ∈ F, j ^ n.factorization j :=
        Finset.prod_coe_sort F (fun j => j ^ n.factorization j)
      _ = n := by
        change (∏ j ∈ n.factorization.support, j ^ n.factorization j)=n
        exact Nat.prod_factorization_pow_eq_self hn
  have gen : ∀ z : Subgroup.zpowers x, z∈Subgroup.zpowers (generatorInCyclicSubgroup x) := by
    intro z
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp z.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,Subtype.ext hk⟩
  let e := zmodMulEquivOfGenerator gen ((Nat.card_zpowers x).trans product.symm)
  have pd (i : F) : Nat.Prime i.val := Nat.prime_of_mem_primeFactors i.property
  have distinct : Function.Injective (fun i : F => i.val) := Subtype.val_injective
  let crt := (finiteReductionEquiv d (fun i => pow_pos (pd i).pos _)
    (distinctPrimePowersArePairwiseCoprime (fun i : F => i.val) (fun i => n.factorization i.val) pd distinct)).toMultiplicative
  let intoCyclic := crt.symm.trans e
  let u := intoCyclic.symm (generatorInCyclicSubgroup x)
  let coord (i : F) := Multiplicative.ofAdd (Pi.single (M:=fun k => ZMod (d k)) i (u.toAdd i))
  let ys (i : F) := (intoCyclic (coord i)).val
  have mapsPower (i : F) : ys i^(d i)=1 := by
    have kill : (coord i)^(d i)=1 := infiniteNamedSingleCyclicCoordinateKilled d u.toAdd i
    exact congrArg Subtype.val (by rw [← map_pow,kill,map_one] :
      (intoCyclic (coord i))^(d i)=1)
  have calcEq : (∏ i, ys i)=x := by
    change (∏ i : F, (intoCyclic (coord i)).val)=x
    change (∏ i : F, (Subgroup.zpowers x).subtype (intoCyclic (coord i)))=x
    rw [← map_prod, ← map_prod, show (∏ i : F, coord i)=u from infiniteNamedSingleCyclicProduct u.toAdd,
      intoCyclic.apply_symm_apply]
    rfl
  exact ⟨ys,fun i => ⟨n.factorization i.val,mapsPower i⟩,calcEq,
    fun i => (intoCyclic (coord i)).property⟩

theorem infiniteNamedRootPrimePartsGenerate {A : Type*} [CommGroup A] :
    (⨆ p : InfiniteNamedPrimes, infiniteNamedPrimePart (A:=A) p)=⊤ := by
  apply top_unique
  intro x _
  obtain ⟨ys,parts,prod,_⟩ := infiniteNamedRootPrimeComponentsByCRT x
  rw [← prod]
  exact (⨆ p : InfiniteNamedPrimes, infiniteNamedPrimePart p).prod_mem (fun i _ =>
    le_iSup (fun p => infiniteNamedPrimePart p) ⟨i.val,Nat.prime_of_mem_primeFactors i.property⟩ (parts i))

abbrev InfiniteNamedComplexRoots := CommGroup.torsion ℂˣ

noncomputable def infiniteNamedRationalResiduesAsRoots :
    AddCircle (1 : ℚ) ≃+ Additive InfiniteNamedComplexRoots :=
  firstIsoExercise17CircleTorsionIsQModZ.trans firstIsoExercise17SameTorsion.toAdditive

abbrev InfiniteNamedAdditivePrimePart {A : Type*} [CommGroup A] (p : InfiniteNamedPrimes) :
    AddSubgroup (Additive (CommGroup.torsion A)) :=
  (infiniteNamedPrimePart (A:=A) p).toAddSubgroup

noncomputable def infiniteNamedRootPartsDirectSum {A : Type*} [CommGroup A] :
    (⨁ p : InfiniteNamedPrimes, InfiniteNamedAdditivePrimePart (A:=A) p) ≃+
      Additive (CommGroup.torsion A) := by
  classical
  let parts (p : InfiniteNamedPrimes) := InfiniteNamedAdditivePrimePart (A:=A) p
  let f := DirectSum.coeAddMonoidHom parts
  have independent : iSupIndep parts :=
    (infiniteNamedPrimePartsIndependent (A:=A)).map_orderIso Subgroup.toAddSubgroup
  have span : (⨆ p, parts p)=⊤ := by
    change (⨆ p, Subgroup.toAddSubgroup (infiniteNamedPrimePart p))=⊤
    rw [← OrderIso.map_iSup,infiniteNamedRootPrimePartsGenerate,OrderIso.map_top]
  have onto : Function.Surjective f := by
    apply AddMonoidHom.range_eq_top.mp
    apply top_unique
    rw [← span]
    apply iSup_le
    intro p x hx
    apply AddMonoidHom.mem_range.mpr
    refine ⟨DirectSum.of (fun i => parts i) p ⟨x,hx⟩,?_⟩
    exact DirectSum.coeAddMonoidHom_of parts p ⟨x,hx⟩
  exact AddEquiv.ofBijective f ⟨independent.dfinsuppSumAddHom_injective,onto⟩

noncomputable def infiniteNamedRationalResiduesPrimeParts :
    AddCircle (1 : ℚ) ≃+ ⨁ p : InfiniteNamedPrimes, InfiniteNamedAdditivePrimePart (A:=ℂˣ) p :=
  infiniteNamedRationalResiduesAsRoots.trans infiniteNamedRootPartsDirectSum.symm

private noncomputable def infiniteNamedRootAtAngle (q : ℚ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ))

theorem infiniteNamedTwelveRootProduct :
    infiniteNamedRootAtAngle (1/12) =
      infiniteNamedRootAtAngle (3/4) * infiniteNamedRootAtAngle (1/3) ∧
    orderOf (infiniteNamedRootAtAngle (3/4))=4 ∧
    orderOf (infiniteNamedRootAtAngle (1/3))=3 := by
  refine ⟨?_,?_,?_⟩
  · unfold infiniteNamedRootAtAngle
    rw [← Complex.exp_add]
    have angles : 2*(Real.pi : ℂ)*Complex.I*((3/4 : ℚ) : ℂ) +
        2*(Real.pi : ℂ)*Complex.I*((1/3 : ℚ) : ℂ) =
        2*(Real.pi : ℂ)*Complex.I*((1/12 : ℚ) : ℂ) + 2*(Real.pi : ℂ)*Complex.I := by
      push_cast
      ring
    rw [angles,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  · apply IsPrimitiveRoot.iff_orderOf.mp
    have root := Complex.isPrimitiveRoot_exp_of_coprime 3 4 (by decide) (by decide)
    simpa [infiniteNamedRootAtAngle, Rat.cast_div] using root
  · apply IsPrimitiveRoot.iff_orderOf.mp
    have root := Complex.isPrimitiveRoot_exp_of_coprime 1 3 (by decide) (by decide)
    simpa [infiniteNamedRootAtAngle, Rat.cast_div] using root

end NamedRootsOfUnity

end

section

section NamedSupportLinks

theorem infiniteNamedFunctionsOfFiniteSupportAreSum {G X : Type*} [Group G] (f : X → G) :
    f∈finiteSupportSubgroup (fun _ : X => G) ↔ (Function.mulSupport f).Finite :=
  Iff.rfl

theorem infiniteNamedRationalSupportMembership :
    infiniteNamedRationalEvenCoordinates ∉ finiteSupportSubgroup (fun _ : ℕ => ℚˣ) ∧
    infiniteNamedRationalSparseCoordinates ∈ finiteSupportSubgroup (fun _ : ℕ => ℚˣ) ∧
    infiniteNamedRationalSparseCoordinates⁻¹ ∈ finiteSupportSubgroup (fun _ : ℕ => ℚˣ) := by
  refine ⟨infiniteNamedRationalEvenSupportInfinite,?_⟩
  have sparse : infiniteNamedRationalSparseCoordinates ∈ finiteSupportSubgroup (fun _ : ℕ => ℚˣ) := by
    rw [infiniteNamedFunctionsOfFiniteSupportAreSum,infiniteNamedRationalSparseSupport]
    exact (Set.finite_singleton _).insert _
  exact ⟨sparse,(finiteSupportSubgroup _).inv_mem sparse⟩

theorem infiniteNamedSquareIsNotCoordinatewiseForPolynomials :
    ((Polynomial.X : Polynomial ℤ)^2).coeff 2 = 1 ∧
      ((Polynomial.X : Polynomial ℤ).coeff 2)^2=0 := by
  constructor
  · simp
  · norm_num [Polynomial.coeff_X]

end NamedSupportLinks

end

section

section FiniteSupportExercises

def InfiniteExerciseEventuallyZero (G : ℕ → Type*) [∀ n, Zero (G n)] :=
  {x : ∀ n, G n // ∃ N : ℕ, ∀ n>N, x n=0}

variable (G : ℕ → Type*) [∀ n, AddCommGroup (G n)]

theorem infiniteEx01FiniteSupportIffBounded (x : ∀ n, G n) :
    Set.Finite {n | x n≠0} ↔ ∃ N : ℕ, ∀ n>N, x n=0 := by
  constructor
  · intro h
    obtain ⟨N,hN⟩ := h.bddAbove
    refine ⟨N,fun n hn => ?_⟩
    by_contra nz
    exact (not_le_of_gt hn) (hN nz)
  · rintro ⟨N,hN⟩
    apply (Set.finite_lt_nat (N+1)).subset
    intro n hn
    by_contra notLt
    exact hn (hN n (by simpa only [Set.mem_ofPred_eq,not_lt,Nat.succ_le_iff] using notLt))

private def infEx01Zero : InfiniteExerciseEventuallyZero G :=
  ⟨fun _ => 0,⟨0,fun _ _ => rfl⟩⟩

private def infEx01Add (x y : InfiniteExerciseEventuallyZero G) : InfiniteExerciseEventuallyZero G := by
  refine ⟨fun n => x.val n + y.val n,?_⟩
  obtain ⟨N,hN⟩ := x.property
  obtain ⟨M,hM⟩ := y.property
  refine ⟨max N M,fun n hn => ?_⟩
  change x.val n + y.val n = 0
  rw [hN n ((le_max_left _ _).trans_lt hn),hM n ((le_max_right _ _).trans_lt hn),zero_add]

private def infEx01Neg (x : InfiniteExerciseEventuallyZero G) : InfiniteExerciseEventuallyZero G := by
  refine ⟨fun n => -x.val n,?_⟩
  obtain ⟨N,hN⟩ := x.property
  exact ⟨N,fun n hn => neg_eq_zero.mpr (hN n hn)⟩

private instance infEx01ZeroInst : Zero (InfiniteExerciseEventuallyZero G) := ⟨infEx01Zero G⟩
private instance infEx01AddInst : Add (InfiniteExerciseEventuallyZero G) := ⟨infEx01Add G⟩
private instance infEx01NegInst : Neg (InfiniteExerciseEventuallyZero G) := ⟨infEx01Neg G⟩

instance infiniteEx01CoordinatewiseAbelianGroup : AddCommGroup (InfiniteExerciseEventuallyZero G) where
  __ := AddGroup.ofLeftAxioms (G := InfiniteExerciseEventuallyZero G)
    (fun x y z => Subtype.ext (funext fun n => add_assoc (x.val n) (y.val n) (z.val n)))
    (fun x => Subtype.ext (funext fun n => zero_add (x.val n)))
    (fun x => Subtype.ext (funext fun n => neg_add_cancel (x.val n)))
  add_comm x y := Subtype.ext (funext fun n => by
    change x.val n + y.val n = y.val n + x.val n
    exact add_comm _ _)

theorem infiniteEx01NegationKeepsSupport (x : InfiniteExerciseEventuallyZero G) :
    {n | (-x).val n≠0} = {n | x.val n≠0} := by
  ext n
  change (-x.val n ≠ 0) ↔ x.val n ≠ 0
  exact not_congr neg_eq_zero

section ArbitraryFamilies

variable {ι : Type*} (A : ι → Type*) [∀ i, Group (A i)]

private def infExMulSupport (f : ∀ i, A i) : Set ι := {i | f i≠1}

theorem infiniteEx02SupportOfIdentity :
    infExMulSupport A (1 : ∀ i, A i) = ∅ := by
  ext i
  simp [infExMulSupport]

theorem infiniteEx02SupportProductSubset (f g : ∀ i, A i) :
    infExMulSupport A (f*g) ⊆ infExMulSupport A f ∪ infExMulSupport A g := by
  intro i hi
  by_contra hout
  have fn : f i=1 := not_ne_iff.mp (fun h => hout (Or.inl h))
  have gn : g i=1 := not_ne_iff.mp (fun h => hout (Or.inr h))
  exact hi (by change f i*g i=1; rw [fn,gn,mul_one])

theorem infiniteEx02SupportInverse (f : ∀ i, A i) :
    infExMulSupport A f⁻¹ = infExMulSupport A f := by
  ext i
  exact not_congr inv_eq_one

def infiniteEx02FiniteSupportBySubgroupTest : Subgroup (∀ i, A i) where
  carrier := {f | (infExMulSupport A f).Finite}
  one_mem' := by
    change (infExMulSupport A (1 : ∀ i, A i)).Finite
    rw [infiniteEx02SupportOfIdentity]
    exact Set.finite_empty
  mul_mem' {f g} hf hg := (hf.union hg).subset (infiniteEx02SupportProductSubset A f g)
  inv_mem' {f} hf := by
    change (infExMulSupport A f⁻¹).Finite
    rw [infiniteEx02SupportInverse]
    exact hf

end ArbitraryFamilies

theorem infiniteEx02BareSupportDependsOnBasepoint :
    (Set.Finite {n : ℕ | (fun _ : ℕ => false) n ≠ false}) ∧
      ¬ (Set.Finite {n : ℕ | (fun _ : ℕ => false) n ≠ true}) := by simp [Set.infinite_univ]

end FiniteSupportExercises

end

section

section InfinitelyManyResidueCoordinates

abbrev InfiniteExercisePositivePlace := {n : ℕ // 0 < n}
abbrev InfiniteExerciseResidueProduct := ∀ n : InfiniteExercisePositivePlace, ZMod n.val

private abbrev IpExPlace := InfiniteExercisePositivePlace
private abbrev IpExResidues := InfiniteExerciseResidueProduct

def infiniteEx04ThreeCoordinates (n : IpExPlace) : ZMod n.val :=
  if n.val∈({2,3,4} : Finset ℕ) then 1 else 0

def infiniteEx04EvenHalves (n : IpExPlace) : ZMod n.val :=
  if Even n.val then (n.val / 2 : ℕ) else 0

def infiniteEx04AllOnesAfterFirst (n : IpExPlace) : ZMod n.val :=
  if 2 ≤ n.val then 1 else 0

theorem infiniteEx04ThreeCoordinateSupport :
    {n : IpExPlace | infiniteEx04ThreeCoordinates n≠0} =
      {n : IpExPlace | n.val∈({2,3,4} : Finset ℕ)} := by
  ext n
  by_cases h : n.val∈({2,3,4} : Finset ℕ)
  · have gt : 1<n.val := by simp only [Finset.mem_insert,Finset.mem_singleton] at h; omega
    let : Fact (1<n.val) := ⟨gt⟩
    change infiniteEx04ThreeCoordinates n≠0 ↔ _
    rw [infiniteEx04ThreeCoordinates,ite_eq_left h]
    exact ⟨fun _ => h,fun _ => one_ne_zero⟩
  · change infiniteEx04ThreeCoordinates n≠0 ↔ _
    rw [infiniteEx04ThreeCoordinates,ite_eq_right h]
    change (0 : ZMod n.val)≠0 ↔ n.val∈({2,3,4} : Finset ℕ)
    simp [h]

theorem infiniteEx04ThreeCoordinateFinite :
    Set.Finite {n : IpExPlace | infiniteEx04ThreeCoordinates n≠0} := by
  rw [infiniteEx04ThreeCoordinateSupport]
  apply ((Set.finite_lt_nat 5).preimage Subtype.val_injective.injOn).subset
  intro n hn
  change n.val<5
  change n.val∈({2,3,4} : Finset ℕ) at hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hn
  omega

private theorem ipExNsmulOnOne (m n : ℕ) :
    m • (1 : ZMod n)=0 ↔ n ∣ m := by
  rw [Nat.smul_one_eq_cast,ZMod.natCast_eq_zero_iff]

theorem infiniteEx04ThreeCoordinatesAnnihilator (m : ℕ) :
    m • infiniteEx04ThreeCoordinates = 0 ↔ 12 ∣ m := by
  constructor
  · intro h
    have d₂ : 2 ∣ m := (ipExNsmulOnOne m 2).mp (congrFun h ⟨2,by decide⟩)
    have d₃ : 3 ∣ m := (ipExNsmulOnOne m 3).mp (congrFun h ⟨3,by decide⟩)
    have d₄ : 4 ∣ m := (ipExNsmulOnOne m 4).mp (congrFun h ⟨4,by decide⟩)
    exact Nat.lcm_dvd (Nat.lcm_dvd d₂ d₃) (d₄ : 4 ∣ m)
  · intro h
    funext n
    change m • infiniteEx04ThreeCoordinates n = 0
    by_cases q : n.val∈({2,3,4} : Finset ℕ)
    · rw [infiniteEx04ThreeCoordinates,ite_eq_left q]
      apply (ipExNsmulOnOne m n.val).mpr
      simp only [Finset.mem_insert,Finset.mem_singleton] at q
      rcases q with q|q|q
      · exact q.symm ▸ (by decide : 2 ∣ 12).trans h
      · exact q.symm ▸ (by decide : 3 ∣ 12).trans h
      · exact q.symm ▸ (by decide : 4 ∣ 12).trans h
    · rw [infiniteEx04ThreeCoordinates,ite_eq_right q,nsmul_zero]

theorem infiniteEx04ThreeCoordinatesOrder : addOrderOf infiniteEx04ThreeCoordinates=12 := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((infiniteEx04ThreeCoordinatesAnnihilator 12).mpr dvd_rfl)
  · exact (infiniteEx04ThreeCoordinatesAnnihilator _).mp (addOrderOf_nsmul_eq_zero _)

private theorem ipExHalfOfPositiveEven (n : IpExPlace) (even : Even n.val) :
    (n.val/2 : ℕ) ≠ 0 ∧ n.val/2<n.val ∧ 2*(n.val/2)=n.val := by
  have eq := even
  obtain ⟨k,hk⟩ := eq
  have hp := n.property
  omega

theorem infiniteEx04EvenHalvesSupport :
    {n : IpExPlace | infiniteEx04EvenHalves n≠0} = {n : IpExPlace | Even n.val} := by
  ext n
  by_cases e : Even n.val
  · change infiniteEx04EvenHalves n≠0 ↔ Even n.val
    rw [infiniteEx04EvenHalves,ite_eq_left e]
    obtain ⟨notZero,smaller,_⟩ := ipExHalfOfPositiveEven n e
    refine ⟨fun _ => e,fun _ h => ?_⟩
    exact (not_le_of_gt smaller) (Nat.le_of_dvd (Nat.pos_of_ne_zero notZero)
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  · change infiniteEx04EvenHalves n≠0 ↔ Even n.val
    rw [infiniteEx04EvenHalves,ite_eq_right e]
    simp [e]

theorem infiniteEx04EvenHalvesInfinite :
    Set.Infinite {n : IpExPlace | infiniteEx04EvenHalves n≠0} := by
  rw [infiniteEx04EvenHalvesSupport]
  let f (k : ℕ) : IpExPlace := ⟨2*(k+1),by omega⟩
  apply Set.infinite_of_injective_forall_mem (f:=f)
  · intro x y he
    have v := congrArg Subtype.val he
    change 2*(x+1)=2*(y+1) at v
    omega
  · intro k
    exact ⟨k+1,by change 2*(k+1)=(k+1)+(k+1); omega⟩

theorem infiniteEx04EvenHalvesOrder : addOrderOf infiniteEx04EvenHalves=2 := by
  have kills : 2 • infiniteEx04EvenHalves = 0 := by
    funext n
    change 2 • infiniteEx04EvenHalves n = 0
    by_cases e : Even n.val
    · rw [infiniteEx04EvenHalves,ite_eq_left e,nsmul_eq_mul,← Nat.cast_mul,
        (ipExHalfOfPositiveEven n e).2.2,ZMod.natCast_self]
    · rw [infiniteEx04EvenHalves,ite_eq_right e,nsmul_zero]
  have nonzero : infiniteEx04EvenHalves ≠ 0 := by
    intro eq
    have coord := congrFun eq (⟨2,by decide⟩ : IpExPlace)
    change infiniteEx04EvenHalves (⟨2,by decide⟩ : IpExPlace) = (0 : ZMod 2) at coord
    rw [infiniteEx04EvenHalves,ite_eq_left (by decide : Even (2 : ℕ))] at coord
    exact (by decide : ((2 / 2 : ℕ) : ZMod 2)≠0) coord
  have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr kills
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp div).resolve_left
    (fun h => nonzero (AddMonoid.addOrderOf_eq_one_iff.mp h))

theorem infiniteEx04TailOnesSupport :
    {n : IpExPlace | infiniteEx04AllOnesAfterFirst n≠0} = {n : IpExPlace | 2≤n.val} := by
  ext n
  by_cases h : 2≤n.val
  · let : Fact (1<n.val) := ⟨h⟩
    change infiniteEx04AllOnesAfterFirst n≠0 ↔ 2≤n.val
    rw [infiniteEx04AllOnesAfterFirst,ite_eq_left h]
    exact ⟨fun _ => h,fun _ => one_ne_zero⟩
  · change infiniteEx04AllOnesAfterFirst n≠0 ↔ 2≤n.val
    rw [infiniteEx04AllOnesAfterFirst,ite_eq_right h]
    simp [h]

theorem infiniteEx04TailOnesInfinite :
    Set.Infinite {n : IpExPlace | infiniteEx04AllOnesAfterFirst n≠0} := by
  rw [infiniteEx04TailOnesSupport]
  let f (k : ℕ) : IpExPlace := ⟨k+2,by omega⟩
  apply Set.infinite_of_injective_forall_mem (f:=f)
  · intro x y he
    have v := congrArg Subtype.val he
    change x+2=y+2 at v
    omega
  · exact fun k => by change 2≤k+2; omega

theorem infiniteEx04TailOnesNoPositiveAnnihilator (m : ℕ) (positive : 0 < m) :
    m • infiniteEx04AllOnesAfterFirst ≠ 0 := by
  intro zero
  have coord := congrFun zero (⟨m+1,by omega⟩ : IpExPlace)
  change m • infiniteEx04AllOnesAfterFirst ⟨m+1,by omega⟩ = 0 at coord
  rw [infiniteEx04AllOnesAfterFirst,ite_eq_left (by change 2 ≤ m + 1; omega)] at coord
  have div := (ipExNsmulOnOne m (m+1)).mp coord
  exact (not_le_of_gt (Nat.lt_succ_self m)) (Nat.le_of_dvd positive div)

theorem infiniteEx04TailOnesInfiniteOrder : addOrderOf infiniteEx04AllOnesAfterFirst=0 := by
  by_contra he
  exact infiniteEx04TailOnesNoPositiveAnnihilator _ (Nat.pos_of_ne_zero he) (addOrderOf_nsmul_eq_zero _)

end InfinitelyManyResidueCoordinates

end

section

section DistinctIndexWords

variable {ι : Type*} {A : Type*} [Group A] (H : ι → Subgroup A)

abbrev InfiniteExerciseLabeledFactor := Σ i : ι, H i

private abbrev IpExFactor := InfiniteExerciseLabeledFactor H

private def ipExFactorValue (x : IpExFactor H) : A := x.2.val

def infiniteEx03WordIndices (w : List (IpExFactor H)) : List ι := w.map Sigma.fst

def infiniteEx03WordValue (w : List (IpExFactor H)) : A := (w.map (ipExFactorValue H)).prod

private def ipExCombineSame (x y : IpExFactor H) (eq : x.1=y.1) : IpExFactor H :=
  ⟨x.1,x.2 * (eq.symm ▸ y.2)⟩

private theorem ipExCombineSameValue (x y : IpExFactor H) (eq : x.1=y.1) :
    ipExFactorValue H (ipExCombineSame H x y eq)=ipExFactorValue H x*ipExFactorValue H y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  change i=j at eq
  subst j
  rfl

private def ipExMergeLast [DecidableEq ι] (y : IpExFactor H) : List (IpExFactor H) → List (IpExFactor H)
  | [] => [y]
  | x::xs => if eq : x.1=y.1 then ipExCombineSame H x y eq :: xs else x :: ipExMergeLast y xs

private theorem ipExMergeLastIndices [DecidableEq ι]
    (y : IpExFactor H) (xs : List (IpExFactor H)) (j : ι) :
    j ∈ infiniteEx03WordIndices H (ipExMergeLast H y xs) ↔
      j ∈ infiniteEx03WordIndices H xs ∨ j=y.1 := by
  induction xs with
  | nil => simp [ipExMergeLast,infiniteEx03WordIndices]
  | cons x xs ih =>
      by_cases h : x.1=y.1
      · simp only [ipExMergeLast,dite_eq_left h,infiniteEx03WordIndices,List.map_cons,List.mem_cons]
        change (j=x.1 ∨ j∈xs.map Sigma.fst) ↔ (j=x.1 ∨ j∈xs.map Sigma.fst) ∨ j=y.1
        rw [← h]
        tauto
      · simp only [ipExMergeLast,dite_eq_right h,infiniteEx03WordIndices,List.map_cons,List.mem_cons]
        change (j=x.1 ∨ j∈infiniteEx03WordIndices H (ipExMergeLast H y xs)) ↔
          (j=x.1 ∨ j∈infiniteEx03WordIndices H xs) ∨ j=y.1
        rw [ih]
        tauto

private theorem ipExMergeLastDistinct [DecidableEq ι] (y : IpExFactor H) (xs : List (IpExFactor H))
    (distinct : (infiniteEx03WordIndices H xs).Nodup) :
    (infiniteEx03WordIndices H (ipExMergeLast H y xs)).Nodup := by
  induction xs with
  | nil => simp [ipExMergeLast,infiniteEx03WordIndices]
  | cons x xs ih =>
      by_cases h : x.1=y.1
      · rw [ipExMergeLast,dite_eq_left h]
        exact distinct
      · rw [ipExMergeLast,dite_eq_right h]
        change (x.1 :: infiniteEx03WordIndices H (ipExMergeLast H y xs)).Nodup
        have parts := List.nodup_cons.mp distinct
        exact List.nodup_cons.mpr ⟨fun bad => ((ipExMergeLastIndices H y xs x.1).mp bad).elim parts.1 h,
          ih parts.2⟩

private theorem ipExWordValueCommutesWithSeparate [DecidableEq ι]
    (cross : ∀ i j, i≠j → ∀ x∈H i, ∀ y∈H j, Commute x y)
    (y : IpExFactor H) (xs : List (IpExFactor H)) (different : y.1∉infiniteEx03WordIndices H xs) :
    Commute (infiniteEx03WordValue H xs) (ipExFactorValue H y) := by
  induction xs with
  | nil => exact Commute.one_left _
  | cons x xs ih =>
      have parts : ¬ (y.1=x.1 ∨ y.1∈infiniteEx03WordIndices H xs) := by
        simpa only [infiniteEx03WordIndices,List.map_cons,List.mem_cons] using different
      have sep : x.1≠y.1 := fun e => parts (Or.inl e.symm)
      have hd := ih (fun h => parts (Or.inr h))
      exact (cross x.1 y.1 sep x.2.val x.2.property y.2.val y.2.property).mul_left hd

private theorem ipExMergeLastValue [DecidableEq ι]
    (cross : ∀ i j, i≠j → ∀ x∈H i, ∀ y∈H j, Commute x y)
    (y : IpExFactor H) (xs : List (IpExFactor H)) (distinct : (infiniteEx03WordIndices H xs).Nodup) :
    infiniteEx03WordValue H (ipExMergeLast H y xs) =
      infiniteEx03WordValue H xs * ipExFactorValue H y := by
  induction xs with
  | nil => simp [ipExMergeLast,infiniteEx03WordValue]
  | cons x xs ih =>
      have parts : x.1∉infiniteEx03WordIndices H xs ∧ (infiniteEx03WordIndices H xs).Nodup :=
        List.nodup_cons.mp distinct
      by_cases h : x.1=y.1
      · rw [ipExMergeLast,dite_eq_left h]
        change ipExFactorValue H (ipExCombineSame H x y h) * infiniteEx03WordValue H xs =
          (ipExFactorValue H x * infiniteEx03WordValue H xs) * ipExFactorValue H y
        rw [ipExCombineSameValue,mul_assoc,mul_assoc,
          (ipExWordValueCommutesWithSeparate H cross y xs (h ▸ parts.1)).eq]
      · rw [ipExMergeLast,dite_eq_right h]
        change ipExFactorValue H x * infiniteEx03WordValue H (ipExMergeLast H y xs) =
          (ipExFactorValue H x * infiniteEx03WordValue H xs) * ipExFactorValue H y
        rw [ih parts.2,mul_assoc]

private def ipExInverseFactor (a : IpExFactor H) : IpExFactor H := ⟨a.1,a.2⁻¹⟩

private theorem ipExReversedInverseWordValue (xs : List (IpExFactor H)) :
    infiniteEx03WordValue H (xs.reverse.map (ipExInverseFactor H)) =
      (infiniteEx03WordValue H xs)⁻¹ := by
  induction xs with
  | nil => simp [infiniteEx03WordValue]
  | cons x xs ih =>
      rw [List.reverse_cons,List.map_append]
      change (List.map (ipExFactorValue H) (List.map (ipExInverseFactor H) xs.reverse ++
        [ipExInverseFactor H x])).prod = (ipExFactorValue H x * infiniteEx03WordValue H xs)⁻¹
      rw [List.map_append,List.prod_append,mul_inv_rev,← ih]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      rfl

private theorem ipExReversedInverseIndices (xs : List (IpExFactor H)) :
    infiniteEx03WordIndices H (xs.reverse.map (ipExInverseFactor H)) = (infiniteEx03WordIndices H xs).reverse := by
  simp only [infiniteEx03WordIndices,List.map_reverse,List.map_map]
  rfl

private theorem ipExTwoDistinctWordsMultiply [DecidableEq ι]
    (cross : ∀ i j, i≠j → ∀ x∈H i, ∀ y∈H j, Commute x y)
    (u v : List (IpExFactor H)) (nu : (infiniteEx03WordIndices H u).Nodup)
    (nv : (infiniteEx03WordIndices H v).Nodup) :
    ∃ w : List (IpExFactor H), (infiniteEx03WordIndices H w).Nodup ∧
      infiniteEx03WordValue H w=infiniteEx03WordValue H u*infiniteEx03WordValue H v := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨u,nu,(mul_one _).symm⟩
  | append_singleton ys y ih =>
      have prev : (infiniteEx03WordIndices H ys).Nodup := by
        apply List.Nodup.sublist (List.sublist_append_left _ [y.1])
        simpa only [infiniteEx03WordIndices,List.map_append,List.map_cons,List.map_nil] using nv
      obtain ⟨w,distinct,val⟩ := ih prev
      refine ⟨ipExMergeLast H y w,ipExMergeLastDistinct H y w distinct,?_⟩
      rw [ipExMergeLastValue H cross y w distinct,val,mul_assoc]
      simp only [infiniteEx03WordValue,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]

private def ipExDistinctProductSubgroup [DecidableEq ι]
    (cross : ∀ i j, i≠j → ∀ x∈H i, ∀ y∈H j, Commute x y) : Subgroup A where
  carrier := {x | ∃ w : List (IpExFactor H), (infiniteEx03WordIndices H w).Nodup ∧ infiniteEx03WordValue H w=x}
  one_mem' := ⟨[],List.nodup_nil,rfl⟩
  mul_mem' {x y} := by
    rintro ⟨u,nu,rfl⟩ ⟨v,nv,rfl⟩
    exact ipExTwoDistinctWordsMultiply H cross u v nu nv
  inv_mem' {x} := by
    rintro ⟨u,nu,rfl⟩
    exact ⟨u.reverse.map (ipExInverseFactor H),by rw [ipExReversedInverseIndices]; exact List.nodup_reverse.mpr nu,
      ipExReversedInverseWordValue H u⟩

theorem infiniteEx03GroupsGeneratedHaveDistinctIndexWords
    (cross : ∀ i j, i≠j → ∀ x∈H i, ∀ y∈H j, Commute x y)
    (generates : (⨆ i, H i)=⊤) (x : A) :
    ∃ w : List (IpExFactor H), (infiniteEx03WordIndices H w).Nodup ∧
      infiniteEx03WordValue H w=x := by
  classical
  have contains : (⨆ i, H i) ≤ ipExDistinctProductSubgroup H cross := by
    apply iSup_le
    intro i y hy
    exact ⟨[⟨i,⟨y,hy⟩⟩],by simp [infiniteEx03WordIndices],by simp [infiniteEx03WordValue,ipExFactorValue]⟩
  rw [generates] at contains
  exact contains (Subgroup.mem_top x)

end DistinctIndexWords

section KleinWordWitness

open Arche.Lessons.Homomorphisms.Automorphisms

def infiniteEx03KleinLines (i : Fin 3) : Subgroup AutomorphismsV4 :=
  Subgroup.zpowers (![automorphismsV4a,automorphismsV4b,automorphismsV4c] i)

private def ipExKleinSingle (i : Fin 3) : InfiniteExerciseLabeledFactor infiniteEx03KleinLines :=
  ⟨i,⟨_,Subgroup.mem_zpowers _⟩⟩

theorem infiniteEx03KleinExpressionsDiffer :
    (⨆ i, infiniteEx03KleinLines i)=⊤ ∧
      (∀ i j, i≠j → ∀ x∈infiniteEx03KleinLines i, ∀ y∈infiniteEx03KleinLines j, Commute x y) ∧
    infiniteEx03WordValue infiniteEx03KleinLines [ipExKleinSingle 2]=automorphismsV4c ∧
    infiniteEx03WordValue infiniteEx03KleinLines [ipExKleinSingle 0,ipExKleinSingle 1]=automorphismsV4c ∧
    infiniteEx03WordIndices infiniteEx03KleinLines [ipExKleinSingle 2] ≠
      infiniteEx03WordIndices infiniteEx03KleinLines [ipExKleinSingle 0,ipExKleinSingle 1] := by
  refine ⟨?_,fun _ _ _ _ _ _ _ => mul_comm _ _,by decide,by decide,by decide⟩
  apply top_unique
  intro x _
  have options : ∀ x : AutomorphismsV4, x=1 ∨ x=automorphismsV4a ∨ x=automorphismsV4b ∨ x=automorphismsV4c := by decide
  rcases options x with rfl|rfl|rfl|rfl
  · exact Subgroup.one_mem _
  · exact le_iSup infiniteEx03KleinLines 0 (Subgroup.mem_zpowers _)
  · exact le_iSup infiniteEx03KleinLines 1 (Subgroup.mem_zpowers _)
  · exact le_iSup infiniteEx03KleinLines 2 (Subgroup.mem_zpowers _)

end KleinWordWitness

end

section

section CountabilityAndGeneration

private abbrev IpExC2 := Multiplicative (ZMod 2)
private def ipExC2Nonidentity : IpExC2 := Multiplicative.ofAdd 1

private abbrev IpExRestricted {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] :=
  infiniteEx02FiniteSupportBySubgroupTest G

theorem infiniteEx05ProductOfAbelianIsAbelian {ι : Type*} (G : ι → Type*) [∀ i, CommGroup (G i)]
    (x y : ∀ i, G i) : x*y=y*x :=
  funext fun i => mul_comm (x i) (y i)

theorem infiniteEx05C2ProductNotCountable : ¬ Countable (ℕ → IpExC2) := by
  intro count
  let : Countable (ℕ → IpExC2) := count
  obtain ⟨f,onto⟩ := exists_surjective_nat (ℕ → IpExC2)
  let d (n : ℕ) : IpExC2 := if f n n=1 then ipExC2Nonidentity else 1
  obtain ⟨n,h⟩ := onto d
  have coord : f n n=d n := congrFun h n
  by_cases eq : f n n=1
  · rw [show d n=ipExC2Nonidentity by simp only [d,ite_eq_left eq],eq] at coord
    exact (by decide : (1 : IpExC2)≠ipExC2Nonidentity) coord
  · rw [show d n=1 by simp only [d,ite_eq_right eq]] at coord
    exact eq coord

theorem infiniteEx05C2ProductNotFinitelyGenerated : ¬ Group.FG (ℕ → IpExC2) := by
  intro fg
  obtain ⟨S,finite,φ,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp fg
  let : Finite S := finite
  exact infiniteEx05C2ProductNotCountable (Function.Surjective.countable onto)

theorem infiniteEx05IntegerProductTorsionFree {ι : Type*} (x : ι → ℤ)
    (m : ℕ) (positive : 0 < m) (h : m • x = 0) : x=0 := by
  funext i
  have coord := congrFun h i
  change (m : ℤ) * x i = 0 at coord
  exact (mul_eq_zero.mp coord).resolve_left (by exact_mod_cast positive.ne')

private def ipExForgetCoordinate {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (j : ι) :
    (∀ i, G i) →* (∀ i : {i // i≠j}, G i.val) where
  toFun x i := x i.val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem ipExForgetKernelCoordinateRange {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] (j : ι) :
    (ipExForgetCoordinate G j).ker=(MonoidHom.mulSingle G j).range := by
  ext x
  constructor
  · intro hx
    refine ⟨x j,?_⟩
    funext i
    by_cases h : i=j
    · subst i
      exact Pi.mulSingle_eq_same _ _
    · have value : x i=1 := congrFun hx ⟨i,h⟩
      exact (Pi.mulSingle_eq_of_ne h _).trans value.symm
  · rintro ⟨g,rfl⟩
    show ipExForgetCoordinate G j ((MonoidHom.mulSingle G j) g)=1
    funext i
    exact Pi.mulSingle_eq_of_ne i.property _

theorem infiniteEx05ProductWithTwoNontrivialCoordinatesNotSimple
    {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (j k : ι) (different : k≠j)
    [Nontrivial (G j)] [Nontrivial (G k)] :
    ¬ IsSimpleGroup (∀ i, G i) := by
  classical
  intro simple
  let : IsSimpleGroup (∀ i, G i) := simple
  let N := (ipExForgetCoordinate G j).ker
  have notBot : N≠⊥ := by
    intro eq
    obtain ⟨a,ha⟩ := exists_ne (1 : G j)
    have mem : Pi.mulSingle j a∈N := by
      change Pi.mulSingle j a∈(ipExForgetCoordinate G j).ker
      rw [ipExForgetKernelCoordinateRange]
      exact ⟨a,rfl⟩
    have equality : Pi.mulSingle j a=(1 : ∀ i, G i) := Subgroup.mem_bot.mp (eq ▸ mem)
    exact ha ((Pi.mulSingle_eq_same j a).symm.trans (congrFun equality j))
  have notTop : N≠⊤ := by
    intro eq
    obtain ⟨a,ha⟩ := exists_ne (1 : G k)
    have mem : Pi.mulSingle k a∈N := eq.symm ▸ Subgroup.mem_top _
    have value : Pi.mulSingle k a k=1 := congrFun mem ⟨k,different⟩
    exact ha ((Pi.mulSingle_eq_same k a).symm.trans value)
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).elim notBot notTop

private theorem ipExCoordinateSupportSingleton {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Group (G i)] (i : ι) (a : G i) (nonidentity : a≠1) :
    infExMulSupport G (Pi.mulSingle i a)={i} := by
  ext j
  by_cases h : j=i
  · subst j
    show Pi.mulSingle i a i ≠ 1 ↔ i∈({i} : Set ι)
    rw [Pi.mulSingle_eq_same]
    exact ⟨fun _ => Set.mem_singleton _,fun _ => nonidentity⟩
  · change Pi.mulSingle i a j ≠ 1 ↔ j∈({i} : Set ι)
    rw [Pi.mulSingle_eq_of_ne h]
    simp [h]

private def ipExRestrictedCoordinate {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Group (G i)]
    (i : ι) (a : G i) : IpExRestricted G :=
  ⟨Pi.mulSingle i a,by
    by_cases h : a=1
    · rw [h,Pi.mulSingle_one]
      exact (IpExRestricted G).one_mem
    · change (infExMulSupport G (Pi.mulSingle i a)).Finite
      rw [ipExCoordinateSupportSingleton G i a h]
      exact Set.finite_singleton _⟩

theorem infiniteEx05RealIndexedC2SumNotCountable :
    ¬ Countable (IpExRestricted (fun _ : ℝ => IpExC2)) := by
  classical
  intro co
  let : Countable (IpExRestricted (fun _ : ℝ => IpExC2)) := co
  let f (r : ℝ) : IpExRestricted (fun _ : ℝ => IpExC2) :=
    ipExRestrictedCoordinate (fun _ => IpExC2) r ipExC2Nonidentity
  have inj : Function.Injective f := by
    intro r s e
    have supports := congrArg (fun x : IpExRestricted (fun _ : ℝ => IpExC2) =>
      infExMulSupport (fun _ => IpExC2) x.val) e
    change infExMulSupport (fun _ : ℝ => IpExC2) (Pi.mulSingle r ipExC2Nonidentity) =
      infExMulSupport (fun _ : ℝ => IpExC2) (Pi.mulSingle s ipExC2Nonidentity) at supports
    rw [ipExCoordinateSupportSingleton _ _ _ (by decide),ipExCoordinateSupportSingleton _ _ _ (by decide)] at supports
    exact Set.singleton_injective supports
  exact (Uncountable.not_countable (α:=ℝ)) (Function.Injective.countable inj)

private def ipExSupportWithin {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (F : Set ι) :
    Subgroup (IpExRestricted G) where
  carrier := {x | infExMulSupport G x.val ⊆ F}
  one_mem' := by
    change infExMulSupport G 1 ⊆ F
    rw [infiniteEx02SupportOfIdentity]
    exact Set.empty_subset _
  mul_mem' {x y} hx hy :=
    (infiniteEx02SupportProductSubset G x.val y.val).trans (Set.union_subset hx hy)
  inv_mem' {x} hx := by
    change infExMulSupport G x.val⁻¹ ⊆ F
    rw [infiniteEx02SupportInverse]
    exact hx

theorem infiniteEx06DirectSumNotFGByUnionOfSupports {ι : Type*} [Infinite ι]
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Nontrivial (G i)] :
    ¬ Group.FG (IpExRestricted G) := by
  classical
  intro fg
  obtain ⟨generators,closure,finite⟩ := Group.fg_iff.mp fg
  let F := ⋃ x∈generators, infExMulSupport G x.val
  have finiteF : F.Finite := finite.biUnion (fun x _ => x.property)
  let S := ipExSupportWithin G F
  have all : (⊤ : Subgroup (IpExRestricted G)) ≤ S := by
    rw [← closure,Subgroup.closure_le]
    intro x h
    exact fun i hi => Set.mem_iUnion₂.mpr ⟨x,h,hi⟩
  obtain ⟨j,hj⟩ := finiteF.exists_notMem
  obtain ⟨a,ha⟩ := exists_ne (1 : G j)
  let f := ipExRestrictedCoordinate G j a
  have mem : f∈S := all (Subgroup.mem_top _)
  have cut : infExMulSupport G f.val={j} := ipExCoordinateSupportSingleton G j a ha
  have inside : infExMulSupport G f.val ⊆ F := mem
  rw [cut] at inside
  exact hj (inside (Set.mem_singleton _))

theorem infiniteEx06CountableIndexCountableGroupsGiveCountableSum {ι : Type*} [Countable ι]
    (G : ι → Type*) [∀ i, Group (G i)] [∀ i, Countable (G i)] :
    Countable (IpExRestricted G) := by
  classical
  let D := IpExRestricted G
  let Pieces (F : Finset ι) : Set D := {x | infExMulSupport G x.val ⊆ (F : Set ι)}
  have covering : (⋃ F, Pieces F)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x.property.toFinset,fun i hi => x.property.mem_toFinset.mpr hi⟩
  have small (F : Finset ι) : (Pieces F).Countable := by
    let restriction (x : Pieces F) (i : F) : G i.val := x.val.val i.val
    apply Function.Injective.countable (f:=restriction)
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases h : i∈F
    · exact congrFun he ⟨i,h⟩
    · have xOne : x.val.val i=1 := not_ne_iff.mp (fun nz => h (x.property nz))
      have yOne : y.val.val i=1 := not_ne_iff.mp (fun nz => h (y.property nz))
      exact xOne.trans yOne.symm
  rw [← Set.countable_univ_iff,← covering]
  exact Set.countable_iUnion small

theorem infiniteEx06CountableButNotFinitelyGenerated :
    Countable (IpExRestricted (fun _ : ℕ => IpExC2)) ∧
      ¬ Group.FG (IpExRestricted (fun _ : ℕ => IpExC2)) :=
  ⟨infiniteEx06CountableIndexCountableGroupsGiveCountableSum _,
    infiniteEx06DirectSumNotFGByUnionOfSupports _⟩

end CountabilityAndGeneration

end

section

section ShiftAndInterleaveExercises

variable (G : Type*) [Group G]

private abbrev IpExSeq := ℕ → G
private abbrev IpExSumSeq := IpExRestricted (fun _ : ℕ => G)

private def ipExShift (x : G × IpExSeq G) : IpExSeq G
  | 0 => x.1
  | n+1 => x.2 n

private def ipExTail (x : IpExSeq G) : IpExSeq G := fun n => x (n+1)

def infiniteEx07FullProductShift : G × IpExSeq G ≃* IpExSeq G where
  toFun := ipExShift G
  invFun x := (x 0,ipExTail G x)
  left_inv x := Prod.ext rfl (funext fun _ => rfl)
  right_inv x := funext fun n => by cases n <;> rfl
  map_mul' _ _ := funext fun n => by cases n <;> rfl

private theorem ipExShiftSupportFinite (g : G) (x : IpExSumSeq G) :
    (infExMulSupport (fun _ => G) (ipExShift G (g,x.val))).Finite := by
  apply ((Set.finite_singleton 0).union (x.property.image Nat.succ)).subset
  intro n hn
  cases n with
  | zero => exact Or.inl (Set.mem_singleton _)
  | succ k => exact Or.inr ⟨k,hn,rfl⟩

private theorem ipExTailSupportFinite (x : IpExSumSeq G) :
    (infExMulSupport (fun _ => G) (ipExTail G x.val)).Finite :=
  x.property.preimage Nat.succ_injective.injOn

def infiniteEx07DirectSumShift : G × IpExSumSeq G ≃* IpExSumSeq G where
  toFun x := ⟨ipExShift G (x.1,x.2.val),ipExShiftSupportFinite G x.1 x.2⟩
  invFun x := (x.val 0,⟨ipExTail G x.val,ipExTailSupportFinite G x⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (funext fun _ => rfl))
  right_inv x := Subtype.ext (funext fun n => by cases n <;> rfl)
  map_mul' _ _ := Subtype.ext (funext fun n => by cases n <;> rfl)

private def ipExInterleave (x : IpExSeq G × IpExSeq G) (n : ℕ) : G :=
  if n % 2 = 0 then x.1 (n / 2) else x.2 (n / 2)

private def ipExEvenProjection (x : IpExSeq G) (n : ℕ) : G := x (2*n)
private def ipExOddProjection (x : IpExSeq G) (n : ℕ) : G := x (2*n+1)

omit [Group G] in
private theorem ipExInterleaveEven (x : IpExSeq G × IpExSeq G) (n : ℕ) :
    ipExInterleave G x (2*n)=x.1 n := by
  rw [ipExInterleave,ite_eq_left (by omega : (2*n)%2=0),show (2*n)/2=n by omega]

omit [Group G] in
private theorem ipExInterleaveOdd (x : IpExSeq G × IpExSeq G) (n : ℕ) :
    ipExInterleave G x (2*n+1)=x.2 n := by
  rw [ipExInterleave,ite_eq_right (by omega : (2*n+1)%2≠0),show (2*n+1)/2=n by omega]

omit [Group G] in
private theorem ipExInterleaveProjections (x : IpExSeq G) :
    ipExInterleave G (ipExEvenProjection G x,ipExOddProjection G x)=x := by
  funext n
  by_cases even : n%2=0
  · rw [ipExInterleave,ite_eq_left even]
    change x (2*(n/2))=x n
    exact congrArg x (by omega)
  · rw [ipExInterleave,ite_eq_right even]
    change x (2*(n/2)+1)=x n
    exact congrArg x (by omega)

private theorem ipExInterleaveMapMul (x y : IpExSeq G × IpExSeq G) :
    ipExInterleave G (x*y)=ipExInterleave G x*ipExInterleave G y := by
  funext n
  by_cases h : n%2=0
  · simp only [ipExInterleave,ite_eq_left h,Prod.fst_mul,Pi.mul_apply]
  · simp only [ipExInterleave,ite_eq_right h,Prod.snd_mul,Pi.mul_apply]

def infiniteEx07FullProductInterleave : IpExSeq G × IpExSeq G ≃* IpExSeq G where
  toFun := ipExInterleave G
  invFun x := (ipExEvenProjection G x,ipExOddProjection G x)
  left_inv x := Prod.ext (funext (ipExInterleaveEven G x)) (funext (ipExInterleaveOdd G x))
  right_inv := ipExInterleaveProjections G
  map_mul' := ipExInterleaveMapMul G

private theorem ipExInterleaveSupportFinite (x y : IpExSumSeq G) :
    (infExMulSupport (fun _ => G) (ipExInterleave G (x.val,y.val))).Finite := by
  apply ((x.property.image (fun i => 2*i)).union (y.property.image (fun i => 2*i+1))).subset
  intro n h
  by_cases even : n%2=0
  · apply Or.inl
    refine ⟨n/2,?_,by change 2*(n/2)=n; omega⟩
    change x.val (n/2)≠1
    change ipExInterleave G (x.val,y.val) n≠1 at h
    rwa [ipExInterleave,ite_eq_left even] at h
  · apply Or.inr
    refine ⟨n/2,?_,by change 2*(n/2)+1=n; omega⟩
    change y.val (n/2)≠1
    change ipExInterleave G (x.val,y.val) n≠1 at h
    rwa [ipExInterleave,ite_eq_right even] at h

private theorem ipExFiniteSupportEvenProjection (x : IpExSumSeq G) :
    (infExMulSupport (fun _ => G) (ipExEvenProjection G x.val)).Finite :=
  x.property.preimage (f:=fun i => 2*i) (fun i _ j _ eq => by change 2*i=2*j at eq; omega)

private theorem ipExFiniteSupportOddProjection (x : IpExSumSeq G) :
    (infExMulSupport (fun _ => G) (ipExOddProjection G x.val)).Finite :=
  x.property.preimage (f:=fun i => 2*i+1) (fun i _ j _ eq => by change 2*i+1=2*j+1 at eq; omega)

def infiniteEx07DirectSumInterleave : IpExSumSeq G × IpExSumSeq G ≃* IpExSumSeq G where
  toFun x := ⟨ipExInterleave G (x.1.val,x.2.val),ipExInterleaveSupportFinite G x.1 x.2⟩
  invFun x := (⟨ipExEvenProjection G x.val,ipExFiniteSupportEvenProjection G x⟩,
    ⟨ipExOddProjection G x.val,ipExFiniteSupportOddProjection G x⟩)
  left_inv x := Prod.ext
    (Subtype.ext (funext (ipExInterleaveEven G (x.1.val,x.2.val))))
    (Subtype.ext (funext (ipExInterleaveOdd G (x.1.val,x.2.val))))
  right_inv x := Subtype.ext (ipExInterleaveProjections G x.val)
  map_mul' x y := Subtype.ext (ipExInterleaveMapMul G (x.1.val,x.2.val) (y.1.val,y.2.val))

theorem infiniteEx07ChosenSumNontrivial [Nontrivial G] : Nontrivial (IpExSumSeq G) := by
  obtain ⟨a,ha⟩ := exists_ne (1 : G)
  refine ⟨⟨ipExRestrictedCoordinate (fun _ : ℕ => G) 0 a,1,fun eq => ?_⟩⟩
  have x := congrArg (fun f : IpExSumSeq G => f.val 0) eq
  change Pi.mulSingle (M:=fun _ : ℕ => G) 0 a 0 = 1 at x
  exact ha ((Pi.mulSingle_eq_same (M:=fun _ : ℕ => G) 0 a).symm.trans x)

theorem infiniteEx07FiniteAbsorberForcesFirstFactorTrivial {K : Type*} [Group K] [Finite K]
    (e : G × K ≃* K) : Subsingleton G := by
  have inject : Function.Injective (fun x : G => e (x,1)) :=
    fun x y h => congrArg Prod.fst (e.injective h)
  let : Finite G := Finite.of_injective _ inject
  have count := Nat.card_congr e.toEquiv
  rw [Nat.card_prod] at count
  have one : Nat.card G=1 := Nat.eq_of_mul_eq_mul_right Nat.card_pos (count.trans (one_mul _).symm)
  exact (Nat.card_eq_one_iff_unique.mp one).1

theorem infiniteEx07FiniteSelfAbsorberIsTrivial {K : Type*} [Group K] [Finite K]
    (e : K × K ≃* K) : Subsingleton K := infiniteEx07FiniteAbsorberForcesFirstFactorTrivial K e

end ShiftAndInterleaveExercises

end

section

section PositiveRationalPrimeIndependence

open scoped BigOperators
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Products.InternalDirectProduct

abbrev InfiniteExercisePositiveRationals := Units.posSubgroup ℚ

private abbrev IpExPositive := InfiniteExercisePositiveRationals
private abbrev ipExPositiveValue (x : IpExPositive) : ℚ := (x.val : ℚ)

private def ipExPositiveUnit (x : ℚ) (pos : 0 < x) : IpExPositive :=
  ⟨Units.mk0 x pos.ne',pos⟩

private def ipExPrimeAsPositive (p : Nat.Primes) : IpExPositive :=
  ipExPositiveUnit (p.val : ℚ) (by exact_mod_cast p.property.pos)

def infiniteEx08PrimeSubgroups (p : Nat.Primes) : Subgroup IpExPositive :=
  Subgroup.zpowers (ipExPrimeAsPositive p)

private def ipExPositiveValueHom : IpExPositive →* ℚ :=
  (Units.coeHom ℚ).comp (Units.posSubgroup ℚ).subtype

private theorem ipExPositiveExt {x y : IpExPositive} (h : ipExPositiveValue x=ipExPositiveValue y) : x=y :=
  Subtype.ext (Units.ext h)

private theorem ipExClearNegativePower (x : ℚ) (ne : x≠0) (k : ℤ) :
    x^k * x^(-k).toNat = x^k.toNat := by
  have eq : k+((-k).toNat : ℤ)=(k.toNat : ℤ) := by omega
  calc
    _ = x^k*x^((-k).toNat : ℤ) := by rw [zpow_natCast]
    _ = _ := by rw [← zpow_add₀ ne,eq,zpow_natCast]

theorem infiniteEx08ClearPrimeDenominators (q : Nat.Primes) (F : Finset Nat.Primes)
    (m : ℤ) (a : Nat.Primes → ℤ)
    (h : (q.val : ℚ)^m = ∏ p ∈ F, (p.val : ℚ)^(a p)) :
    q.val^m.toNat * (∏ p ∈ F, p.val^(-(a p)).toNat) =
      q.val^(-m).toNat * (∏ p ∈ F, p.val^(a p).toNat) := by
  have qnz : (q.val : ℚ)≠0 := by exact_mod_cast q.property.ne_zero
  have cleared :
      (q.val : ℚ)^m.toNat * (∏ p ∈ F, (p.val : ℚ)^(-(a p)).toNat) =
      (q.val : ℚ)^(-m).toNat * (∏ p ∈ F, (p.val : ℚ)^(a p).toNat) := by
    calc
      _ = (q.val : ℚ)^m * ((q.val : ℚ)^(-m).toNat *
          ∏ p ∈ F, (p.val : ℚ)^(-(a p)).toNat) := by
        rw [← mul_assoc,ipExClearNegativePower _ qnz]
      _ = (∏ p ∈ F, (p.val : ℚ)^(a p)) *
          ((q.val : ℚ)^(-m).toNat * ∏ p ∈ F, (p.val : ℚ)^(-(a p)).toNat) := by rw [h]
      _ = (q.val : ℚ)^(-m).toNat * ((∏ p ∈ F, (p.val : ℚ)^(a p)) *
          ∏ p ∈ F, (p.val : ℚ)^(-(a p)).toNat) := by ac_rfl
      _ = _ := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro p _
        exact ipExClearNegativePower _ (by exact_mod_cast p.property.ne_zero) _
  exact_mod_cast cleared

private theorem ipExOtherPrimePowerExponentZero (q p : Nat.Primes) (ne : q≠p) (k : ℕ) :
    (p.val^k).factorization q.val=0 := by
  rw [Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization p.property,
    Finsupp.single_eq_of_ne (fun eq => ne (Subtype.ext eq))]
  simp

private theorem ipExAbsentPrimeExponentZero (q : Nat.Primes) (F : Finset Nat.Primes) (out : q∉F)
    (a : Nat.Primes → ℕ) : (∏ p ∈ F, p.val^(a p)).factorization q.val=0 := by
  rw [Nat.factorization_prod_apply (fun p _ => pow_ne_zero _ p.property.ne_zero)]
  apply Finset.sum_eq_zero
  intro p hp
  exact ipExOtherPrimePowerExponentZero q p (fun e => out (e.symm ▸ hp)) _

theorem infiniteEx08IndependenceByClearingPrimeDenominators (q : Nat.Primes) (F : Finset Nat.Primes)
    (out : q∉F) (m : ℤ) (a : Nat.Primes → ℤ)
    (h : (q.val : ℚ)^m = ∏ p ∈ F, (p.val : ℚ)^(a p)) : m=0 := by
  have cleared := infiniteEx08ClearPrimeDenominators q F m a h
  have factor := congrArg (fun n : ℕ => n.factorization q.val) cleared
  have allNonzero (b : Nat.Primes → ℕ) : (∏ p ∈ F, p.val^(b p))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ p.property.ne_zero)
  rw [Nat.factorization_mul (pow_ne_zero _ q.property.ne_zero) (allNonzero _),
    Nat.factorization_mul (pow_ne_zero _ q.property.ne_zero) (allNonzero _),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self q.property,
    Nat.factorization_pow_self q.property,ipExAbsentPrimeExponentZero q F out,
    ipExAbsentPrimeExponentZero q F out,add_zero,add_zero] at factor
  omega

private def ipExPrimeProduct (S : Finset Nat.Primes) (a : Nat.Primes → ℤ) : IpExPositive :=
  ∏ p ∈ S, (ipExPrimeAsPositive p)^(a p)

private theorem ipExPrimeProductExtend (S T : Finset Nat.Primes) (contained : S⊆T)
    (a : Nat.Primes → ℤ) :
    ipExPrimeProduct T (fun p => if p∈S then a p else 0)=ipExPrimeProduct S a := by
  classical
  unfold ipExPrimeProduct
  rw [← Finset.prod_subset contained]
  · apply Finset.prod_congr rfl
    intro p hp
    simp only [ite_eq_left hp]
  · intro p _ hp
    simp only [ite_eq_right hp,zpow_zero]

private def ipExProductsAvoiding (q : Nat.Primes) : Subgroup IpExPositive where
  carrier := {x | ∃ S : Finset Nat.Primes, q∉S ∧ ∃ a : Nat.Primes → ℤ, ipExPrimeProduct S a=x}
  one_mem' := ⟨∅,Finset.notMem_empty _,(fun _ => 0),by simp [ipExPrimeProduct]⟩
  mul_mem' {x y} := by
    classical
    rintro ⟨S,hS,a,rfl⟩ ⟨T,hT,b,rfl⟩
    let a' (p : Nat.Primes) := if p∈S then a p else 0
    let b' (p : Nat.Primes) := if p∈T then b p else 0
    refine ⟨S∪T,fun h => (Finset.mem_union.mp h).elim hS hT,fun p => a' p+b' p,?_⟩
    calc
      _ = ipExPrimeProduct (S∪T) a' * ipExPrimeProduct (S∪T) b' := by
        unfold ipExPrimeProduct
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun p _ => zpow_add _ _ _)
      _ = _ := by
        rw [ipExPrimeProductExtend S (S∪T) Finset.subset_union_left,
          ipExPrimeProductExtend T (S∪T) Finset.subset_union_right]
  inv_mem' {x} := by
    rintro ⟨S,hS,a,rfl⟩
    refine ⟨S,hS,fun p => -a p,?_⟩
    simp only [ipExPrimeProduct,zpow_neg,Finset.prod_inv_distrib]

private theorem ipExPrimeFamilyJoinAvoiding (q : Nat.Primes) :
    othersJoin infiniteEx08PrimeSubgroups q ≤ ipExProductsAvoiding q := by
  apply iSup_le
  intro p x hx
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨{p.val},(fun h => p.property (Finset.mem_singleton.mp h).symm),fun _ => k,
    by simp [ipExPrimeProduct]⟩

theorem infiniteEx08PrimeSubgroupsIndependent :
    IndependentFactors infiniteEx08PrimeSubgroups := by
  intro q
  apply le_bot_iff.mp
  rintro x ⟨hx,hy⟩
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨F,out,a,w⟩ := ipExPrimeFamilyJoinAvoiding q hy
  have mapped := congrArg ipExPositiveValueHom w
  rw [map_zpow] at mapped
  change ipExPositiveValueHom (∏ p ∈ F, (ipExPrimeAsPositive p)^(a p)) =
    (q.val : ℚ)^m at mapped
  rw [map_prod] at mapped
  simp only [map_zpow,show ∀ p : Nat.Primes, ipExPositiveValueHom (ipExPrimeAsPositive p)=p.val from fun _ => rfl] at mapped
  have zero := infiniteEx08IndependenceByClearingPrimeDenominators q F out m a mapped.symm
  exact Subgroup.mem_bot.mpr (zero.symm ▸ zpow_zero _)

end PositiveRationalPrimeIndependence

section PositiveRationalPrimeGeneration

open scoped BigOperators
open Arche.Lessons.Products.InternalDirectProduct

private theorem ipExPositiveNatGenerated (n : ℕ) (hn : 0<n) :
    ipExPositiveUnit (n : ℚ) (by exact_mod_cast hn) ∈ (⨆ p, infiniteEx08PrimeSubgroups p) := by
  let P (p : n.primeFactors) : Nat.Primes := ⟨p.val,Nat.prime_of_mem_primeFactors p.property⟩
  have factored : ipExPositiveUnit (n : ℚ) (by exact_mod_cast hn) =
      ∏ p : n.primeFactors, (ipExPrimeAsPositive (P p))^(n.factorization p.val) := by
    apply ipExPositiveExt
    change (n : ℚ) = ipExPositiveValueHom _
    rw [map_prod]
    simp only [map_pow,show ∀ p : Nat.Primes, ipExPositiveValueHom (ipExPrimeAsPositive p)=p.val from fun _ => rfl]
    exact_mod_cast Nat.prod_primeFactors_coe_pow_factorization hn.ne'
  rw [factored]
  apply Subgroup.prod_mem
  intro p _
  exact (le_iSup infiniteEx08PrimeSubgroups (P p))
    ((infiniteEx08PrimeSubgroups (P p)).pow_mem (Subgroup.mem_zpowers _) _)

theorem infiniteEx08PrimeSubgroupsGenerate : (⨆ p, infiniteEx08PrimeSubgroups p) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let q := ipExPositiveValue x
  have qpos : 0<q := x.property
  have npos : 0<q.num := Rat.num_pos.mpr qpos
  have apos : 0<q.num.natAbs := Int.natAbs_pos.mpr npos.ne'
  have bpos : 0<q.den := q.den_pos
  have hnum := ipExPositiveNatGenerated q.num.natAbs apos
  have hden := ipExPositiveNatGenerated q.den bpos
  have quotient := (⨆ p, infiniteEx08PrimeSubgroups p).div_mem hnum hden
  suffices equality : x = ipExPositiveUnit (q.num.natAbs : ℚ) (by exact_mod_cast apos) /
      ipExPositiveUnit (q.den : ℚ) (by exact_mod_cast bpos) by rwa [equality]
  apply ipExPositiveExt
  change q = ipExPositiveValueHom (_ / _)
  rw [map_div]
  change q = (q.num.natAbs : ℚ) / (q.den : ℚ)
  have num : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg npos.le]
  rw [num,Rat.num_div_den]

theorem infiniteEx08PrimeSubgroupsNormal (p : Nat.Primes) :
    (infiniteEx08PrimeSubgroups p).Normal := inferInstance

private def ipExPrimeExponentHom (p : Nat.Primes) :
    Multiplicative ℤ →* infiniteEx08PrimeSubgroups p where
  toFun k := ⟨(ipExPrimeAsPositive p)^(Multiplicative.toAdd k),⟨Multiplicative.toAdd k,rfl⟩⟩
  map_one' := Subtype.ext (zpow_zero _)
  map_mul' x y := Subtype.ext (zpow_add _ (Multiplicative.toAdd x) (Multiplicative.toAdd y))

private noncomputable def ipExPrimeExponentIso (p : Nat.Primes) :
    Multiplicative ℤ ≃* infiniteEx08PrimeSubgroups p := by
  apply MulEquiv.ofBijective (ipExPrimeExponentHom p)
  constructor
  · intro a b equal
    have same : (ipExPrimeAsPositive p)^(Multiplicative.toAdd a) =
        (ipExPrimeAsPositive p)^(Multiplicative.toAdd b) := congrArg Subtype.val equal
    have cancels : (ipExPrimeAsPositive p)^(Multiplicative.toAdd a-Multiplicative.toAdd b)=1 := by
      rw [zpow_sub,same,mul_inv_cancel]
    have valuation := congrArg ipExPositiveValueHom cancels
    rw [map_zpow,map_one] at valuation
    have pvalue : ipExPositiveValueHom (ipExPrimeAsPositive p) = (p.val : ℚ) := rfl
    rw [pvalue] at valuation
    have zero := infiniteEx08IndependenceByClearingPrimeDenominators p ∅ (Finset.notMem_empty _)
      (Multiplicative.toAdd a-Multiplicative.toAdd b) (fun _ => 0) (by simpa using valuation)
    apply Multiplicative.toAdd.injective
    exact sub_eq_zero.mp zero
  · intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    exact ⟨Multiplicative.ofAdd k,Subtype.ext hk⟩

private noncomputable def ipExPrimeExponentFamilyIso :
    finiteSupportSubgroup (fun _ : Nat.Primes => Multiplicative ℤ) ≃*
    finiteSupportSubgroup (fun p => infiniteEx08PrimeSubgroups p) where
  toFun x := ⟨fun p => ipExPrimeExponentIso p (x.val p),x.property.subset (by
    intro p hp hx
    exact hp ((congrArg (ipExPrimeExponentIso p) hx).trans (map_one _)))⟩
  invFun x := ⟨fun p => (ipExPrimeExponentIso p).symm (x.val p),x.property.subset (by
    intro p hp hx
    exact hp ((congrArg (ipExPrimeExponentIso p).symm hx).trans (map_one _)))⟩
  left_inv x := Subtype.ext (funext fun p => (ipExPrimeExponentIso p).symm_apply_apply (x.val p))
  right_inv x := Subtype.ext (funext fun p => (ipExPrimeExponentIso p).apply_symm_apply (x.val p))
  map_mul' x y := Subtype.ext (funext fun p => map_mul (ipExPrimeExponentIso p) (x.val p) (y.val p))

noncomputable def infiniteEx08PositiveRationalsByInternalSum :
    IpExPositive ≃* finiteSupportSubgroup (fun _ : Nat.Primes => Multiplicative ℤ) :=
  (internalSumIsoByCollecting infiniteEx08PrimeSubgroups infiniteEx08PrimeSubgroupsNormal
    infiniteEx08PrimeSubgroupsGenerate infiniteEx08PrimeSubgroupsIndependent).symm.trans
      ipExPrimeExponentFamilyIso.symm

theorem infiniteEx08NoSquareRootOfTwo (x : IpExPositive) :
    x^2 ≠ ipExPrimeAsPositive ⟨2,Nat.prime_two⟩ := by
  intro h
  have hq := congrArg ipExPositiveValueHom h
  rw [map_pow] at hq
  change (ipExPositiveValue x)^2=(2 : ℚ) at hq
  have primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have valuation := congrArg (padicValRat 2) hq
  have vtwo : padicValRat 2 (2 : ℚ) = 1 := by
    convert padicValRat.self (by decide : 1 < 2) using 1
  rw [padicValRat.pow,vtwo] at valuation
  omega

theorem infiniteEx08RationalsAndPositiveRationalsNotIsomorphic :
    ¬ Nonempty (Multiplicative ℚ ≃* IpExPositive) := by
  rintro ⟨e⟩
  obtain ⟨a,ha⟩ := e.surjective (ipExPrimeAsPositive ⟨2,Nat.prime_two⟩)
  let half := Multiplicative.ofAdd (Multiplicative.toAdd a / 2)
  have two : half^2=a := by
    apply Multiplicative.toAdd.injective
    change 2 • (Multiplicative.toAdd a / 2) = Multiplicative.toAdd a
    rw [nsmul_eq_mul]
    ring
  exact infiniteEx08NoSquareRootOfTwo (e half) ((map_pow e half 2).symm.trans ((congrArg e two).trans ha))

theorem infiniteEx08BothCountable : Countable ℚ ∧ Countable IpExPositive :=
  ⟨inferInstance,(show Function.Injective ipExPositiveValue from fun _ _ => ipExPositiveExt).countable⟩

theorem infiniteEx08BothTorsionFree : IsAddTorsionFree ℚ ∧ IsMulTorsionFree IpExPositive := by
  constructor
  · infer_instance
  · exact infiniteEx08PositiveRationalsByInternalSum.injective.isMulTorsionFree
      infiniteEx08PositiveRationalsByInternalSum.toMonoidHom

end PositiveRationalPrimeGeneration

end

section

section HomomorphismsBetweenProductsAndSums

open Arche.Lessons.Homomorphisms.MapsFromCyclic

private abbrev IpExIntProduct := ℕ → ℤ
private abbrev IpExIntSum := Π₀ _ : ℕ, ℤ

private def ipExIntegerHom {A : Type*} [AddGroup A] (a : A) : ℤ →+ A where
  toFun k := k • a
  map_zero' := zero_zsmul a
  map_add' n m := add_zsmul a n m

private theorem ipExIntegerHomFormula {A : Type*} [AddGroup A] (f : ℤ →+ A) (m : ℤ) :
    f m = m • f 1 := by
  calc
    _ = f (m • (1 : ℤ)) := by simp
    _ = _ := map_zsmul f m (1 : ℤ)

def infiniteEx09EvaluationAtOne (A : Type*) [AddCommGroup A] : (ℤ →+ A) ≃+ A where
  toFun f := f 1
  invFun := ipExIntegerHom
  left_inv f := AddMonoidHom.ext (fun m => (ipExIntegerHomFormula f m).symm)
  right_inv a := one_zsmul a
  map_add' _ _ := rfl

def infiniteEx09HomFromIntegerSum :
    (IpExIntSum →+ ℤ) ≃+ IpExIntProduct where
  toFun f i := f (DFinsupp.single i 1)
  invFun y := DFinsupp.sumAddHom (fun i => ipExIntegerHom (y i))
  left_inv f := by
    apply DFinsupp.addHom_ext
    intro i a
    rw [DFinsupp.sumAddHom_single]
    change a • f (DFinsupp.single i 1) = f (DFinsupp.single i a)
    rw [← map_zsmul]
    congr 1
    ext j
    by_cases h : j=i
    · subst j
      rw [DFinsupp.zsmul_apply,DFinsupp.single_eq_same,DFinsupp.single_eq_same,zsmul_one]
      exact Int.cast_id
    · rw [DFinsupp.zsmul_apply,DFinsupp.single_eq_of_ne h,DFinsupp.single_eq_of_ne h,zsmul_zero]
  right_inv y := by
    funext i
    change DFinsupp.sumAddHom (fun j => ipExIntegerHom (y j)) (DFinsupp.single i 1) = y i
    rw [DFinsupp.sumAddHom_single]
    exact one_zsmul _
  map_add' _ _ := rfl

def infiniteEx09HomToIntegerProductComponents : (ℤ →+ IpExIntProduct) ≃+ (∀ _ : ℕ, ℤ →+ ℤ) where
  toFun f i :=
    { toFun := fun n => f n i
      map_zero' := congrFun (map_zero f) i
      map_add' := fun x y => congrFun (map_add f x y) i }
  invFun f :=
    { toFun := fun n i => f i n
      map_zero' := funext (fun i => map_zero (f i))
      map_add' := fun x y => funext (fun i => map_add (f i) x y) }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def infiniteEx09HomToIntegerProductByCoordinates : (ℤ →+ IpExIntProduct) ≃+ IpExIntProduct :=
  infiniteEx09HomToIntegerProductComponents.trans (AddEquiv.piCongrRight fun _ => infiniteEx09EvaluationAtOne ℤ)

theorem infiniteEx09TwoProductIdentificationsAgree :
    infiniteEx09HomToIntegerProductByCoordinates = infiniteEx09EvaluationAtOne IpExIntProduct := by
  ext
  rfl

def infiniteEx09HomToIntegerSum : (ℤ →+ IpExIntSum) ≃+ IpExIntSum :=
  infiniteEx09EvaluationAtOne _

theorem infiniteEx09HomGroupUncountable : ¬ Countable (IpExIntSum →+ ℤ) := by
  intro co
  let : Countable (IpExIntSum →+ ℤ) := co
  let : Countable IpExIntProduct := infiniteEx09HomFromIntegerSum.surjective.countable
  obtain ⟨f,surj⟩ := exists_surjective_nat IpExIntProduct
  obtain ⟨n,h⟩ := surj (fun j => f j j + 1)
  have impossible := congrFun h n
  omega

theorem infiniteEx09SourceSumCountable : Countable IpExIntSum := by
  classical
  let X := IpExRestricted (fun _ : ℕ => Multiplicative ℤ)
  let : Countable X := infiniteEx06CountableIndexCountableGroupsGiveCountableSum _
  let f (x : IpExIntSum) : X := ⟨fun i => Multiplicative.ofAdd (x i),by
    change Set.Finite {i : ℕ | Multiplicative.ofAdd (x i)≠1}
    apply x.support.finite_toSet.subset
    intro i hi
    exact DFinsupp.mem_support_iff.mpr hi⟩
  apply Function.Injective.countable (f:=f)
  intro x y he
  apply DFinsupp.ext
  intro i
  exact congrArg (fun z : X => (z.val i).toAdd) he

theorem infiniteEx10AgreementOnTheGeneratedSum {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)]
    {K : Type*} [Group K] (f g : (∀ i, G i) →* K)
    [DecidableEq ι] (agrees : ∀ i, f.comp (familyCoordinate G i)=g.comp (familyCoordinate G i))
    (x : ∀ i, G i) (hx : x∈finiteSupportSubgroup G) : f x=g x := by
  have onGenerators : Set.EqOn f g (⋃ i, ((familyCoordinate G i).range : Set (∀ j, G j))) := by
    intro y hy
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp hy
    exact DFunLike.congr_fun (agrees i) a
  apply agreementOnClosureBySubgroup f g _ onGenerators
  rwa [← finiteSupport_iff_closure_coordinateRanges]

private def ipExConstantC2Element : ℕ → IpExC2 := fun _ => ipExC2Nonidentity

theorem infiniteEx10ConstantFamilyNotGenerated :
    ipExConstantC2Element ∉ (finiteSupportSubgroup (fun _ : ℕ => IpExC2)) := by
  intro h
  change (familySupport (fun _ : ℕ => IpExC2) ipExConstantC2Element).Finite at h
  have equality : familySupport (fun _ : ℕ => IpExC2) ipExConstantC2Element = Set.univ := by
    ext i
    change ipExC2Nonidentity≠1 ↔ i∈Set.univ
    exact ⟨fun _ => Set.mem_univ _,fun _ => by decide⟩
  rw [equality] at h
  exact Set.infinite_univ h

theorem infiniteEx10DistinctMapsAgreeOnEveryCoordinate :
    let G := fun _ : ℕ => IpExC2
    let m := QuotientGroup.mk' (finiteSupportSubgroup G)
    m ≠ 1 ∧ ∀ i, m.comp (familyCoordinate G i)=1 := by
  let G := fun _ : ℕ => IpExC2
  let m := QuotientGroup.mk' (finiteSupportSubgroup G)
  constructor
  · intro equality
    have hc : m ipExConstantC2Element = 1 :=
      congrArg (fun f : (∀ i, G i) →* ((∀ i, G i) ⧸ finiteSupportSubgroup G) =>
        f ipExConstantC2Element) equality
    exact infiniteEx10ConstantFamilyNotGenerated ((QuotientGroup.eq_one_iff _).mp hc)
  · intro i
    ext a
    exact (QuotientGroup.eq_one_iff _).mpr (familySumCoordinate G i a).property

theorem infiniteEx02SameFiniteSupportAsTheDirectSum {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] :
    infiniteEx02FiniteSupportBySubgroupTest G = finiteSupportSubgroup G := by
  ext x
  exact Iff.rfl

theorem infiniteEx05A5TimesA5NotSimple :
    ¬ IsSimpleGroup (alternatingGroup (Fin 5) × alternatingGroup (Fin 5)) := by
  let A := alternatingGroup (Fin 5)
  let : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  let e : (Fin 2 → A) ≃* A × A := {
    toFun := fun x => (x 0,x 1)
    invFun := fun x => ![x.1,x.2]
    left_inv := fun x => funext (fun i => by fin_cases i <;> rfl)
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  exact fun simple => infiniteEx05ProductWithTwoNontrivialCoordinatesNotSimple
    (fun _ : Fin 2 => A) 0 1 (by decide) (e.isSimpleGroup_congr.mpr simple)

theorem infiniteEx06UncountableFactorCounterexample :
    ¬ Countable (IpExRestricted (fun _ : ℕ => Multiplicative ℝ)) := by
  intro co
  let : Countable (IpExRestricted (fun _ : ℕ => Multiplicative ℝ)) := co
  let f (x : ℝ) : IpExRestricted (fun _ : ℕ => Multiplicative ℝ) :=
    ipExRestrictedCoordinate _ 0 (Multiplicative.ofAdd x)
  have hi : Function.Injective f := by
    intro x y he
    have exactCoords := congrArg (fun z : IpExRestricted (fun _ : ℕ => Multiplicative ℝ) => z.val 0) he
    change Pi.mulSingle (M:=fun _ : ℕ => Multiplicative ℝ) 0 (Multiplicative.ofAdd x) 0 =
      Pi.mulSingle (M:=fun _ : ℕ => Multiplicative ℝ) 0 (Multiplicative.ofAdd y) 0 at exactCoords
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same] at exactCoords
    exact congrArg Multiplicative.toAdd exactCoords
  exact (Uncountable.not_countable (α:=ℝ)) hi.countable

end HomomorphismsBetweenProductsAndSums

end

section

section Exercise17BinaryBases

open scoped BigOperators
open Module

private theorem infiniteExercise17ScalarCases (r : ZMod 2) : r=0 ∨ r=1 :=
  (by decide : ∀ r : ZMod 2, r=0 ∨ r=1) r

private def infiniteExercise17BinaryScalar {A : Type*} [AddCommGroup A] (r : ZMod 2) (a : A) :=
  if r=0 then 0 else a

@[instance_reducible]
def infiniteExercise17BinaryModule {A : Type*} [AddCommGroup A] (h : ∀ a : A, 2 • a=0) :
    Module (ZMod 2) A where
  smul := infiniteExercise17BinaryScalar
  one_smul a := by
    change infiniteExercise17BinaryScalar 1 a=a
    simp [infiniteExercise17BinaryScalar]
  mul_smul r s a := by
    change infiniteExercise17BinaryScalar (r*s) a =
      infiniteExercise17BinaryScalar r (infiniteExercise17BinaryScalar s a)
    rcases infiniteExercise17ScalarCases r with rfl|rfl <;>
      rcases infiniteExercise17ScalarCases s with rfl|rfl <;> simp [infiniteExercise17BinaryScalar]
  smul_zero r := by
    change infiniteExercise17BinaryScalar r (0 : A)=0
    simp [infiniteExercise17BinaryScalar]
  smul_add r a b := by
    change infiniteExercise17BinaryScalar r (a+b) =
      infiniteExercise17BinaryScalar r a + infiniteExercise17BinaryScalar r b
    rcases infiniteExercise17ScalarCases r with rfl|rfl <;> simp [infiniteExercise17BinaryScalar]
  add_smul r s a := by
    change infiniteExercise17BinaryScalar (r+s) a =
      infiniteExercise17BinaryScalar r a + infiniteExercise17BinaryScalar s a
    have double : a+a=0 := by simpa only [two_nsmul] using h a
    have two : (1 : ZMod 2)+1=0 := by decide
    rcases infiniteExercise17ScalarCases r with rfl|rfl <;>
      rcases infiniteExercise17ScalarCases s with rfl|rfl <;>
      simp [infiniteExercise17BinaryScalar, two, double]
  zero_smul a := by
    change infiniteExercise17BinaryScalar 0 a=0
    simp [infiniteExercise17BinaryScalar]

private theorem infiniteExercise17ZmultiplesAsLine {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (x : A) : AddSubgroup.zmultiples x = (Submodule.span (ZMod 2) {x}).toAddSubgroup := by
  apply le_antisymm
  · exact AddSubgroup.zmultiples_le.mpr (Submodule.subset_span (by simp))
  · change Submodule.span (ZMod 2) {x} ≤ AddSubgroup.toZModSubmodule 2 (AddSubgroup.zmultiples x)
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (AddSubgroup.mem_zmultiples x))

theorem infiniteExercise17BasisLinesInternal {I A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (b : Basis I (ZMod 2) A) :
    (∀ i, (AddSubgroup.zmultiples (b i)).Normal) ∧
    (⨆ i : I, AddSubgroup.zmultiples (b i))=⊤ ∧
    iSupIndep (fun i => AddSubgroup.zmultiples (b i)) ∧
    (∀ i, Nat.card (AddSubgroup.zmultiples (b i))=2) := by
  refine ⟨fun _ => inferInstance,?_,?_,?_⟩
  · simp_rw [infiniteExercise17ZmultiplesAsLine]
    change (⨆ i, (AddSubgroup.toZModSubmodule 2).symm (Submodule.span (ZMod 2) {b i}))=⊤
    rw [← OrderIso.map_iSup,← Submodule.span_range_eq_iSup,b.span_eq,OrderIso.map_top]
  · have indep := b.linearIndependent.iSupIndep_span_singleton
    simp_rw [infiniteExercise17ZmultiplesAsLine]
    change iSupIndep ((AddSubgroup.toZModSubmodule 2).symm ∘ fun i => Submodule.span _ {b i})
    exact indep.map_orderIso (AddSubgroup.toZModSubmodule 2).symm
  · intro i
    rw [Nat.card_zmultiples]
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    apply addOrderOf_eq_prime
    · calc
        (2 : ℕ) • b i = (((2 : ℕ) : ZMod 2)) • b i := (Nat.cast_smul_eq_nsmul _ _ _).symm
        _ = 0 := by rw [ZMod.natCast_self,zero_smul]
    · exact b.ne_zero i

theorem infiniteExercise17BasisFinitaryIndependence {I A : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] (b : Basis I (ZMod 2) A)
    (F : Finset I) (c : I) (outside : c∉F) :
    Disjoint (AddSubgroup.zmultiples (b c)) (⨆ i : F, AddSubgroup.zmultiples (b i.val)) := by
  have full := (iSupIndep_def.mp (infiniteExercise17BasisLinesInternal b).2.2.1) c
  apply full.mono_right
  apply iSup_le
  intro i
  exact le_iSup_of_le i.val (le_iSup_of_le (fun e => outside (e ▸ i.property)) le_rfl)

noncomputable def infiniteExercise17BasisDirectSumByCoefficients {I A : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] (b : Basis I (ZMod 2) A) :
    A ≃+ (I →₀ ZMod 2) := b.repr.toAddEquiv

theorem infiniteExercise17CoordinateOfBasisElement {I A : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] (b : Basis I (ZMod 2) A) (i : I) :
    infiniteExercise17BasisDirectSumByCoefficients b (b i)=Finsupp.single i 1 :=
  b.repr_self i

theorem infiniteExercise17BasisByZorn {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] :
    ∃ B : Set A, ∃ b : Basis B (ZMod 2) A, ∀ i : B, b i=i.val := by
  classical
  let S : Set (Set A) := {B | LinearIndepOn (ZMod 2) id B}
  have empty : ∅ ∈ S := linearIndepOn_empty _ _
  have union_upper (C : Set (Set A)) (all : C ⊆ S)
      (chain : IsChain (· ⊆ ·) C) (_ : C.Nonempty) : ∃ U∈S, ∀ F∈C, F ⊆ U := by
    refine ⟨⋃₀ C,linearIndepOn_sUnion_of_directed chain.directedOn (fun F hF => all hF),?_⟩
    exact fun F hF => Set.subset_sUnion_of_mem hF
  obtain ⟨B,_,maximal⟩ := zorn_subset_nonempty S union_upper ∅ empty
  have spans : Submodule.span (ZMod 2) B=⊤ := by
    apply top_unique
    intro x _
    by_contra outside
    have added : insert x B ∈ S := by
      apply LinearIndepOn.insert' maximal.prop
      intro r hr
      rcases infiniteExercise17ScalarCases r with rfl|rfl
      · rfl
      · change (1 : ZMod 2) • x ∈ Submodule.span (ZMod 2) (id '' B) at hr
        rw [one_smul,Set.image_id] at hr
        exact False.elim (outside hr)
    have same := maximal.eq_of_ge added (Set.subset_insert _ _)
    have mem : x∈B := same.symm ▸ Set.mem_insert x B
    exact outside (Submodule.subset_span mem)
  have independent : LinearIndependent (ZMod 2) (fun i : B => i.val) := maximal.prop
  have range : Set.range (fun i : B => i.val)=B := Subtype.range_coe
  let b := Basis.mk independent (show ⊤ ≤ Submodule.span (ZMod 2) (Set.range (fun i : B => i.val)) by
    rw [range,spans])
  exact ⟨B,b,fun _ => Basis.mk_apply _ _ _⟩

theorem infiniteExercise17BinaryProductHasUncountableBasis :
    ∃ B : Set InfiniteNamedBinaryProduct, ¬ Countable B ∧
      Nonempty (InfiniteNamedBinaryProduct ≃+ (B →₀ ZMod 2)) := by
  let := infiniteExercise17BinaryModule (A:=InfiniteNamedBinaryProduct)
    (fun x => (two_nsmul x).trans (infiniteNamedBinaryDoubleZero x))
  obtain ⟨B,b,_⟩ := infiniteExercise17BasisByZorn (A:=InfiniteNamedBinaryProduct)
  let e := infiniteExercise17BasisDirectSumByCoefficients b
  refine ⟨B,?_,⟨e⟩⟩
  intro countable
  exact infiniteNamedBinaryProductNotCountable e.injective.countable

section GreedyBasisFromListing

variable {A : Type*} [AddCommGroup A] [Module (ZMod 2) A] [DecidableEq A]

private def infiniteExercise17GreedyStages (f : ℕ → A)
    (test : (S : Finset A) → (a : A) → Decidable (a∈Submodule.span (ZMod 2) (S : Set A))) :
    ℕ → Finset A
  | 0 => ∅
  | n+1 =>
      let kept := infiniteExercise17GreedyStages f test n
      @ite _ (f n∈Submodule.span (ZMod 2) (kept : Set A)) (test kept (f n)) kept (insert (f n) kept)

theorem infiniteExercise17GreedySpanningSet (f : ℕ → A) (onto : Function.Surjective f)
    (test : (S : Finset A) → (a : A) → Decidable (a∈Submodule.span (ZMod 2) (S : Set A))) :
    let B : Set A := ⋃ n : ℕ, (infiniteExercise17GreedyStages f test n : Set A)
    LinearIndepOn (ZMod 2) id B ∧ Submodule.span (ZMod 2) B=⊤ := by
  let stages := infiniteExercise17GreedyStages f test
  let B : Set A := ⋃ n : ℕ, (stages n : Set A)
  change LinearIndepOn (ZMod 2) id B ∧ Submodule.span (ZMod 2) B=⊤
  have step (k : ℕ) : stages (k+1) =
      @ite (Finset A) (f k∈Submodule.span (ZMod 2) (stages k : Set A))
        (test (stages k) (f k)) (stages k) (insert (f k) (stages k)) := rfl
  have monotone : Monotone stages := by
    apply monotone_nat_of_le_succ
    intro n
    rw [step]
    split
    · exact le_rfl
    · exact Finset.subset_insert _ _
  have indep (n : ℕ) : LinearIndepOn (ZMod 2) id (stages n : Set A) := by
    induction n with
    | zero => simp [stages,infiniteExercise17GreedyStages]
    | succ k ih =>
        rw [step]
        split
        · exact ih
        · rename_i outside
          rw [Finset.coe_insert]
          apply LinearIndepOn.insert' ih
          intro r hr
          rcases infiniteExercise17ScalarCases r with rfl|rfl
          · rfl
          · change (1 : ZMod 2) • f k ∈ Submodule.span (ZMod 2) (id '' (stages k : Set A)) at hr
            rw [one_smul,Set.image_id] at hr
            exact False.elim (outside hr)
  have every (n : ℕ) : f n∈Submodule.span (ZMod 2) (stages (n+1) : Set A) := by
    rw [step]
    split
    · assumption
    · exact Submodule.subset_span (Finset.mem_insert_self _ _)
  have dir : Directed (· ⊆ ·) (fun n => (stages n : Set A)) := fun i j =>
    ⟨max i j,monotone (le_max_left _ _),monotone (le_max_right _ _)⟩
  refine ⟨linearIndepOn_iUnion_of_directed dir indep,top_unique ?_⟩
  intro a _
  obtain ⟨n,rfl⟩ := onto a
  exact Submodule.span_mono (Set.subset_iUnion (fun n => (stages n : Set A)) (n+1)) (every n)

private def infiniteExercise17DecidableSpan (S : Finset A) (a : A) :
    Decidable (a∈Submodule.span (ZMod 2) (S : Set A)) :=
  decidable_of_iff (∃ f : S → ZMod 2, ∑ i : S, f i • i.val=a)
    (Submodule.mem_span_finset' (R:=ZMod 2)).symm

theorem infiniteExercise17BasisSetFromListing (f : ℕ → A) (onto : Function.Surjective f) :
    ∃ B : Set A, LinearIndepOn (ZMod 2) id B ∧ Submodule.span (ZMod 2) B=⊤ :=
  ⟨_,infiniteExercise17GreedySpanningSet f onto infiniteExercise17DecidableSpan⟩

end GreedyBasisFromListing

end Exercise17BinaryBases

end

section

section RegroupingInternalSum

open Arche.Lessons.Products.InternalDirectProduct
open scoped Pointwise

variable {I G : Type*} [Group G]

/-- Uniqueness supplies a common support, which cannot meet both sides of the partition. -/
theorem exercise11EqualDisjointSupportsAreEmpty {J : Set I} {F₁ F₂ : Finset I}
    (first : (F₁ : Set I) ⊆ J) (second : (F₂ : Set I) ⊆ Jᶜ) (same : F₁=F₂) :
    F₁=∅ ∧ F₂=∅ := by
  have empty : F₁=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    second (show i∈F₂ from same ▸ hi) (first hi)
  exact ⟨empty,same.symm.trans empty⟩

theorem exercise11RegroupingByUniqueReducedSupports
    (J : Set I) (A B : Subgroup G) [A.Normal] [B.Normal]
    (generate : A ⊔ B=⊤)
    (reduced : G → Finset I → Prop)
    (empty : ∀ x, reduced x ∅ → x=1)
    (unique : ∀ x F₁ F₂, reduced x F₁ → reduced x F₂ → F₁=F₂)
    (left : ∀ x ∈ A, ∃ F : Finset I, (F : Set I) ⊆ J ∧ reduced x F)
    (right : ∀ x ∈ B, ∃ F : Finset I, (F : Set I) ⊆ Jᶜ ∧ reduced x F) :
    A ⊓ B=⊥ ∧ Nonempty ((A × B) ≃* G) := by
  have inf : A ⊓ B=⊥ := by
    apply bot_unique
    intro x h
    obtain ⟨F₁,s₁,e₁⟩ := left x h.1
    obtain ⟨F₂,s₂,e₂⟩ := right x h.2
    have e := (exercise11EqualDisjointSupportsAreEmpty s₁ s₂ (unique x F₁ F₂ e₁ e₂)).1
    exact Subgroup.mem_bot.mpr (empty x (e ▸ e₁))
  have full : (A : Set G) * (B : Set G)=Set.univ := by
    have e := congrArg (fun H : Subgroup G => (H : Set G))
      ((commutingProductIsJoin A B (normalFactorsCommuteByCommutator A B inf)).trans generate)
    exact e
  exact ⟨inf,⟨internalIsoByMultiplication A B inf full⟩⟩

private abbrev ip11GeneratedBy (H : I → Subgroup G) (J : Set I) :=
  ⨆ j : J, H j.val

theorem exercise11RegroupInternalDirectSum [DecidableEq I] (H : I → Subgroup G) [∀ i, (H i).Normal]
    (generate : (⨆ i, H i)=⊤) (J : Set I)
    (e : finiteSupportSubgroup (fun i => ↥(H i)) ≃* G)
    (coords : ∀ i (x : H i), e (familySumCoordinate (fun i => ↥(H i)) i x)=x.val) :
    let A := ip11GeneratedBy H J
    let B := ip11GeneratedBy H Jᶜ
    A ⊓ B=⊥ ∧ Nonempty ((A × B) ≃* G) := by
  classical
  intro A B
  have full : A ⊔ B=⊤ := by
    apply top_unique
    rw [← generate]
    apply iSup_le
    intro i
    by_cases h : i∈J
    · exact (le_iSup (fun j : J => H j.val) ⟨i,h⟩).trans le_sup_left
    · exact (le_iSup (fun j : (Jᶜ : Set I) => H j.val) ⟨i,h⟩).trans le_sup_right
  let reduced (x : G) (F : Finset I) : Prop :=
    ∃ f : finiteSupportSubgroup (fun i => ↥(H i)),
      e f=x ∧ familySupport (fun i => ↥(H i)) f.val = F
  have empty (x : G) (hx : reduced x ∅) : x=1 := by
    obtain ⟨f,rfl,hf⟩ := hx
    have eq : f=1 := by
      apply Subtype.ext
      funext i
      by_contra h
      have mem : i ∈ familySupport (fun i => ↥(H i)) f.val := h
      rw [hf] at mem
      exact Finset.notMem_empty i mem
    rw [eq,map_one]
  have unique (x : G) (F₁ F₂ : Finset I) (h₁ : reduced x F₁) (h₂ : reduced x F₂) : F₁=F₂ := by
    obtain ⟨f,xf,hf⟩ := h₁
    obtain ⟨g,xg,hg⟩ := h₂
    have eq : f=g := e.injective (xf.trans xg.symm)
    exact Finset.coe_injective (hf.symm.trans (eq ▸ hg))
  have piece (K : Set I) (x : G) (hx : x ∈ ip11GeneratedBy H K) :
      ∃ F : Finset I, (F : Set I) ⊆ K ∧ reduced x F := by
    let f := e.symm x
    let F := f.property.toFinset
    refine ⟨F,?_,f,e.apply_symm_apply x,f.property.coe_toFinset.symm⟩
    intro i hi
    by_contra no
    let p := (familySumProjection (fun i => ↥(H i)) i).comp e.symm.toMonoidHom
    have hand : ip11GeneratedBy H K ≤ p.ker := by
      apply iSup_le
      intro j y hy
      have inj : e.symm y=familySumCoordinate (fun i => ↥(H i)) j.val ⟨y,hy⟩ := by
        apply e.injective
        rw [e.apply_symm_apply,coords]
      change (e.symm y).val i=1
      rw [inj]
      exact Pi.mulSingle_eq_of_ne (M := fun i => ↥(H i)) (fun (h : i=j.val) => no (h.symm ▸ j.property)) _
    have hi0 : f.val i=1 := hand hx
    exact (f.property.mem_toFinset.mp hi) hi0
  exact exercise11RegroupingByUniqueReducedSupports J A B full reduced empty unique (piece J) (piece Jᶜ)

end RegroupingInternalSum

end

section

section PrimePlaceTorsion
open scoped BigOperators

abbrev PrimePlaceProduct := (p : Nat.Primes) → ZMod p.val

def primePlaceSupport (f : PrimePlaceProduct) : Set Nat.Primes := {p | f p ≠ 0}

def primePlaceFiniteSupport : AddSubgroup PrimePlaceProduct where
  carrier := {f | (primePlaceSupport f).Finite}
  zero_mem' := by
    change (primePlaceSupport 0).Finite
    simp [primePlaceSupport]
  add_mem' {f g} hf hg := by
    change (primePlaceSupport f).Finite at hf
    change (primePlaceSupport g).Finite at hg
    apply (hf.union hg).subset
    intro p hp
    change f p+g p≠0 at hp
    by_cases h : f p=0
    · refine Or.inr ?_
      change g p≠0
      simpa only [h,zero_add] using hp
    · exact Or.inl h
  neg_mem' {f} hf := by
    change (primePlaceSupport f).Finite at hf
    apply hf.subset
    intro p hp
    change -f p≠0 at hp
    exact fun h => hp (by simp [h])

private theorem ip12PrimeDivisorsFinite {n : ℕ} (hn : 0 < n) :
    {p : Nat.Primes | p.val ∣ n}.Finite := by
  have h := (n.divisors.finite_toSet).preimage (f := fun p : Nat.Primes => p.val)
    Subtype.val_injective.injOn
  exact h.subset (fun p hp => Nat.mem_divisors.mpr ⟨hp,hn.ne'⟩)

theorem exercise12TorsionEqFiniteSupport (f : PrimePlaceProduct) :
    f ∈ primePlaceFiniteSupport ↔ IsOfFinAddOrder f := by
  constructor
  · intro hm
    have hs : (primePlaceSupport f).Finite := hm
    let m := ∏ p ∈ hs.toFinset, p.val
    have mp : 0 < m := Finset.prod_pos fun p _ => p.property.pos
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,mp,?_⟩
    ext p
    change m • f p=0
    by_cases h : f p=0
    · simp [h]
    · have pd : p.val ∣ m := Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val)
        (hs.mem_toFinset.mpr h)
      rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff m p.val).mpr pd,zero_mul]
  · intro torsion
    obtain ⟨m,mp,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp torsion
    change (primePlaceSupport f).Finite
    refine (ip12PrimeDivisorsFinite mp).subset (fun p hp => ?_)
    by_contra div
    let : Fact p.val.Prime := ⟨p.property⟩
    have ep : (m : ZMod p.val) * f p=0 := by
      have ep : m • f p=0 := congrFun h p
      rwa [nsmul_eq_mul] at ep
    exact hp ((mul_eq_zero.mp ep).resolve_left ((ZMod.natCast_eq_zero_iff m p.val).not.mpr div))

private noncomputable def ip12DivideOutside (n : ℕ) (f : PrimePlaceProduct) : PrimePlaceProduct :=
  fun p => letI : Fact p.val.Prime := ⟨p.property⟩
    if p.val ∣ n then 0 else (n : ZMod p.val)⁻¹ * f p

theorem exercise12DivideModuloFiniteSupport (f : PrimePlaceProduct) (n : ℕ) (np : 0 < n) :
    n • ip12DivideOutside n f - f ∈ primePlaceFiniteSupport := by
  change (primePlaceSupport (n • ip12DivideOutside n f - f)).Finite
  refine (ip12PrimeDivisorsFinite np).subset (fun p hp => ?_)
  by_contra div
  change ¬p.val ∣ n at div
  let : Fact p.val.Prime := ⟨p.property⟩
  apply hp
  change n • (ip12DivideOutside n f p) - f p=0
  have n0 : (n : ZMod p.val)≠0 := (ZMod.natCast_eq_zero_iff n p.val).not.mpr div
  rw [nsmul_eq_mul,ip12DivideOutside,ite_eq_right div,← mul_assoc,mul_inv_cancel₀ n0,one_mul,sub_self]

theorem exercise12DivisibleQuotient (n : ℕ) (np : 0 < n)
    (x : PrimePlaceProduct ⧸ primePlaceFiniteSupport) :
    ∃ y : PrimePlaceProduct ⧸ primePlaceFiniteSupport, n • y=x := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective primePlaceFiniteSupport x
  refine ⟨QuotientAddGroup.mk' primePlaceFiniteSupport (ip12DivideOutside n f),?_⟩
  rw [← map_nsmul,← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (exercise12DivideModuloFiniteSupport f n np)

private theorem ip12NontrivialConstant :
    (fun p : Nat.Primes => (1 : ZMod p.val)) ∉ primePlaceFiniteSupport := by
  intro h
  have support : primePlaceSupport (fun p : Nat.Primes => (1 : ZMod p.val)) = Set.univ := by
    ext p
    let : Fact p.val.Prime := ⟨p.property⟩
    exact iff_of_true one_ne_zero (Set.mem_univ _)
  change (primePlaceSupport _).Finite at h
  rw [support] at h
  exact Set.infinite_univ h

private theorem ip12ComplementQuotient (D : AddSubgroup PrimePlaceProduct)
    (sup : primePlaceFiniteSupport ⊔ D=⊤) (inf : primePlaceFiniteSupport ⊓ D=⊥) :
    Nonempty (D ≃+ (PrimePlaceProduct ⧸ primePlaceFiniteSupport)) := by
  let q := QuotientAddGroup.mk' primePlaceFiniteSupport
  let r := q.comp D.subtype
  have onto : Function.Surjective r := by
    intro x
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective primePlaceFiniteSupport x
    have mf : f ∈ primePlaceFiniteSupport ⊔ D := sup.symm ▸ AddSubgroup.mem_top _
    obtain ⟨a,ma,b,mb,eq⟩ := AddSubgroup.mem_sup.mp mf
    have qa : q a=0 := (QuotientAddGroup.eq_zero_iff a).mpr ma
    refine ⟨⟨b,mb⟩,?_⟩
    change q b=q f
    rw [← eq,map_add,qa,zero_add]
  have inj : Function.Injective r := (AddMonoidHom.ker_eq_bot_iff r).mp (by
    apply bot_unique
    intro d hd
    have hD : d.val ∈ primePlaceFiniteSupport ⊓ D :=
      ⟨(QuotientAddGroup.eq_zero_iff d.val).mp hd,d.property⟩
    rw [inf,AddSubgroup.mem_bot] at hD
    exact AddSubgroup.mem_bot.mpr (Subtype.ext hD))
  exact ⟨AddEquiv.ofBijective r ⟨inj,onto⟩⟩

theorem exercise12TorsionHasNoComplement (D : AddSubgroup PrimePlaceProduct) :
    ¬ (primePlaceFiniteSupport ⊔ D=⊤ ∧ primePlaceFiniteSupport ⊓ D=⊥) := by
  rintro ⟨sup,inf⟩
  obtain ⟨e⟩ := ip12ComplementQuotient D sup inf
  have dz : D ≠ ⊥ := by
    intro h
    rw [h,sup_bot_eq] at sup
    exact ip12NontrivialConstant (sup.symm ▸ AddSubgroup.mem_top _)
  obtain ⟨f,hf⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp dz
  have nw : ¬ ∀ p, f.val p=0 := fun h => hf (Subtype.ext (funext h))
  obtain ⟨p,hp⟩ := not_forall.mp nw
  obtain ⟨y,hy⟩ := exercise12DivisibleQuotient p.val p.property.pos (e f)
  have he : p.val • e.symm y = f := by
    apply e.injective
    rw [map_nsmul,e.apply_symm_apply,hy]
  have atp : p.val • (e.symm y).val p=f.val p := congrArg (fun z : D => z.val p) he
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul] at atp
  exact hp atp.symm

end PrimePlaceTorsion

end

section

section UnboundedExponents
open Subgroup

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]

private def ip13CommonMultiple (M : ℕ) : ℕ :=
  ((Finset.range (M+1)).erase 0).lcm id

private theorem ip13CommonMultiplePos (M : ℕ) : 0 < ip13CommonMultiple M := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact (Finset.mem_erase.mp hx).1

private theorem ip13DvdCommonMultiple {n M : ℕ} (hn : 0 < n) (le : n ≤ M) :
    n ∣ ip13CommonMultiple M :=
  Finset.dvd_lcm (f := id) (Finset.mem_erase.mpr ⟨hn.ne',Finset.mem_range.mpr (by omega)⟩)

theorem exercise13BoundedExponentsGiveTorsion (M : ℕ) (bounded : ∀ i, Monoid.exponent (G i) ≤ M)
    (f : ∀ i, G i) : IsOfFinOrder f := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨ip13CommonMultiple M,ip13CommonMultiplePos M,?_⟩
  ext i
  change f i ^ ip13CommonMultiple M=1
  have ep : 0 < Monoid.exponent (G i) :=
    Nat.pos_of_ne_zero (Monoid.exponent_ne_zero_of_finite (G := G i))
  have d : Monoid.exponent (G i) ∣ ip13CommonMultiple M := ip13DvdCommonMultiple ep (bounded i)
  exact (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp d) (f i)

private theorem ip13UnboundedElementOrder (h : ∀ M, ∃ i, M < Monoid.exponent (G i)) (M : ℕ) :
    ∃ i, ∃ x : G i, M < orderOf x := by
  by_contra! bounded
  obtain ⟨i,hi⟩ := h (ip13CommonMultiple M)
  have exDiv : Monoid.exponent (G i) ∣ ip13CommonMultiple M :=
    Monoid.exponent_dvd.mpr fun x => ip13DvdCommonMultiple (orderOf_pos x) (bounded i x)
  exact hi.not_ge (Nat.le_of_dvd (ip13CommonMultiplePos M) exDiv)

theorem exercise13UnboundedExponentsGiveInfiniteOrder (h : ∀ M, ∃ i, M < Monoid.exponent (G i)) :
    ∃ f : ∀ i, G i, ¬IsOfFinOrder f := by
  classical
  have maxElt (i : I) : ∃ g : G i, ∀ x : G i, orderOf x ≤ orderOf g := by
    let : Fintype (G i) := Fintype.ofFinite _
    obtain ⟨g,_,mx⟩ := Finset.exists_max_image (Finset.univ : Finset (G i)) orderOf
      ⟨1,Finset.mem_univ _⟩
    exact ⟨g,fun x => mx x (Finset.mem_univ _)⟩
  choose f mf using maxElt
  refine ⟨f,?_⟩
  intro torsion
  obtain ⟨m,mp,e⟩ := torsion.exists_pow_eq_one
  obtain ⟨i,x,hx⟩ := ip13UnboundedElementOrder G h m
  have eq : f i ^ m=1 := congrFun e i
  have d : orderOf (f i) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr eq
  exact hx.not_ge ((mf i x).trans (Nat.le_of_dvd mp d))

theorem exercise13InfiniteOrderIffUnboundedExponents :
    (∃ f : ∀ i, G i, ¬IsOfFinOrder f) ↔ ∀ M, ∃ i, M < Monoid.exponent (G i) := by
  constructor
  · rintro ⟨f,h⟩ M
    by_contra! bounded
    exact h (exercise13BoundedExponentsGiveTorsion G M bounded f)
  · exact exercise13UnboundedExponentsGiveInfiniteOrder G

end UnboundedExponents

end

section

section FiniteSupportNormalSubgroups

open Subgroup

variable {S : Type*} [Group S]

private abbrev Ip15W (S : Type*) [Group S] := finiteSupportSubgroup (fun _ : ℕ => S)

private abbrev ip15Single (j : ℕ) : S →* Ip15W S :=
  familySumCoordinate (fun _ : ℕ => S) j

private theorem ip15At (j : ℕ) (x : S) : (ip15Single j x).val j=x :=
  Pi.mulSingle_eq_same _ _

private theorem ip15Away {i j : ℕ} (h : i≠j) (x : S) : (ip15Single j x).val i=1 :=
  Pi.mulSingle_eq_of_ne (M := fun _ : ℕ => S) h x

def exercise15SupportedOn (J : Set ℕ) : Subgroup (Ip15W S) where
  carrier := {f | ∀ i ∉ J, f.val i=1}
  one_mem' := fun _ _ => rfl
  mul_mem' {f g} hf hg := fun i hi => by change f.val i*g.val i=1; rw [hf i hi,hg i hi,one_mul]
  inv_mem' {f} hf := fun i hi => by change (f.val i)⁻¹=1; rw [hf i hi,inv_one]

instance exercise15SupportedOnNormal (J : Set ℕ) : (exercise15SupportedOn (S := S) J).Normal where
  conj_mem f hf g i hi := by
    change g.val i*f.val i*(g.val i)⁻¹=1
    rw [hf i hi,mul_one,mul_inv_cancel]

def exercise15UnionOfSupports (N : Subgroup (Ip15W S)) : Set ℕ :=
  {i | ∃ f ∈ N, f.val i≠1}

private theorem ip15AssembleFromCoordinates (N : Subgroup (Ip15W S)) (f : Ip15W S)
    (h : ∀ i, f.val i≠1 → ip15Single i (f.val i) ∈ N) :
    f ∈ N := by
  classical
  have fs : (familySupport (fun _ : ℕ => S) f.val).Finite := f.property
  let F := fs.toFinset
  let v (i : ℕ) := ip15Single i (f.val i)
  have commute : (F : Set ℕ).Pairwise (fun i j => Commute (v i) (v j)) := by
    intro i _ j _ ne
    apply Subtype.ext
    exact Pi.mulSingle_commute (f := fun _ : ℕ => S) ne (f.val i) (f.val j)
  have e : F.noncommProd v commute=f := by
    apply Subtype.ext
    change (finiteSupportSubgroup (fun _ : ℕ => S)).subtype (F.noncommProd v commute)=f.val
    rw [Finset.map_noncommProd]
    exact familyProductOverFiniteSupport (fun _ : ℕ => S) f.val F (fun i hi => fs.mem_toFinset.mpr hi)
  rw [← e]
  exact N.noncommProd_mem _ (fun i hi => h i (fs.mem_toFinset.mp hi))

theorem exercise15FiniteFactorsGiveCountableSum [Finite S] : Countable (Ip15W S) := by
  classical
  let size (f : Ip15W S) : ℕ := f.property.toFinset.sup id+1
  let encode (f : Ip15W S) : Σ n : ℕ, Fin n → S :=
    ⟨size f,fun i => f.val i.val⟩
  have outside (f : Ip15W S) (i : ℕ) (hi : size f ≤ i) : f.val i=1 := by
    by_contra ne
    have mem := f.property.mem_toFinset.mpr ne
    have le : i ≤ f.property.toFinset.sup id := Finset.le_sup (f := id) mem
    change f.property.toFinset.sup id+1 ≤ i at hi
    omega
  have inj : Function.Injective encode := by
    intro f g h
    have sizes : size f=size g := congrArg Sigma.fst h
    apply Subtype.ext
    funext i
    by_cases small : i < size f
    · have eq := congrArg (fun e : Σ n : ℕ, Fin n → S =>
          if p : i < e.1 then e.2 ⟨i,p⟩ else 1) h
      simpa only [encode,dite_eq_left small,dite_eq_left (sizes ▸ small)] using eq
    · rw [outside f i (by omega),outside g i (by omega)]
  exact inj.countable

variable [IsSimpleGroup S]

private theorem ip15Centerless (nonabelian : ∃ a b : S, a*b≠b*a) : center S=⊥ := by
  rcases Subgroup.Normal.eq_bot_or_eq_top (center S) with h|h
  · exact h
  · obtain ⟨a,b,ne⟩ := nonabelian
    have bm : b ∈ center S := h.symm ▸ mem_top b
    exact (ne ((mem_center_iff.mp bm) a)).elim

private theorem ip15AllAtPlace (nonabelian : ∃ a b : S, a*b≠b*a) (N : Subgroup (Ip15W S)) [N.Normal]
    (j : ℕ) (hj : j ∈ exercise15UnionOfSupports N) : ∀ x : S, ip15Single j x ∈ N := by
  obtain ⟨f,hf,fn⟩ := hj
  have nc : f.val j ∉ center S := by rw [ip15Centerless nonabelian,mem_bot]; exact fn
  obtain ⟨s,hs⟩ := not_forall.mp (mt mem_center_iff.mpr nc)
  let a := ip15Single j s
  let c := a*f*a⁻¹*f⁻¹
  have hc : c ∈ N := N.mul_mem (‹N.Normal›.conj_mem _ hf a) (N.inv_mem hf)
  have cj : c.val j=s*f.val j*s⁻¹*(f.val j)⁻¹ := by
    change a.val j*f.val j*(a.val j)⁻¹*(f.val j)⁻¹=_
    rw [ip15At]
  have cn : c.val j≠1 := by
    intro h
    apply hs
    rw [cj] at h
    calc
      s*f.val j = (s*f.val j*s⁻¹*(f.val j)⁻¹)*(f.val j)*s := by group
      _ = f.val j*s := by rw [h,one_mul]
  have same : ip15Single j (c.val j)=c := by
    apply Subtype.ext
    funext i
    by_cases e : i=j
    · subst i
      exact ip15At _ _
    · rw [ip15Away e]
      change 1=a.val i*f.val i*(a.val i)⁻¹*(f.val i)⁻¹
      rw [ip15Away e]
      group
  let M := N.comap (ip15Single j)
  have Mnormal : M.Normal := inferInstance
  have mem : c.val j ∈ M := by change ip15Single j (c.val j) ∈ N; rwa [same]
  have neq : M≠⊥ := fun h => cn (mem_bot.mp (h ▸ mem))
  have mtop := (Subgroup.Normal.eq_bot_or_eq_top M).resolve_left neq
  intro x
  change x ∈ M
  rw [mtop]
  exact mem_top x

theorem exercise15EveryNormalIsSupported (nonabelian : ∃ a b : S, a*b≠b*a)
    (N : Subgroup (Ip15W S)) [N.Normal] : N=exercise15SupportedOn (exercise15UnionOfSupports N) := by
  apply le_antisymm
  · intro f hn i hi
    by_contra h
    exact hi ⟨f,hn,h⟩
  · intro f hf
    apply ip15AssembleFromCoordinates N f
    intro i hin
    have iJ : i ∈ exercise15UnionOfSupports N := by
      by_contra m
      exact hin (hf i m)
    exact ip15AllAtPlace nonabelian N i iJ _

theorem exercise15SupportedSetsDistinct :
    Function.Injective (exercise15SupportedOn (S := S)) := by
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have mem (J : Set ℕ) (j : ℕ) : ip15Single j s ∈ exercise15SupportedOn J ↔ j∈J := by
    constructor
    · intro h
      by_contra no
      exact hs ((ip15At j s).symm.trans (h j no))
    · intro h i hi
      have ne : i≠j := fun h' => hi (h'.symm ▸ h)
      exact ip15Away ne s
  intro J K e
  ext j
  rw [← mem J j,← mem K j,e]

theorem exercise15UncountablyManyNormalSubgroups :
    ¬ Countable {N : Subgroup (Ip15W S) // N.Normal} := by
  intro c
  let F : Set ℕ → {N : Subgroup (Ip15W S) // N.Normal} :=
    fun J => ⟨exercise15SupportedOn J,inferInstance⟩
  have inj : Function.Injective F :=
    fun _ _ h => exercise15SupportedSetsDistinct (congrArg Subtype.val h)
  let : Countable (Set ℕ) := inj.countable
  obtain ⟨listing,onto⟩ := exists_surjective_nat (Set ℕ)
  obtain ⟨j,hj⟩ := onto {n : ℕ | n ∉ listing n}
  have e : j∈listing j ↔ j∉listing j := Iff.of_eq (congrArg (fun T : Set ℕ => j ∈ T) hj)
  exact (fun h => (e.mp h) h) (e.mpr (fun h => (e.mp h) h))

end FiniteSupportNormalSubgroups

end

section

section QuotientByFiniteSupport
open scoped BigOperators

private abbrev Ip16P := InfiniteNamedBinaryProduct
private abbrev Ip16W := infiniteNamedBinaryFiniteSupport
private abbrev Ip16Q := Ip16P ⧸ Ip16W

private abbrev ip16Mk := QuotientAddGroup.mk' Ip16W

private theorem ip16Two (a : ZMod 2) : 2 • a=0 :=
  (by decide : ∀ a : ZMod 2, 2 • a=0) a

theorem exercise16QuotientExponentTwo : ∀ x : Ip16Q, 2 • x=0 := by
  intro x
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective Ip16W x
  have two : (2 : ℕ) • f=0 := funext (fun n => ip16Two (f n))
  rw [← map_nsmul,two,map_zero]

theorem exercise16QuotientNontrivial : ∃ x : Ip16Q, x≠0 := by
  refine ⟨ip16Mk (fun _ => 1),?_⟩
  exact (QuotientAddGroup.eq_zero_iff _).not.mpr infiniteNamedBinaryConstantOutsideSum

theorem exercise16QuotientExponent : AddMonoid.exponent Ip16Q = 2 := by
  have div : AddMonoid.exponent Ip16Q ∣ 2 :=
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr exercise16QuotientExponentTwo
  rcases (Nat.dvd_prime Nat.prime_two).mp div with h|h
  · obtain ⟨x,nz⟩ := exercise16QuotientNontrivial
    have d : AddMonoid.exponent Ip16Q ∣ 1 := by rw [h]
    have e := (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mp d) x
    rw [one_nsmul] at e
    exact (nz e).elim
  · exact h

/-- Translating the finite-support subgroup gives exactly the fibre of any coset. -/
noncomputable def exercise16CosetEquivFiniteSupport (q : Ip16Q) :
    Ip16W ≃ {f : Ip16P // ip16Mk f=q} := by
  let f := (QuotientAddGroup.mk'_surjective Ip16W q).choose
  have hf : ip16Mk f=q := (QuotientAddGroup.mk'_surjective Ip16W q).choose_spec
  exact
    { toFun := fun w => ⟨f+w.val,by
        have ew : ip16Mk w.val=0 := (QuotientAddGroup.eq_zero_iff _).mpr w.property
        rw [map_add,hf,ew,add_zero]⟩
      invFun := fun x => ⟨x.val-f,(QuotientAddGroup.eq_zero_iff _).mp (by
        change ip16Mk (x.val-f)=0
        rw [map_sub,x.property,hf,sub_self])⟩
      left_inv := fun w => Subtype.ext (show f+w.val-f=w.val by abel)
      right_inv := fun x => Subtype.ext (show f+(x.val-f)=x.val by abel) }

private theorem ip16FiniteSupportInfinite : Infinite Ip16W := by
  apply Infinite.of_injective (fun i : ℕ =>
    (⟨infiniteNamedBinaryCoordinate i,infiniteNamedBinaryCoordinateHasFiniteSupport i⟩ : Ip16W))
  intro i j h
  by_contra e
  have eq := congrArg (fun w : Ip16W => w.val i) h
  change (if i=i then (1 : ZMod 2) else 0) = (if j=i then 1 else 0) at eq
  have ne : j≠i := Ne.symm e
  simp [ne] at eq

theorem exercise16CosetsCountablyInfinite (q : Ip16Q) :
    Countable {f : Ip16P // ip16Mk f=q} ∧ Infinite {f : Ip16P // ip16Mk f=q} := by
  let : Countable Ip16W := infiniteNamedBinaryDirectSumCountable
  let : Infinite Ip16W := ip16FiniteSupportInfinite
  exact ⟨(exercise16CosetEquivFiniteSupport q).symm.injective.countable,
    Infinite.of_injective _ (exercise16CosetEquivFiniteSupport q).injective⟩

theorem exercise16QuotientUncountableByCosets : ¬ Countable Ip16Q := by
  intro cq
  let : ∀ q : Ip16Q, Countable {f : Ip16P // ip16Mk f=q} :=
    fun q => (exercise16CosetsCountablyInfinite q).1
  let embed : Ip16P → Σ q : Ip16Q, {f : Ip16P // ip16Mk f=q} :=
    fun f => ⟨ip16Mk f,⟨f,rfl⟩⟩
  have inj : Function.Injective embed :=
    fun _ _ e => congrArg (fun u : Σ q : Ip16Q, {f : Ip16P // ip16Mk f=q} => u.2.val) e
  exact infiniteNamedBinaryProductNotCountable inj.countable

private def ip16Alternating : Ip16P := fun i => if i % 2 = 0 then 1 else 0
private def ip16AlternatingOther : Ip16P := fun i => if i % 2 = 0 then 0 else 1

theorem exercise16AlternatingCosetsDistinct :
    ip16Mk ip16Alternating ≠ ip16Mk ip16AlternatingOther := by
  have e : ip16Alternating-ip16AlternatingOther=fun _ => 1 := by
    funext i
    change (if i%2=0 then (1 : ZMod 2) else 0) - (if i%2=0 then 0 else 1) = 1
    split <;> decide
  intro h
  have diff : ip16Mk (ip16Alternating-ip16AlternatingOther)=0 := by rw [map_sub,h,sub_self]
  rw [e] at diff
  exact infiniteNamedBinaryConstantOutsideSum ((QuotientAddGroup.eq_zero_iff _).mp diff)

-- An initial digit 1 marks the length; the first digit of the input is least significant.
private def ip16PrefixCode : List Bool → ℕ
  | [] => 1
  | b::t => b.toNat + 2 * ip16PrefixCode t

private theorem ip16PrefixCodeInterval (w : List Bool) :
    2^w.length ≤ ip16PrefixCode w ∧ ip16PrefixCode w < 2^(w.length+1) := by
  induction w with
  | nil => decide
  | cons b w h =>
    rcases h with ⟨lo,hi⟩
    cases b <;> simp only [ip16PrefixCode,List.length_cons,pow_succ,Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem ip16PrefixCodeInj : Function.Injective ip16PrefixCode := by
  intro a
  induction a with
  | nil =>
    intro b e
    cases b with
    | nil => rfl
    | cons h t =>
      have lo := (ip16PrefixCodeInterval t).1
      have pos : 0 < 2^t.length := pow_pos (by decide) _
      cases h <;> simp only [ip16PrefixCode,Bool.toNat_false,Bool.toNat_true] at e <;> omega
  | cons h t ih =>
    intro b e
    cases b with
    | nil =>
      have lo := (ip16PrefixCodeInterval t).1
      have pos : 0 < 2^t.length := pow_pos (by decide) _
      cases h <;> simp only [ip16PrefixCode,Bool.toNat_false,Bool.toNat_true] at e <;> omega
    | cons k w =>
      have hd : h=k := by cases h <;> cases k <;>
        simp only [ip16PrefixCode,Bool.toNat_false,Bool.toNat_true] at e <;> first | rfl | omega
      subst k
      have tl : ip16PrefixCode t=ip16PrefixCode w := by simp only [ip16PrefixCode] at e; omega
      rw [ih tl]

private def ip16Prefix (s : Ip16P) (n : ℕ) : List Bool :=
  List.ofFn (fun j : Fin n => decide (s j.val=1))

private theorem ip16PrefixLength (s : Ip16P) (n : ℕ) : (ip16Prefix s n).length=n :=
  List.length_ofFn

private def ip16Prefixes (s : Ip16P) : Set ℕ := Set.range (fun n => ip16PrefixCode (ip16Prefix s n))

private theorem ip16PrefixesInfinite (s : Ip16P) : (ip16Prefixes s).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b e
  have len := congrArg List.length (ip16PrefixCodeInj e)
  simpa only [ip16PrefixLength] using len

private theorem ip16PrefixIndexBound (s : Ip16P) (n : ℕ) :
    n ≤ ip16PrefixCode (ip16Prefix s n) := by
  have lo := (ip16PrefixCodeInterval (ip16Prefix s n)).1
  rw [ip16PrefixLength] at lo
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := n))).trans lo

private def ip16Characteristic (s : Ip16P) : Ip16P := fun k =>
  if ∃ n : Fin (k+1), ip16PrefixCode (ip16Prefix s n.val)=k then 1 else 0

private theorem ip16CharacteristicAt (s : Ip16P) (k : ℕ) :
    ip16Characteristic s k=1 ↔ k∈ip16Prefixes s := by
  unfold ip16Characteristic
  split
  next h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨fun _ => ⟨n.val,hn⟩,fun _ => rfl⟩
  next h =>
    refine ⟨fun e => (zero_ne_one e).elim,?_⟩
    rintro ⟨n,hn⟩
    have le := ip16PrefixIndexBound s n
    change ip16PrefixCode (ip16Prefix s n)=k at hn
    rw [hn] at le
    exact (h ⟨⟨n,by omega⟩,hn⟩).elim

private theorem ip16BitCharacter (s : Ip16P) (k : ℕ) :
    ip16Characteristic s k=0 ↔ k∉ip16Prefixes s := by
  have one := ip16CharacteristicAt s k
  rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) (ip16Characteristic s k) with zero|o
  · rw [zero] at one ⊢
    simp at one ⊢
    exact one
  · rw [o] at one ⊢
    simp at one ⊢
    exact one

private theorem ip16BinaryAtMostOne (a b : ZMod 2) (h : decide (a=1)=decide (b=1)) :
    a=b := (by decide : ∀ a b : ZMod 2, decide (a=1)=decide (b=1) → a=b) a b h

private theorem ip16IntersectionFinite (s t : Ip16P) {m : ℕ} (d : s m≠t m) :
    (ip16Prefixes s ∩ ip16Prefixes t).Finite := by
  refine ((Set.finite_Iic m).image fun n => ip16PrefixCode (ip16Prefix s n)).subset ?_
  rintro k ⟨⟨n,hn⟩,⟨n',hn'⟩⟩
  have same := ip16PrefixCodeInj (hn.trans hn'.symm)
  have lengthEq : n=n' := by
    have e := congrArg List.length same
    simpa only [ip16PrefixLength] using e
  subst n'
  refine ⟨n,?_,hn⟩
  show n ≤ m
  by_contra! nm
  apply d
  have bits := congrFun (List.ofFn_injective same) (⟨m,nm⟩ : Fin n)
  exact ip16BinaryAtMostOne _ _ bits

theorem exercise16PrefixInjection :
    Function.Injective (fun s : Ip16P => ip16Mk (ip16Characteristic s)) := by
  intro s t e
  by_contra ne
  obtain ⟨m,hm⟩ := not_forall.mp (fun h => ne (funext h))
  have small := ip16IntersectionFinite s t hm
  have infinite : (ip16Prefixes s \ ip16Prefixes t).Infinite := by
    have h := (ip16PrefixesInfinite s).sdiff small
    exact h.mono (by intro x hx; exact ⟨hx.1,fun xt => hx.2 ⟨hx.1,xt⟩⟩)
  change ip16Mk (ip16Characteristic s)=ip16Mk (ip16Characteristic t) at e
  have dd : ip16Mk (ip16Characteristic s-ip16Characteristic t)=0 := by rw [map_sub,e,sub_self]
  have finite : (infiniteNamedBinaryPlaces (ip16Characteristic s-ip16Characteristic t)).Finite :=
    (QuotientAddGroup.eq_zero_iff _).mp dd
  apply infinite
  refine finite.subset (fun k hk => ?_)
  change ip16Characteristic s k-ip16Characteristic t k≠0
  rw [(ip16CharacteristicAt s k).mpr hk.1,(ip16BitCharacter t k).mpr hk.2,sub_zero]
  exact one_ne_zero

theorem exercise16QuotientUncountableByPrefixes : ¬ Countable Ip16Q := by
  intro cq
  exact infiniteNamedBinaryProductNotCountable exercise16PrefixInjection.countable

end QuotientByFiniteSupport

end

section

section TwoInfiniteDecompositions

open scoped BigOperators

private abbrev Ip18W := ℕ →₀ ZMod 2

noncomputable def exercise18A (n : ℕ) : Ip18W := Finsupp.single n 1

noncomputable def exercise18B : ℕ → Ip18W
  | 0 => exercise18A 0
  | n+1 => exercise18A n+exercise18A (n+1)

private theorem ip18Double (x : Ip18W) : x+x=0 := by
  ext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (x i)

theorem exercise18Telescoping (n : ℕ) :
    (∑ i ∈ Finset.range (n+1),exercise18B i)=exercise18A n := by
  induction n with
  | zero => simp [exercise18B]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,exercise18B,← add_assoc,ip18Double,zero_add]

private theorem ip18AAt (n : ℕ) : exercise18A n n=1 :=
  Finsupp.single_eq_same

private theorem ip18AAway {i j : ℕ} (h : i≠j) : exercise18A j i=0 :=
  Finsupp.single_eq_of_ne h

private theorem ip18BAt (n : ℕ) : exercise18B n n=1 := by
  cases n with
  | zero => exact ip18AAt 0
  | succ n =>
    change exercise18A n (n+1)+exercise18A (n+1) (n+1)=1
    rw [ip18AAway (by omega),ip18AAt,zero_add]

private theorem ip18BAwayWhenLt {i j : ℕ} (h : j < i) : exercise18B j i=0 := by
  cases j with
  | zero => exact ip18AAway (by omega)
  | succ j =>
    change exercise18A j i+exercise18A (j+1) i=0
    rw [ip18AAway (by omega),ip18AAway (by omega),zero_add]

private theorem ip18ByLargestPlace (v : ℕ → Ip18W) (diag : ∀ m, v m m=1)
    (below : ∀ i j, j < i → v j i=0) : LinearIndependent (ZMod 2) v := by
  rw [linearIndependent_iff_injective_finsuppLinearCombination]
  apply (Finsupp.linearCombination (ZMod 2) v).ker_eq_bot.mp
  apply bot_unique
  intro c hc
  by_contra hb
  have nz : c≠0 := by simpa only [Submodule.mem_bot] using hb
  have nonempty : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr nz
  let m := c.support.max' nonempty
  have hm : m∈c.support := Finset.max'_mem _ _
  have fz : Finsupp.linearCombination (ZMod 2) v c=0 := hc
  have atM := congrArg (fun x : Ip18W => x m) fz
  change (Finsupp.linearCombination (ZMod 2) v c) m=0 at atM
  rw [Finsupp.linearCombination_apply,Finsupp.sum,Finsupp.finsetSum_apply] at atM
  have k : (∑ i ∈ c.support, (c i • v i) m)=c m := by
    rw [Finset.sum_eq_single m]
    · rw [Finsupp.smul_apply,diag,smul_eq_mul,mul_one]
    · intro i hi im
      have le := Finset.le_max' c.support i hi
      have lt : i < m := lt_of_le_of_ne le im
      rw [Finsupp.smul_apply,below m i lt,smul_zero]
    · exact fun h => (h hm).elim
  exact Finsupp.mem_support_iff.mp hm (k.symm.trans atM)

theorem exercise18AIndependent : LinearIndependent (ZMod 2) exercise18A :=
  ip18ByLargestPlace _ ip18AAt (fun _ _ h => ip18AAway h.ne')

theorem exercise18BIndependent : LinearIndependent (ZMod 2) exercise18B :=
  ip18ByLargestPlace _ ip18BAt (fun _ _ h => ip18BAwayWhenLt h)

private theorem ip18ASpans : Submodule.span (ZMod 2) (Set.range exercise18A)=⊤ := by
  apply top_unique
  intro f _
  rw [← Finsupp.sum_single f]
  apply Submodule.sum_mem
  intro i _
  have h := (Submodule.subset_span (Set.mem_range_self i) :
    exercise18A i ∈ Submodule.span (ZMod 2) (Set.range exercise18A))
  have eq : Finsupp.single i (f i)=f i • exercise18A i := by
    rw [exercise18A,Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [eq]
  exact Submodule.smul_mem _ _ h

private theorem ip18BSpans : Submodule.span (ZMod 2) (Set.range exercise18B)=⊤ := by
  apply top_unique
  rw [← ip18ASpans]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [← exercise18Telescoping i]
  exact Submodule.sum_mem _ (fun j _ => Submodule.subset_span (Set.mem_range_self j))

theorem exercise18BothDecompose :
    (iSupIndep (fun i => Submodule.span (ZMod 2) {exercise18A i}) ∧
      (⨆ i, Submodule.span (ZMod 2) {exercise18A i})=⊤) ∧
    (iSupIndep (fun i => Submodule.span (ZMod 2) {exercise18B i}) ∧
      (⨆ i, Submodule.span (ZMod 2) {exercise18B i})=⊤) := by
  have spanFamily (v : ℕ → Ip18W) :
      (⨆ i, Submodule.span (ZMod 2) {v i})=Submodule.span (ZMod 2) (Set.range v) := by
    rw [← Submodule.span_iUnion,Set.iUnion_singleton_eq_range]
  exact ⟨⟨exercise18AIndependent.iSupIndep_span_singleton,(spanFamily _).trans ip18ASpans⟩,
    ⟨exercise18BIndependent.iSupIndep_span_singleton,(spanFamily _).trans ip18BSpans⟩⟩

private theorem ip18MemCyclic (x v : Ip18W) :
    x ∈ Submodule.span (ZMod 2) {v} ↔ x=0 ∨ x=v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    rcases (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a with rfl|rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl|rfl)
    · exact ⟨0,zero_smul _ _⟩
    · exact ⟨1,one_smul _ _⟩

theorem exercise18SummandIsCyclic (v : Ip18W) :
    (Submodule.span (ZMod 2) {v}).toAddSubgroup=AddSubgroup.zmultiples v := by
  apply le_antisymm
  · intro x hx
    rcases (ip18MemCyclic x v).mp hx with rfl|rfl
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.mem_zmultiples _
  · exact AddSubgroup.zmultiples_le.mpr (Submodule.mem_span_singleton_self v)

theorem exercise18NewSummand (n : ℕ) :
    Submodule.span (ZMod 2) {exercise18B 1} ≠ Submodule.span (ZMod 2) {exercise18A n} := by
  intro h
  have mem : exercise18B 1 ∈ Submodule.span (ZMod 2) {exercise18A n} :=
    h ▸ Submodule.mem_span_singleton_self _
  have atOne := ip18BAt 1
  have atZero : exercise18B 1 0=1 := by
    change exercise18A 0 0+exercise18A 1 0=1
    rw [ip18AAt,ip18AAway (by decide : (0 : ℕ)≠1),add_zero]
  rcases (ip18MemCyclic _ _).mp mem with zero|equal
  · rw [zero] at atOne
    exact zero_ne_one atOne
  · by_cases e : n=0
    · subst n
      rw [equal,ip18AAway (by decide : (1 : ℕ)≠0)] at atOne
      exact zero_ne_one atOne
    · rw [equal,ip18AAway (Ne.symm e)] at atZero
      exact zero_ne_one atZero

private theorem ip18SubmoduleGroups (v : ℕ → Ip18W)
    (hi : iSupIndep (fun i => Submodule.span (ZMod 2) {v i}))
    (hg : (⨆ i, Submodule.span (ZMod 2) {v i})=⊤) :
    iSupIndep (fun i => AddSubgroup.zmultiples (v i)) ∧
      (⨆ i, AddSubgroup.zmultiples (v i))=⊤ := by
  let e := (AddSubgroup.toZModSubmodule (M := Ip18W) 2).symm
  have transform (i : ℕ) : e (Submodule.span (ZMod 2) {v i})=AddSubgroup.zmultiples (v i) :=
    exercise18SummandIsCyclic _
  have indep := hi.map_orderIso e
  have eq : e ∘ (fun i => Submodule.span (ZMod 2) {v i}) = (fun i => AddSubgroup.zmultiples (v i)) :=
    funext transform
  have gen := congrArg e hg
  rw [OrderIso.map_iSup,OrderIso.map_top] at gen
  change (⨆ i, (e ∘ fun i => Submodule.span (ZMod 2) {v i}) i)=⊤ at gen
  rw [eq] at indep gen
  exact ⟨indep,gen⟩

theorem exercise18BothInternalGroupDecompositions :
    (iSupIndep (fun i => AddSubgroup.zmultiples (exercise18A i)) ∧
      (⨆ i, AddSubgroup.zmultiples (exercise18A i))=⊤) ∧
    (iSupIndep (fun i => AddSubgroup.zmultiples (exercise18B i)) ∧
      (⨆ i, AddSubgroup.zmultiples (exercise18B i))=⊤) :=
  ⟨ip18SubmoduleGroups _ exercise18BothDecompose.1.1 exercise18BothDecompose.1.2,
    ip18SubmoduleGroups _ exercise18BothDecompose.2.1 exercise18BothDecompose.2.2⟩

theorem exercise18NewCyclicSummand (n : ℕ) :
    AddSubgroup.zmultiples (exercise18B 1) ≠ AddSubgroup.zmultiples (exercise18A n) := by
  intro h
  apply exercise18NewSummand n
  apply (AddSubgroup.toZModSubmodule (M := Ip18W) 2).symm.injective
  change (Submodule.span (ZMod 2) {exercise18B 1}).toAddSubgroup =
    (Submodule.span (ZMod 2) {exercise18A n}).toAddSubgroup
  rw [exercise18SummandIsCyclic,exercise18SummandIsCyclic,h]

end TwoInfiniteDecompositions

end

section

section BinaryBlockPermutations
open scoped BigOperators

private abbrev Ip19P := ℕ → ZMod 2
private abbrev Ip19W := ℕ →₀ ZMod 2
private abbrev Ip19Blocks := ℕ × ZMod 2

private theorem ip19Double (a : ZMod 2) : a+a=0 :=
  (by decide : ∀ a : ZMod 2, a+a=0) a

private theorem ip19Binary (a : ZMod 2) : a=0 ∨ a=1 :=
  (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) a

private def ip19BlockPerm (f : Ip19P) : Equiv.Perm Ip19Blocks where
  toFun p := (p.1,p.2+f p.1)
  invFun p := (p.1,p.2+f p.1)
  left_inv := fun p => Prod.ext rfl (by simp [add_assoc,ip19Double])
  right_inv := fun p => Prod.ext rfl (by simp [add_assoc,ip19Double])

private def ip19BlockHom : Multiplicative Ip19P →* Equiv.Perm Ip19Blocks where
  toFun f := ip19BlockPerm f.toAdd
  map_one' := Equiv.ext (fun p => Prod.ext rfl (by change p.2+0=p.2; simp))
  map_mul' f g := Equiv.ext (fun p => Prod.ext rfl (by
    change p.2+(f.toAdd p.1+g.toAdd p.1)=(p.2+g.toAdd p.1)+f.toAdd p.1
    ac_rfl))

private def ip19BlockEquiv : ℕ ≃ Ip19Blocks := Nat.divModEquiv 2

/-- Both the point labels and the block indices are shifted down by one from the lesson. -/
def exercise19PointwiseSwaps : Multiplicative Ip19P →* Equiv.Perm ℕ where
  toFun f := ip19BlockEquiv.symm.permCongr (ip19BlockHom f)
  map_one' := by rw [map_one]; exact ip19BlockEquiv.symm.permCongr_refl
  map_mul' f g := by
    rw [map_mul]
    ext x
    simp [Equiv.permCongr_apply,Equiv.Perm.mul_apply]

theorem exercise19BlockAction (f : Ip19P) (n : ℕ) (b : ZMod 2) :
    exercise19PointwiseSwaps (Multiplicative.ofAdd f) (ip19BlockEquiv.symm (n,b)) =
      ip19BlockEquiv.symm (n,b+f n) := by
  change ip19BlockEquiv.symm (ip19BlockPerm f (ip19BlockEquiv (ip19BlockEquiv.symm (n,b))))=_
  rw [Equiv.apply_symm_apply]
  rfl

theorem exercise19ProductInjective : Function.Injective exercise19PointwiseSwaps := by
  intro f g h
  apply (Multiplicative.toAdd.injective)
  funext n
  have he := congrArg (fun s : Equiv.Perm ℕ => s (ip19BlockEquiv.symm (n,0))) h
  change exercise19PointwiseSwaps (Multiplicative.ofAdd f.toAdd) _ =
    exercise19PointwiseSwaps (Multiplicative.ofAdd g.toAdd) _ at he
  rw [exercise19BlockAction,exercise19BlockAction] at he
  have hv := congrArg Prod.snd (ip19BlockEquiv.symm.injective he)
  simpa only [zero_add] using hv

private noncomputable def ip19FiniteInclusion : Multiplicative Ip19W →* Multiplicative Ip19P :=
  Finsupp.coeFnAddHom.toMultiplicative

noncomputable def exercise19FiniteSwaps : Multiplicative Ip19W →* Equiv.Perm ℕ :=
  exercise19PointwiseSwaps.comp ip19FiniteInclusion

theorem exercise19FiniteSwapInjective : Function.Injective exercise19FiniteSwaps :=
  exercise19ProductInjective.comp (fun _ _ h => Multiplicative.toAdd.injective (Finsupp.ext (congrFun h)))

noncomputable abbrev ip19Generator (i : ℕ) : Multiplicative Ip19W :=
  Multiplicative.ofAdd (Finsupp.single i 1)

def ip19Swap (i : ℕ) : Equiv.Perm ℕ :=
  Equiv.swap (2*i) (2*i+1)

private theorem ip19PointFormula (i : ℕ) (b : ZMod 2) :
    ip19BlockEquiv.symm (i,b)=2*i+b.val := by
  change i*2+b.val=2*i+b.val
  rw [Nat.mul_comm i 2]

theorem exercise19OnSingle (i : ℕ) : exercise19FiniteSwaps (ip19Generator i)=ip19Swap i := by
  ext x
  obtain ⟨⟨j,b⟩,rfl⟩ := ip19BlockEquiv.symm.surjective x
  change exercise19PointwiseSwaps (Multiplicative.ofAdd (Finsupp.single i 1 : Ip19W))
    (ip19BlockEquiv.symm (j,b))=_
  rw [exercise19BlockAction]
  by_cases e : j=i
  · subst j
    rcases ip19Binary b with rfl|rfl
    · simp [ip19PointFormula,ip19Swap,ZMod.val_one'' (by decide : 2 ≠ 1)]
    · have h : (1 : ZMod 2)+1=0 := by decide
      simp only [Finsupp.single_eq_same,h,ip19PointFormula,ip19Swap]
      change 2*i+0=Equiv.swap (2*i) (2*i+1) (2*i+1)
      rw [Equiv.swap_apply_right,Nat.add_zero]
  · have off : (Finsupp.single i 1 : Ip19W) j=0 := Finsupp.single_eq_of_ne e
    rw [off,add_zero,ip19PointFormula,ip19Swap,Equiv.swap_apply_of_ne_of_ne]
    · have lt := b.val_lt
      omega
    · have lt := b.val_lt
      omega

private theorem ip19SumExpression (f : Ip19W) :
    Multiplicative.ofAdd f = (f.support.toList.map fun i => ip19Generator i).prod := by
  apply Multiplicative.toAdd.injective
  change f = (f.support.toList.map fun i => Finsupp.single i (1 : ZMod 2)).sum
  rw [Finset.sum_map_toList]
  nth_rw 1 [← Finsupp.sum_single f]
  apply Finset.sum_congr rfl
  intro i hi
  have ne := Finsupp.mem_support_iff.mp hi
  rcases ip19Binary (f i) with h|h
  · exact (ne h).elim
  · rw [h]

theorem exercise19FiniteSwapFormula (f : Ip19W) :
    exercise19FiniteSwaps (Multiplicative.ofAdd f) = (f.support.toList.map ip19Swap).prod := by
  rw [ip19SumExpression f,map_list_prod]
  simp [List.map_map,Function.comp_def,exercise19OnSingle]

theorem exercise19FiniteUniqueness (F : Multiplicative Ip19W →* Equiv.Perm ℕ)
    (h : ∀ i, F (ip19Generator i)=ip19Swap i) : F=exercise19FiniteSwaps := by
  apply MonoidHom.ext
  intro f
  change F (Multiplicative.ofAdd f.toAdd)=exercise19FiniteSwaps (Multiplicative.ofAdd f.toAdd)
  rw [exercise19FiniteSwapFormula,ip19SumExpression f.toAdd,map_list_prod]
  simp [List.map_map,Function.comp_def,h]

theorem exercise19PermutationsUncountable :
    ¬ Countable (Equiv.Perm ℕ) := by
  intro c
  apply infiniteNamedBinaryProductNotCountable
  exact (exercise19ProductInjective.comp Multiplicative.ofAdd.injective).countable

end BinaryBlockPermutations

end

section

section FinitaryPermutationsVersusSum

open Equiv Equiv.Perm

private abbrev Ip20C2 := ℤˣ
private abbrev ip20Sym (n : ℕ) := Equiv.Perm (Fin (n+2))
private abbrev ip20First (n : ℕ) : Fin (n+2) := ⟨0,by omega⟩
private abbrev ip20Second (n : ℕ) : Fin (n+2) := ⟨1,by omega⟩
private abbrev ip20T (n : ℕ) : ip20Sym n := Equiv.swap (ip20First n) (ip20Second n)
private theorem ip20FirstNeSecond (n : ℕ) : ip20First n≠ip20Second n :=
  fun h => (by decide : (0 : ℕ)≠1) (congrArg Fin.val h)

private theorem ip20FiniteMapsDetermined (n : ℕ) (f g : ip20Sym n →* Ip20C2)
    (h : f (ip20T n)=g (ip20T n)) : f=g := by
  apply MonoidHom.ext
  intro σ
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact f.map_one.trans g.map_one.symm
  | mul_swap σ x y ne ih =>
    have c := Equiv.Perm.isConj_swap (ip20FirstNeSecond n) ne
    have cf := isConj_iff_eq.mp (f.map_isConj c)
    have cg := isConj_iff_eq.mp (g.map_isConj c)
    rw [map_mul,map_mul,ih,← cf,← cg,h]

private noncomputable def ip20FiniteHomEquiv (n : ℕ) :
    (ip20Sym n →* Ip20C2) ≃ Ip20C2 := by
  apply Equiv.ofBijective (fun f => f (ip20T n))
  refine ⟨fun f g h => ip20FiniteMapsDetermined n f g h,?_⟩
  intro v
  rcases Int.units_eq_one_or v with h|h
  · exact ⟨1,h.symm⟩
  · exact ⟨Equiv.Perm.sign,(Equiv.Perm.sign_swap (ip20FirstNeSecond n)).trans h.symm⟩

theorem exercise20FiniteSymmetricTwoMaps (n : ℕ) :
    Nat.card (ip20Sym n →* Ip20C2)=2 := by
  rw [Nat.card_congr (ip20FiniteHomEquiv n)]
  let e : Ip20C2 ≃ Fin 2 :=
    { toFun := fun x => if x=1 then 0 else 1
      invFun := fun i => if i=0 then 1 else -1
      left_inv := fun x => by
        rcases Int.units_eq_one_or x with h|h <;> subst x <;> decide
      right_inv := by decide }
  rw [Nat.card_congr e,Nat.card_fin]

private abbrev Ip20FSym := infiniteNamedFinitaryPermutations

private def ip20OfPrefix (n : ℕ) : Equiv.Perm {i : ℕ // i < n} →* Ip20FSym :=
  (Equiv.Perm.ofSubtype (p := fun i : ℕ => i < n)).codRestrict _ fun σ => by
    change (infiniteNamedMovedPoints (Equiv.Perm.ofSubtype σ)).Finite
    apply (Set.finite_Iio n).subset
    intro i hi
    by_contra ht
    exact hi (Equiv.Perm.ofSubtype_apply_of_not_mem σ ht)

private theorem ip20SwapOfPrefix (n : ℕ) (a b : {i : ℕ // i < n}) :
    ip20OfPrefix n (Equiv.swap a b)=infiniteNamedFinitarySwap a.val b.val :=
  Subtype.ext (Equiv.Perm.ofSubtype_swap_eq a b)

private theorem ip20EveryFinitaryInPrefix (f : Ip20FSym) :
    ∃ (n : ℕ) (σ : Equiv.Perm {i : ℕ // i < n}), ip20OfPrefix n σ=f := by
  obtain ⟨n,hf⟩ := infiniteNamedFinitaryPermutationHasBound f
  let e := Equiv.Perm.subtypeEquivSubtypePerm (fun i : ℕ => i < n)
  let fixed : {u : Equiv.Perm ℕ // ∀ a, ¬ a < n → u a=a} :=
    ⟨f.val,fun a ha => hf a (Nat.le_of_not_gt ha)⟩
  refine ⟨n,e.symm fixed,Subtype.ext ?_⟩
  have eq := congrArg (fun u : {u : Equiv.Perm ℕ // ∀ a, ¬ a < n → u a=a} => u.val)
    (e.apply_symm_apply fixed)
  exact eq

private theorem ip20AllFinitarySwapsConjugate {a b : ℕ} (h : a≠b) :
    IsConj (infiniteNamedFinitarySwap 0 1) (infiniteNamedFinitarySwap a b) := by
  let n := max a b+2
  let a' : {i : ℕ // i < n} := ⟨a,by dsimp [n]; omega⟩
  let b' : {i : ℕ // i < n} := ⟨b,by dsimp [n]; omega⟩
  let o : {i : ℕ // i < n} := ⟨0,by dsimp [n]; omega⟩
  let p : {i : ℕ // i < n} := ⟨1,by dsimp [n]; omega⟩
  have ab : a'≠b' := fun eq => h (congrArg Subtype.val eq)
  have op : o≠p := fun eq => (by decide : (0 : ℕ)≠1) (congrArg Subtype.val eq)
  have conj := (ip20OfPrefix n).map_isConj (Equiv.Perm.isConj_swap op ab)
  rw [ip20SwapOfPrefix,ip20SwapOfPrefix] at conj
  exact conj

theorem exercise20FinitaryMapsDetermined (f g : Ip20FSym →* Ip20C2)
    (h : f (infiniteNamedFinitarySwap 0 1)=g (infiniteNamedFinitarySwap 0 1)) : f=g := by
  apply MonoidHom.ext
  intro k
  obtain ⟨n,σ,rfl⟩ := ip20EveryFinitaryInPrefix k
  let : Fintype {i : ℕ // i < n} := Fintype.ofFinite _
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rw [map_one,map_one,map_one]
  | mul_swap σ a b ne ih =>
    have ab : a.val≠b.val := fun e => ne (Subtype.ext e)
    have cc := ip20AllFinitarySwapsConjugate ab
    have cf := isConj_iff_eq.mp (f.map_isConj cc)
    have cg := isConj_iff_eq.mp (g.map_isConj cc)
    rw [map_mul,map_mul,map_mul,ip20SwapOfPrefix,ih,← cf,← cg,h]

theorem exercise20FinitaryMapsAtMostTwo : Nat.card (Ip20FSym →* Ip20C2) ≤ 2 := by
  have fi : Function.Injective (fun f : Ip20FSym →* Ip20C2 => f (infiniteNamedFinitarySwap 0 1)) :=
    fun f g h => exercise20FinitaryMapsDetermined f g h
  have card := Nat.card_le_card_of_injective _ fi
  have finiteTwo : Nat.card Ip20C2=2 :=
    (Nat.card_congr (ip20FiniteHomEquiv 0).symm).trans (exercise20FiniteSymmetricTwoMaps 0)
  rw [finiteTwo] at card
  exact card

private noncomputable def ip20HomFamilies :
    (finiteSupportSubgroup ip20Sym →* Ip20C2) ≃ (ℕ → Ip20C2) :=
  (homsOutOfFamilySum ip20Sym).trans
    (({ toFun := Subtype.val
        invFun := fun a => ⟨a,fun _ _ _ x y => mul_comm (a _ x) (a _ y)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } :
       {a : ∀ i, ip20Sym i →* Ip20C2 // FamilyImagesCommute ip20Sym a} ≃
          (∀ i, ip20Sym i →* Ip20C2)).trans (Equiv.piCongrRight ip20FiniteHomEquiv))

private def ip20BinaryToUnit (x : ZMod 2) : Ip20C2 := if x=0 then 1 else -1

private theorem ip20BinaryToUnitInjective : Function.Injective ip20BinaryToUnit :=
  (by decide : ∀ x y, ip20BinaryToUnit x=ip20BinaryToUnit y → x=y)

theorem exercise20DirectSumMapsUncountable : ¬ Countable (finiteSupportSubgroup ip20Sym →* Ip20C2) := by
  intro countable
  let f : InfiniteNamedBinaryProduct → (ℕ → Ip20C2) := fun x i => ip20BinaryToUnit (x i)
  have fInj : Function.Injective f :=
    fun _ _ h => funext (fun i => ip20BinaryToUnitInjective (congrFun h i))
  exact infiniteNamedBinaryProductNotCountable (ip20HomFamilies.symm.injective.comp fInj).countable

theorem exercise20FinitaryNotDirectSum :
    ¬ Nonempty (Ip20FSym ≃* finiteSupportSubgroup ip20Sym) := by
  rintro ⟨e⟩
  have count : Countable (Ip20FSym →* Ip20C2) :=
    (show Function.Injective (fun f : Ip20FSym →* Ip20C2 => f (infiniteNamedFinitarySwap 0 1)) from
      fun f g h => exercise20FinitaryMapsDetermined f g h).countable
  exact exercise20DirectSumMapsUncountable (e.monoidHomCongrLeftEquiv (N := Ip20C2)).symm.injective.countable

end FinitaryPermutationsVersusSum

end

section

open scoped commutatorElement

section CommutatorWords

variable {V W : Type*} [Group V] [Group W]

def commutatorWordProduct (l : List (V × V)) : V := (l.map (fun x => ⁅x.1,x.2⁆)).prod

def CommutatorWordBound (n : ℕ) (x : V) : Prop :=
  ∃ l : List (V × V), l.length ≤ n ∧ commutatorWordProduct l = x

theorem derivedExactlyCommutatorWords (x : V) :
    x ∈ commutator V ↔ ∃ l : List (V × V), commutatorWordProduct l = x := by
  rw [commutator_eq_closure]
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,b,rfl⟩ := mem_commutatorSet_iff.mp hx
      exact ⟨[(a,b)], by simp [commutatorWordProduct]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a ++ b, by simp only [commutatorWordProduct, List.map_append, List.prod_append] at *; rw [ha,hb]⟩
    | inv x _ hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨(a.map Prod.swap).reverse, ?_⟩
      rw [← ha]
      simp only [commutatorWordProduct, List.map_reverse, List.map_map, List.prod_inv_reverse]
      congr 2
      apply List.map_congr_left
      intro a _
      change ⁅a.2,a.1⁆ = ⁅a.1,a.2⁆⁻¹
      simp only [commutatorElement_def]
      group
  · rintro ⟨l,rfl⟩
    exact (Subgroup.closure (commutatorSet V)).list_prod_mem fun z hz => by
      obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hz
      exact Subgroup.subset_closure (commutator_mem_commutatorSet a b)

theorem commutatorWordMap (f : V →* W) (l : List (V × V)) :
    f (commutatorWordProduct l) = commutatorWordProduct (l.map (fun x => (f x.1,f x.2))) := by
  simp only [commutatorWordProduct, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact map_commutatorElement f _ _

theorem commutatorWordBoundIffExactLength (n : ℕ) (x : V) :
    CommutatorWordBound n x ↔ ∃ entries : Fin n → V × V, commutatorWordProduct (List.ofFn entries) = x := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    let m := l ++ List.replicate (n - l.length) ((1 : V),1)
    have size : m.length = n := by simp [m, Nat.add_sub_of_le hl]
    have unchanged : commutatorWordProduct m = commutatorWordProduct l := by
      simp [m, commutatorWordProduct, List.map_replicate]
    refine ⟨fun i => m.get (i.cast size.symm), ?_⟩
    have ofList (l : List (V × V)) (k : ℕ) (h : l.length = k) :
        List.ofFn (fun i : Fin k => l.get (i.cast h.symm)) = l := by
      subst k
      exact List.ofFn_get _
    rw [ofList _ _ size,unchanged]
  · rintro ⟨entries,eq⟩
    exact ⟨List.ofFn entries,by rw [List.length_ofFn],eq⟩

theorem commutatorWordBound_mono {n m : ℕ} (h : n ≤ m) {x : V}
    (inside : CommutatorWordBound n x) : CommutatorWordBound m x :=
  let ⟨l,hl,hx⟩ := inside
  ⟨l,hl.trans h,hx⟩

end CommutatorWords

section ProductCommutators

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

theorem infiniteProductCentreCoordinatewise [DecidableEq I] (x : ∀ i, G i) :
    x ∈ Subgroup.center (∀ i, G i) ↔ ∀ i, x i ∈ Subgroup.center (G i) := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro comm i g
    have h := congrFun (comm (familyCoordinate G i g)) i
    change Pi.mulSingle i g i * x i = x i * Pi.mulSingle i g i at h
    simpa only [Pi.mulSingle_eq_same] using h
  · intro comm g
    exact funext (fun i => comm i (g i))

theorem infiniteSumCentreCoordinatewise [DecidableEq I] (x : finiteSupportSubgroup G) :
    x ∈ Subgroup.center (finiteSupportSubgroup G) ↔ ∀ i, x.val i ∈ Subgroup.center (G i) := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro comm i g
    have h := congrArg (fun z : finiteSupportSubgroup G => z.val i) (comm (familySumCoordinate G i g))
    change Pi.mulSingle i g i * x.val i = x.val i * Pi.mulSingle i g i at h
    simpa only [Pi.mulSingle_eq_same] using h
  · intro comm g
    exact Subtype.ext (funext fun i => comm i (g.val i))

theorem infiniteSumDerivedCoordinatewise [DecidableEq I] (x : finiteSupportSubgroup G) :
    x ∈ commutator (finiteSupportSubgroup G) ↔ ∀ i, x.val i ∈ commutator (G i) := by
  constructor
  · intro h i
    obtain ⟨l,hl⟩ := (derivedExactlyCommutatorWords _).mp h
    exact (derivedExactlyCommutatorWords _).mpr ⟨l.map (fun z =>
      (familySumProjection G i z.1, familySumProjection G i z.2)),
      (commutatorWordMap (familySumProjection G i) l).symm.trans (congrArg (familySumProjection G i) hl)⟩
  · intro h
    classical
    let support : (familySupport G x.val).Finite := x.property
    let s := support.toFinset
    have hs : familySupport G x.val ⊆ s := fun i hi => support.mem_toFinset.mpr hi
    rw [← familySumProductOverFiniteSupport G x s hs]
    apply Subgroup.noncommProd_mem
    intro i _
    obtain ⟨l,hl⟩ := (derivedExactlyCommutatorWords _).mp (h i)
    exact (derivedExactlyCommutatorWords _).mpr ⟨l.map (fun z =>
      (familySumCoordinate G i z.1,familySumCoordinate G i z.2)),
      (commutatorWordMap (familySumCoordinate G i) l).symm.trans (congrArg (familySumCoordinate G i) hl)⟩

theorem infiniteProductDerivedExactlyUniformWordBound (x : ∀ i, G i) :
    x ∈ commutator (∀ i, G i) ↔ ∃ n, ∀ i, CommutatorWordBound n (x i) := by
  constructor
  · intro mem
    obtain ⟨l,hl⟩ := (derivedExactlyCommutatorWords _).mp mem
    refine ⟨l.length, fun i => ?_⟩
    let f := familyProjection G i
    exact ⟨l.map (fun z => (f z.1,f z.2)),by rw [List.length_map],
      (commutatorWordMap f l).symm.trans (congrArg f hl)⟩
  · rintro ⟨n,h⟩
    classical
    choose entries equation using (fun i => (commutatorWordBoundIffExactLength n (x i)).mp (h i))
    let bundle (j : Fin n) : (∀ i, G i) × (∀ i, G i) :=
      (fun i => (entries i j).1,fun i => (entries i j).2)
    apply (derivedExactlyCommutatorWords _).mpr
    refine ⟨List.ofFn bundle,funext (fun i => ?_)⟩
    have map := commutatorWordMap (familyProjection G i) (List.ofFn bundle)
    rw [List.map_ofFn] at map
    exact map.trans (equation i)

theorem infiniteProductDerivedContainedInProductOfDerived (x : ∀ i, G i)
    (hx : x ∈ commutator (∀ i, G i)) : ∀ i, x i ∈ commutator (G i) := by
  obtain ⟨_,bound⟩ := (infiniteProductDerivedExactlyUniformWordBound G x).mp hx
  intro i
  obtain ⟨l,_,hl⟩ := bound i
  exact (derivedExactlyCommutatorWords _).mpr ⟨l,hl⟩

def IndicesWithWidthAbove (n : ℕ) : Set I :=
  {i | ∃ x ∈ commutator (G i), ¬ CommutatorWordBound n x}

private theorem chooseBadIndex (n : ℕ) (infinite : ∀ m, (IndicesWithWidthAbove G m).Infinite)
    (earlier : (m : ℕ) → m < n → I) :
    ∃ i ∈ IndicesWithWidthAbove G n, i ∉ Set.range (fun j : Fin n => earlier j.val j.isLt) := by
  have finite := Set.finite_range (fun j : Fin n => earlier j.val j.isLt)
  exact (infinite n).exists_notMem_finite finite

private noncomputable def chooseDistinctBadIndices (infinite : ∀ m, (IndicesWithWidthAbove G m).Infinite) :
    ℕ → I := fun n =>
  Nat.strongRecOn n (fun n previous => (chooseBadIndex G n infinite previous).choose)

private theorem chooseDistinctBadIndices_spec (infinite : ∀ m, (IndicesWithWidthAbove G m).Infinite) (n : ℕ) :
    chooseDistinctBadIndices G infinite n ∈ IndicesWithWidthAbove G n ∧
      ∀ m < n, chooseDistinctBadIndices G infinite n ≠ chooseDistinctBadIndices G infinite m := by
  have h := (chooseBadIndex G n infinite (fun m _ => chooseDistinctBadIndices G infinite m)).choose_spec
  have unfold : chooseDistinctBadIndices G infinite n =
      (chooseBadIndex G n infinite (fun m _ => chooseDistinctBadIndices G infinite m)).choose := by
    conv_lhs => unfold chooseDistinctBadIndices
    rw [Nat.strongRecOn_eq]
    rfl
  rw [unfold]
  exact ⟨h.1, fun m hm eq => h.2 ⟨⟨m,hm⟩,eq.symm⟩⟩

theorem infiniteProductDerivedEqualityCriterion :
    (∀ x : ∀ i, G i, (∀ i, x i ∈ commutator (G i)) → x ∈ commutator (∀ i, G i)) ↔
      ∃ n, (IndicesWithWidthAbove G n).Finite := by
  classical
  constructor
  · intro equal
    by_contra noFinite
    have infinite (n : ℕ) : (IndicesWithWidthAbove G n).Infinite :=
      fun h => noFinite ⟨n,h⟩
    let j := chooseDistinctBadIndices G infinite
    have injective : Function.Injective j := by
      intro a b eq
      rcases lt_trichotomy a b with small|same|large
      · exact ((chooseDistinctBadIndices_spec G infinite b).2 a small eq.symm).elim
      · exact same
      · exact ((chooseDistinctBadIndices_spec G infinite a).2 b large eq).elim
    have bad : ∀ n, j n ∈ IndicesWithWidthAbove G n :=
      fun n => (chooseDistinctBadIndices_spec G infinite n).1
    choose g gDerived gToo using bad
    let f (i : I) : G i := if h : i ∈ Set.range j then h.choose_spec ▸ g h.choose else 1
    have hf (n : ℕ) : f (j n) = g n := by
      have present : j n ∈ Set.range j := Set.mem_range_self n
      have en : present.choose = n := injective present.choose_spec
      change (if h : j n ∈ Set.range j then h.choose_spec ▸ g h.choose else 1) = g n
      rw [dite_eq_left present]
      have transport (m : ℕ) (eq : m = n) (eq' : j m = j n) : eq' ▸ g m = g n := by subst m; rfl
      exact transport _ en present.choose_spec
    have all (i : I) : f i ∈ commutator (G i) := by
      by_cases inRange : i ∈ Set.range j
      · obtain ⟨n,rfl⟩ := inRange
        rw [hf]
        exact gDerived n
      · have val : f i = 1 := dite_eq_right inRange
        rw [val]
        exact Subgroup.one_mem _
    obtain ⟨n, bound⟩ := (infiniteProductDerivedExactlyUniformWordBound G f).mp (equal f all)
    have atN := bound (j n)
    rw [hf] at atN
    exact gToo n atN
  · rintro ⟨n,finite⟩ x xd
    have each (i : I) : ∃ k, CommutatorWordBound k (x i) := by
      obtain ⟨l,eq⟩ := (derivedExactlyCommutatorWords _).mp (xd i)
      exact ⟨l.length,l,le_rfl,eq⟩
    choose lengths words using each
    let F := (finite.image lengths).toFinset
    let N := max n (F.sup id)
    refine (infiniteProductDerivedExactlyUniformWordBound G x).mpr ⟨N, fun i => ?_⟩
    by_cases inBad : i ∈ IndicesWithWidthAbove G n
    · have h : lengths i ∈ F := (finite.image lengths).mem_toFinset.mpr (Set.mem_image_of_mem lengths inBad)
      exact commutatorWordBound_mono ((Finset.le_sup h).trans (le_max_right _ _)) (words i)
    · have serves : CommutatorWordBound n (x i) := by
        by_contra unbounded
        exact inBad ⟨x i,xd i,unbounded⟩
      exact commutatorWordBound_mono (le_max_left _ _) serves

end ProductCommutators

end

section

open scoped commutatorElement

section WordBounds

def HasFiniteCommutatorWordBound (G : Type*) [Group G] : Prop :=
  ∃ n, ∀ x ∈ commutator G, CommutatorWordBound n x

theorem finiteGroupHasCommutatorWordBound (G : Type*) [Group G] [Finite G] :
    HasFiniteCommutatorWordBound G := by
  classical
  let : Fintype (commutator G) := Fintype.ofFinite _
  have each (x : commutator G) : ∃ n, CommutatorWordBound n x.val := by
    obtain ⟨l,hl⟩ := (derivedExactlyCommutatorWords x.val).mp x.property
    exact ⟨l.length,l,le_rfl,hl⟩
  choose n h using each
  refine ⟨Finset.univ.sup n,fun x hx => ?_⟩
  exact commutatorWordBound_mono (Finset.le_sup (f := n) (Finset.mem_univ ⟨x,hx⟩)) (h ⟨x,hx⟩)

theorem abelianGroupHasZeroCommutatorWordBound (G : Type*) [CommGroup G] :
    ∀ x ∈ commutator G, CommutatorWordBound 0 x := by
  intro x hx
  have trivial : commutator G = ⊥ := commutator_eq_bot G
  rw [trivial] at hx
  exact ⟨[],le_rfl,(Subgroup.mem_bot.mp hx).symm⟩

private abbrev Exercise14A5 := alternatingGroup (Fin 5)

private def a5CycleLong : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3 * Equiv.swap 0 4

private def a5CycleShort : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 1 2

private def a5CycleOther : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 1 4

private def exercise14A5Pair (i : Fin 4) : Exercise14A5 × Exercise14A5 :=
  let a : Exercise14A5 := ⟨a5CycleLong,by change Equiv.Perm.sign a5CycleLong = 1; decide⟩
  let b : Exercise14A5 := ⟨a5CycleShort,by change Equiv.Perm.sign a5CycleShort = 1; decide⟩
  let c : Exercise14A5 := ⟨a5CycleOther,by change Equiv.Perm.sign a5CycleOther = 1; decide⟩
  ![(1,1),(a,b),(a,c),(b,c)] i

private def exercise14A5Representative (i : Fin 4) : Exercise14A5 :=
  ⁅(exercise14A5Pair i).1,(exercise14A5Pair i).2⁆

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem exercise14A5RepresentativeCycleTypes :
    ∀ x : Exercise14A5, ∃ i : Fin 4, (exercise14A5Representative i).val.cycleType = x.val.cycleType := by
  decide

theorem exercise14A5EveryElementOneCommutator (x : Exercise14A5) :
    ∃ a b : Exercise14A5, ⁅a,b⁆ = x := by
  obtain ⟨i,hi⟩ := exercise14A5RepresentativeCycleTypes x
  obtain ⟨g,hg⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hi)
  let a := (exercise14A5Pair i).1
  let b := (exercise14A5Pair i).2
  have normal : (alternatingGroup (Fin 5)).Normal := inferInstance
  refine ⟨⟨g*a.val*g⁻¹,normal.conj_mem _ a.property g⟩,
    ⟨g*b.val*g⁻¹,normal.conj_mem _ b.property g⟩,Subtype.ext ?_⟩
  change ⁅g*a.val*g⁻¹,g*b.val*g⁻¹⁆ = x.val
  change (MulAut.conj g) ⁅a.val,b.val⁆ = x.val at hg
  rw [map_commutatorElement] at hg
  exact hg

theorem exercise14UniformWidthOneForA5 (x : Exercise14A5) :
    CommutatorWordBound 1 x := by
  obtain ⟨a,b,e⟩ := exercise14A5EveryElementOneCommutator x
  exact ⟨[(a,b)],le_rfl,by rw [← e]; simp [commutatorWordProduct]⟩

variable {I : Type*} (G : I → Type*) [∀ i, Group (G i)]

theorem infiniteProductDerivedIfAllWidthsUniform
    (n : ℕ) (bound : ∀ i x, x ∈ commutator (G i) → CommutatorWordBound n x) :
    ∀ x : ∀ i, G i, (∀ i, x i ∈ commutator (G i)) → x ∈ commutator (∀ i, G i) :=
  fun x hx => (infiniteProductDerivedExactlyUniformWordBound G x).mpr ⟨n, fun i => bound i (x i) (hx i)⟩

theorem infiniteProductDerivedIfAllWidthsBounded
    (bounded : ∀ i, HasFiniteCommutatorWordBound (G i)) :
    (∀ x : ∀ i, G i, (∀ i, x i ∈ commutator (G i)) → x ∈ commutator (∀ i, G i)) ↔
      ∃ n, ∀ i x, x ∈ commutator (G i) → CommutatorWordBound n x := by
  classical
  constructor
  · intro equality
    obtain ⟨n,finite⟩ := (infiniteProductDerivedEqualityCriterion G).mp equality
    choose bounds bound using bounded
    let F := (finite.image bounds).toFinset
    refine ⟨max n (F.sup id), fun i x hx => ?_⟩
    by_cases inBad : i ∈ IndicesWithWidthAbove G n
    · have h : bounds i ∈ F := (finite.image bounds).mem_toFinset.mpr (Set.mem_image_of_mem bounds inBad)
      exact commutatorWordBound_mono ((Finset.le_sup h).trans (le_max_right _ _)) (bound i x hx)
    · apply commutatorWordBound_mono (le_max_left _ _)
      by_contra tooMany
      exact inBad ⟨x,hx,tooMany⟩
  · rintro ⟨n,bound⟩
    exact infiniteProductDerivedIfAllWidthsUniform G n bound

theorem exercise14ConstantFiniteGroupCase (G : Type*) [Group G] [Finite G] :
    ∀ x : I → G, (∀ i, x i ∈ commutator G) → x ∈ commutator (I → G) := by
  obtain ⟨n,h⟩ := finiteGroupHasCommutatorWordBound G
  exact infiniteProductDerivedIfAllWidthsUniform (fun _ : I => G) n (fun _ => h)

theorem exercise14AllA5Case :
    ∀ x : I → Exercise14A5, x ∈ commutator (I → Exercise14A5) :=
  fun x => (infiniteProductDerivedExactlyUniformWordBound (fun _ => Exercise14A5) x).mpr
    ⟨1, fun i => exercise14UniformWidthOneForA5 (x i)⟩

theorem exercise14FiniteExceptionsToA5Case (J : Finset I)
    (elsewhere : ∀ i ∉ J, Nonempty (G i ≃* Exercise14A5)) :
    ∀ x : ∀ i, G i, (∀ i, x i ∈ commutator (G i)) → x ∈ commutator (∀ i, G i) := by
  apply (infiniteProductDerivedEqualityCriterion G).mpr
  refine ⟨1,J.finite_toSet.subset (fun i hi => ?_)⟩
  by_contra outside
  obtain ⟨iso⟩ := elsewhere i outside
  obtain ⟨x,_,tooMany⟩ := hi
  obtain ⟨a,b,e⟩ := exercise14A5EveryElementOneCommutator (iso x)
  have he : ⁅iso.symm a,iso.symm b⁆ = x := by
    rw [← map_commutatorElement, e, iso.symm_apply_apply]
  exact tooMany ⟨[(iso.symm a,iso.symm b)],le_rfl,by simp [commutatorWordProduct,he]⟩

theorem exercise14OneUnboundedGroupAndOtherFactorsTrivial (j : I)
    (unbounded : ¬ HasFiniteCommutatorWordBound (G j))
    (others : ∀ i ≠ j, Subsingleton (G i)) :
    (∀ x : ∀ i, G i, (∀ i, x i ∈ commutator (G i)) → x ∈ commutator (∀ i, G i)) ∧
      ¬ ∃ n, ∀ i x, x ∈ commutator (G i) → CommutatorWordBound n x := by
  constructor
  · apply (infiniteProductDerivedEqualityCriterion G).mpr
    refine ⟨0,(Set.finite_singleton j).subset (fun i hi => ?_)⟩
    by_contra outside
    have := others i outside
    obtain ⟨x,_,tooMany⟩ := hi
    exact tooMany ⟨[],le_rfl,Subsingleton.elim _ _⟩
  · rintro ⟨n,serves⟩
    exact unbounded ⟨n,serves j⟩

end WordBounds

end

end Arche.Lessons.Products.InfiniteProducts
