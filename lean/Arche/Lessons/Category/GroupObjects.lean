import Arche.Lessons.Category.ProductArrows
import Arche.Lessons.Interchange
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Instances.Real

/-!
Certificates for internal groups in groups and among manifolds, and for homomorphisms of internal
groups (issue 501). In Lean, `f ≫ g` is the prose `g ∘ f`. The internal group laws are
`Products.Internal` of InternalGroups.lean. `EckmannHilton` of Mathlib is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.GroupObjects

open CategoryTheory Arche.InternalGroups Arche.Lessons.Category.ProductArrows

universe v u

/-- top.interchange.units-agree.proof. Two operations, each with its own unit. -/
theorem unitsAgree {A : Type u} (H V : A → A → A) (e f : A)
    (hu : ∀ a, H e a = a ∧ H a e = a) (vu : ∀ a, V f a = a ∧ V a f = a)
    (grid : ∀ a b c d, H (V a c) (V b d) = V (H a b) (H c d)) :
    e = f ∧ H = V ∧ (∀ x y, H x y = H y x) ∧ (∀ x y, V x y = V y x) := by
  -- Step 1. Columns first.
  have columns : H (V f e) (V e f) = e := by
    rw [(vu e).1, (vu e).2, (hu e).1]
  -- Step 2. Rows first.
  have rows : V (H f e) (H e f) = f := by
    rw [(hu f).2, (hu f).1, (vu f).1]
  -- Step 3. Interchange for the grid with rows f, e and e, f.
  have same : e = f := columns.symm.trans ((grid f e e f).trans rows)
  subst same
  exact ⟨rfl, Arche.Interchange.diagonals H V e hu vu grid⟩

/-! ### Groups -/

/-- grp.products.product-universal-property. Direct products and the trivial group in Grp. -/
def groups : Products GrpCat.{u} where
  prod G H := GrpCat.of (G × H)
  fst := GrpCat.ofHom (MonoidHom.fst _ _)
  snd := GrpCat.ofHom (MonoidHom.snd _ _)
  pair a b := GrpCat.ofHom (a.hom.prod b.hom)
  first _ _ := rfl
  second _ _ := rfl
  unique a b f l r := by
    apply GrpCat.hom_ext
    ext s
    · exact congrArg (fun h => h.hom s) l
    · exact congrArg (fun h => h.hom s) r
  one := GrpCat.of PUnit
  erase _ := GrpCat.ofHom 1
  terminal _ := by
    apply GrpCat.hom_ext
    ext s

/-- cat.pairing.diagonal. In groups the diagonal is g ↦ (g, g). -/
theorem groupDiagonal (G : GrpCat.{u}) (g : G) :
    (diagonal (groups.binary G G)).hom g = (g, g) := by
  obtain ⟨⟨h₁, h₂⟩, _⟩ := diagonal_spec (groups.binary G G)
  exact Prod.ext (congrArg (fun h => h.hom g) h₁) (congrArg (fun h => h.hom g) h₂)

/-- Homomorphisms that are equal as functions are equal. -/
theorem forgetEquality {S T : GrpCat.{u}} (f g : S ⟶ T) :
    f = g ↔ (↾(f : S → T)) = (↾(g : S → T)) := by
  constructor
  · intro h
    rw [h]
  · intro h
    apply GrpCat.hom_ext
    ext s
    exact types_congr_hom h s

/-- cat.internal.set, read in Grp. The five equations are equations between functions. -/
theorem forgetDiagrams {G : GrpCat.{u}} (m : groups.prod G G ⟶ G) (e : groups.one ⟶ G)
    (i : G ⟶ G) :
    groups.Internal m e i ↔ Ordinary (X := G) m.hom (e.hom PUnit.unit) i.hom := by
  rw [← inSets (X := G) m.hom e.hom i.hom]
  unfold Products.Internal
  exact and_congr (forgetEquality _ _) (and_congr (forgetEquality _ _)
    (and_congr (forgetEquality _ _) (and_congr (forgetEquality _ _) (forgetEquality _ _))))

/-- cat.internal.groups-in-groups.proof, part 1. -/
theorem structureForced {G : GrpCat.{u}} (m : groups.prod G G ⟶ G) (e : groups.one ⟶ G)
    (i : G ⟶ G) (h : groups.Internal m e i) :
    (∀ x y z w : G, m.hom (x * z, y * w) = m.hom (x, y) * m.hom (z, w)) ∧
    e.hom PUnit.unit = 1 ∧
    (∀ x y : G, m.hom (x, y) = x * y) ∧ (∀ x : G, i.hom x = x⁻¹) ∧
    (∀ x y : G, x * y = y * x) := by
  -- Step 1. Interchange is that m preserves products.
  have interchange (x y z w : G) : m.hom (x * z, y * w) = m.hom (x, y) * m.hom (z, w) :=
    m.hom.map_mul (x, y) (z, w)
  -- Step 2. The units.
  obtain ⟨_, right, left, inverse, _⟩ := (forgetDiagrams m e i).mp h
  have units : e.hom PUnit.unit = 1 :=
    (unitsAgree (fun x y : G => m.hom (x, y)) (fun x y : G => x * y) (e.hom PUnit.unit) 1
      (fun a => ⟨left a, right a⟩) (fun a => ⟨one_mul a, mul_one a⟩)
      (fun a b c d => interchange a b c d)).1
  rw [units] at left right inverse
  -- Step 3. The operations, by two uses of interchange.
  have agree (x y : G) : x * y = m.hom (x, y) := calc
    x * y = m.hom (x, 1) * m.hom (1, y) := by rw [right, left]
    _ = m.hom (x * 1, 1 * y) := (interchange x 1 1 y).symm
    _ = m.hom (x, y) := by rw [mul_one, one_mul]
  have cross (x y : G) : m.hom (x, y) = y * x := calc
    m.hom (x, y) = m.hom (1 * x, y * 1) := by rw [one_mul, mul_one]
    _ = m.hom (1, y) * m.hom (x, 1) := interchange 1 y x 1
    _ = y * x := by rw [left, right]
  -- Step 4. The inverse.
  have inverses (x : G) : i.hom x = x⁻¹ := by
    have law : x * i.hom x = 1 := (agree x (i.hom x)).trans (inverse x)
    exact (inv_eq_of_mul_eq_one_right law).symm
  exact ⟨interchange, units, fun x y => (agree x y).symm, inverses,
    fun x y => (agree x y).trans (cross x y)⟩

/-- cat.internal.groups-in-groups.proof, part 2. -/
theorem abelianInternal {G : GrpCat.{u}} (comm : ∀ x y : G, x * y = y * x) :
    ∃ (m : groups.prod G G ⟶ G) (e : groups.one ⟶ G) (i : G ⟶ G),
      (∀ x y : G, m.hom (x, y) = x * y) ∧ e.hom PUnit.unit = 1 ∧ (∀ x : G, i.hom x = x⁻¹) ∧
      groups.Internal m e i := by
  -- Step 5. The operations are homomorphisms.
  have multiplication (x y z w : G) : x * z * (y * w) = x * y * (z * w) := by
    rw [mul_assoc, ← mul_assoc z y w, comm z y, mul_assoc y z w, ← mul_assoc]
  have inversion (x y : G) : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
    rw [mul_inv_rev, comm]
  let m : groups.prod G G ⟶ G := GrpCat.ofHom
    { toFun := fun p : G × G => p.1 * p.2
      map_one' := mul_one 1
      map_mul' := fun p q => multiplication p.1 p.2 q.1 q.2 }
  let e : groups.one ⟶ G := GrpCat.ofHom
    { toFun := fun _ : PUnit => (1 : G)
      map_one' := rfl
      map_mul' := fun _ _ => (mul_one 1).symm }
  let i : G ⟶ G := GrpCat.ofHom
    { toFun := fun x : G => x⁻¹
      map_one' := inv_one
      map_mul' := inversion }
  refine ⟨m, e, i, fun _ _ => rfl, rfl, fun _ => rfl, ?_⟩
  -- Step 6. The group laws give the five equations of functions, hence of homomorphisms.
  exact (forgetDiagrams m e i).mpr
    ⟨fun x y z => mul_assoc x y z, fun x => mul_one x, fun x => one_mul x,
      fun x => mul_inv_cancel x, fun x => inv_mul_cancel x⟩

/-- Three arrows that make a group an internal group in Grp. -/
structure Structure (G : GrpCat.{u}) where
  m : groups.prod G G ⟶ G
  e : groups.one ⟶ G
  i : G ⟶ G
  laws : groups.Internal m e i

/-- cat.internal.groups-in-groups.proof. Both parts and the conclusion: the groups that carry an
internal structure are the abelian ones, and the structure is unique. -/
theorem groupsInGroups (G : GrpCat.{u}) :
    (∀ s : Structure G,
      (∀ x y z w : G, s.m.hom (x * z, y * w) = s.m.hom (x, y) * s.m.hom (z, w)) ∧
      s.e.hom PUnit.unit = 1 ∧ (∀ x y : G, s.m.hom (x, y) = x * y) ∧
      (∀ x : G, s.i.hom x = x⁻¹) ∧ (∀ x y : G, x * y = y * x)) ∧
    ((∀ x y : G, x * y = y * x) → ∃ s : Structure G, (∀ x y : G, s.m.hom (x, y) = x * y) ∧
      s.e.hom PUnit.unit = 1 ∧ (∀ x : G, s.i.hom x = x⁻¹)) ∧
    (Nonempty (Structure G) ↔ ∀ x y : G, x * y = y * x) ∧
    (∀ s t : Structure G, s = t) := by
  have one := fun s : Structure G => structureForced s.m s.e s.i s.laws
  have two (comm : ∀ x y : G, x * y = y * x) : ∃ s : Structure G,
      (∀ x y : G, s.m.hom (x, y) = x * y) ∧ s.e.hom PUnit.unit = 1 ∧
      (∀ x : G, s.i.hom x = x⁻¹) := by
    obtain ⟨m, e, i, hm, he, hi, laws⟩ := abelianInternal comm
    exact ⟨⟨m, e, i, laws⟩, hm, he, hi⟩
  refine ⟨one, two, ⟨fun ⟨s⟩ => (one s).2.2.2.2, fun comm => ?_⟩, ?_⟩
  · obtain ⟨s, _⟩ := two comm
    exact ⟨s⟩
  · intro s t
    obtain ⟨_, es, ms, is, _⟩ := one s
    obtain ⟨_, et, mt, it, _⟩ := one t
    obtain ⟨m, e, i, _⟩ := s
    obtain ⟨m', e', i', _⟩ := t
    have hm : m = m' := by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      rintro ⟨x, y⟩
      exact (ms x y).trans (mt x y).symm
    have he : e = e' := by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      rintro ⟨⟩
      exact es.trans et.symm
    have hi : i = i' := by
      apply GrpCat.hom_ext
      apply MonoidHom.ext
      intro x
      exact (is x).trans (it x).symm
    subst hm he hi
    rfl

/-- cat.internal.tuple. The group read off from an internal group in Grp is the group it is built
on: a group structure on the same set with product m is the given one. -/
theorem readOff {G : Type u} [given : Group G] (s : Structure (GrpCat.of G)) (other : Group G)
    (h : ∀ x y : G, other.mul x y = s.m.hom (x, y)) : other = given := by
  apply Group.ext
  funext x y
  exact (h x y).trans ((structureForced s.m s.e s.i s.laws).2.2.1 x y)

/-- The multiplication of a non-abelian group is not a homomorphism from the square. -/
theorem multiplicationFails {G : Type u} [Group G] (a b : G) (h : a * b ≠ b * a) :
    ((1 : G), b) * (a, 1) = (a, b) ∧
    ¬ ∃ φ : G × G →* G, ∀ x y, φ (x, y) = x * y := by
  have product : ((1 : G), b) * (a, 1) = (a, b) := Prod.ext (one_mul a) (mul_one b)
  refine ⟨product, ?_⟩
  rintro ⟨φ, hφ⟩
  apply h
  calc
    a * b = φ (a, b) := (hφ a b).symm
    _ = φ (1, b) * φ (a, 1) := by rw [← product, φ.map_mul]
    _ = b * a := by rw [hφ, hφ, one_mul, mul_one]

open Arche.Interchange (p q)

/-- cat.internal.every-group-is-internal.witness. The letters 1, 2, 3 are 0, 1, 2 in `Fin 3`. -/
theorem symmetricGroup :
    (p * q) 2 = 0 ∧ (q * p) 2 = 1 ∧ p * q ≠ q * p ∧
    ¬ Nonempty (Structure (GrpCat.of (Equiv.Perm (Fin 3)))) ∧
    (¬ ∃ φ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3),
      ∀ x y, φ (x, y) = x * y) ∧
    ¬ ∀ G : GrpCat.{0}, Nonempty (Structure G) := by
  have one : (p * q) 2 = 0 := by decide
  have two : (q * p) 2 = 1 := by decide
  have clash : p * q ≠ q * p := by
    intro same
    have bad : (0 : Fin 3) = 1 :=
      one.symm.trans ((congrArg (fun r : Equiv.Perm (Fin 3) => r 2) same).trans two)
    exact absurd bad (by decide)
  have none : ¬ Nonempty (Structure (GrpCat.of (Equiv.Perm (Fin 3)))) :=
    fun ⟨s⟩ => clash ((structureForced s.m s.e s.i s.laws).2.2.2.2 p q)
  exact ⟨one, two, clash, none, (multiplicationFails p q clash).2, fun all => none (all _)⟩

/-- cat.pairing.needs-pairs. The groups with at most two elements, with all homomorphisms. -/
def atMostTwo : ObjectProperty GrpCat.{u} := fun G => ∀ a b c : G, a = b ∨ a = c ∨ b = c

/-- cat.pairing.needs-pairs. A group with exactly two elements has no product with itself in the
category of groups with at most two elements, although it has one in Grp. -/
theorem needsPairs (C : atMostTwo.{u}.FullSubcategory) (c : C.obj) (nontrivial : c ≠ 1) :
    (¬ ∃ (P : atMostTwo.{u}.FullSubcategory) (p₁ p₂ : P ⟶ C), Arche.PairCodes.Binary p₁ p₂) ∧
    Arche.PairCodes.Binary (groups.fst (X := C.obj) (Y := C.obj)) groups.snd ∧
    ∃ f : Bool × Bool → C.obj × C.obj, Function.Bijective f := by
  -- The only members are 1 and c.
  have members (x : C.obj) : x = 1 ∨ x = c := by
    rcases C.property x 1 c with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.symm nontrivial
  refine ⟨?_, groups.binary _ _, ?_⟩
  · rintro ⟨P, p₁, p₂, product⟩
    -- The identity and the trivial homomorphism.
    let t (b : Bool) : C ⟶ C :=
      if b then 𝟙 C else ObjectProperty.homMk (GrpCat.ofHom (1 : C.obj →* C.obj))
    have atC (b : Bool) : (t b).hom.hom c = if b then c else 1 := by
      cases b <;> rfl
    have apart (a b : Bool) (h : (t a).hom.hom c = (t b).hom.hom c) : a = b := by
      rw [atC, atC] at h
      cases a <;> cases b
      · rfl
      · exact absurd h.symm nontrivial
      · exact absurd h nontrivial
      · rfl
    -- Each of the four pairs needs its own homomorphism, hence its own image of c.
    choose z hz _ using fun a b => product C (t a) (t b)
    have separate (a b a' b' : Bool) (h : (z a b).hom.hom c = (z a' b').hom.hom c) :
        a = a' ∧ b = b' := by
      have read₁ (a b : Bool) : p₁.hom.hom ((z a b).hom.hom c) = (t a).hom.hom c :=
        congrArg (fun k : C ⟶ C => k.hom.hom c) (hz a b).1
      have read₂ (a b : Bool) : p₂.hom.hom ((z a b).hom.hom c) = (t b).hom.hom c :=
        congrArg (fun k : C ⟶ C => k.hom.hom c) (hz a b).2
      exact ⟨apart _ _ ((read₁ a b).symm.trans ((congrArg _ h).trans (read₁ a' b'))),
        apart _ _ ((read₂ a b).symm.trans ((congrArg _ h).trans (read₂ a' b')))⟩
    -- P has at most two elements, so already three of the images cannot be different.
    rcases P.property ((z true true).hom.hom c) ((z true false).hom.hom c)
      ((z false true).hom.hom c) with h | h | h
    · exact Bool.noConfusion (separate _ _ _ _ h).2
    · exact Bool.noConfusion (separate _ _ _ _ h).1
    · exact Bool.noConfusion (separate _ _ _ _ h).1
  · -- In Grp the product has four elements.
    let g (b : Bool) : C.obj := if b then c else 1
    have inj (a b : Bool) (h : g a = g b) : a = b := by
      cases a <;> cases b
      · rfl
      · exact absurd h.symm nontrivial
      · exact absurd h nontrivial
      · rfl
    have surj (x : C.obj) : ∃ b, g b = x := by
      rcases members x with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    refine ⟨fun p => (g p.1, g p.2), fun p q h => ?_, fun ⟨x, y⟩ => ?_⟩
    · exact Prod.ext (inj _ _ (congrArg Prod.fst h)) (inj _ _ (congrArg Prod.snd h))
    · obtain ⟨a, ha⟩ := surj x
      obtain ⟨b, hb⟩ := surj y
      exact ⟨(a, b), Prod.ext ha hb⟩

/-- cat.pairing.needs-pairs. The category has a group of order two. -/
theorem orderTwo : ∃ (C : atMostTwo.{0}.FullSubcategory) (c : C.obj), c ≠ 1 :=
  ⟨⟨GrpCat.of (Multiplicative (ZMod 2)),
    (by decide : ∀ a b c : Multiplicative (ZMod 2), a = b ∨ a = c ∨ b = c)⟩,
    Multiplicative.ofAdd (1 : ZMod 2),
    (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)⟩

/-! ### Homomorphisms of internal groups -/

section Homomorphisms

variable {C : Type u} [Category.{v} C]

/-- cat.internal.homomorphism. The three squares. -/
def IsHomomorphism (P : Products C) {G G' : C} (m : P.prod G G ⟶ G) (e : P.one ⟶ G) (i : G ⟶ G)
    (m' : P.prod G' G' ⟶ G') (e' : P.one ⟶ G') (i' : G' ⟶ G') (h : G ⟶ G') : Prop :=
  m ≫ h = times (P.binary G G) (P.binary G' G') h h ≫ m' ∧ e ≫ h = e' ∧ i ≫ h = h ≫ i'

/-- cat.internal.homomorphism. The identity arrow. -/
theorem identityHomomorphism (P : Products C) {G : C} (m : P.prod G G ⟶ G) (e : P.one ⟶ G)
    (i : G ⟶ G) : IsHomomorphism P m e i m e i (𝟙 G) := by
  refine ⟨?_, Category.comp_id e, (Category.comp_id i).trans (Category.id_comp i).symm⟩
  rw [(interchange (P.binary G G)).1, Category.comp_id, Category.id_comp]

/-- cat.internal.homomorphism-in-sets.proof. -/
theorem homomorphismInSets {X X' : Type u} (m : X × X → X) (e : PUnit.{u+1} → X) (i : X → X)
    (m' : X' × X' → X') (e' : PUnit.{u+1} → X') (i' : X' → X')
    (hX : sets.Internal (G := X) (↾m) (↾e) (↾i))
    (hX' : sets.Internal (G := X') (↾m') (↾e') (↾i')) (h : X → X') :
    IsHomomorphism sets (G := X) (G' := X') (↾m) (↾e) (↾i) (↾m') (↾e') (↾i') (↾h) ↔
      ∀ x y, h (m (x, y)) = m' (h x, h y) := by
  obtain ⟨_, idR, _, invR, _⟩ := (inSets m e i).mp hX
  obtain ⟨assoc', idR', idL', invR', invL'⟩ := (inSets m' e' i').mp hX'
  have act (x y : X) : times (sets.binary X X) (sets.binary X' X') (↾h) (↾h) (x, y) = (h x, h y) :=
    setTimes (↾h) (↾h) x y
  -- Step 1. The first equation at a pair.
  have first : ((↾m) ≫ (↾h) = times (sets.binary X X) (sets.binary X' X') (↾h) (↾h) ≫ (↾m')) ↔
      ∀ x y, h (m (x, y)) = m' (h x, h y) := by
    constructor
    · intro same x y
      exact (types_congr_hom same (x, y)).trans (congrArg m' (act x y))
    · intro rule
      apply ConcreteCategory.hom_ext
      rintro ⟨x, y⟩
      exact (rule x y).trans (congrArg m' (act x y)).symm
  refine ⟨fun all => first.mp all.1, fun rule => ⟨first.mpr rule, ?_, ?_⟩⟩
  -- Cancellation and uniqueness of inverses in the target.
  all_goals
    have cancel (a b c : X') (same : m' (a, b) = m' (a, c)) : b = c := by
      have moved : m' (i' a, m' (a, b)) = m' (i' a, m' (a, c)) := by rw [same]
      rwa [← assoc', ← assoc', invL', idL', idL'] at moved
    -- Step 2. The unit.
    have unit : h (e .unit) = e' .unit := by
      have double : m' (h (e .unit), h (e .unit)) = h (e .unit) := by rw [← rule, idR]
      exact cancel (h (e .unit)) _ _ (double.trans (idR' _).symm)
  · apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact unit
  · -- Step 3. Inverses.
    apply ConcreteCategory.hom_ext
    intro x
    have law : m' (h x, h (i x)) = e' .unit := by rw [← rule, invR, unit]
    exact cancel (h x) _ _ (law.trans (invR' (h x)).symm)

end Homomorphisms

/-! ### Manifolds -/

noncomputable section Manifolds

open scoped Manifold ContDiff

/-- cat.internal.manifolds, the convention. A Hausdorff, second countable space with charts in a
finite-dimensional real normed space `E`, smooth changes of charts and no boundary. Mathlib takes the
values of charts in a space `H` that the model `I` identifies with `E`. -/
structure Man : Type (u + 1) where
  carrier : Type u
  E : Type
  H : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [topH : TopologicalSpace H]
  I : ModelWithCorners ℝ E H
  [boundaryless : I.Boundaryless]
  [top : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [countable : SecondCountableTopology carrier]
  [charts : ChartedSpace H carrier]
  [smooth : IsManifold I ∞ carrier]

attribute [instance] Man.normed Man.space Man.finite Man.topH Man.boundaryless Man.top
  Man.hausdorff Man.countable Man.charts Man.smooth

/-- cat.internal.manifolds. The arrows of Man are the smooth maps. -/
@[ext] structure Smooth (M N : Man.{u}) where
  toFun : M.carrier → N.carrier
  smooth : ContMDiff M.I N.I ∞ toFun

/-- Quoted fact 1: identities and composites are smooth. -/
instance : Category Man.{u} where
  Hom := Smooth
  id M := ⟨id, contMDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.smooth.comp f.smooth⟩

/-- Quoted fact 2: the one-point manifold, of dimension 0. -/
def pointManifold : Man.{u} where
  carrier := PUnit
  E := EuclideanSpace ℝ (Fin 0)
  H := EuclideanSpace ℝ (Fin 0)
  I := 𝓡 0
  charts := ChartedSpace.ofDiscreteTopology
  smooth := IsManifold.of_discreteTopology _

/-- Quoted fact 3: the product manifold. -/
def productManifold (M N : Man.{u}) : Man.{u} where
  carrier := M.carrier × N.carrier
  E := M.E × N.E
  H := ModelProd M.H N.H
  I := M.I.prod N.I

/-- The dimension of a product is the sum of the dimensions. -/
theorem productDimension (M N : Man.{u}) :
    Module.finrank ℝ (productManifold M N).E = Module.finrank ℝ M.E + Module.finrank ℝ N.E :=
  Module.finrank_prod

/-- cat.internal.manifolds, the consequence. Products and the terminal object of Man are those of
sets. The smoothness of projections, pairings and constants is taken from Mathlib. -/
def manifolds : Products Man.{u} where
  prod := productManifold
  fst := ⟨Prod.fst, contMDiff_fst⟩
  snd := ⟨Prod.snd, contMDiff_snd⟩
  pair a b := ⟨fun s => (a.toFun s, b.toFun s), a.smooth.prodMk b.smooth⟩
  first _ _ := rfl
  second _ _ := rfl
  unique a b f l r := by
    apply Smooth.ext
    funext s
    exact Prod.ext (congrFun (congrArg Smooth.toFun l) s) (congrFun (congrArg Smooth.toFun r) s)
  one := pointManifold
  erase _ := ⟨fun _ => PUnit.unit, contMDiff_const⟩
  terminal _ := Smooth.ext (funext fun _ => rfl)

/-- Two smooth maps are equal when they are equal as functions. -/
theorem smoothEquality {S T : Man.{u}} (f g : S ⟶ T) :
    f = g ↔ (↾f.toFun : S.carrier ⟶ T.carrier) = ↾g.toFun := by
  constructor
  · intro h
    rw [h]
  · intro h
    exact Smooth.ext (funext (types_congr_hom h))

/-- The five equations in Man are equations between functions. -/
theorem smoothDiagrams {G : Man.{u}} (m : manifolds.prod G G ⟶ G) (e : manifolds.one ⟶ G)
    (i : G ⟶ G) :
    manifolds.Internal m e i ↔
      Ordinary (X := G.carrier) m.toFun (e.toFun PUnit.unit) i.toFun := by
  rw [← inSets (X := G.carrier) m.toFun e.toFun i.toFun]
  unfold Products.Internal
  exact and_congr (smoothEquality _ _) (and_congr (smoothEquality _ _)
    (and_congr (smoothEquality _ _) (and_congr (smoothEquality _ _) (smoothEquality _ _))))

/-- cat.internal.lie-group. Group operations on a manifold, with smooth product and inversion. -/
def IsLie (G : Man.{u}) (m : G.carrier × G.carrier → G.carrier) (a : G.carrier)
    (i : G.carrier → G.carrier) : Prop :=
  Ordinary m a i ∧ ContMDiff (G.I.prod G.I) G.I ∞ m ∧ ContMDiff G.I G.I ∞ i

/-- cat.internal.smooth.proof. -/
theorem inMan (G : Man.{u}) (m : G.carrier × G.carrier → G.carrier)
    (e : PUnit.{u+1} → G.carrier) (i : G.carrier → G.carrier) :
    (∃ (M : manifolds.prod G G ⟶ G) (E : manifolds.one ⟶ G) (I : G ⟶ G),
      M.toFun = m ∧ E.toFun = e ∧ I.toFun = i ∧ manifolds.Internal M E I) ↔
    IsLie G m (e .unit) i := by
  constructor
  · -- Step 1. The equations hold for the functions, and arrows are smooth.
    rintro ⟨M, E, I, rfl, rfl, rfl, laws⟩
    exact ⟨(smoothDiagrams M E I).mp laws, M.smooth, I.smooth⟩
  · -- Step 2. The map e is constant, hence smooth, and the laws give equal functions.
    rintro ⟨laws, hm, hi⟩
    have he : ContMDiff (M := pointManifold.{u}.carrier) pointManifold.{u}.I G.I ∞ e := by
      have constant : e = fun _ => e .unit := funext fun _ => rfl
      rw [constant]
      exact contMDiff_const
    refine ⟨⟨m, hm⟩, ⟨e, he⟩, ⟨i, hi⟩, rfl, rfl, rfl, ?_⟩
    exact (smoothDiagrams _ _ _).mpr laws

/-- The definition agrees with Mathlib's `LieGroup` for a group whose set is the manifold. -/
theorem isLie_iff (G : Man.{u}) [Group G.carrier] :
    IsLie G (fun p => p.1 * p.2) 1 (fun x => x⁻¹) ↔ LieGroup G.I ∞ G.carrier := by
  constructor
  · rintro ⟨_, hm, hi⟩
    exact { toIsManifold := G.smooth, contMDiff_mul := hm, contMDiff_inv := hi }
  · intro h
    exact ⟨⟨mul_assoc, mul_one, one_mul, mul_inv_cancel, inv_mul_cancel⟩,
      h.contMDiff_mul, h.contMDiff_inv⟩

/-- The real line as a manifold with one chart. -/
def line : Man.{0} where
  carrier := ℝ
  E := ℝ
  H := ℝ
  I := 𝓘(ℝ, ℝ)

/-- cat.internal.lie-group, the example. Addition and negation are linear, hence smooth. -/
theorem lineLie : IsLie line (fun p : ℝ × ℝ => p.1 + p.2) (0 : ℝ) (fun x : ℝ => -x) := by
  refine ⟨⟨fun x y z : ℝ => add_assoc x y z, fun x : ℝ => add_zero x, fun x : ℝ => zero_add x,
    fun x : ℝ => add_neg_cancel x, fun x : ℝ => neg_add_cancel x⟩, ?_, ?_⟩
  · change ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => p.1 + p.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff
  · exact (-ContinuousLinearMap.id ℝ ℝ).contMDiff

end Manifolds

end Arche.Lessons.Category.GroupObjects
