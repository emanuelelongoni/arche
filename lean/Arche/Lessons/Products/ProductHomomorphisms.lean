import Mathlib
import Arche.Lessons.Products.DirectProduct
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.Products.ChineseRemainder
import Arche.Lessons.Homomorphisms.Automorphisms
import Arche.Lessons.Homomorphisms.AutOfCyclic
import Arche.Lessons.Homomorphisms.SimpleGroups
import Arche.Lessons.Homomorphisms.Isomorphisms
import Arche.Lessons.Homomorphisms.MapsFromCyclic

namespace Arche.Lessons.Products.ProductHomomorphisms

section

section MapsOut

variable {G H K : Type*} [Group G] [Group H] [Group K]

def commutingRestrictions (f : G × H →* K) :
    { p : (G →* K) × (H →* K) // ∀ g h, Commute (p.1 g) (p.2 h) } := by
  refine ⟨(f.comp (MonoidHom.inl G H), f.comp (MonoidHom.inr G H)), fun g h => ?_⟩
  change f (g,1) * f (1,h) = f (1,h) * f (g,1)
  rw [← map_mul, ← map_mul]
  simp

theorem recoverFromCommutingRestrictions (f : G × H →* K) (g : G) (h : H) :
    f (g,h) = (commutingRestrictions f).val.1 g * (commutingRestrictions f).val.2 h := by
  change f (g,h) = f (g,1) * f (1,h)
  rw [← map_mul]
  simp

/-- Move the middle two terms past each other to verify multiplication. -/
def assembleCommutingRestrictions (a : G →* K) (b : H →* K)
    (comm : ∀ g h, Commute (a g) (b h)) : G × H →* K where
  toFun x := a x.1 * b x.2
  map_one' := by simp
  map_mul' x y := by
    change a (x.1 * y.1) * b (x.2 * y.2) = _
    rw [map_mul, map_mul, mul_assoc (a x.1), ← mul_assoc (a y.1),
      (comm y.1 x.2).eq, mul_assoc (b x.2), ← mul_assoc (a x.1)]

def mapsOutOfProductByRestriction :
    (G × H →* K) ≃ { p : (G →* K) × (H →* K) // ∀ g h, Commute (p.1 g) (p.2 h) } where
  toFun := commutingRestrictions
  invFun p := assembleCommutingRestrictions p.val.1 p.val.2 p.property
  left_inv f := MonoidHom.ext (fun x => (recoverFromCommutingRestrictions f x.1 x.2).symm)
  right_inv p := Subtype.ext (Prod.ext
    (MonoidHom.ext fun g => by
      change p.val.1 g * p.val.2 1 = p.val.1 g
      rw [map_one, mul_one])
    (MonoidHom.ext fun h => by
      change p.val.1 1 * p.val.2 h = p.val.2 h
      rw [map_one, one_mul]))

def mapsOutOfProductToAbelianByRestriction {C : Type*} [CommGroup C] :
    (G × H →* C) ≃ (G →* C) × (H →* C) :=
  mapsOutOfProductByRestriction.trans
    { toFun := Subtype.val
      invFun := fun p => ⟨p, fun g h => Commute.all (p.1 g) (p.2 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end MapsOut

section Arrays

variable {A B C D E F : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]

theorem pointwiseHomAdditionRespectsAddition (f f' : A →+ C) (a a' : A) :
    (f + f') (a + a') = (f a + f' a) + (f a' + f' a') := by
  change f (a + a') + f' (a + a') = _
  rw [map_add, map_add]
  ac_rfl

theorem pointwiseHomInverse (f : A →+ C) (a : A) : (f + -f) a = 0 := by
  change f a + -f a = 0
  exact add_neg_cancel (f a)

structure HomArray (A B C D : Type*) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] where
  aa : A →+ C
  ab : B →+ C
  ba : A →+ D
  bb : B →+ D

def HomArray.toHom (f : HomArray A B C D) : A × B →+ C × D :=
  ((f.aa.comp (AddMonoidHom.fst A B)) + (f.ab.comp (AddMonoidHom.snd A B))).prod
    ((f.ba.comp (AddMonoidHom.fst A B)) + (f.bb.comp (AddMonoidHom.snd A B)))

def HomArray.ofHom (f : A × B →+ C × D) : HomArray A B C D where
  aa := (AddMonoidHom.fst C D).comp (f.comp (AddMonoidHom.inl A B))
  ab := (AddMonoidHom.fst C D).comp (f.comp (AddMonoidHom.inr A B))
  ba := (AddMonoidHom.snd C D).comp (f.comp (AddMonoidHom.inl A B))
  bb := (AddMonoidHom.snd C D).comp (f.comp (AddMonoidHom.inr A B))

theorem HomArray.toHom_ofHom (f : A × B →+ C × D) : (HomArray.ofHom f).toHom = f := by
  apply AddMonoidHom.ext
  rintro ⟨a,b⟩
  have split : f (a, b) = f (a, 0) + f (0, b) := by
    rw [← map_add]
    simp
  exact split.symm

theorem HomArray.ofHom_toHom (f : HomArray A B C D) : HomArray.ofHom f.toHom = f := by
  have aa : (HomArray.ofHom f.toHom).aa = f.aa := by
    apply AddMonoidHom.ext
    intro x
    change f.aa x + f.ab 0 = f.aa x
    rw [map_zero, add_zero]
  have ab : (HomArray.ofHom f.toHom).ab = f.ab := by
    apply AddMonoidHom.ext
    intro x
    change f.aa 0 + f.ab x = f.ab x
    rw [map_zero, zero_add]
  have ba : (HomArray.ofHom f.toHom).ba = f.ba := by
    apply AddMonoidHom.ext
    intro x
    change f.ba x + f.bb 0 = f.ba x
    rw [map_zero, add_zero]
  have bb : (HomArray.ofHom f.toHom).bb = f.bb := by
    apply AddMonoidHom.ext
    intro x
    change f.ba 0 + f.bb x = f.bb x
    rw [map_zero, zero_add]
  generalize he : HomArray.ofHom f.toHom = g at aa ab ba bb ⊢
  cases f; cases g
  cases aa; cases ab; cases ba; cases bb; rfl

def homArraysByProjectionsAndRestrictions : (A × B →+ C × D) ≃ HomArray A B C D where
  toFun := HomArray.ofHom
  invFun := HomArray.toHom
  left_inv := HomArray.toHom_ofHom
  right_inv := HomArray.ofHom_toHom

def HomArray.compose (g : HomArray C D E F) (f : HomArray A B C D) : HomArray A B E F where
  aa := g.aa.comp f.aa + g.ab.comp f.ba
  ab := g.aa.comp f.ab + g.ab.comp f.bb
  ba := g.ba.comp f.aa + g.bb.comp f.ba
  bb := g.ba.comp f.ab + g.bb.comp f.bb

theorem HomArray.toHom_compose (g : HomArray C D E F) (f : HomArray A B C D) :
    (g.compose f).toHom = g.toHom.comp f.toHom := by
  apply AddMonoidHom.ext
  rintro ⟨a,b⟩
  apply Prod.ext
  · change (g.aa (f.aa a) + g.ab (f.ba a)) + (g.aa (f.ab b) + g.ab (f.bb b)) =
      g.aa (f.aa a + f.ab b) + g.ab (f.ba a + f.bb b)
    rw [map_add, map_add]; ac_rfl
  · change (g.ba (f.aa a) + g.bb (f.ba a)) + (g.ba (f.ab b) + g.bb (f.bb b)) =
      g.ba (f.aa a + f.ab b) + g.bb (f.ba a + f.bb b)
    rw [map_add, map_add]; ac_rfl

def HomArray.identity : HomArray A B A B := ⟨AddMonoidHom.id _, 0, 0, AddMonoidHom.id _⟩

theorem HomArray.toHom_identity : (HomArray.identity (A := A) (B := B)).toHom = AddMonoidHom.id _ :=
  AddMonoidHom.ext (fun x => Prod.ext (add_zero x.1) (zero_add x.2))

theorem HomArray.invertible_iff (f : HomArray A B A B) :
    (∃ g : HomArray A B A B, f.compose g = HomArray.identity ∧ g.compose f = HomArray.identity) ↔
      ∃ e : A × B ≃+ A × B, e.toAddMonoidHom = f.toHom := by
  constructor
  · rintro ⟨g, fg, gf⟩
    have right := congrArg HomArray.toHom fg
    have left := congrArg HomArray.toHom gf
    rw [HomArray.toHom_compose, HomArray.toHom_identity] at right left
    refine ⟨{ f.toHom with
      invFun := g.toHom
      left_inv := fun x => congrArg (fun h : A × B →+ A × B => h x) left
      right_inv := fun x => congrArg (fun h : A × B →+ A × B => h x) right }, rfl⟩
  · rintro ⟨e, he⟩
    refine ⟨HomArray.ofHom e.symm.toAddMonoidHom, ?_, ?_⟩
    all_goals
      apply (homArraysByProjectionsAndRestrictions (A := A) (B := B) (C := A) (D := B)).symm.injective
      change HomArray.toHom _ = HomArray.toHom HomArray.identity
      rw [HomArray.toHom_compose, HomArray.toHom_identity, HomArray.toHom_ofHom, ← he]
      apply AddMonoidHom.ext
      intro x
    · exact e.apply_symm_apply x
    · exact e.symm_apply_apply x

end Arrays

end

section

section

variable {G H : Type*} [Group G] [Group H]

/-- The factorwise construction uses the two coordinate inverses. -/
def factorwiseAutomorphisms : MulAut G × MulAut H →* MulAut (G × H) where
  toFun p := MulEquiv.prodCongr p.1 p.2
  map_one' := MulEquiv.ext (fun _ => rfl)
  map_mul' _ _ := MulEquiv.ext (fun _ => rfl)

theorem factorwiseAutomorphisms_injective : Function.Injective
    (factorwiseAutomorphisms (G := G) (H := H)) := by
  intro a b h
  refine Prod.ext (MulEquiv.ext fun g => ?_) (MulEquiv.ext fun h' => ?_)
  · exact congrArg (fun e : MulAut (G × H) => (e (g, 1)).1) h
  · exact congrArg (fun e : MulAut (G × H) => (e (1, h')).2) h

theorem factorwiseAutomorphisms_range_iff (e : MulAut (G × H)) :
    e ∈ (factorwiseAutomorphisms (G := G) (H := H)).range ↔
      (∀ g : G, (e (g, 1)).2 = 1) ∧ (∀ h : H, (e (1, h)).1 = 1) := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨fun _ => map_one b, fun _ => map_one a⟩
  · rintro ⟨hg, hh⟩
    let a : G →* G := (MonoidHom.fst G H).comp (e.toMonoidHom.comp (MonoidHom.inl G H))
    let b : H →* H := (MonoidHom.snd G H).comp (e.toMonoidHom.comp (MonoidHom.inr G H))
    have separate (g : G) (h : H) : e (g, h) = (a g, b h) := by
      calc
        e (g, h) = e ((g, 1) * (1, h)) := by simp
        _ = e (g, 1) * e (1, h) := e.map_mul _ _
        _ = (a g, b h) := by
          apply Prod.ext
          · change (e (g, 1)).1 * (e (1, h)).1 = a g
            rw [hh, mul_one]
            rfl
          · change (e (g, 1)).2 * (e (1, h)).2 = b h
            rw [hg, one_mul]
            rfl
    have aBij : Function.Bijective a := by
      constructor
      · intro x y heq
        have hxy : e (x, 1) = e (y, 1) := by
          rw [separate, separate, heq]
        exact congrArg Prod.fst (e.injective hxy)
      · intro y
        obtain ⟨⟨x, h⟩, heq⟩ := e.surjective (y, 1)
        rw [separate] at heq
        exact ⟨x, congrArg Prod.fst heq⟩
    have bBij : Function.Bijective b := by
      constructor
      · intro x y heq
        have hxy : e (1, x) = e (1, y) := by
          rw [separate, separate, heq]
        exact congrArg Prod.snd (e.injective hxy)
      · intro y
        obtain ⟨⟨g, x⟩, heq⟩ := e.surjective (1, y)
        rw [separate] at heq
        exact ⟨x, congrArg Prod.snd heq⟩
    exact ⟨(MulEquiv.ofBijective a aBij, MulEquiv.ofBijective b bBij),
      MulEquiv.ext (fun p => (separate p.1 p.2).symm)⟩

theorem factorwiseCoordinateImages (e : MulAut (G × H))
    (preserves : (∀ g : G, (e (g, 1)).2 = 1) ∧ (∀ h : H, (e (1, h)).1 = 1)) :
    Set.range (fun g : G => e (g, 1)) = Set.range (fun g : G => (g, (1 : H))) ∧
      Set.range (fun h : H => e (1, h)) = Set.range (fun h : H => ((1 : G), h)) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (factorwiseAutomorphisms_range_iff e).mpr preserves
  constructor
  · ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨a g, Prod.ext rfl (map_one b).symm⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨j, rfl⟩ := a.surjective g
      exact ⟨j, Prod.ext rfl (map_one b)⟩
  · ext x
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨b h, Prod.ext (map_one a).symm rfl⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨j, rfl⟩ := b.surjective h
      exact ⟨j, Prod.ext (map_one a) rfl⟩

open Arche.Lessons.Products.ChineseRemainder in
noncomputable def factorwiseAutomorphismIsoOfCoprime [Finite G] [Finite H]
    (co : (Nat.card G).Coprime (Nat.card H)) :
    MulAut G × MulAut H ≃* MulAut (G × H) := by
  refine MulEquiv.ofBijective factorwiseAutomorphisms ⟨factorwiseAutomorphisms_injective, ?_⟩
  intro e
  apply (factorwiseAutomorphisms_range_iff e).2
  constructor
  · intro g
    have root : e (g, 1) ^ Nat.card G = 1 := by
      rw [← map_pow]
      simp [Prod.pow_def, pow_card_eq_one']
    have mem := (coprimeProductFirstFactorIsPowerRoots co (e (g, 1))).mpr root
    simpa [Arche.Lessons.Products.DirectProduct.firstFactor, Subgroup.mem_prod, Subgroup.mem_bot] using mem
  · intro h
    have root : e (1, h) ^ Nat.card H = 1 := by
      rw [← map_pow]
      simp [Prod.pow_def, pow_card_eq_one']
    have mem := (coprimeProductSecondFactorIsPowerRoots co (e (1, h))).mpr root
    simpa [Arche.Lessons.Products.DirectProduct.secondFactor, Subgroup.mem_prod, Subgroup.mem_bot] using mem

end

section

variable {G H : Type*} [Group G] [Group H]

local instance centerCommGroupForShear : CommGroup (Subgroup.center G) :=
  { (inferInstance : Group (Subgroup.center G)) with
    mul_comm := fun a b => Subtype.ext ((Subgroup.mem_center_iff.mp b.property) a.val) }

private def centralShearHom (f : H →* Subgroup.center G) : G × H →* G × H where
  toFun x := (x.1 * (f x.2 : G), x.2)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · change (x.1 * y.1) * ((f (x.2 * y.2)).val) = (x.1 * (f x.2).val) * (y.1 * (f y.2).val)
      rw [map_mul, Subgroup.coe_mul]
      have move := (Subgroup.mem_center_iff.mp (f x.2).property) y.1
      simp only [← mul_assoc]
      rw [mul_assoc x.1 y.1, move, ← mul_assoc]
    · rfl

/-- The pointwise inverse of the central homomorphism gives the inverse shear. -/
def centralShear (f : H →* Subgroup.center G) : MulAut (G × H) where
  __ := centralShearHom f
  invFun := centralShearHom f⁻¹
  left_inv x := Prod.ext (by change (x.1 * (f x.2).val) * ((f⁻¹) x.2).val = x.1; simp [mul_assoc]) rfl
  right_inv x := Prod.ext (by change (x.1 * ((f⁻¹) x.2).val) * (f x.2).val = x.1; simp [mul_assoc]) rfl

@[simp] theorem centralShear_apply (f : H →* Subgroup.center G) (g : G) (h : H) :
    centralShear f (g, h) = (g * (f h).val, h) := rfl

def centralShearEmbedding : (H →* Subgroup.center G) →* MulAut (G × H) where
  toFun := centralShear
  map_one' := MulEquiv.ext (fun x => by
    rcases x with ⟨g, h⟩
    simp [centralShear_apply])
  map_mul' f k := MulEquiv.ext (fun x => by
    rcases x with ⟨g, h⟩
    change centralShear (f * k) (g, h) = centralShear f (centralShear k (g, h))
    rw [centralShear_apply, centralShear_apply, centralShear_apply]
    have comm := congrArg Subtype.val (mul_comm (f h) (k h))
    exact Prod.ext (by
      change g * ((f h).val * (k h).val) = (g * (k h).val) * (f h).val
      rw [mul_assoc]
      exact congrArg (g * ·) comm) rfl)

theorem centralShearEmbedding_injective : Function.Injective
    (centralShearEmbedding (G := G) (H := H)) := by
  intro f k eq
  apply MonoidHom.ext
  intro h
  apply Subtype.ext
  have atIdentity := congrArg (fun e : MulAut (G × H) => (e (1, h)).1) eq
  change 1 * (f h).val = 1 * (k h).val at atIdentity
  simpa only [one_mul] using atIdentity

theorem centralShear_coordinate_images (f : H →* Subgroup.center G) :
    (∀ g : G, centralShear f (g, 1) = (g, 1)) ∧
      Set.range (fun h : H => centralShear f (1, h)) = Set.range (fun h : H => ((f h).val, h)) := by
  constructor
  · intro g
    simp [centralShear_apply]
  · congr 1
    funext h
    simp [centralShear_apply]

theorem centralShear_factorwise_iff_trivial (f : H →* Subgroup.center G) :
    centralShear f ∈ factorwiseAutomorphisms.range ↔ f = 1 := by
  rw [factorwiseAutomorphisms_range_iff]
  constructor
  · rintro ⟨_, h⟩
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    simpa [centralShear_apply] using h x
  · rintro rfl
    simp [centralShear_apply]

def centralShearOther (k : G →* Subgroup.center H) : MulAut (G × H) :=
  ((MulEquiv.prodComm (M := G) (N := H)).trans (centralShear k)).trans (MulEquiv.prodComm (M := H) (N := G))

theorem centralShearOther_apply (k : G →* Subgroup.center H) (g : G) (h : H) :
    centralShearOther k (g, h) = (g, (k g).val * h) := by
  change (g, h * (k g).val) = _
  exact Prod.ext rfl ((Subgroup.mem_center_iff.mp (k g).property) h)

end

end

section

open scoped BigOperators

section ScalarCopies

variable (p : ℕ) {V : Type*} [AddCommGroup V] (killed : ∀ v : V, p • v = 0)

/-- Repeated addition descends to a residue because p times the vector is zero. -/
def primeResidueCopies (v : V) : ZMod p →+ V :=
  ZMod.lift p ⟨{ toFun := fun x : ℤ => x • v
                 map_zero' := zero_zsmul _
                 map_add' := fun a b => add_zsmul _ _ _ }, by
    change (p : ℤ) • v = 0
    simpa only [natCast_zsmul] using killed v⟩

theorem primeResidueCopiesOnInteger (v : V) (x : ℤ) :
    primeResidueCopies p killed v (x : ZMod p) = x • v := ZMod.lift_coe _ _ _

theorem primeResidueCopiesOnNatural (v : V) (x : ℕ) :
    primeResidueCopies p killed v (x : ZMod p) = x • v := by
  simpa only [Int.cast_natCast, natCast_zsmul] using primeResidueCopiesOnInteger p killed v (x : ℤ)

theorem primeResidueCopiesOne (v : V) : primeResidueCopies p killed v 1 = v := by
  simpa only [Nat.cast_one, one_nsmul] using primeResidueCopiesOnNatural p killed v 1

theorem primeResidueCopiesRange (v : V) :
    (primeResidueCopies p killed v).range = AddSubgroup.zmultiples v := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective c
    rw [primeResidueCopiesOnInteger]
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨(a : ZMod p), primeResidueCopiesOnInteger p killed v a⟩

variable [Fact p.Prime]

theorem primeResidueCopiesInjective (v : V) (nonzero : v ≠ 0) :
    Function.Injective (primeResidueCopies p killed v) := by
  have order : addOrderOf v = p := addOrderOf_eq_prime (killed v) nonzero
  apply (ZMod.lift_injective (n := p)).2
  intro x hx
  change x • v = 0 at hx
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (by simpa only [order] using (addOrderOf_dvd_iff_zsmul_eq_zero.mpr hx))


omit [Fact p.Prime] in
include killed in
theorem newPrimeGeneratorTrivialIntersection (prime : p.Prime) (W : AddSubgroup V) (v : V) (outside : v ∉ W) :
    W ⊓ AddSubgroup.zmultiples v = ⊥ := by
  let : Fact p.Prime := ⟨prime⟩
  let Z := AddSubgroup.zmultiples v
  have ne : v ≠ 0 := fun h => outside (h ▸ W.zero_mem)
  have card : Nat.card Z = p := (Nat.card_zmultiples v).trans (addOrderOf_eq_prime (killed v) ne)
  let : Fact (Nat.card Z).Prime := ⟨card.symm ▸ prime⟩
  let I := W.comap Z.subtype
  rcases I.eq_bot_or_eq_top_of_prime_card with low | high
  · apply (AddSubgroup.eq_bot_iff_forall _).mpr
    rintro x ⟨hW,hZ⟩
    have mem : (⟨x,hZ⟩ : Z) ∈ I := hW
    rw [low] at mem
    exact congrArg Subtype.val (AddSubgroup.mem_bot.mp mem)
  · exfalso
    apply outside
    have mem : (⟨v, ⟨1, one_zsmul v⟩⟩ : Z) ∈ I := high.symm ▸ AddSubgroup.mem_top _
    exact mem

end ScalarCopies

section ColumnMaps

variable (p : ℕ) {V : Type*} [AddCommGroup V] (killed : ∀ v : V, p • v = 0)

def primeColumnSum {k : ℕ} (v : Fin k → V) : (Fin k → ZMod p) →+ V where
  toFun x := ∑ i, primeResidueCopies p killed (v i) (x i)
  map_zero' := by simp
  map_add' _ _ := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem primeColumnSumOnSingle {k : ℕ} (v : Fin k → V) (i : Fin k) (t : ZMod p) :
    primeColumnSum p killed v (Pi.single i t) = primeResidueCopies p killed (v i) t := by
  change (∑ j, primeResidueCopies p killed (v j) (Pi.single (M := fun _ : Fin k => ZMod p) i t j)) = _
  rw [Finset.sum_eq_single i (fun j _ ne => by rw [Pi.single_eq_of_ne ne, map_zero])
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]

theorem primeCoordinateExpansion {k : ℕ} (x : Fin k → ZMod p) :
    (∑ i, Pi.single i (x i) : Fin k → ZMod p) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ ne => Pi.single_eq_of_ne (M := fun _ : Fin k => ZMod p) ne.symm (x i))
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]

theorem primeColumnSumUnique {k : ℕ} (f : (Fin k → ZMod p) →+ V) :
    primeColumnSum p killed (fun i => f (Pi.single i 1)) = f := by
  apply AddMonoidHom.ext
  intro x
  conv_rhs => rw [← primeCoordinateExpansion p x, map_sum]
  change (∑ i, primeResidueCopies p killed (f (Pi.single i 1)) (x i)) = _
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (x i)
  rw [← hz, primeResidueCopiesOnInteger, ← map_zsmul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, zsmul_one]
  · rw [Pi.smul_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zsmul_zero]

def goodPrimeColumns [Fact p.Prime] : {k : ℕ} → (Fin k → V) → Prop
  | 0, _ => True
  | k+1, v => goodPrimeColumns (fun i : Fin k => v i.castSucc) ∧
      v (Fin.last k) ∉ (primeColumnSum p killed (fun i : Fin k => v i.castSucc)).range

theorem primeColumnSumAppend {k : ℕ} (v : Fin (k+1) → V) (x : Fin (k+1) → ZMod p) :
    primeColumnSum p killed v x =
      primeColumnSum p killed (fun i : Fin k => v i.castSucc) (fun i => x i.castSucc) +
      primeResidueCopies p killed (v (Fin.last k)) (x (Fin.last k)) :=
  Fin.sum_univ_castSucc (fun i => primeResidueCopies p killed (v i) (x i))

theorem goodPrimeColumnsByDistinctSums [Fact p.Prime] :
    ∀ {k : ℕ} (v : Fin k → V), goodPrimeColumns p killed v ↔
      Function.Injective (primeColumnSum p killed v) := by
  intro k
  induction k with
  | zero =>
    intro v
    exact ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ => trivial⟩
  | succ k ih =>
    intro v
    let w : Fin k → V := fun i => v i.castSucc
    let c := v (Fin.last k)
    constructor
    · rintro ⟨prev, outside⟩ x y eq
      rw [primeColumnSumAppend, primeColumnSumAppend] at eq
      let S := primeColumnSum p killed w
      let R := primeResidueCopies p killed c
      have outside' : c ∉ S.range := outside
      change S (fun i => x i.castSucc) + R (x (Fin.last k)) =
        S (fun i => y i.castSucc) + R (y (Fin.last k)) at eq
      have difference : R (x (Fin.last k)) - R (y (Fin.last k)) =
          S (fun i => y i.castSucc) - S (fun i => x i.castSucc) := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm] using eq
      have intersection : R (x (Fin.last k)) - R (y (Fin.last k)) = 0 := by
        apply AddSubgroup.mem_bot.mp
        rw [← newPrimeGeneratorTrivialIntersection p killed (Fact.out : p.Prime) S.range c outside']
        exact ⟨difference ▸ S.range.sub_mem (Set.mem_range_self _) (Set.mem_range_self _),
          by
            change _ ∈ AddSubgroup.zmultiples c
            rw [← primeResidueCopiesRange p killed c]
            exact R.range.sub_mem (Set.mem_range_self _) (Set.mem_range_self _)⟩
      have co : c ≠ 0 := fun h => outside' (h ▸ S.range.zero_mem)
      have endEq := primeResidueCopiesInjective p killed c co (sub_eq_zero.mp intersection)
      rw [endEq] at eq
      have samePrefix := (ih w).mp prev (add_right_cancel eq)
      funext i
      refine Fin.lastCases endEq (fun j => congrFun samePrefix j) i
    · intro inj
      refine ⟨(ih w).mpr (fun x y eq => ?_), fun h => ?_⟩
      · have result := inj (a₁ := Fin.snoc x 0) (a₂ := Fin.snoc y 0) (by
          rw [primeColumnSumAppend, primeColumnSumAppend]
          simpa only [Fin.snoc_last, Fin.snoc_castSucc, map_zero, add_zero] using eq)
        funext i
        simpa only [Fin.snoc_castSucc] using congrFun result i.castSucc
      · obtain ⟨z, hz⟩ := h
        have result := inj (a₁ := Fin.snoc z 0) (a₂ := Fin.snoc 0 1) (by
          rw [primeColumnSumAppend, primeColumnSumAppend]
          simp only [Fin.snoc_last, Fin.snoc_castSucc, map_zero, add_zero, primeResidueCopiesOne]
          simpa only [zero_add] using hz)
        exact zero_ne_one (by simpa only [Fin.snoc_last] using congrFun result (Fin.last k))

theorem goodPrimeColumnsPrefixSize [Fact p.Prime] [Finite V] {k : ℕ} (v : Fin k → V)
    (good : goodPrimeColumns p killed v) :
    Nat.card (primeColumnSum p killed v).range = p ^ k := by
  let e := AddMonoidHom.ofInjective (f := primeColumnSum p killed v)
    ((goodPrimeColumnsByDistinctSums p killed v).mp good)
  rw [Nat.card_congr e.symm.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]


abbrev GoodPrimeTuples [Fact p.Prime] (k : ℕ) :=
  {v : Fin k → V // goodPrimeColumns p killed v}

def goodPrimeTuplesByAppending [Fact p.Prime] (k : ℕ) :
    GoodPrimeTuples p killed (k+1) ≃
      Σ v : GoodPrimeTuples p killed k, { x : V // x ∉ (primeColumnSum p killed v.val).range } where
  toFun v := ⟨⟨fun i => v.val i.castSucc, v.property.1⟩, ⟨v.val (Fin.last k), v.property.2⟩⟩
  invFun v := ⟨Fin.snoc v.1.val v.2.val, by
    change goodPrimeColumns p killed (fun i : Fin k => (Fin.snoc v.1.val v.2.val : Fin (k+1) → V) i.castSucc) ∧ _
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using And.intro v.1.property v.2.property⟩
  left_inv v := Subtype.ext (Fin.snoc_init_self v.val)
  right_inv v := by
    have first : (⟨fun i : Fin k => (Fin.snoc v.1.val v.2.val : Fin (k+1) → V) i.castSucc, by
      simpa only [Fin.snoc_castSucc] using v.1.property⟩ : GoodPrimeTuples p killed k) = v.1 :=
      Subtype.ext (funext fun i => by simp only [Fin.snoc_castSucc])
    apply Sigma.ext first
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change (x ∉ (primeColumnSum p killed
        (fun i : Fin k => (Fin.snoc v.1.val v.2.val : Fin (k+1) → V) i.castSucc)).range) ↔ _
      simp only [Fin.snoc_castSucc])).mpr
    change (Fin.snoc v.1.val v.2.val : Fin (k+1) → V) (Fin.last k) = v.2.val
    simp only [Fin.snoc_last]

theorem goodPrimeTuplesCount [Fact p.Prime] [Finite V] (k : ℕ) :
    Nat.card (GoodPrimeTuples p killed k) = ∏ j : Fin k, (Nat.card V - p ^ (j : ℕ)) := by
  classical
  induction k with
  | zero =>
    let e : GoodPrimeTuples p killed 0 ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨Fin.elim0, trivial⟩,
        fun _ => Subtype.ext (funext fun i => Fin.elim0 i), fun _ => rfl⟩
    rw [Nat.card_congr e, Finset.prod_of_isEmpty]
    exact Nat.card_unique
  | succ k ih =>
    let : Fintype V := Fintype.ofFinite _
    let : Fintype (GoodPrimeTuples p killed k) := Fintype.ofFinite _
    have choices (v : GoodPrimeTuples p killed k) :
        Nat.card {x : V // x ∉ (primeColumnSum p killed v.val).range} = Nat.card V - p ^ k := by
      have count := goodPrimeColumnsPrefixSize p killed v.val v.property
      rw [← count, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_compl _
    rw [Nat.card_congr (goodPrimeTuplesByAppending p killed k), Nat.card_sigma]
    simp_rw [choices]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, ih,
      Fin.prod_univ_castSucc]
    rfl

end ColumnMaps


section ElementaryAutomorphisms

variable (p n : ℕ)

private theorem elementaryExponent (x : Fin n → ZMod p) : p • x = 0 := by
  funext i
  change p • x i = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem elementaryScalarsAsRepeatedSums (x : Fin n → ZMod p) (a : ℕ) :
    (a : ZMod p) • x = a • x := by
  funext i
  change (a : ZMod p) * x i = a • x i
  exact (nsmul_eq_mul _ _).symm

theorem elementaryAdditiveMapRespectsScalars (f : (Fin n → ZMod p) →+ (Fin n → ZMod p))
    (a : ZMod p) (x : Fin n → ZMod p) : f (a • x) = a • f x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  have copies (z : Fin n → ZMod p) : (k : ZMod p) • z = k • z := by
    funext i
    change (k : ZMod p) * z i = k • z i
    exact (zsmul_eq_mul _ _).symm
  rw [copies, copies, map_zsmul]

def elementaryLinearAutomorphismIso :
    MulAut (Multiplicative (Fin n → ZMod p)) ≃*
      ((Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) where
  toFun f := { f.toAdditive with
    map_smul' := elementaryAdditiveMapRespectsScalars p n f.toAdditive.toAddMonoidHom }
  invFun f := f.toAddEquiv.toMultiplicative
  left_inv _ := MulEquiv.ext (fun _ => rfl)
  right_inv _ := LinearEquiv.ext (fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext (fun _ => rfl)

def elementaryAutomorphismsByMatrices :
    MulAut (Multiplicative (Fin n → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
  (elementaryLinearAutomorphismIso p n).trans
    ((Matrix.GeneralLinearGroup.toLin).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).symm

theorem elementaryAutomorphismCountByMatrices [Fact p.Prime] :
    Nat.card (MulAut (Multiplicative (Fin n → ZMod p))) =
      ∏ j : Fin n, (p ^ n - p ^ (j : ℕ)) := by
  rw [Nat.card_congr (elementaryAutomorphismsByMatrices p n).toEquiv, Matrix.card_GL_field, ZMod.card]

private theorem elementaryResidueCopiesAreScalars {d : ℕ} (a : ZMod p) (x : Fin d → ZMod p) :
    primeResidueCopies p (elementaryExponent p d) x a = a • x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  rw [primeResidueCopiesOnInteger]
  funext i
  change k • x i = (k : ZMod p) * x i
  exact zsmul_eq_mul _ _

theorem elementarySpanEqualsColumnSumRange {d k : ℕ} (v : Fin k → (Fin d → ZMod p)) :
    (Submodule.span (ZMod p) (Set.range v)).toAddSubgroup =
      (primeColumnSum p (elementaryExponent p d) v).range := by
  ext x
  change x ∈ Submodule.span (ZMod p) (Set.range v) ↔
    ∃ a : Fin k → ZMod p, (∑ i, primeResidueCopies p (elementaryExponent p d) (v i) (a i)) = x
  rw [Submodule.mem_span_range_iff_exists_fun]
  simp only [elementaryResidueCopiesAreScalars]

theorem elementaryColumnsFormBasisCondition [Fact p.Prime] {d : ℕ} :
    ∀ {k : ℕ} (v : Fin k → (Fin d → ZMod p)),
      LinearIndependent (ZMod p) v ↔ goodPrimeColumns p (elementaryExponent p d) v := by
  intro k
  induction k with
  | zero => intro v; exact iff_of_true linearIndependent_empty_type trivial
  | succ k ih =>
    intro v
    rw [linearIndependent_finSucc', ih]
    have h := elementarySpanEqualsColumnSumRange p (fun i : Fin k => v i.castSucc)
    change _ ∧ (v (Fin.last k) ∉ (Submodule.span (ZMod p)
      (Set.range fun i : Fin k => v i.castSucc)).toAddSubgroup) ↔ _
    rw [h]
    rfl

/-- An automorphism is recovered from the written generator-image formula. -/
noncomputable def elementaryAutomorphismByGoodColumns [Fact p.Prime]
    (v : GoodPrimeTuples p (elementaryExponent p n) n) :
    (Fin n → ZMod p) ≃+ (Fin n → ZMod p) := by
  let f := primeColumnSum p (elementaryExponent p n) v.val
  have inj := (goodPrimeColumnsByDistinctSums _ _ _).mp v.property
  exact AddEquiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩

noncomputable def elementaryAutomorphismsByGeneratorImages [Fact p.Prime] :
    ((Fin n → ZMod p) ≃+ (Fin n → ZMod p)) ≃ GoodPrimeTuples p (elementaryExponent p n) n where
  toFun e := ⟨fun i => e (Pi.single i 1),
    (goodPrimeColumnsByDistinctSums _ _ _).mpr (by
      change Function.Injective (primeColumnSum p (elementaryExponent p n) (fun i => e.toAddMonoidHom (Pi.single i 1)))
      rw [primeColumnSumUnique p (elementaryExponent p n) e.toAddMonoidHom]
      exact e.injective)⟩
  invFun := elementaryAutomorphismByGoodColumns p n
  left_inv e := AddEquiv.ext (fun x =>
    congrArg (fun f : (Fin n → ZMod p) →+ (Fin n → ZMod p) => f x)
      (primeColumnSumUnique p (elementaryExponent p n) e.toAddMonoidHom))
  right_inv v := Subtype.ext (funext fun i => by
    change primeColumnSum p (elementaryExponent p n) v.val (Pi.single i 1) = v.val i
    rw [primeColumnSumOnSingle, primeResidueCopiesOne])

theorem elementaryAutomorphismCountByGeneratorImages [Fact p.Prime] :
    Nat.card ((Fin n → ZMod p) ≃+ (Fin n → ZMod p)) = ∏ j : Fin n, (p ^ n - p ^ (j : ℕ)) := by
  rw [Nat.card_congr (elementaryAutomorphismsByGeneratorImages p n),
    goodPrimeTuplesCount, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

end ElementaryAutomorphisms

end

section

section DirectPower

variable {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]

def powerCoordinate (i : ι) : G →* (ι → G) := MonoidHom.mulSingle (fun _ : ι => G) i

def powerFactor (i : ι) : Subgroup (ι → G) := (powerCoordinate (G := G) i).range

theorem powerFactorSupport (i : ι) (x : ι → G) :
    x ∈ powerFactor i ↔ ∀ j, j ≠ i → x j = 1 := by
  constructor
  · rintro ⟨g, rfl⟩ j h
    exact Pi.mulSingle_eq_of_ne (M := fun _ : ι => G) h g
  · intro support
    refine ⟨x i, funext (fun j => ?_)⟩
    by_cases h : j = i
    · subst j
      exact Pi.mulSingle_eq_same (M := fun _ : ι => G) _ _
    · change Pi.mulSingle (M := fun _ : ι => G) i (x i) j = _
      rw [Pi.mulSingle_eq_of_ne h, support _ h]

instance powerFactorNormal (i : ι) : (powerFactor (G := G) i).Normal where
  conj_mem x hx y := (powerFactorSupport _ _).mpr (fun j hj => by
    change y j * x j * (y j)⁻¹ = 1
    rw [(powerFactorSupport _ _).mp hx j hj, mul_one, mul_inv_cancel])

theorem powerFactorOrderDetectsIndex [Nontrivial G] {i j : ι}
    (h : powerFactor (G := G) i ≤ powerFactor j) : i = j := by
  obtain ⟨x, nonone⟩ := exists_ne (1 : G)
  by_contra ne
  exact nonone ((Pi.mulSingle_eq_same (M := fun _ : ι => G) i x).symm.trans
    ((powerFactorSupport _ _).mp (h (Set.mem_range_self x)) i ne))

/-- The inverse uses the inverse coordinate maps at the forward-permuted coordinates. -/
def permutedPowerAutomorphism (a : ι → MulAut G) (σ : Equiv.Perm ι) : MulAut (ι → G) where
  toFun x i := a i (x (σ.symm i))
  invFun x i := (a (σ i)).symm (x (σ i))
  left_inv x := funext (fun i => by simp)
  right_inv x := funext (fun i => by simp)
  map_mul' x y := funext (fun i => (a i).map_mul _ _)

omit [DecidableEq ι] in
theorem permutedPowerAutomorphism_composition (a b : ι → MulAut G) (σ τ : Equiv.Perm ι) :
    permutedPowerAutomorphism a σ * permutedPowerAutomorphism b τ =
      permutedPowerAutomorphism (fun i => a i * b (σ.symm i)) (σ * τ) :=
  MulEquiv.ext (fun _ => rfl)

theorem permutedPowerAutomorphism_single (a : ι → MulAut G) (σ : Equiv.Perm ι)
    (j : ι) (x : G) : permutedPowerAutomorphism a σ (powerCoordinate j x) =
      powerCoordinate (σ j) (a (σ j) x) := by
  funext i
  change a i (Pi.mulSingle (M := fun _ : ι => G) j x (σ.symm i)) = Pi.mulSingle (M := fun _ : ι => G) (σ j) (a (σ j) x) i
  by_cases same : i = σ j
  · subst i; rw [σ.symm_apply_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · have ne : σ.symm i ≠ j := fun h => same ((σ.apply_symm_apply i).symm.trans (congrArg σ h))
    rw [Pi.mulSingle_eq_of_ne ne, Pi.mulSingle_eq_of_ne same, map_one]

theorem permutedPowerAutomorphism_factor (a : ι → MulAut G) (σ : Equiv.Perm ι) (i : ι) :
    (powerFactor i).map (permutedPowerAutomorphism a σ).toMonoidHom = powerFactor (σ i) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨a (σ i) z, (permutedPowerAutomorphism_single a σ i z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨u, rfl⟩ := (a (σ i)).surjective z
    exact ⟨powerCoordinate i u, Set.mem_range_self _, permutedPowerAutomorphism_single a σ i u⟩

theorem permutedPowerAutomorphism_injective [Nontrivial G] :
    Function.Injective (fun p : (ι → MulAut G) × Equiv.Perm ι => permutedPowerAutomorphism p.1 p.2) := by
  rintro ⟨a, σ⟩ ⟨b, τ⟩ h
  change permutedPowerAutomorphism a σ = permutedPowerAutomorphism b τ at h
  have eq : σ = τ := by
    ext i
    apply powerFactorOrderDetectsIndex (G := G)
    rw [← permutedPowerAutomorphism_factor a σ i, ← permutedPowerAutomorphism_factor b τ i, h]
  subst τ
  refine Prod.ext (funext fun i => MulEquiv.ext fun x => ?_) rfl
  have atSingle := congrArg (fun e : MulAut (ι → G) => e (powerCoordinate (σ.symm i) x) i) h
  change permutedPowerAutomorphism a σ (powerCoordinate (σ.symm i) x) i =
    permutedPowerAutomorphism b σ (powerCoordinate (σ.symm i) x) i at atSingle
  rw [permutedPowerAutomorphism_single, permutedPowerAutomorphism_single, σ.apply_symm_apply] at atSingle
  simpa only [powerCoordinate, MonoidHom.coe_mulSingle, Pi.mulSingle_eq_same] using atSingle

def permutedPowerSubgroup : Subgroup (MulAut (ι → G)) where
  carrier := Set.range (fun p : (ι → MulAut G) × Equiv.Perm ι => permutedPowerAutomorphism p.1 p.2)
  one_mem' := ⟨(fun _ => 1, 1), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a, σ⟩, rfl⟩ ⟨⟨b, τ⟩, rfl⟩
    exact ⟨(fun i => a i * b (σ.symm i), σ * τ), (permutedPowerAutomorphism_composition a b σ τ).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨a, σ⟩, rfl⟩
    exact ⟨(fun i => (a (σ i))⁻¹, σ⁻¹), MulEquiv.ext (fun _ => rfl)⟩

theorem permutedPowerSubgroup_count [Fintype ι] [Nontrivial G] [Finite G] :
    Nat.card (permutedPowerSubgroup (G := G) (ι := ι)) =
      (Nat.card (MulAut G)) ^ Nat.card ι * (Nat.card ι).factorial := by
  let e := Equiv.ofInjective _ (permutedPowerAutomorphism_injective (G := G) (ι := ι))
  change Nat.card (Set.range _) = _
  rw [Nat.card_congr e.symm, Nat.card_prod, Nat.card_fun, Nat.card_perm]

private theorem powerFactorNotBot [Nontrivial G] (i : ι) : powerFactor (G := G) i ≠ ⊥ := by
  obtain ⟨x, nonone⟩ := exists_ne (1 : G)
  intro h
  have hx : powerCoordinate i x ∈ powerFactor i := Set.mem_range_self x
  rw [h] at hx
  have atI := congrFun (Subgroup.mem_bot.mp hx) i
  exact nonone ((Pi.mulSingle_eq_same (M := fun _ : ι => G) i x).symm.trans atI)

private theorem powerFactorFromNontrivialNormal [IsSimpleGroup G] (center : Subgroup.center G = ⊥)
    (N : Subgroup (ι → G)) [normal : N.Normal] (nontrivial : N ≠ ⊥) :
    ∃ i, powerFactor (G := G) i ≤ N := by
  classical
  obtain ⟨x, hx, ne⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra! h
    exact nontrivial ((Subgroup.eq_bot_iff_forall N).mpr h)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 1 := by
    by_contra! bad
    exact ne (funext bad)
  obtain ⟨y, hy⟩ : ∃ y : G, x i * y ≠ y * x i := by
    by_contra! commute
    have mem : x i ∈ Subgroup.center G := (Subgroup.mem_center_iff).mpr (fun j => (commute j).symm)
    rw [center] at mem
    exact hi (Subgroup.mem_bot.mp mem)
  let Y := powerCoordinate i y
  let c := x * Y * x⁻¹ * Y⁻¹
  have cN : c ∈ N := by
    change x * Y * x⁻¹ * Y⁻¹ ∈ N
    rw [show x * Y * x⁻¹ * Y⁻¹ = x * (Y * x⁻¹ * Y⁻¹) by group]
    exact N.mul_mem hx (normal.conj_mem _ (N.inv_mem hx) Y)
  have cFactor : c ∈ powerFactor i := (powerFactorSupport i c).mpr (fun j hj => by
    change x j * Pi.mulSingle (M := fun _ : ι => G) i y j * (x j)⁻¹ * (Pi.mulSingle (M := fun _ : ι => G) i y j)⁻¹ = 1
    simp [Pi.mulSingle_eq_of_ne hj])
  have cNe : c i ≠ 1 := by
    change x i * Pi.mulSingle (M := fun _ : ι => G) i y i * (x i)⁻¹ * (Pi.mulSingle (M := fun _ : ι => G) i y i)⁻¹ ≠ 1
    rw [Pi.mulSingle_eq_same]
    exact fun h => hy (by
      have hh := congrArg (fun z => z * (y * x i)) h
      simpa only [one_mul, show (x i * y * (x i)⁻¹ * y⁻¹) * (y * x i) = x i * y by group] using hh)
  let I := N.comap (powerCoordinate i)
  have Inormal : I.Normal := normal.comap _
  have nz : I ≠ ⊥ := by
    intro low
    obtain ⟨z, hz⟩ := cFactor
    have hZ : z ∈ I := by
      change powerCoordinate i z ∈ N
      rwa [hz]
    rw [low] at hZ
    rcases Subgroup.mem_bot.mp hZ with rfl
    rw [map_one] at hz
    exact cNe (congrFun hz.symm i)
  have full : I = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal I).resolve_left nz
  refine ⟨i, ?_⟩
  intro t ht
  obtain ⟨z, rfl⟩ := ht
  exact show z ∈ I from full.symm ▸ Subgroup.mem_top z

def IsMinimalNormalPower (N : Subgroup (ι → G)) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ M : Subgroup (ι → G), M.Normal → M ≠ ⊥ → M ≤ N → M = N

theorem minimalNormalPowersAreCoordinates [IsSimpleGroup G] (center : Subgroup.center G = ⊥)
    (N : Subgroup (ι → G)) : IsMinimalNormalPower N ↔ ∃ i, N = powerFactor i := by
  constructor
  · rintro ⟨normal, ne, minimal⟩
    let : N.Normal := normal
    obtain ⟨i, le⟩ := powerFactorFromNontrivialNormal center N ne
    exact ⟨i, (minimal _ inferInstance (powerFactorNotBot i) le).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨inferInstance, powerFactorNotBot i, fun M normal ne le => ?_⟩
    let : M.Normal := normal
    obtain ⟨j, hj⟩ := powerFactorFromNontrivialNormal center M ne
    have equal := powerFactorOrderDetectsIndex (hj.trans le)
    exact le_antisymm le (equal ▸ hj)


private noncomputable def powerCoordinateIso (i : ι) : G ≃* powerFactor (G := G) i :=
  MonoidHom.ofInjective (f := powerCoordinate (G := G) i) (fun x y h => by
    have atI := congrFun h i
    simpa only [powerCoordinate, MonoidHom.coe_mulSingle, Pi.mulSingle_eq_same] using atI)

private theorem automorphismDeterminedOnAllPowerFactors [Fintype ι]
    (e f : MulAut (ι → G)) (agrees : ∀ i g, e (powerCoordinate i g) = f (powerCoordinate i g)) :
    e = f := by
  apply MulEquiv.ext
  intro x
  have axes (i j : ι) (ne : i ≠ j) : Commute (powerCoordinate i (x i)) (powerCoordinate j (x j)) := by
    funext k
    by_cases h : k = i
    · subst k
      simp [powerCoordinate, Pi.mulSingle_eq_of_ne ne]
    · simp [powerCoordinate, Pi.mulSingle_eq_of_ne h]
  let S : Finset ι := Finset.univ
  let factors := fun i => powerCoordinate i (x i)
  have hc : (S : Set ι).Pairwise (fun i j => Commute (factors i) (factors j)) :=
    fun i _ j _ ne => axes i j ne
  have all : S.noncommProd factors hc = x := by
    funext i
    let eval := Pi.evalMonoidHom (fun _ : ι => G) i
    change eval (S.noncommProd factors hc) = x i
    rw [Finset.map_noncommProd]
    have isolated (j : ι) (ne : j ≠ i) : eval (factors j) = 1 :=
      Pi.mulSingle_eq_of_ne (M := fun _ : ι => G) ne.symm _
    let values := fun j => eval (factors j)
    let comm : (S : Set ι).Pairwise (fun i j => Commute (values i) (values j)) :=
      fun i hi j hj ne => (hc hi hj ne).map eval
    change S.noncommProd values comm = x i
    rw [← Finset.mul_noncommProd_erase S (Finset.mem_univ i) values comm]
    have allOnes := Finset.noncommProd_eq_pow_card (S.erase i) values
      (comm.mono fun _ h => Finset.mem_of_mem_erase h) 1
      (fun j hj => isolated j (Finset.ne_of_mem_erase hj))
    rw [allOnes, one_pow, mul_one]
    exact Pi.mulSingle_eq_same _ _
  conv_lhs => rw [← all, Finset.map_noncommProd]
  conv_rhs => rw [← all, Finset.map_noncommProd]
  congr 1
  funext i
  exact agrees i (x i)

theorem powerAutomorphismOfPermutedFactors [Fintype ι]
    (e : MulAut (ι → G)) (σ : Equiv.Perm ι)
    (mapping : ∀ j, (powerFactor j).map e.toMonoidHom = powerFactor (σ j)) :
    ∃ a : ι → MulAut G, e = permutedPowerAutomorphism a σ := by
  let a (j : ι) : MulAut G :=
    ((powerCoordinateIso j).trans (e.subgroupMap (powerFactor j))).trans
      ((MulEquiv.subgroupCongr (mapping j)).trans (powerCoordinateIso (σ j)).symm)
  refine ⟨fun i => a (σ.symm i), automorphismDeterminedOnAllPowerFactors _ _ (fun j x => ?_)⟩
  rw [permutedPowerAutomorphism_single, σ.symm_apply_apply]
  have coordinate := congrArg Subtype.val
    ((powerCoordinateIso (σ j)).apply_symm_apply
      (MulEquiv.subgroupCongr (mapping j) (e.subgroupMap (powerFactor j) (powerCoordinateIso j x))))
  have coe (i : ι) (x : G) : ((powerCoordinateIso i x : powerFactor i) : ι → G) =
      powerCoordinate i x := rfl
  change _ = _ at coordinate
  rw [coe] at coordinate
  exact coordinate.symm

omit [DecidableEq ι] in
private theorem minimalNormalPowerMaps (e : MulAut (ι → G)) (N : Subgroup (ι → G))
    (h : IsMinimalNormalPower N) : IsMinimalNormalPower (N.map e.toMonoidHom) := by
  rcases h with ⟨normal, ne, minimal⟩
  have mapinj := Subgroup.map_injective (f := e.toMonoidHom) e.injective
  refine ⟨normal.map _ e.surjective, fun h => ne (mapinj (h.trans (Subgroup.map_bot e.toMonoidHom).symm)), ?_⟩
  intro M hm hM le
  have pull := hm.comap e.toMonoidHom
  have recovered : (M.comap e.toMonoidHom).map e.toMonoidHom = M :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective _
  have sub : M.comap e.toMonoidHom ≤ N := by
    apply (Subgroup.map_le_map_iff_of_injective (f := e.toMonoidHom) e.injective).mp
    rwa [recovered]
  have nonbot : M.comap e.toMonoidHom ≠ ⊥ := fun h =>
    hM (recovered.symm.trans (by rw [h, Subgroup.map_bot]))
  rw [← recovered, minimal _ pull nonbot sub]

theorem powerCoordinatesPermuteFromImages [Nontrivial G] [Finite ι] (e : MulAut (ι → G))
    (images : ∀ i, ∃ j, (powerFactor i).map e.toMonoidHom = powerFactor j) :
    ∃ σ : Equiv.Perm ι, ∀ j, (powerFactor j).map e.toMonoidHom = powerFactor (σ j) := by
  classical
  choose σ good using images
  have hinj : Function.Injective σ := by
    intro i j h
    apply powerFactorOrderDetectsIndex (G := G)
    apply (Subgroup.map_le_map_iff_of_injective (f := e.toMonoidHom) e.injective).mp
    rw [good, good, h]
  exact ⟨Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩, good⟩

theorem simpleNonabelianPowerAutomorphisms [Fintype ι] [IsSimpleGroup G]
    (nonabelian : ¬ IsMulCommutative G) (e : MulAut (ι → G)) :
    ∃ (a : ι → MulAut G) (σ : Equiv.Perm ι), e = permutedPowerAutomorphism a σ := by
  have center : Subgroup.center G = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_right
      (fun h => nonabelian (Subgroup.center_eq_top_iff.mp h))
  have images (i : ι) : ∃ j, (powerFactor i).map e.toMonoidHom = powerFactor j :=
    (minimalNormalPowersAreCoordinates center _).mp
      (minimalNormalPowerMaps e _ ((minimalNormalPowersAreCoordinates center _).mpr ⟨i,rfl⟩))
  obtain ⟨σ, hσ⟩ := powerCoordinatesPermuteFromImages e images
  obtain ⟨a, ha⟩ := powerAutomorphismOfPermutedFactors e σ hσ
  exact ⟨a, σ, ha⟩

/-- At the cited uniqueness step, the original and transported decompositions have the same factors. -/
theorem centerlessPowerByCitedDecompositionUniqueness [Fintype ι] [Nontrivial G]
    (e : MulAut (ι → G))
    (uniqueFactors : Set.range (fun i => (powerFactor i).map e.toMonoidHom) =
      Set.range (powerFactor (G := G) (ι := ι))) :
    ∃ (a : ι → MulAut G) (σ : Equiv.Perm ι), e = permutedPowerAutomorphism a σ := by
  obtain ⟨σ, hσ⟩ := powerCoordinatesPermuteFromImages e (fun i => by
    have h : (powerFactor i).map e.toMonoidHom ∈ Set.range (powerFactor (G := G)) :=
      uniqueFactors ▸ Set.mem_range_self i
    obtain ⟨j, hj⟩ := h
    exact ⟨j, hj.symm⟩)
  obtain ⟨a, ha⟩ := powerAutomorphismOfPermutedFactors e σ hσ
  exact ⟨a, σ, ha⟩

omit [DecidableEq ι] in
theorem trivialPowerAutomorphisms [Subsingleton G] (e : MulAut (ι → G)) :
    e = permutedPowerAutomorphism (fun _ => 1) 1 :=
  MulEquiv.ext (fun _ => Subsingleton.elim _ _)

end DirectPower

end

section

open scoped BigOperators

universe homCountingLevels

section KernelSorting

variable {L T V : Type*} [Group L] [Group T] [Group V]

abbrev InjectiveHom (L T : Type*) [Group L] [Group T] :=
  { f : L →* T // Function.Injective f }

abbrev NormalSubgroups (L : Type*) [Group L] := { N : Subgroup L // N.Normal }

def injectiveHomsBySourceIso (e : L ≃* V) : InjectiveHom L T ≃ InjectiveHom V T where
  toFun f := ⟨f.val.comp e.symm.toMonoidHom, f.property.comp e.symm.injective⟩
  invFun f := ⟨f.val.comp e.toMonoidHom, f.property.comp e.injective⟩
  left_inv f := by apply Subtype.ext; ext x; exact congrArg f.val (e.symm_apply_apply x)
  right_inv f := by apply Subtype.ext; ext x; exact congrArg f.val (e.apply_symm_apply x)

private def kernelSort (f : L →* T) : NormalSubgroups L := ⟨f.ker, inferInstance⟩

private scoped instance (N : NormalSubgroups L) : N.val.Normal := N.property

/-- Descend to the quotient by the kernel, and recover the original map by precomposition. -/
def mapsWithKernelByInjectiveQuotient (N : NormalSubgroups L) :
    { f : L →* T // kernelSort f = N } ≃ InjectiveHom (L ⧸ N.val) T where
  toFun f := by
    have equality : f.val.ker = N.val := congrArg Subtype.val f.property
    let desc := QuotientGroup.lift N.val f.val equality.ge
    refine ⟨desc, desc.ker_eq_bot_iff.mp ?_⟩
    rw [Subgroup.eq_bot_iff_forall]
    intro t ht
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.val t
    have hx : f.val x = 1 := MonoidHom.mem_ker.mp ht
    exact MonoidHom.mem_ker.mp (show x ∈ (QuotientGroup.mk' N.val).ker by
      rw [QuotientGroup.ker_mk', ← equality]
      exact MonoidHom.mem_ker.mpr hx)
  invFun g := by
    refine ⟨g.val.comp (QuotientGroup.mk' N.val), Subtype.ext ?_⟩
    change (g.val.comp (QuotientGroup.mk' N.val)).ker = N.val
    apply Eq.trans _ (QuotientGroup.ker_mk' N.val)
    ext x
    change g.val (QuotientGroup.mk' N.val x) = 1 ↔ QuotientGroup.mk' N.val x = 1
    rw [← g.val.map_one, g.property.eq_iff]
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv g := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.val q
    rfl

theorem homCountBySortingKernels [Finite L] [Finite T] [Fintype (NormalSubgroups L)] :
    Nat.card (L →* T) = ∑ N : NormalSubgroups L, Nat.card (InjectiveHom (L ⧸ N.val) T) := by
  let : Finite (L →* T) := FunLike.finite _
  calc
    Nat.card (L →* T) =
        Nat.card (Σ N : NormalSubgroups L, {f : L →* T // kernelSort f = N}) :=
      Nat.card_congr (Equiv.sigmaFiberEquiv kernelSort).symm
    _ = ∑ N : NormalSubgroups L, Nat.card {f : L →* T // kernelSort f = N} :=
      Nat.card_sigma
    _ = _ := Finset.sum_congr rfl fun N _ => Nat.card_congr (mapsWithKernelByInjectiveQuotient N)

private theorem quotientOrderStrictOfNontrivialKernel [Finite L] (N : NormalSubgroups L)
    (ne : N.val ≠ ⊥) : Nat.card (L ⧸ N.val) < Nat.card L := by
  let : Nontrivial N.val := (Subgroup.nontrivial_iff_ne_bot N.val).2 ne
  have large := (Finite.one_lt_card_iff_nontrivial (α := N.val)).2 inferInstance
  have positive : 0 < N.val.index := N.val.index_eq_card.trans_gt Nat.card_pos
  calc
    Nat.card (L ⧸ N.val) = N.val.index := N.val.index_eq_card.symm
    _ < Nat.card N.val * N.val.index := by
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right large positive
    _ = Nat.card L := N.val.card_mul_index

private theorem injectionCountSubtractsNontrivialKernels [Finite L] [Finite T]
    [Fintype (NormalSubgroups L)] [DecidableEq (NormalSubgroups L)] :
    Nat.card (InjectiveHom L T) = Nat.card (L →* T) -
      ∑ N ∈ Finset.univ.erase (⟨⊥, inferInstance⟩ : NormalSubgroups L),
        Nat.card (InjectiveHom (L ⧸ N.val) T) := by
  let bottom : NormalSubgroups L := ⟨⊥, inferInstance⟩
  have equality := Finset.sum_erase_add Finset.univ
    (fun N : NormalSubgroups L => Nat.card (InjectiveHom (L ⧸ N.val) T)) (Finset.mem_univ bottom)
  rw [← homCountBySortingKernels, show (Nat.card (InjectiveHom (L ⧸ bottom.val) T)) =
    Nat.card (InjectiveHom L T) from Nat.card_congr (injectiveHomsBySourceIso QuotientGroup.quotientBot)] at equality
  rw [← equality, Nat.add_sub_cancel_left]

end KernelSorting

section CountInduction

variable {G H : Type homCountingLevels} [Group G] [Group H] [Finite G] [Finite H]

theorem injectionCountsFromSmallerKernelQuotients (bound : ℕ)
    (homEqual : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ bound →
      Nat.card (L →* G) = Nat.card (L →* H)) :
    ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ bound →
      Nat.card (InjectiveHom L G) = Nat.card (InjectiveHom L H) := by
  classical
  have help (m : ℕ) : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L = m → m ≤ bound →
      Nat.card (InjectiveHom L G) = Nat.card (InjectiveHom L H) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro L _ _ card small
      let : Fintype (NormalSubgroups L) := Fintype.ofFinite _
      rw [injectionCountSubtractsNontrivialKernels, injectionCountSubtractsNontrivialKernels,
        homEqual L (card.trans_le small)]
      congr 1
      refine Finset.sum_congr rfl (fun N hN => ?_)
      have ne : N.val ≠ ⊥ := fun h =>
        (Finset.mem_erase.mp hN).1 (Subtype.ext h)
      have smaller : Nat.card (L ⧸ N.val) < m := (quotientOrderStrictOfNontrivialKernel N ne).trans_eq card
      exact ih _ smaller (L ⧸ N.val) rfl (smaller.le.trans small)
  intro L _ _ h
  exact help (Nat.card L) L rfl h

/-- The two tests with the target groups themselves give injections in both directions. -/
noncomputable def finiteGroupsIsoByKernelSortedHomCounts
    (homEqual : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Nat.card L ≤ max (Nat.card G) (Nat.card H) →
      Nat.card (L →* G) = Nat.card (L →* H)) : G ≃* H := by
  classical
  have injEqual := injectionCountsFromSmallerKernelQuotients _ homEqual
  let : Finite (G →* G) := FunLike.finite _
  let : Finite (H →* H) := FunLike.finite _
  have GG : 0 < Nat.card (InjectiveHom G G) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id _, fun _ _ h => h⟩⟩, inferInstance⟩
  have HH : 0 < Nat.card (InjectiveHom H H) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨MonoidHom.id _, fun _ _ h => h⟩⟩, inferInstance⟩
  rw [injEqual G (le_max_left _ _)] at GG
  rw [← injEqual H (le_max_right _ _)] at HH
  let f := (Nat.card_pos_iff.mp GG).1.some
  let g := (Nat.card_pos_iff.mp HH).1.some
  have equal := le_antisymm (Nat.card_le_card_of_injective f.val f.property)
    (Nat.card_le_card_of_injective g.val g.property)
  let : Fintype G := Fintype.ofFinite _
  let : Fintype H := Fintype.ofFinite _
  let e : G ≃ H := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using equal)
  exact MulEquiv.ofBijective f.val ⟨f.property, f.property.surjective_of_finite e⟩

end CountInduction

section HomCountCancellation

variable {L X Y : Type*} [Group L] [Group X] [Group Y]

def homsByTargetIso (e : X ≃* Y) : (L →* X) ≃ (L →* Y) where
  toFun f := e.toMonoidHom.comp f
  invFun f := e.symm.toMonoidHom.comp f
  left_inv f := MonoidHom.ext (fun x => e.symm_apply_apply (f x))
  right_inv f := MonoidHom.ext (fun x => e.apply_symm_apply (f x))

theorem homCountOfTwoFactors :
    Nat.card (L →* (X × Y)) = Nat.card (L →* X) * Nat.card (L →* Y) := by
  let e : (L →* X × Y) ≃ (L →* X) × (L →* Y) :=
    ⟨fun f => ((MonoidHom.fst X Y).comp f, (MonoidHom.snd X Y).comp f),
      fun f => f.1.prod f.2, fun _ => MonoidHom.ext (fun _ => rfl), fun _ => rfl⟩
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

theorem homCountOfDirectPower (n : ℕ) :
    Nat.card (L →* (Fin n → X)) = Nat.card (L →* X) ^ n := by
  let e : (L →* (Fin n → X)) ≃ (Fin n → (L →* X)) :=
    ⟨fun f i => (Pi.evalMonoidHom (fun _ : Fin n => X) i).comp f,
      MonoidHom.pi, fun _ => MonoidHom.ext (fun _ => rfl), fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

variable {A B G H : Type homCountingLevels} [Group A] [Group B] [Group G] [Group H] [Finite A] [Finite B]

noncomputable def finiteCancellationByDividingHomCounts
    (hG : ∀ (L : Type homCountingLevels) [Group L] [Finite L], Finite (L →* G))
    (same : G ≃* H) (products : A × G ≃* B × H) : A ≃* B := by
  apply finiteGroupsIsoByKernelSortedHomCounts
  intro L _ _ _
  let : Finite (L →* G) := hG L
  have sameCount := Nat.card_congr (homsByTargetIso (L := L) same)
  have productCount := Nat.card_congr (homsByTargetIso (L := L) products)
  rw [homCountOfTwoFactors, homCountOfTwoFactors, ← sameCount] at productCount
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos productCount

noncomputable def finiteRootsByTakingHomCountRoots (n : ℕ) (positive : 0 < n)
    (powers : (Fin n → A) ≃* (Fin n → B)) : A ≃* B := by
  apply finiteGroupsIsoByKernelSortedHomCounts
  intro L _ _ _
  have powerCount := Nat.card_congr (homsByTargetIso (L := L) powers)
  rw [homCountOfDirectPower, homCountOfDirectPower] at powerCount
  exact Nat.pow_left_injective positive.ne' powerCount

end HomCountCancellation

end

section

open scoped Pointwise

universe v

section CancellationForms

open Arche.Lessons.Products.InternalDirectProduct

variable (G : Type v) [Group G]

def ProductDecomposition {W : Type v} [Group W] (A K : Subgroup W) : Prop :=
  A.Normal ∧ K.Normal ∧ (A : Set W) * (K : Set W) = Set.univ ∧ A ⊓ K = ⊥

def ExternalCancellation (finiteOnly : Prop) : Prop :=
  ∀ (A B H : Type v) [Group A] [Group B] [Group H],
    (finiteOnly → Finite A) → (finiteOnly → Finite B) →
    Nonempty (H ≃* G) → Nonempty (A × G ≃* B × H) → Nonempty (A ≃* B)

def InternalCancellationTwo (finiteOnly : Prop) : Prop :=
  ∀ (W W' : Type v) [Group W] [Group W'],
    (finiteOnly → Finite W) → (finiteOnly → Finite W') →
    ∀ (A K : Subgroup W) (B J : Subgroup W'),
      ProductDecomposition A K → ProductDecomposition B J →
      Nonempty (K ≃* G) → Nonempty (J ≃* G) → Nonempty (W ≃* W') → Nonempty (A ≃* B)

def InternalCancellationOne (finiteOnly : Prop) : Prop :=
  ∀ (W : Type v) [Group W], (finiteOnly → Finite W) →
    ∀ (A K B J : Subgroup W), ProductDecomposition A K → ProductDecomposition B J →
      Nonempty (K ≃* G) → Nonempty (J ≃* G) → Nonempty (A ≃* B)

theorem cancellationExternalImpliesInternalTwo (mode : Prop)
    (cancel : ExternalCancellation G mode) : InternalCancellationTwo G mode := by
  rintro W W' _ _ fW fW' A K B J ⟨aN,kN,full,meet⟩ ⟨bN,jN,full',meet'⟩ ⟨k⟩ ⟨j⟩ ⟨w⟩
  let : A.Normal := aN
  let : K.Normal := kN
  let : B.Normal := bN
  let : J.Normal := jN
  apply cancel A B J
    (fun h => let := fW h; inferInstance)
    (fun h => let := fW' h; inferInstance) ⟨j⟩
  exact ⟨((MulEquiv.prodCongr (MulEquiv.refl A) k.symm).trans
    (internalIsoByMultiplication A K meet full)).trans
      (w.trans (internalIsoByMultiplication B J meet' full').symm)⟩

theorem cancellationInternalTwoImpliesOne (mode : Prop)
    (cancel : InternalCancellationTwo G mode) : InternalCancellationOne G mode := by
  intro W _ fW A K B J first second a b
  exact cancel W W fW fW A K B J first second a b ⟨MulEquiv.refl W⟩

theorem cancellationInternalOneImpliesExternal (mode : Prop)
    (fG : mode → Finite G) (cancel : InternalCancellationOne G mode) : ExternalCancellation G mode := by
  rintro A B H _ _ _ _ fB ⟨h⟩ ⟨e⟩
  obtain ⟨aN,kN,full,meet,⟨a⟩,⟨k⟩⟩ := imageFactorsOfProductIso e
  obtain ⟨bN,jN,full',meet',⟨b⟩,⟨j⟩⟩ := imageFactorsOfProductIso (MulEquiv.refl (B × H))
  have fin : mode → Finite (B × H) := fun condition =>
    let _ := fB condition
    let _ : Finite G := fG condition
    let _ : Finite H := Finite.of_equiv G h.symm.toEquiv
    inferInstance
  obtain ⟨result⟩ := cancel (B × H) fin _ _ _ _
    ⟨aN,kN,full,meet⟩ ⟨bN,jN,full',meet'⟩ ⟨k.symm⟩ ⟨j.symm.trans h⟩
  exact ⟨a.trans (result.trans b.symm)⟩

theorem cancellationFormsEquivalent (mode : Prop) (fG : mode → Finite G) :
    (ExternalCancellation G mode ↔ InternalCancellationTwo G mode) ∧
      (InternalCancellationTwo G mode ↔ InternalCancellationOne G mode) := by
  have ab := cancellationExternalImpliesInternalTwo G mode
  have bc := cancellationInternalTwoImpliesOne G mode
  have ca := cancellationInternalOneImpliesExternal G mode fG
  exact ⟨⟨ab, ca ∘ bc⟩, ⟨bc, ab ∘ ca⟩⟩

theorem cancellationExternalFixedRight (mode : Prop) :
    ExternalCancellation G mode ↔
      ∀ (A B : Type v) [Group A] [Group B], (mode → Finite A) → (mode → Finite B) →
        Nonempty (A × G ≃* B × G) → Nonempty (A ≃* B) := by
  constructor
  · intro h A B _ _ fa fb iso
    exact h A B G fa fb ⟨MulEquiv.refl _⟩ iso
  · rintro h A B H _ _ _ fa fb ⟨e⟩ ⟨w⟩
    exact h A B fa fb ⟨w.trans (MulEquiv.prodCongr (MulEquiv.refl _) e)⟩

theorem trivialFactorCancellation : ExternalCancellation PUnit False := by
  apply (cancellationExternalFixedRight PUnit False).mpr
  rintro A B _ _ _ _ ⟨e⟩
  exact ⟨(MulEquiv.prodUnique (M := A) (N := PUnit)).symm.trans (e.trans (MulEquiv.prodUnique (M := B) (N := PUnit)))⟩

end CancellationForms

section DecompositionComparison

variable {ι : Type*} (R : ι → Type v) [∀ i, Group (R i)]

def FactorListProduct : List ι → Type v
  | [] => PUnit
  | i :: is => R i × FactorListProduct is

instance factorListProductGroup (l : List ι) : Group (FactorListProduct R l) :=
  match l with
  | [] => inferInstanceAs (Group PUnit)
  | i :: is =>
    let _ := factorListProductGroup is
    inferInstanceAs (Group (R i × FactorListProduct R is))

private def factorListProductCons (i : ι) (l : List ι) :
    FactorListProduct R (i :: l) ≃* R i × FactorListProduct R l :=
  MulEquiv.refl _

def factorListProductAppend (l r : List ι) :
    FactorListProduct R (l ++ r) ≃* FactorListProduct R l × FactorListProduct R r :=
  match l with
  | [] => (MulEquiv.uniqueProd (M := FactorListProduct R r) (N := PUnit)).symm
  | i :: l => (factorListProductCons R i (l ++ r)).trans
      ((MulEquiv.prodCongr (MulEquiv.refl _) (factorListProductAppend l r)).trans
      ((MulEquiv.prodAssoc).symm.trans
        (MulEquiv.prodCongr (factorListProductCons R i l).symm (MulEquiv.refl _))))

theorem factorListProductPermutation {l r : List ι} (h : l.Perm r) :
    Nonempty (FactorListProduct R l ≃* FactorListProduct R r) := by
  induction h with
  | nil => exact ⟨MulEquiv.refl _⟩
  | cons i _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨(factorListProductCons R i _).trans
      ((MulEquiv.prodCongr (MulEquiv.refl _) e).trans (factorListProductCons R i _).symm)⟩
  | swap i j rest =>
    let e : (R j × R i × FactorListProduct R rest) ≃* (R i × R j × FactorListProduct R rest) :=
      (MulEquiv.prodAssoc).symm.trans
      ((MulEquiv.prodCongr (MulEquiv.prodComm (M := R j) (N := R i)) (MulEquiv.refl _)).trans
        (MulEquiv.prodAssoc))
    exact ⟨e⟩
  | trans _ _ left right =>
    obtain ⟨x⟩ := left
    obtain ⟨y⟩ := right
    exact ⟨x.trans y⟩

def expandRepeatedFactors (l : List ι) (n : ℕ) : List ι := (List.replicate n l).flatten

theorem expandRepeatedFactors_multiset (l : List ι) (n : ℕ) :
    (↑(expandRepeatedFactors l n) : Multiset ι) = n • (↑l : Multiset ι) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expandRepeatedFactors, List.replicate_succ, List.flatten_cons,
      add_nsmul, one_nsmul] at *
    rw [← Multiset.coe_add, ih, add_comm]

/-- Comparison from the cited uniqueness up to multiplicity of indecomposable types. -/
theorem finiteCancellationByComparingIndecomposableLists {A B : Type v} [Group A] [Group B]
    (lA lB lG lH : List ι)
    (a : A ≃* FactorListProduct R lA) (b : B ≃* FactorListProduct R lB)
    (sameProducts : (↑(lA ++ lG) : Multiset ι) = ↑(lB ++ lH))
    (sameFactors : (↑lG : Multiset ι) = ↑lH) : Nonempty (A ≃* B) := by
  simp only [← Multiset.coe_add] at sameProducts
  rw [← sameFactors] at sameProducts
  have matched : (↑lA : Multiset ι) = ↑lB := add_right_cancel sameProducts
  obtain ⟨e⟩ := factorListProductPermutation R (Multiset.coe_eq_coe.mp matched)
  exact ⟨a.trans (e.trans b.symm)⟩

theorem finiteRootsByComparingRepeatedIndecomposableLists {A B : Type v} [Group A] [Group B]
    (lA lB : List ι) (a : A ≃* FactorListProduct R lA) (b : B ≃* FactorListProduct R lB)
    {n : ℕ} (positive : 0 < n)
    (sameProducts : (↑(expandRepeatedFactors lA n) : Multiset ι) = ↑(expandRepeatedFactors lB n)) :
    Nonempty (A ≃* B) := by
  classical
  rw [expandRepeatedFactors_multiset, expandRepeatedFactors_multiset] at sameProducts
  have matched : (↑lA : Multiset ι) = ↑lB := by
    apply Multiset.ext.mpr
    intro i
    have count := congrArg (Multiset.count i) sameProducts
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at count
    exact Nat.eq_of_mul_eq_mul_left positive count
  obtain ⟨e⟩ := factorListProductPermutation R (Multiset.coe_eq_coe.mp matched)
  exact ⟨a.trans (e.trans b.symm)⟩


private def powerSeparateHead (T : Type v) [Group T] (n : ℕ) :
    (Fin (n+1) → T) ≃* T × (Fin n → T) where
  toFun x := (x 0, fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv x := by
    apply Prod.ext
    · change (Fin.cons x.1 x.2 : Fin (n+1) → T) 0 = x.1
      rw [Fin.cons_zero]
    · funext i
      change (Fin.cons x.1 x.2 : Fin (n+1) → T) i.succ = x.2 i
      rw [Fin.cons_succ]
  map_mul' _ _ := rfl

def repeatedFactorListProduct (l : List ι) (n : ℕ) :
    (Fin n → FactorListProduct R l) ≃* FactorListProduct R (expandRepeatedFactors l n) :=
  match n with
  | 0 =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext (fun i => Fin.elim0 i)
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  | n+1 =>
    (powerSeparateHead _ n).trans
      ((MulEquiv.prodCongr (MulEquiv.refl _) (repeatedFactorListProduct l n)).trans
        (factorListProductAppend R l (expandRepeatedFactors l n)).symm)

/-- The only imported premise is Krull–Remak–Schmidt uniqueness on the chosen types.
    Construct the concatenated decompositions, compare them, and cancel multiplicities. -/
theorem finiteCancellationByCitedKrullRemakSchmidt {A B G H : Type v}
    [Group A] [Group B] [Group G] [Group H]
    (uniqueness : ∀ l r, Nonempty (FactorListProduct R l ≃* FactorListProduct R r) →
      (↑l : Multiset ι) = ↑r)
    (lA lB lG lH : List ι)
    (a : A ≃* FactorListProduct R lA) (b : B ≃* FactorListProduct R lB)
    (g : G ≃* FactorListProduct R lG) (h : H ≃* FactorListProduct R lH)
    (same : G ≃* H) (products : A × G ≃* B × H) : Nonempty (A ≃* B) := by
  let appendA := (factorListProductAppend R lA lG).trans (MulEquiv.prodCongr a.symm g.symm)
  let appendB := (factorListProductAppend R lB lH).trans (MulEquiv.prodCongr b.symm h.symm)
  have both := uniqueness (lA ++ lG) (lB ++ lH) ⟨appendA.trans (products.trans appendB.symm)⟩
  have common := uniqueness lG lH ⟨g.symm.trans (same.trans h)⟩
  exact finiteCancellationByComparingIndecomposableLists R lA lB lG lH a b both common

theorem finiteRootsByCitedKrullRemakSchmidt {A B : Type v} [Group A] [Group B]
    (uniqueness : ∀ l r, Nonempty (FactorListProduct R l ≃* FactorListProduct R r) →
      (↑l : Multiset ι) = ↑r)
    (lA lB : List ι) (a : A ≃* FactorListProduct R lA) (b : B ≃* FactorListProduct R lB)
    {n : ℕ} (positive : 0 < n) (powers : (Fin n → A) ≃* (Fin n → B)) : Nonempty (A ≃* B) := by
  let longA := (MulEquiv.piCongrRight (fun _ : Fin n => a)).trans (repeatedFactorListProduct R lA n)
  let longB := (MulEquiv.piCongrRight (fun _ : Fin n => b)).trans (repeatedFactorListProduct R lB n)
  have both := uniqueness _ _ ⟨longA.symm.trans (powers.trans longB)⟩
  exact finiteRootsByComparingRepeatedIndecomposableLists R lA lB a b positive both

end DecompositionComparison

end

section

section CyclicProductMapExercises

open Arche.Lessons.Homomorphisms.MapsFromCyclic
open Arche.Lessons.Homomorphisms.Automorphisms

abbrev ProductHomsExerciseC (n : ℕ) := Multiplicative (ZMod n)

private def phExCyclicGenerator (n : ℕ) : ProductHomsExerciseC n := Multiplicative.ofAdd 1

private theorem phExCyclicGeneratorOrder (n : ℕ) : orderOf (phExCyclicGenerator n) = n :=
  ZMod.addOrderOf_one n

private theorem phExCyclicGeneratorPowers (n : ℕ) : Subgroup.zpowers (phExCyclicGenerator n) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩ := ZMod.intCast_surjective x.toAdd
  exact ⟨z,by
    change z • (1 : ZMod n) = x.toAdd
    simpa [zsmul_eq_mul] using hz⟩

private def phExAdmissible (m n : ℕ) (A : Type*) [Group A] :=
  {u : A × A // u.1 ^ m = 1 ∧ u.2 ^ n = 1 ∧ u.1*u.2 = u.2*u.1}

private theorem phExProductMapByCyclicGenerators {A : Type*} [Group A] (m n : ℕ)
    (F F' : ProductHomsExerciseC m × ProductHomsExerciseC n →* A)
    (hx : F (phExCyclicGenerator m,1) = F' (phExCyclicGenerator m,1))
    (hy : F (1,phExCyclicGenerator n) = F' (1,phExCyclicGenerator n)) : F = F' := by
  have hf : F.comp (MonoidHom.inl _ _) = F'.comp (MonoidHom.inl _ _) :=
    homDeterminedByGenerator _ (phExCyclicGeneratorPowers m) _ _ hx
  have hg : F.comp (MonoidHom.inr _ _) = F'.comp (MonoidHom.inr _ _) :=
    homDeterminedByGenerator _ (phExCyclicGeneratorPowers n) _ _ hy
  ext x
  have same (x : ProductHomsExerciseC m × ProductHomsExerciseC n) : F x = F' x := by
    obtain ⟨a,b⟩ := x
    have e : (a,b) = (a,1)*(1,b) := by simp
    rw [e,map_mul,map_mul]
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hf a) (DFunLike.congr_fun hg b)
  exact same x

private noncomputable def phExMapFromCyclicImage {A : Type*} [Group A] (n : ℕ)
    (a : A) (ha : a^n=1) : ProductHomsExerciseC n →* A :=
  byMatchingExponents (phExCyclicGenerator n) (phExCyclicGeneratorPowers n) a
    (Or.inr (by rwa [phExCyclicGeneratorOrder]))

private theorem phExMapFromCyclicImage_onPowers {A : Type*} [Group A] (n : ℕ)
    (a : A) (ha : a^n=1) (k : ℤ) :
    phExMapFromCyclicImage n a ha (phExCyclicGenerator n ^ k) = a^k :=
  byMatchingExponents_apply _ _ _ _ _

private theorem phExMapFromCyclicImage_onGenerator {A : Type*} [Group A] (n : ℕ)
    (a : A) (ha : a^n=1) : phExMapFromCyclicImage n a ha (phExCyclicGenerator n) = a := by
  simpa only [zpow_one] using phExMapFromCyclicImage_onPowers n a ha 1

private noncomputable def phExMapFromCommutingImages {A : Type*} [Group A] (m n : ℕ)
    (u : phExAdmissible m n A) : ProductHomsExerciseC m × ProductHomsExerciseC n →* A := by
  let f := phExMapFromCyclicImage m u.val.1 u.property.1
  let g := phExMapFromCyclicImage n u.val.2 u.property.2.1
  have commuting (x : ProductHomsExerciseC m) (y : ProductHomsExerciseC n) : Commute (f x) (g y) := by
    have hx : x ∈ Subgroup.zpowers (phExCyclicGenerator m) := by rw [phExCyclicGeneratorPowers]; exact Subgroup.mem_top _
    have hy : y ∈ Subgroup.zpowers (phExCyclicGenerator n) := by rw [phExCyclicGeneratorPowers]; exact Subgroup.mem_top _
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    change Commute (phExMapFromCyclicImage m _ _ _) (phExMapFromCyclicImage n _ _ _)
    rw [phExMapFromCyclicImage_onPowers,phExMapFromCyclicImage_onPowers]
    exact (show Commute u.val.1 u.val.2 from u.property.2.2).zpow_zpow i j
  exact {
    toFun := fun x => f x.1*g x.2
    map_one' := by simp
    map_mul' := fun x y => by
      change f (x.1*y.1)*g (x.2*y.2) = _
      rw [map_mul,map_mul]
      calc
        _ = f x.1*(f y.1*g x.2)*g y.2 := by simp only [mul_assoc]
        _ = f x.1*(g x.2*f y.1)*g y.2 := by rw [(commuting y.1 x.2).eq]
        _ = _ := by simp only [mul_assoc] }

private theorem phExMapFromCommutingImages_generators {A : Type*} [Group A] (m n : ℕ)
    (u : phExAdmissible m n A) :
    phExMapFromCommutingImages m n u (phExCyclicGenerator m,1) = u.val.1 ∧
      phExMapFromCommutingImages m n u (1,phExCyclicGenerator n) = u.val.2 := by
  constructor
  · change phExMapFromCyclicImage m u.val.1 u.property.1 (phExCyclicGenerator m)*
      phExMapFromCyclicImage n u.val.2 u.property.2.1 1 = _
    rw [map_one,mul_one,phExMapFromCyclicImage_onGenerator]
  · change phExMapFromCyclicImage m u.val.1 u.property.1 1*
      phExMapFromCyclicImage n u.val.2 u.property.2.1 (phExCyclicGenerator n) = _
    rw [map_one,one_mul,phExMapFromCyclicImage_onGenerator]

noncomputable def productHomsEx02ProductMapsByCommutingImages (m n : ℕ) (A : Type*) [Group A] :
    (ProductHomsExerciseC m × ProductHomsExerciseC n →* A) ≃ phExAdmissible m n A where
  toFun F := ⟨(F (phExCyclicGenerator m,1),F (1,phExCyclicGenerator n)),by
    have hx := generatorImageCondition (phExCyclicGenerator m) (F.comp (MonoidHom.inl _ _))
    have hy := generatorImageCondition (phExCyclicGenerator n) (F.comp (MonoidHom.inr _ _))
    rw [phExCyclicGeneratorOrder] at hx hy
    refine ⟨hx,hy,?_⟩
    rw [← map_mul,← map_mul]
    congr 1
    simp⟩
  invFun := phExMapFromCommutingImages m n
  left_inv F := phExProductMapByCyclicGenerators m n _ _
    (phExMapFromCommutingImages_generators m n _).1 (phExMapFromCommutingImages_generators m n _).2
  right_inv u := Subtype.ext (Prod.ext (phExMapFromCommutingImages_generators m n u).1
    (phExMapFromCommutingImages_generators m n u).2)

private abbrev PhExC4 := ProductHomsExerciseC 4
private abbrev PhExC2 := ProductHomsExerciseC 2
private abbrev PhExS3 := Equiv.Perm (Fin 3)

private def phExC4Half : PhExC4 := Multiplicative.ofAdd 2

theorem productHomsEx02CyclicImageChoices :
    (∀ x : PhExC4, x^4=1) ∧ (∀ y : PhExC4, y^2=1 ↔ y=1 ∨ y=phExC4Half) := by decide

private def phExC4ImagesIndependent :
    phExAdmissible 4 2 PhExC4 ≃ PhExC4 × {y : PhExC4 // y=1 ∨ y=phExC4Half} where
  toFun u := (u.val.1,⟨u.val.2,(productHomsEx02CyclicImageChoices.2 _).mp u.property.2.1⟩)
  invFun u := ⟨(u.1,u.2.val),productHomsEx02CyclicImageChoices.1 u.1,
    (productHomsEx02CyclicImageChoices.2 _).mpr u.2.property,mul_comm _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem productHomsEx02C4C2Count : Nat.card (PhExC4 × PhExC2 →* PhExC4) = 8 := by
  rw [Nat.card_congr ((productHomsEx02ProductMapsByCommutingImages 4 2 PhExC4).trans
    phExC4ImagesIndependent),Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

private def phExS3Sign : PhExS3 →* PhExC2 where
  toFun x := if x.sign=1 then 1 else phExCyclicGenerator 2
  map_one' := by decide
  map_mul' := (by decide : ∀ x y : PhExS3,
    (if (x*y).sign=1 then 1 else phExCyclicGenerator 2) =
      (if x.sign=1 then 1 else phExCyclicGenerator 2)*(if y.sign=1 then 1 else phExCyclicGenerator 2))

private theorem phExS3WordCases : ∀ x : PhExS3,
    x=1 ∨ x=automorphismsS3t12 ∨ x=automorphismsS3cycle ∨
      x=automorphismsS3cycle^2 ∨ x=automorphismsS3t12*automorphismsS3cycle ∨
      x=automorphismsS3t12*automorphismsS3cycle^2 := by decide

private theorem phExS3HomKillsCycle (f : PhExS3 →* PhExC2) (x : PhExS3) (cube : x^3=1) :
    f x=1 := by
  have by3 := orderOf_dvd_iff_pow_eq_one.mpr (show f x^3=1 by rw [← map_pow,cube,map_one])
  have by2 := orderOf_dvd_natCard (f x)
  change orderOf (f x) ∣ Nat.card (ZMod 2) at by2
  rw [Nat.card_zmod] at by2
  have one : orderOf (f x) = 1 := Nat.dvd_one.mp (Nat.dvd_gcd by3 by2)
  exact orderOf_eq_one_iff.mp one

private theorem phExS3HomDeterminedByTransposition (f g : PhExS3 →* PhExC2)
    (agreement : f automorphismsS3t12 = g automorphismsS3t12) : f=g := by
  have cube : automorphismsS3cycle^3=1 := by decide
  have cycle := (phExS3HomKillsCycle f _ cube).trans (phExS3HomKillsCycle g _ cube).symm
  ext x
  rcases phExS3WordCases x with h|h|h|h|h|h <;> rw [h] <;> simp only [map_one,map_pow,map_mul,agreement,cycle]

theorem productHomsEx02S3MapsTrivialOrSign (f : PhExS3 →* PhExC2) :
    f=1 ∨ f=phExS3Sign := by
  have cases : ∀ y : PhExC2, y=1 ∨ y=phExCyclicGenerator 2 := by decide
  rcases cases (f automorphismsS3t12) with eq|eq
  · exact Or.inl (phExS3HomDeterminedByTransposition _ _ eq)
  · exact Or.inr (phExS3HomDeterminedByTransposition _ _ (eq.trans (by decide)))

private noncomputable def phExS3MapEquiv :
    (PhExS3 →* PhExC2) ≃ PhExC2 := by
  let f (h : PhExS3 →* PhExC2) := h automorphismsS3t12
  apply Equiv.ofBijective f
  constructor
  · intro f g h
    exact phExS3HomDeterminedByTransposition f g h
  · intro y
    have cases : ∀ y : PhExC2, y=1 ∨ y=phExCyclicGenerator 2 := by decide
    rcases cases y with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨phExS3Sign,by decide⟩

private noncomputable def phExC2MapEquiv : (PhExC2 →* PhExC2) ≃ PhExC2 := by
  have all : ∀ y : PhExC2, y^2=1 := by decide
  let e := generatorImageEquiv (H:=PhExC2) (phExCyclicGenerator 2) (phExCyclicGeneratorPowers 2)
  exact e.trans {
    toFun := Subtype.val
    invFun := fun x => ⟨x,by rw [phExCyclicGeneratorOrder]; exact all x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private def phExCommProductMaps {M N A : Type*} [Group M] [Group N] [CommGroup A] :
    (M × N →* A) ≃ (M →* A) × (N →* A) where
  toFun f := (f.comp (MonoidHom.inl M N),f.comp (MonoidHom.inr M N))
  invFun f := f.1.coprod f.2
  left_inv := MonoidHom.coprod_unique
  right_inv f := Prod.ext (MonoidHom.coprod_comp_inl f.1 f.2) (MonoidHom.coprod_comp_inr f.1 f.2)

noncomputable def productHomsEx02S3TimesC2Parameters :
    (PhExS3 × PhExC2 →* PhExC2) ≃ PhExC2 × PhExC2 :=
  phExCommProductMaps.trans (Equiv.prodCongr phExS3MapEquiv phExC2MapEquiv)

theorem productHomsEx02S3TimesC2Count : Nat.card (PhExS3 × PhExC2 →* PhExC2) = 4 := by
  rw [Nat.card_congr productHomsEx02S3TimesC2Parameters,Nat.card_prod]
  change Nat.card (ZMod 2) * Nat.card (ZMod 2) = 4
  rw [Nat.card_zmod]

theorem productHomsEx02TranspositionChoices : ∀ x : PhExS3,
    x^2=1 ↔ x=1 ∨ x=automorphismsS3t12 ∨ x=automorphismsS3t13 ∨ x=automorphismsS3t23 := by decide

theorem productHomsEx02CommutingPairsForm (x y : PhExS3) (hx : x^2=1) (hy : y^2=1) :
    x*y=y*x ↔ x=1 ∨ y=1 ∨ x=y := by
  obtain hx|hx|hx|hx := (productHomsEx02TranspositionChoices x).mp hx <;>
    obtain hy|hy|hy|hy := (productHomsEx02TranspositionChoices y).mp hy <;>
    rw [hx,hy] <;> decide

theorem productHomsEx02DisplayedTranspositions (x y : PhExS3)
    (hx : x=automorphismsS3t12) (hy : y=automorphismsS3t13) :
    x*y=automorphismsS3cycle⁻¹ ∧ y*x=automorphismsS3cycle := by
  rw [hx,hy]
  decide

theorem productHomsEx02KleinToS3Count : Nat.card (PhExC2 × PhExC2 →* PhExS3) = 10 := by
  rw [Nat.card_congr (productHomsEx02ProductMapsByCommutingImages 2 2 PhExS3)]
  change Nat.card {u : PhExS3 × PhExS3 // u.1^2=1 ∧ u.2^2=1 ∧ u.1*u.2=u.2*u.1} = 10
  rw [Nat.card_eq_fintype_card]
  decide

end CyclicProductMapExercises

end

section

section CyclicFourTimesTwoAutomorphisms

abbrev ProductHomsC4TimesC2 := ProductHomsExerciseC 4 × ProductHomsExerciseC 2

private abbrev Ph42 := ProductHomsC4TimesC2

private def phEx42a : Ph42 := (phExCyclicGenerator 4,1)
private def phEx42b : Ph42 := (1,phExCyclicGenerator 2)
private def phEx42half : Ph42 := (phExC4Half,1)
private def phEx42diag : Ph42 := (phExC4Half,phExCyclicGenerator 2)

private theorem phEx42Card : Nat.card Ph42=8 := by
  rw [Nat.card_prod]
  change Nat.card (ZMod 4)*Nat.card (ZMod 2)=8
  rw [Nat.card_zmod,Nat.card_zmod]

private theorem phEx42OrderFour (x : Ph42) : orderOf x=4 ↔ x^2≠1 := by
  have fourth : ∀ x : Ph42, x^4=1 := by decide
  have div : orderOf x ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (fourth x)
  rw [show x^2≠1 ↔ ¬ orderOf x ∣ 2 from not_congr (orderOf_dvd_iff_pow_eq_one.symm)]
  have lt := Nat.le_of_dvd (by decide : 0<4) div
  have pos := orderOf_pos x
  generalize he : orderOf x = n at *
  interval_cases n <;> norm_num at *

private theorem phEx42OrderTwo (x : Ph42) : orderOf x=2 ↔ x^2=1 ∧ x≠1 := by
  rw [← (orderOf_dvd_iff_pow_eq_one (x:=x) (n:=2)),
    show x≠1 ↔ orderOf x≠1 from not_congr (orderOf_eq_one_iff.symm)]
  constructor
  · intro h
    rw [h]
    decide
  · rintro ⟨div,ne⟩
    exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp div).resolve_left ne

theorem productHomsEx04OrderFourChoices :
    ∀ x : Ph42, x^2≠1 ↔ x=phEx42a ∨ x=phEx42a⁻¹ ∨ x=phEx42a*phEx42b ∨ x=phEx42a⁻¹*phEx42b := by
  decide

theorem productHomsEx04OrderTwoChoices :
    ∀ x : Ph42, x^2=1 ∧ x≠1 ↔ x=phEx42half ∨ x=phEx42b ∨ x=phEx42diag := by decide

private theorem phEx42AllFourthPowers : ∀ x : Ph42, x^4=1 := by decide
private theorem phEx42EveryOrderFourSquaresToHalf :
    ∀ x : Ph42, x^2≠1 → x^2=phEx42half := by decide

private abbrev phEx42FirstCandidates := {x : Ph42 // x^2≠1}
private abbrev phEx42SecondCandidates := {y : Ph42 // y=phEx42b ∨ y=phEx42diag}

private theorem phEx42SecondKill (y : phEx42SecondCandidates) : y.val^2=1 := by
  have h := y.property
  rcases h with h|h <;> rw [h] <;> decide

private theorem phEx42GoodSecondNotInFirst (x : phEx42FirstCandidates) (y : phEx42SecondCandidates) :
    y.val ∉ Subgroup.zpowers x.val := by
  intro hy
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
  have size := (phEx42OrderFour x.val).mpr x.property
  have noPower (j : Fin 4) : ∀ u : Ph42, u^2≠1 →
      u^j.val ≠ phEx42b ∧ u^j.val ≠ phEx42diag := by
    fin_cases j <;> decide
  have bad := noPower ⟨k%4,Nat.mod_lt _ (by decide)⟩ x.val x.property
  have neq : x.val ^ (k%4) ≠ y.val := by
    rcases y.property with hy|hy
    · exact fun eq => bad.1 (eq.trans hy)
    · exact fun eq => bad.2 (eq.trans hy)
  apply neq
  calc
    _ = x.val^(k%orderOf x.val) := congrArg (fun n => x.val^(k%n)) size.symm
    _ = _ := (pow_mod_orderOf x.val k).trans hk

private noncomputable def phEx42Candidate (x : phEx42FirstCandidates) (y : phEx42SecondCandidates) :
    Ph42 →* Ph42 :=
  phExMapFromCommutingImages 4 2 ⟨(x.val,y.val),phEx42AllFourthPowers x.val,phEx42SecondKill y,mul_comm _ _⟩

private theorem phEx42CandidateGenerators (x : phEx42FirstCandidates) (y : phEx42SecondCandidates) :
    phEx42Candidate x y phEx42a = x.val ∧ phEx42Candidate x y phEx42b = y.val :=
  phExMapFromCommutingImages_generators 4 2 _

private theorem phEx42CandidateOntoByLagrange (x : phEx42FirstCandidates) (y : phEx42SecondCandidates) :
    Function.Surjective (phEx42Candidate x y) := by
  let f := phEx42Candidate x y
  have fgen := phEx42CandidateGenerators x y
  have xIn : x.val ∈ f.range := ⟨phEx42a,fgen.1⟩
  have yIn : y.val ∈ f.range := ⟨phEx42b,fgen.2⟩
  have contain : Subgroup.zpowers x.val ≤ f.range := Subgroup.zpowers_le.mpr xIn
  have strict : (Subgroup.zpowers x.val : Set Ph42) ⊂ (f.range : Set Ph42) :=
    Set.ssubset_iff_subset_ne.mpr ⟨contain,fun e => phEx42GoodSecondNotInFirst x y (by
      change y.val ∈ (Subgroup.zpowers x.val : Set Ph42)
      rw [e]
      exact yIn)⟩
  have more := Set.ncard_lt_ncard strict
  change Nat.card (Subgroup.zpowers x.val) < Nat.card f.range at more
  rw [Nat.card_zpowers,(phEx42OrderFour _).mpr x.property] at more
  have div := f.range.card_subgroup_dvd_card
  rw [phEx42Card] at div
  have atMost := Nat.le_of_dvd (by decide : 0<8) div
  have cards : Nat.card f.range = 8 := by
    generalize h : Nat.card f.range = n at *
    interval_cases n <;> norm_num at *
  have top := (Subgroup.card_eq_iff_eq_top f.range).mp (cards.trans phEx42Card.symm)
  exact MonoidHom.range_eq_top.mp top

private noncomputable def phEx42CandidateAutomorphism (x : phEx42FirstCandidates)
    (y : phEx42SecondCandidates) : MulAut Ph42 :=
  MulEquiv.ofBijective (phEx42Candidate x y)
    ((Finite.surjective_iff_bijective).mp (phEx42CandidateOntoByLagrange x y))

private theorem phEx42AutFirst (f : MulAut Ph42) : (f phEx42a)^2≠1 := by
  intro h
  exact (by decide : phEx42a^2≠1) (f.injective (by rw [map_pow,map_one]; exact h))

private theorem phEx42AutSecond (f : MulAut Ph42) : f phEx42b=phEx42b ∨ f phEx42b=phEx42diag := by
  have hTwo : (f phEx42b)^2=1 := by rw [← map_pow,show phEx42b^2=1 by decide,map_one]
  have neOne : f phEx42b≠1 := fun h => (by decide : phEx42b≠1) (f.injective (h.trans (map_one f).symm))
  have hs : f phEx42half = phEx42half := by
    rw [← show phEx42a^2=phEx42half by decide,map_pow]
    exact phEx42EveryOrderFourSquaresToHalf _ (phEx42AutFirst f)
  rcases (productHomsEx04OrderTwoChoices _).mp ⟨hTwo,neOne⟩ with bad|b|diag
  · exact False.elim ((by decide : phEx42b≠phEx42half) (f.injective (bad.trans hs.symm)))
  · exact Or.inl b
  · exact Or.inr diag

noncomputable def productHomsEx04AutomorphismsByGeneratorChoices :
    MulAut Ph42 ≃ phEx42FirstCandidates × phEx42SecondCandidates where
  toFun f := (⟨f phEx42a,phEx42AutFirst f⟩,⟨f phEx42b,phEx42AutSecond f⟩)
  invFun u := phEx42CandidateAutomorphism u.1 u.2
  left_inv f := by
    apply MulEquiv.ext
    intro z
    exact DFunLike.congr_fun (phExProductMapByCyclicGenerators 4 2
      (phEx42Candidate ⟨f phEx42a,phEx42AutFirst f⟩ ⟨f phEx42b,phEx42AutSecond f⟩)
      f.toMonoidHom (phEx42CandidateGenerators ⟨f phEx42a,phEx42AutFirst f⟩ ⟨f phEx42b,phEx42AutSecond f⟩).1
      (phEx42CandidateGenerators ⟨f phEx42a,phEx42AutFirst f⟩ ⟨f phEx42b,phEx42AutSecond f⟩).2) z
  right_inv u := Prod.ext (Subtype.ext (phEx42CandidateGenerators u.1 u.2).1)
    (Subtype.ext (phEx42CandidateGenerators u.1 u.2).2)

theorem productHomsEx04AutomorphismCount : Nat.card (MulAut Ph42) = 8 := by
  rw [Nat.card_congr productHomsEx04AutomorphismsByGeneratorChoices,Nat.card_prod]
  change Nat.card {x : Ph42 // x^2≠1} * Nat.card {y : Ph42 // y=phEx42b ∨ y=phEx42diag} = 8
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

private def phEx42PsiFun (x : Ph42) : Ph42 :=
  (Multiplicative.ofAdd (x.1.toAdd + 2 * (x.2.toAdd.val : ZMod 4)),x.2)

private def phEx42ChiFun (x : Ph42) : Ph42 := (x.1⁻¹,x.2)

private def phEx42MuFun (x : Ph42) : Ph42 :=
  (x.1,Multiplicative.ofAdd ((x.1.toAdd.val : ZMod 2)+x.2.toAdd))

def productHomsEx03Psi : MulAut Ph42 where
  toFun := phEx42PsiFun
  invFun := phEx42PsiFun
  left_inv := (by decide : ∀ x, phEx42PsiFun (phEx42PsiFun x)=x)
  right_inv := (by decide : ∀ x, phEx42PsiFun (phEx42PsiFun x)=x)
  map_mul' := (by decide : ∀ x y, phEx42PsiFun (x*y)=phEx42PsiFun x*phEx42PsiFun y)

def productHomsEx04Chi : MulAut Ph42 where
  toFun := phEx42ChiFun
  invFun := phEx42ChiFun
  left_inv := (by decide : ∀ x, phEx42ChiFun (phEx42ChiFun x)=x)
  right_inv := (by decide : ∀ x, phEx42ChiFun (phEx42ChiFun x)=x)
  map_mul' := (by decide : ∀ x y, phEx42ChiFun (x*y)=phEx42ChiFun x*phEx42ChiFun y)

def productHomsEx04Mu : MulAut Ph42 where
  toFun := phEx42MuFun
  invFun := phEx42MuFun
  left_inv := (by decide : ∀ x, phEx42MuFun (phEx42MuFun x)=x)
  right_inv := (by decide : ∀ x, phEx42MuFun (phEx42MuFun x)=x)
  map_mul' := (by decide : ∀ x y, phEx42MuFun (x*y)=phEx42MuFun x*phEx42MuFun y)

theorem productHomsEx03FixingFirstFactor (f : MulAut Ph42) :
    (∀ x : PhExC4, f (x,1)=(x,1)) ↔ f=1 ∨ f=productHomsEx03Psi := by
  constructor
  · intro h
    have e₁ : f phEx42a=phEx42a := h _
    rcases phEx42AutSecond f with b|diag
    · left
      apply MulEquiv.ext
      intro z
      exact DFunLike.congr_fun (phExProductMapByCyclicGenerators 4 2 f.toMonoidHom (MonoidHom.id _) e₁ b) z
    · right
      apply MulEquiv.ext
      intro z
      exact DFunLike.congr_fun (phExProductMapByCyclicGenerators 4 2 f.toMonoidHom productHomsEx03Psi.toMonoidHom
        (e₁.trans (by decide)) (diag.trans (by decide))) z
  · rintro (rfl|rfl)
    · exact fun _ => rfl
    · exact (by decide : ∀ x, phEx42PsiFun (x,1) = (x,1))

theorem productHomsEx03SecondFactorImage :
    Set.range (fun t : PhExC2 => productHomsEx03Psi (1,t)) = {1,phEx42diag} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    have options : ∀ t : PhExC2, phEx42PsiFun (1,t)=1 ∨ phEx42PsiFun (1,t)=phEx42diag := by decide
    exact options t
  · rintro (h|h)
    · exact ⟨1,(map_one productHomsEx03Psi).trans h.symm⟩
    · exact ⟨phExCyclicGenerator 2,(by decide : phEx42PsiFun phEx42b=phEx42diag).trans h.symm⟩

private theorem phEx42Involution (f : MulAut Ph42) (h : f^2=1) (ne : f≠1) : orderOf f=2 := by
  have div := orderOf_dvd_iff_pow_eq_one.mpr h
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp div).resolve_left (fun o => ne (orderOf_eq_one_iff.mp o))

theorem productHomsEx04NoncommutingAndTwoInvolutions :
    productHomsEx03Psi*productHomsEx04Mu ≠ productHomsEx04Mu*productHomsEx03Psi ∧
      orderOf productHomsEx03Psi=2 ∧ orderOf productHomsEx04Chi=2 ∧
      productHomsEx03Psi ≠ productHomsEx04Chi := by
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    exact (by decide : phEx42PsiFun (phEx42MuFun phEx42a) ≠ phEx42MuFun (phEx42PsiFun phEx42a))
      (congrArg (fun f : MulAut Ph42 => f phEx42a) eq)
  · apply phEx42Involution
    · apply MulEquiv.ext
      exact (by decide : ∀ x, phEx42PsiFun (phEx42PsiFun x)=x)
    · intro eq
      exact (by decide : phEx42PsiFun phEx42b≠phEx42b) (congrArg (fun f : MulAut Ph42 => f phEx42b) eq)
  · apply phEx42Involution
    · apply MulEquiv.ext
      exact (by decide : ∀ x, phEx42ChiFun (phEx42ChiFun x)=x)
    · intro eq
      exact (by decide : phEx42ChiFun phEx42a≠phEx42a) (congrArg (fun f : MulAut Ph42 => f phEx42a) eq)
  · intro eq
    exact (by decide : phEx42PsiFun phEx42b≠phEx42ChiFun phEx42b)
      (congrArg (fun f : MulAut Ph42 => f phEx42b) eq)

end CyclicFourTimesTwoAutomorphisms

end

section

section CyclicProductClassificationAndFlaw

private noncomputable def phEx42CentralGeneratorMap : PhExC2 →* Subgroup.center PhExC4 :=
  phExMapFromCyclicImage 2 ⟨phExC4Half,Subgroup.mem_center_iff.mpr (fun z => mul_comm z _)⟩
    (Subtype.ext (by decide : phExC4Half^2=1))

theorem productHomsEx03PsiIsCentralShear : productHomsEx03Psi = centralShear phEx42CentralGeneratorMap := by
  apply MulEquiv.ext
  intro z
  have same := phExProductMapByCyclicGenerators 4 2 productHomsEx03Psi.toMonoidHom
    (centralShear phEx42CentralGeneratorMap).toMonoidHom
  apply DFunLike.congr_fun (same ?_ ?_) z
  · change productHomsEx03Psi phEx42a = centralShear phEx42CentralGeneratorMap (phExCyclicGenerator 4,1)
    rw [centralShear_apply,map_one]
    change phEx42PsiFun phEx42a = (phExCyclicGenerator 4*1,1)
    decide
  · change productHomsEx03Psi phEx42b = centralShear phEx42CentralGeneratorMap (1,phExCyclicGenerator 2)
    rw [centralShear_apply]
    have h : (phEx42CentralGeneratorMap (phExCyclicGenerator 2) : PhExC4)=phExC4Half :=
      congrArg Subtype.val (phExMapFromCyclicImage_onGenerator 2 _ _)
    rw [h,one_mul]
    decide

theorem productHomsEx04TwoInvolutionsExcludeQuaternion :
    ¬ Nonempty (MulAut Ph42 ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  have h := productHomsEx04NoncommutingAndTwoInvolutions
  have one := (e.orderOf_eq productHomsEx03Psi).trans h.2.1
  have two := (e.orderOf_eq productHomsEx04Chi).trans h.2.2.1
  have squareCases : ∀ q : QuaternionGroup 2, q^2=1 ∧ q≠1 → q=QuaternionGroup.a 1*QuaternionGroup.a 1 := by decide
  have only (q : QuaternionGroup 2) (hq : orderOf q=2) : q=QuaternionGroup.a 1*QuaternionGroup.a 1 := by
    apply squareCases
    rw [← orderOf_dvd_iff_pow_eq_one, hq]
    exact ⟨dvd_rfl,fun eq => by rw [eq,orderOf_one] at hq; contradiction⟩
  exact h.2.2.2 (e.injective ((only _ one).trans (only _ two).symm))

private def phEx42Rotation : MulAut Ph42 := productHomsEx03Psi * productHomsEx04Mu

private def phEx42D4Word : DihedralGroup 4 → MulAut Ph42
  | .r i => phEx42Rotation ^ i.val
  | .sr i => productHomsEx03Psi * phEx42Rotation ^ i.val

private theorem phEx42D4WordMul : ∀ x y : DihedralGroup 4, ∀ z : Ph42,
    phEx42D4Word (x*y) z = phEx42D4Word x (phEx42D4Word y z) := by decide

private def phEx42D4Hom : DihedralGroup 4 →* MulAut Ph42 where
  toFun := phEx42D4Word
  map_one' := MulEquiv.ext (by
    change ∀ x : Ph42, phEx42D4Word 1 x = x
    decide)
  map_mul' x y := MulEquiv.ext (phEx42D4WordMul x y)

private theorem phEx42D4WordInjective : Function.Injective phEx42D4Hom := by
  intro x y he
  have a := congrArg (fun e : MulAut Ph42 => e phEx42a) he
  have b := congrArg (fun e : MulAut Ph42 => e phEx42b) he
  have signatures : ∀ x y : DihedralGroup 4,
      (phEx42D4Word x phEx42a,phEx42D4Word x phEx42b) =
        (phEx42D4Word y phEx42a,phEx42D4Word y phEx42b) → x=y := by decide
  exact signatures x y (Prod.ext a b)

noncomputable def productHomsEx04AutomorphismGroupIsDihedral : MulAut Ph42 ≃* DihedralGroup 4 := by
  let : Finite (MulAut Ph42) := Finite.of_injective _ productHomsEx04AutomorphismsByGeneratorChoices.injective
  let : Fintype (MulAut Ph42) := Fintype.ofFinite _
  have equal : Fintype.card (DihedralGroup 4) = Fintype.card (MulAut Ph42) := by
    rw [DihedralGroup.card,← Nat.card_eq_fintype_card,productHomsEx04AutomorphismCount]
  exact (MulEquiv.ofBijective phEx42D4Hom ⟨phEx42D4WordInjective,
    phEx42D4WordInjective.surjective_of_finite (Fintype.equivOfCardEq equal)⟩).symm

private abbrev PhEx42EndomorphismImages := {x : Ph42 // x^2≠1} × {y : Ph42 // y^2=1 ∧ y≠1}

private noncomputable def phEx42AnyOrderPreservingGenerators (u : PhEx42EndomorphismImages) :
    Ph42 →* Ph42 :=
  phExMapFromCommutingImages 4 2
    ⟨(u.1.val,u.2.val),phEx42AllFourthPowers u.1.val,u.2.property.1,mul_comm _ _⟩

private theorem phEx42AnyOrderPreservingGenerators_onGenerators (u : PhEx42EndomorphismImages) :
    phEx42AnyOrderPreservingGenerators u phEx42a=u.1.val ∧
      phEx42AnyOrderPreservingGenerators u phEx42b=u.2.val :=
  phExMapFromCommutingImages_generators 4 2 _

private theorem phEx42FoldsRangeIntoFirstWhenHalf (u : PhEx42EndomorphismImages)
    (hy : u.2.val = phEx42half) :
    (phEx42AnyOrderPreservingGenerators u).range = Subgroup.zpowers u.1.val := by
  let f := phEx42AnyOrderPreservingGenerators u
  have h := phEx42AnyOrderPreservingGenerators_onGenerators u
  have xIn : u.1.val ∈ (phEx42AnyOrderPreservingGenerators u).range := ⟨phEx42a,h.1⟩
  apply le_antisymm ?_ (Subgroup.zpowers_le.mpr xIn)
  rintro _ ⟨⟨a,b⟩,rfl⟩
  have aIn : a ∈ Subgroup.zpowers (phExCyclicGenerator 4) :=
    (phExCyclicGeneratorPowers 4).symm ▸ Subgroup.mem_top _
  have bIn : b ∈ Subgroup.zpowers (phExCyclicGenerator 2) :=
    (phExCyclicGeneratorPowers 2).symm ▸ Subgroup.mem_top _
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp aIn
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp bIn
  have fa : f phEx42a=u.1.val := h.1
  have fb : f phEx42b=u.1.val^2 := h.2.trans
    (hy.trans (phEx42EveryOrderFourSquaresToHalf _ u.1.property).symm)
  have input : (phExCyclicGenerator 4^i,phExCyclicGenerator 2^j) = phEx42a^i*phEx42b^j := by
    exact Prod.ext (by simp [phEx42a,phEx42b]) (by simp [phEx42a,phEx42b])
  rw [input]
  change f (phEx42a^i*phEx42b^j) ∈ Subgroup.zpowers u.1.val
  rw [map_mul,map_zpow,map_zpow,fa,fb]
  exact (Subgroup.zpowers _).mul_mem
    ((Subgroup.zpowers _).zpow_mem (Subgroup.mem_zpowers _) _)
    ((Subgroup.zpowers _).zpow_mem ((Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _) _)

theorem productHomsEx05BadSecondImageExactly (u : PhEx42EndomorphismImages) :
    ¬ Function.Bijective (phEx42AnyOrderPreservingGenerators u) ↔ u.2.val=phEx42half := by
  constructor
  · intro nonBij
    by_contra hn
    have cand : u.2.val=phEx42b ∨ u.2.val=phEx42diag :=
      ((productHomsEx04OrderTwoChoices _).mp u.2.property).resolve_left hn
    exact nonBij ((Finite.surjective_iff_bijective).mp (phEx42CandidateOntoByLagrange u.1 ⟨u.2.val,cand⟩))
  · intro bad bij
    have range := phEx42FoldsRangeIntoFirstWhenHalf u bad
    have cc : Nat.card (Subgroup.zpowers u.1.val)=4 :=
      (Nat.card_zpowers _).trans ((phEx42OrderFour _).mpr u.1.property)
    rw [← range,MonoidHom.range_eq_top.mpr bij.2,Subgroup.card_top,phEx42Card] at cc
    contradiction

private def phEx42FlawParams : PhEx42EndomorphismImages :=
  (⟨phEx42a,by decide⟩,⟨phEx42half,by decide⟩)

private def phEx42FlawExplicit : Ph42 →* Ph42 where
  toFun x := ((phEx42PsiFun x).1,1)
  map_one' := by decide
  map_mul' := (by decide : ∀ x y,
    ((phEx42PsiFun (x*y)).1,1) = ((phEx42PsiFun x).1,(1 : PhExC2))*((phEx42PsiFun y).1,1))

theorem productHomsEx05CollapsedGeneratorImages :
    phEx42FlawExplicit phEx42a=phEx42a ∧ phEx42FlawExplicit phEx42b=phEx42half ∧
    orderOf (phEx42FlawExplicit phEx42a)=4 ∧ orderOf (phEx42FlawExplicit phEx42b)=2 ∧
    phEx42FlawExplicit.range = Subgroup.zpowers phEx42a ∧
    Nat.card phEx42FlawExplicit.range = 4 ∧ ¬ Function.Bijective phEx42FlawExplicit := by
  have e₁ : phEx42FlawExplicit phEx42a=phEx42a := by decide
  have e₂ : phEx42FlawExplicit phEx42b=phEx42half := by decide
  have h := phEx42AnyOrderPreservingGenerators_onGenerators phEx42FlawParams
  have eq := phExProductMapByCyclicGenerators 4 2 phEx42FlawExplicit
    (phEx42AnyOrderPreservingGenerators phEx42FlawParams) (e₁.trans h.1.symm) (e₂.trans h.2.symm)
  have size := (phEx42OrderFour phEx42a).mpr (by decide)
  have range := phEx42FoldsRangeIntoFirstWhenHalf phEx42FlawParams rfl
  change (phEx42AnyOrderPreservingGenerators phEx42FlawParams).range = _ at range
  refine ⟨e₁,e₂,e₁ ▸ size,e₂ ▸ (phEx42OrderTwo _).mpr (by decide),eq ▸ range,?_,?_⟩
  · rw [eq,range,Nat.card_zpowers]
    exact size
  · rw [eq]
    exact (productHomsEx05BadSecondImageExactly _).mpr rfl

theorem productHomsEx05TwelveCandidateImages : Nat.card PhEx42EndomorphismImages = 12 := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  decide

private def phEx42BadChoiceEquiv :
    {u : PhEx42EndomorphismImages // u.2.val=phEx42half} ≃ phEx42FirstCandidates where
  toFun u := u.val.1
  invFun x := ⟨(x,⟨phEx42half,by decide⟩),rfl⟩
  left_inv u := Subtype.ext (Prod.ext rfl (Subtype.ext u.property.symm))
  right_inv _ := rfl

theorem productHomsEx05FourBadCandidateImages :
    Nat.card {u : PhEx42EndomorphismImages // u.2.val=phEx42half} = 4 := by
  rw [Nat.card_congr phEx42BadChoiceEquiv]
  change Nat.card {x : Ph42 // x^2≠1}=4
  rw [Nat.card_eq_fintype_card]
  decide

end CyclicProductClassificationAndFlaw

end

section

section GeneralLinearExercise

theorem productHomsEx01MatrixGroupOrders :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))=6 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))=48 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))=168 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 5))=480 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_,?_,?_,?_⟩ <;> rw [Matrix.card_GL_field,ZMod.card] <;> decide

private abbrev PhExF2 := ZMod 2
private abbrev PhExPlane := Fin 2 → PhExF2
private abbrev PhExGL2 := Matrix.GeneralLinearGroup (Fin 2) PhExF2
private abbrev PhExGL2Points := {v : PhExPlane // v≠0}

private def phExGL2Linear : PhExGL2 ≃* (PhExPlane ≃ₗ[PhExF2] PhExPlane) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

private def phExGL2Restriction (A : PhExGL2) : Equiv.Perm PhExGL2Points where
  toFun x := ⟨phExGL2Linear A x.val,fun h => x.property ((phExGL2Linear A).injective (h.trans
    ((phExGL2Linear A).map_zero.symm)))⟩
  invFun x := ⟨(phExGL2Linear A).symm x.val,fun h => x.property ((phExGL2Linear A).symm.injective
    (h.trans ((phExGL2Linear A).symm.map_zero.symm)))⟩
  left_inv x := Subtype.ext ((phExGL2Linear A).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((phExGL2Linear A).apply_symm_apply x.val)

def productHomsEx01ActionOfGL2 : PhExGL2 →* Equiv.Perm PhExGL2Points where
  toFun := phExGL2Restriction
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun A : PhExPlane ≃ₗ[PhExF2] PhExPlane => A x.val) (map_one phExGL2Linear)
  map_mul' A B := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun A : PhExPlane ≃ₗ[PhExF2] PhExPlane => A x.val) (map_mul phExGL2Linear A B)

theorem productHomsEx01ActionInjectiveByBasis : Function.Injective productHomsEx01ActionOfGL2 := by
  intro A B he
  apply phExGL2Linear.injective
  apply LinearEquiv.toLinearMap_injective
  let basis := Pi.basisFun PhExF2 (Fin 2)
  apply basis.ext
  intro i
  have nonzero : basis i ≠ 0 := basis.ne_zero i
  let v : PhExGL2Points := ⟨basis i,nonzero⟩
  exact congrArg (fun ρ : Equiv.Perm PhExGL2Points => (ρ v).val) he

private theorem phExGL2HasThreePoints : Fintype.card PhExGL2Points = 3 := by
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  decide

noncomputable def productHomsEx01GL2IsoS3 :
    PhExGL2 ≃* Equiv.Perm (Fin 3) := by
  classical
  let points : PhExGL2Points ≃ Fin 3 := Fintype.equivOfCardEq
    (phExGL2HasThreePoints.trans (Fintype.card_fin _).symm)
  let : Fintype PhExGL2 := Fintype.ofFinite _
  have equal : Fintype.card PhExGL2 = Fintype.card (Equiv.Perm PhExGL2Points) := by
    rw [← Nat.card_eq_fintype_card,productHomsEx01MatrixGroupOrders.1,Fintype.card_perm,phExGL2HasThreePoints]
    decide
  let action := MulEquiv.ofBijective productHomsEx01ActionOfGL2
    ⟨productHomsEx01ActionInjectiveByBasis,productHomsEx01ActionInjectiveByBasis.surjective_of_finite
      (Fintype.equivOfCardEq equal)⟩
  exact action.trans (Equiv.permCongrHom points)

end GeneralLinearExercise

end

section

section CoprimeProductAutomorphismExercises

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.AutOfCyclic
open Arche.Lessons.Products.ChineseRemainder

private theorem phExCyclicCard (n : ℕ) : Nat.card (ProductHomsExerciseC n) = n := Nat.card_zmod n

private noncomputable def phExAutAsUnits (n : ℕ) [NeZero n] :
    MulAut (ProductHomsExerciseC n) ≃* (ZMod n)ˣ :=
  (cyclicAutomorphismUnitsIso (phExCyclicGenerator n) (phExCyclicGeneratorPowers n)
    (by rw [phExCyclicGeneratorOrder]; exact Nat.pos_of_ne_zero (NeZero.ne _))).symm.trans
      (Units.mapEquiv (ZMod.ringEquivCongr (phExCyclicGeneratorOrder n)).toMulEquiv)

private theorem phExAutC2Card : Nat.card (MulAut PhExC2) = 1 := by
  rw [Nat.card_congr (phExAutAsUnits 2).toEquiv,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  decide

@[instance_reducible]
private noncomputable def phExAutC2Unique : Unique (MulAut PhExC2) :=
  { default := 1
    uniq := fun _ => (Nat.card_eq_one_iff_unique.mp phExAutC2Card).1.allEq _ _ }

private noncomputable def phExUnitsCyclicTwo (n : ℕ) [NeZero n]
    (card : Nat.card (ZMod n)ˣ = 2) : (ZMod n)ˣ ≃* PhExC2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : IsCyclic (ZMod n)ˣ := isCyclic_of_prime_card card
  let : IsCyclic PhExC2 := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨phExCyclicGenerator 2,phExCyclicGeneratorPowers 2⟩
  exact mulEquivOfCyclicCardEq (card.trans (phExCyclicCard 2).symm)

private noncomputable def phExAutC3ToC2 : MulAut (ProductHomsExerciseC 3) ≃* PhExC2 :=
  (phExAutAsUnits 3).trans (phExUnitsCyclicTwo 3 (by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    decide))

private noncomputable def phExAutC4ToC2 : MulAut PhExC4 ≃* PhExC2 :=
  (phExAutAsUnits 4).trans (phExUnitsCyclicTwo 4 (by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    decide))

private def phExUnitTwoModFive : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem productHomsEx06UnitChoices :
    (∀ x : (ZMod 3)ˣ, x=1 ∨ x= -1) ∧ (∀ x : (ZMod 4)ˣ, x=1 ∨ x= -1) ∧
    (∀ x : (ZMod 5)ˣ, x=1 ∨ x=phExUnitTwoModFive ∨ x=phExUnitTwoModFive^2 ∨ x=phExUnitTwoModFive^3) :=
  by decide

private noncomputable def phExAutC5ToC4 : MulAut (ProductHomsExerciseC 5) ≃* PhExC4 := by
  have gen (x : (ZMod 5)ˣ) : x ∈ Subgroup.zpowers phExUnitTwoModFive := by
    rcases productHomsEx06UnitChoices.2.2 x with rfl|rfl|rfl|rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _
    · exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _
  have card : Nat.card (ZMod 5)ˣ = 4 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    decide
  exact (phExAutAsUnits 5).trans (zmodMulEquivOfGenerator gen card).symm

private noncomputable def phExAutKleinToS3 : MulAut (PhExC2 × PhExC2) ≃* PhExS3 :=
  (MulAut.congr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm).trans automorphismsV4ByLinearCount

noncomputable def productHomsEx06TwoThreeFive :
    MulAut (PhExC2 × ProductHomsExerciseC 3 × ProductHomsExerciseC 5) ≃* PhExC2 × PhExC4 := by
  let : Unique (MulAut PhExC2) := phExAutC2Unique
  let e1 := factorwiseAutomorphismIsoOfCoprime
    (G:=PhExC2) (H:=ProductHomsExerciseC 3 × ProductHomsExerciseC 5) (by
      rw [Nat.card_prod,phExCyclicCard,phExCyclicCard,phExCyclicCard]
      decide)
  let e2 := factorwiseAutomorphismIsoOfCoprime
    (G:=ProductHomsExerciseC 3) (H:=ProductHomsExerciseC 5) (by rw [phExCyclicCard,phExCyclicCard]; decide)
  exact e1.symm.trans (MulEquiv.uniqueProd.trans
    (e2.symm.trans (phExAutC3ToC2.prodCongr phExAutC5ToC4)))

noncomputable def productHomsEx06SixByTwo :
    MulAut (ProductHomsExerciseC 6 × PhExC2) ≃* PhExC2 × PhExS3 := by
  let split : ProductHomsExerciseC 6 ≃* ProductHomsExerciseC 3 × PhExC2 :=
    ((crtByExplicitBezoutInverse 3 2 1 (-1) (by decide)).toMultiplicative).trans
      (MulEquiv.prodMultiplicative (ZMod 3) (ZMod 2))
  let regroup : ProductHomsExerciseC 6 × PhExC2 ≃* ProductHomsExerciseC 3 × PhExC2 × PhExC2 :=
    (split.prodCongr (MulEquiv.refl _)).trans MulEquiv.prodAssoc
  let e := factorwiseAutomorphismIsoOfCoprime
    (G:=ProductHomsExerciseC 3) (H:=PhExC2 × PhExC2) (by
      rw [Nat.card_prod,phExCyclicCard,phExCyclicCard]
      decide)
  exact (MulAut.congr regroup).trans (e.symm.trans (phExAutC3ToC2.prodCongr phExAutKleinToS3))

noncomputable def productHomsEx06TwelveByFive :
    MulAut (ProductHomsExerciseC 12 × ProductHomsExerciseC 5) ≃* PhExC2 × PhExC2 × PhExC4 := by
  let split : ProductHomsExerciseC 12 ≃* PhExC4 × ProductHomsExerciseC 3 :=
    ((crtByExplicitBezoutInverse 4 3 1 (-1) (by decide)).toMultiplicative).trans
      (MulEquiv.prodMultiplicative (ZMod 4) (ZMod 3))
  let regroup : ProductHomsExerciseC 12 × ProductHomsExerciseC 5 ≃*
      PhExC4 × ProductHomsExerciseC 3 × ProductHomsExerciseC 5 :=
    (split.prodCongr (MulEquiv.refl _)).trans MulEquiv.prodAssoc
  let e1 := factorwiseAutomorphismIsoOfCoprime
    (G:=PhExC4) (H:=ProductHomsExerciseC 3 × ProductHomsExerciseC 5) (by
      rw [Nat.card_prod,phExCyclicCard,phExCyclicCard,phExCyclicCard]
      decide)
  let e2 := factorwiseAutomorphismIsoOfCoprime
    (G:=ProductHomsExerciseC 3) (H:=ProductHomsExerciseC 5) (by rw [phExCyclicCard,phExCyclicCard]; decide)
  exact (MulAut.congr regroup).trans (e1.symm.trans (phExAutC4ToC2.prodCongr
    (e2.symm.trans (phExAutC3ToC2.prodCongr phExAutC5ToC4))))

theorem productHomsEx06AutomorphismOrders :
    Nat.card (MulAut (PhExC2 × ProductHomsExerciseC 3 × ProductHomsExerciseC 5))=8 ∧
    Nat.card (MulAut (ProductHomsExerciseC 6 × PhExC2))=12 ∧
    Nat.card (MulAut (ProductHomsExerciseC 12 × ProductHomsExerciseC 5))=16 := by
  refine ⟨?_,?_,?_⟩
  · rw [Nat.card_congr productHomsEx06TwoThreeFive.toEquiv,Nat.card_prod,phExCyclicCard,phExCyclicCard]
  · rw [Nat.card_congr productHomsEx06SixByTwo.toEquiv,Nat.card_prod,phExCyclicCard,
      Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  · rw [Nat.card_congr productHomsEx06TwelveByFive.toEquiv,Nat.card_prod,Nat.card_prod,
      phExCyclicCard,phExCyclicCard]

theorem productHomsEx06TwelveByFiveUnitsSixty :
    Nonempty (MulAut (ProductHomsExerciseC 12 × ProductHomsExerciseC 5) ≃* (ZMod 60)ˣ) ∧
    Nat.card (ZMod 60)ˣ = 16 := by
  let crt : ProductHomsExerciseC 60 ≃* (ProductHomsExerciseC 12 × ProductHomsExerciseC 5) :=
    ((crtByExplicitBezoutInverse 12 5 3 (-7) (by decide)).toMultiplicative).trans
      (MulEquiv.prodMultiplicative (ZMod 12) (ZMod 5))
  exact ⟨⟨(MulAut.congr crt).symm.trans (phExAutAsUnits 60)⟩,by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
    decide⟩

theorem productHomsEx07IndividualAutAbelianButKleinAutNot :
    (∀ f g : MulAut PhExC2, f*g=g*f) ∧
    (∃ f g : MulAut (PhExC2 × PhExC2), f*g≠g*f) := by
  constructor
  · let : Unique (MulAut PhExC2) := phExAutC2Unique
    exact fun _ _ => Subsingleton.elim _ _
  · let e := phExAutKleinToS3
    refine ⟨e.symm automorphismsS3t12,e.symm automorphismsS3t13,fun h => ?_⟩
    have eq := congrArg e h
    simp only [map_mul,MulEquiv.apply_symm_apply] at eq
    exact (by decide : automorphismsS3t12*automorphismsS3t13 ≠ automorphismsS3t13*automorphismsS3t12) eq

theorem productHomsEx07CoprimeConclusion {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (cop : (Nat.card G).Coprime (Nat.card H))
    (gAb : ∀ a b : MulAut G, a*b=b*a) (hAb : ∀ a b : MulAut H, a*b=b*a)
    (a b : MulAut (G × H)) : a*b=b*a := by
  let e := factorwiseAutomorphismIsoOfCoprime (G:=G) (H:=H) cop
  apply e.symm.injective
  rw [map_mul,map_mul]
  exact Prod.ext (gAb _ _) (hAb _ _)

end CoprimeProductAutomorphismExercises

end

section

section AutomorphismsOfTheSymmetricSquare

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups
open Arche.Lessons.Products.DirectProduct
open Arche.Lessons.Products.InternalDirectProduct

abbrev ProductHomsS3Square := PhExS3 × PhExS3

private abbrev PhExS3Sq := ProductHomsS3Square
private abbrev phExS3First := firstFactor PhExS3 PhExS3
private abbrev phExS3Second := secondFactor PhExS3 PhExS3

private theorem phExS3FirstMem (x : PhExS3Sq) : x ∈ phExS3First ↔ x.2=1 := by
  simp [firstFactor,Subgroup.mem_prod,Subgroup.mem_bot]

private theorem phExS3SecondMem (x : PhExS3Sq) : x ∈ phExS3Second ↔ x.1=1 := by
  simp [secondFactor,Subgroup.mem_prod,Subgroup.mem_bot]

theorem productHomsEx08SwapOutsideFactorwise (G : Type*) [Group G] [Nontrivial G] :
    MulEquiv.prodComm (M:=G) (N:=G) ∉ (factorwiseAutomorphisms (G:=G) (H:=G)).range := by
  intro small
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  exact hg (((factorwiseAutomorphisms_range_iff _).mp small).1 g)

theorem productHomsEx08FactorwiseProper (G : Type*) [Group G] [Nontrivial G] :
    (factorwiseAutomorphisms (G:=G) (H:=G)).range ≠ ⊤ := by
  intro all
  exact productHomsEx08SwapOutsideFactorwise G (all.symm ▸ Subgroup.mem_top _)

private theorem phExS3Card : Nat.card PhExS3=6 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

private theorem phExS3FirstCard : Nat.card phExS3First = 6 :=
  (Nat.card_congr (firstFactorIso (G:=PhExS3) (H:=PhExS3)).toEquiv).symm.trans phExS3Card

private theorem phExS3SecondCard : Nat.card phExS3Second = 6 :=
  (Nat.card_congr (secondFactorIso (G:=PhExS3) (H:=PhExS3)).toEquiv).symm.trans phExS3Card

private theorem phExS3CentralTrivial (x : PhExS3)
    (commute : ∀ y : PhExS3, x*y=y*x) : x=1 := by
  have two : ∀ x : PhExS3, (x*automorphismsS3t12=automorphismsS3t12*x ∧
      x*automorphismsS3t13=automorphismsS3t13*x) → x=1 := by decide
  exact two x ⟨commute _,commute _⟩

private theorem phExS3NormalNontrivialCardLower (K : Subgroup PhExS3) [K.Normal] (hne : K≠⊥) :
    3 ≤ Nat.card K := by
  rcases (simpleExamplesS3NormalsAndMaximal K).1.mp inferInstance with eq|eq|eq
  · exact False.elim (hne eq)
  · let : simpleExamplesS3Alternating.Normal :=
      (simpleExamplesS3NormalsAndMaximal _).1.mpr (Or.inr (Or.inl rfl))
    have index : simpleExamplesS3Alternating.index = 2 := by
      exact (Nat.card_congr simpleExamplesS3QuotientC2.toEquiv).trans (Nat.card_zmod 2)
    have h := simpleExamplesS3Alternating.card_mul_index
    rw [index,phExS3Card] at h
    have acard : Nat.card simpleExamplesS3Alternating = 3 :=
      Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (h.trans (by decide : 3*2=6).symm)
    rw [eq,acard]
  · rw [eq,Subgroup.card_top,phExS3Card]
    decide

private theorem phExS3SquareIntersectionCardLower (N F : Subgroup PhExS3Sq)
    [N.Normal] [F.Normal] (iso : F ≃* PhExS3) (nontrivial : N ⊓ F ≠ ⊥) :
    3 ≤ Nat.card (N ⊓ F : Subgroup PhExS3Sq) := by
  let I := N ⊓ F
  let IRel := I.subgroupOf F
  let K := IRel.map iso.toMonoidHom
  let : I.Normal := inferInstance
  let : IRel.Normal := (show I.Normal from inferInstance).subgroupOf F
  let : K.Normal := (show IRel.Normal from inferInstance).map _ iso.surjective
  let e1 : IRel ≃* I := Subgroup.subgroupOfEquivOfLe inf_le_right
  let e2 : IRel ≃* K := IRel.equivMapOfInjective _ iso.injective
  have card : Nat.card I = Nat.card K := Nat.card_congr (e1.symm.trans e2).toEquiv
  have ne : K≠⊥ := by
    intro eq
    rw [eq,Subgroup.card_bot] at card
    exact nontrivial (I.eq_bot_of_card_eq card)
  exact card.symm ▸ phExS3NormalNontrivialCardLower K ne

theorem productHomsEx08OnlyNormalCopies (N : Subgroup PhExS3Sq) [N.Normal] (card : Nat.card N=6) :
    N=phExS3First ∨ N=phExS3Second := by
  by_cases firstTrivial : N⊓phExS3First=⊥
  · right
    have commute := normalFactorsCommuteByCommutator N phExS3First firstTrivial
    have le : N ≤ phExS3Second := by
      intro n hn
      apply (phExS3SecondMem n).mpr
      apply phExS3CentralTrivial
      intro g
      have mem : (g,1) ∈ phExS3First := (phExS3FirstMem _).mpr rfl
      exact congrArg Prod.fst (commute n hn (g,1) mem).eq
    exact Subgroup.eq_of_le_of_card_ge le (phExS3SecondCard.trans card.symm).le
  by_cases secondTrivial : N⊓phExS3Second=⊥
  · left
    have commute := normalFactorsCommuteByCommutator N phExS3Second secondTrivial
    have le : N ≤ phExS3First := by
      intro n hn
      apply (phExS3FirstMem n).mpr
      apply phExS3CentralTrivial
      intro g
      have mem : (1,g) ∈ phExS3Second := (phExS3SecondMem _).mpr rfl
      exact congrArg Prod.snd (commute n hn (1,g) mem).eq
    exact Subgroup.eq_of_le_of_card_ge le (phExS3FirstCard.trans card.symm).le
  let I := N ⊓ phExS3First
  let J := N ⊓ phExS3Second
  have cardI : 3 ≤ Nat.card I :=
    phExS3SquareIntersectionCardLower N phExS3First firstFactorIso.symm firstTrivial
  have cardJ : 3 ≤ Nat.card J :=
    phExS3SquareIntersectionCardLower N phExS3Second secondFactorIso.symm secondTrivial
  have meet : I ⊓ J = ⊥ := by
    have below : I ⊓ J ≤ phExS3First ⊓ phExS3Second :=
      inf_le_inf (inf_le_right : I ≤ phExS3First) (inf_le_right : J ≤ phExS3Second)
    rw [factorsMeetOnlyInIdentity] at below
    exact le_bot_iff.mp below
  let mulPair (z : I × J) : N := ⟨z.1.val*z.2.val,N.mul_mem z.1.property.1 z.2.property.1⟩
  have inj : Function.Injective mulPair := by
    intro x y heq
    exact (uniqueRepresentationIffTrivialMeet I J).mpr meet (congrArg Subtype.val heq)
  have bound := Nat.card_le_card_of_injective mulPair inj
  rw [Nat.card_prod,card] at bound
  have ge := Nat.mul_le_mul cardI cardJ
  omega

theorem productHomsEx08NormalCopiesIffCoordinateFactors (N : Subgroup PhExS3Sq) [N.Normal] :
    Nonempty (N ≃* PhExS3) ↔ N=phExS3First ∨ N=phExS3Second := by
  constructor
  · rintro ⟨e⟩
    exact productHomsEx08OnlyNormalCopies N ((Nat.card_congr e.toEquiv).trans phExS3Card)
  · rintro (rfl|rfl)
    · exact ⟨firstFactorIso.symm⟩
    · exact ⟨secondFactorIso.symm⟩

private def phExS3Swap : MulAut PhExS3Sq := MulEquiv.prodComm

private theorem phExS3FirstNeSecond : phExS3First ≠ phExS3Second := by
  intro same
  have hh : (automorphismsS3t12,1) ∈ phExS3First := (phExS3FirstMem _).mpr rfl
  rw [same] at hh
  exact (by decide : automorphismsS3t12 ≠ 1) ((phExS3SecondMem _).mp hh)

private theorem phExS3SwapFirst :
    phExS3First.map phExS3Swap.toMonoidHom = phExS3Second := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (phExS3SecondMem _).mpr ((phExS3FirstMem y).mp hy)
  · intro hx
    refine ⟨(x.2,1),(phExS3FirstMem _).mpr rfl,?_⟩
    exact Prod.ext ((phExS3SecondMem x).mp hx).symm rfl

private theorem phExS3SwapSecond :
    phExS3Second.map phExS3Swap.toMonoidHom = phExS3First := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (phExS3FirstMem _).mpr ((phExS3SecondMem y).mp hy)
  · intro hx
    refine ⟨(1,x.1),(phExS3SecondMem _).mpr rfl,?_⟩
    exact Prod.ext rfl ((phExS3FirstMem x).mp hx).symm

private theorem phExS3AutPermutesCoordinateFactors (e : MulAut PhExS3Sq) :
    (phExS3First.map e.toMonoidHom = phExS3First ∧ phExS3Second.map e.toMonoidHom = phExS3Second) ∨
    (phExS3First.map e.toMonoidHom = phExS3Second ∧ phExS3Second.map e.toMonoidHom = phExS3First) := by
  let : (phExS3First.map e.toMonoidHom).Normal := (show phExS3First.Normal from inferInstance).map _ e.surjective
  let : (phExS3Second.map e.toMonoidHom).Normal := (show phExS3Second.Normal from inferInstance).map _ e.surjective
  have one := productHomsEx08OnlyNormalCopies (phExS3First.map e.toMonoidHom)
    ((Nat.card_congr (e.subgroupMap phExS3First).toEquiv).symm.trans phExS3FirstCard)
  have two := productHomsEx08OnlyNormalCopies (phExS3Second.map e.toMonoidHom)
    ((Nat.card_congr (e.subgroupMap phExS3Second).toEquiv).symm.trans phExS3SecondCard)
  have different : phExS3First.map e.toMonoidHom ≠ phExS3Second.map e.toMonoidHom := by
    intro same
    have h := congrArg (fun K : Subgroup PhExS3Sq => K.comap e.toMonoidHom) same
    rw [Subgroup.comap_map_eq_self_of_injective e.injective,
      Subgroup.comap_map_eq_self_of_injective e.injective] at h
    exact phExS3FirstNeSecond h
  rcases one with a|a <;> rcases two with b|b
  · exact False.elim (different (a.trans b.symm))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact False.elim (different (a.trans b.symm))

private theorem phExS3PreservingIsFactorwise (e : MulAut PhExS3Sq)
    (ha : phExS3First.map e.toMonoidHom = phExS3First)
    (hb : phExS3Second.map e.toMonoidHom = phExS3Second) :
    e ∈ (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range := by
  apply (factorwiseAutomorphisms_range_iff e).mpr
  constructor
  · intro g
    apply (phExS3FirstMem _).mp
    rw [← ha]
    exact ⟨(g,1),(phExS3FirstMem _).mpr rfl,rfl⟩
  · intro g
    apply (phExS3SecondMem _).mp
    rw [← hb]
    exact ⟨(1,g),(phExS3SecondMem _).mpr rfl,rfl⟩

private theorem phExS3SwapTimesNotFactorwise
    (a : MulAut PhExS3 × MulAut PhExS3) :
    phExS3Swap * factorwiseAutomorphisms a ∉
      (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range := by
  intro h
  have mem : factorwiseAutomorphisms a ∈
      (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range := ⟨a,rfl⟩
  have bad := (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range.mul_mem h
    ((factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range.inv_mem mem)
  rw [mul_inv_cancel_right] at bad
  exact productHomsEx08SwapOutsideFactorwise PhExS3 bad

noncomputable def productHomsEx08AutByTwoDisjointFactorwiseFamilies :
    Bool × (MulAut PhExS3 × MulAut PhExS3) ≃ MulAut PhExS3Sq := by
  let f (z : Bool × (MulAut PhExS3 × MulAut PhExS3)) : MulAut PhExS3Sq :=
    if z.1 then phExS3Swap*factorwiseAutomorphisms z.2 else factorwiseAutomorphisms z.2
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨a,p⟩ ⟨b,q⟩ eq
    cases a <;> cases b
    · exact Prod.ext rfl (factorwiseAutomorphisms_injective eq)
    · exact False.elim (phExS3SwapTimesNotFactorwise q ⟨p,eq⟩)
    · exact False.elim (phExS3SwapTimesNotFactorwise p ⟨q,eq.symm⟩)
    · exact Prod.ext rfl (factorwiseAutomorphisms_injective (mul_left_cancel eq))
  · intro e
    rcases phExS3AutPermutesCoordinateFactors e with kept|exchanged
    · obtain ⟨p,hp⟩ := phExS3PreservingIsFactorwise e kept.1 kept.2
      exact ⟨(false,p),hp⟩
    · have hcomp (K : Subgroup PhExS3Sq) : K.map (phExS3Swap*e : MulAut PhExS3Sq).toMonoidHom =
          (K.map e.toMonoidHom).map phExS3Swap.toMonoidHom := by
        rw [Subgroup.map_map]
        congr 1
      have hkeep₁ : phExS3First.map (phExS3Swap*e : MulAut PhExS3Sq).toMonoidHom = phExS3First := by
        rw [hcomp,exchanged.1,phExS3SwapSecond]
      have hkeep₂ : phExS3Second.map (phExS3Swap*e : MulAut PhExS3Sq).toMonoidHom = phExS3Second := by
        rw [hcomp,exchanged.2,phExS3SwapFirst]
      obtain ⟨p,hp⟩ := phExS3PreservingIsFactorwise _ hkeep₁ hkeep₂
      refine ⟨(true,p),?_⟩
      change phExS3Swap * factorwiseAutomorphisms p = e
      rw [hp,← mul_assoc,show phExS3Swap*phExS3Swap=1 from MulEquiv.ext (fun _ => rfl),one_mul]

theorem productHomsEx08S3SquareAutCountAndIndex :
    Nat.card (MulAut PhExS3Sq) = 72 ∧
    (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range.index = 2 := by
  have six : Nat.card (MulAut PhExS3) = 6 := automorphismsS3CountByGeneratorImages.2.1
  have cardBool : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have size : Nat.card (MulAut PhExS3Sq) = 72 := by
    rw [← Nat.card_congr productHomsEx08AutByTwoDisjointFactorwiseFamilies,Nat.card_prod,Nat.card_prod,six,cardBool]
  let e := MonoidHom.ofInjective (f:=factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3))
    factorwiseAutomorphisms_injective
  have subgroupSize : Nat.card (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range = 36 := by
    rw [← Nat.card_congr e.toEquiv,Nat.card_prod,six]
  have mul := (factorwiseAutomorphisms (G:=PhExS3) (H:=PhExS3)).range.card_mul_index
  rw [size,subgroupSize] at mul
  exact ⟨size,by omega⟩

end AutomorphismsOfTheSymmetricSquare

end

section

section PrimeColumnExercises

variable (p : ℕ) [Fact p.Prime]

private abbrev PhExPrimePower (n : ℕ) := Fin n → ZMod p

private theorem phExPrimePowerKilled (n : ℕ) (v : PhExPrimePower p n) : p • v=0 := by
  funext i
  exact ZModModule.char_nsmul_eq_zero p (v i)

omit [Fact p.Prime] in
private theorem phExPrimePowerCard (n : ℕ) : Nat.card (PhExPrimePower p n) = p^n := by
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]

theorem productHomsEx10ChoicesAfterPrefix {k n : ℕ}
    (v : Fin k → PhExPrimePower p n) (good : goodPrimeColumns p (phExPrimePowerKilled p n) v) :
    Nat.card {x : PhExPrimePower p n // x ∉ (primeColumnSum p (phExPrimePowerKilled p n) v).range} =
      p^n-p^k := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let V := PhExPrimePower p n
  let W := (primeColumnSum p (phExPrimePowerKilled p n) v).range
  let : Fintype V := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  change Nat.card {x : V // ¬ x∈W} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    ← Nat.card_eq_fintype_card (α:=V),← Nat.card_eq_fintype_card (α:=W)]
  exact congrArg₂ (· - ·) (phExPrimePowerCard p n)
    (goodPrimeColumnsPrefixSize p (phExPrimePowerKilled p n) v good)

private theorem phExAppendGoodColumns {k n : ℕ} (v : Fin k → PhExPrimePower p n)
    (good : goodPrimeColumns p (phExPrimePowerKilled p n) v) {w : PhExPrimePower p n}
    (outside : w ∉ (primeColumnSum p (phExPrimePowerKilled p n) v).range) :
    goodPrimeColumns p (phExPrimePowerKilled p n) (Fin.snoc v w) := by
  let appended : Fin (k+1) → PhExPrimePower p n := Fin.snoc v w
  change goodPrimeColumns p (phExPrimePowerKilled p n) (fun i : Fin k => appended i.castSucc) ∧
    appended (Fin.last k) ∉
      (primeColumnSum p (phExPrimePowerKilled p n) (fun i : Fin k => appended i.castSucc)).range
  simpa only [appended,Fin.snoc_castSucc,Fin.snoc_last] using And.intro good outside

theorem productHomsEx09ExtendNonzeroByFreshColumns (n : ℕ) (positive : 0<n)
    (v : PhExPrimePower p n) (nonzero : v≠0) :
    ∃ cols : Fin n → PhExPrimePower p n,
      goodPrimeColumns p (phExPrimePowerKilled p n) cols ∧ cols ⟨0,positive⟩=v := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  have build : ∀ k≤n, ∃ cols : Fin k → PhExPrimePower p n,
      goodPrimeColumns p (phExPrimePowerKilled p n) cols ∧ (∀ i : Fin k, i.val=0 → cols i=v) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨Fin.elim0,trivial,fun i => Fin.elim0 i⟩
    | succ k ih =>
        intro le
        obtain ⟨prev,good,first⟩ := ih (Nat.le_of_succ_le le)
        by_cases kzero : k=0
        · subst k
          have out : v ∉ (primeColumnSum p (phExPrimePowerKilled p n) prev).range := by
            rintro ⟨x,eq⟩
            rw [show x=0 from Subsingleton.elim _ _,map_zero] at eq
            exact nonzero eq.symm
          refine ⟨Fin.snoc prev v,phExAppendGoodColumns p prev good out,?_⟩
          intro i _
          rw [show i=Fin.last 0 from Fin.ext (by have h := i.isLt; simp),Fin.snoc_last]
        · have klt : k < n := Nat.lt_of_succ_le le
          have powerLt : p^k < p^n := Nat.pow_lt_pow_right (Fact.out (p:=p.Prime)).one_lt klt
          have count := productHomsEx10ChoicesAfterPrefix p prev good
          have nz : 0 < Nat.card {x : PhExPrimePower p n //
              x ∉ (primeColumnSum p (phExPrimePowerKilled p n) prev).range} := by
            rw [count]
            exact Nat.sub_pos_of_lt powerLt
          let one : Nonempty {x : PhExPrimePower p n //
              x ∉ (primeColumnSum p (phExPrimePowerKilled p n) prev).range} :=
            (Nat.card_pos_iff.mp nz).1
          obtain ⟨⟨w,out⟩⟩ := one
          refine ⟨Fin.snoc prev w,phExAppendGoodColumns p prev good out,?_⟩
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · intro h
            exact False.elim (kzero h)
          · intro h
            rw [Fin.snoc_castSucc]
            exact first j h
  obtain ⟨cols,good,eq⟩ := build n le_rfl
  exact ⟨cols,good,eq _ rfl⟩

private theorem phExColumnSumAppendRange {n k : ℕ} (cols : Fin k → PhExPrimePower p n)
    (last x : PhExPrimePower p n) :
    x ∈ (primeColumnSum p (phExPrimePowerKilled p n) (Fin.snoc cols last)).range ↔
      ∃ old ∈ (primeColumnSum p (phExPrimePowerKilled p n) cols).range,
        ∃ c : ZMod p, old + primeResidueCopies p (phExPrimePowerKilled p n) last c = x := by
  constructor
  · rintro ⟨xs,rfl⟩
    exact ⟨_,⟨fun i => xs i.castSucc,rfl⟩,xs (Fin.last k),by
      rw [primeColumnSumAppend]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]⟩
  · rintro ⟨_,⟨old,rfl⟩,c,eq⟩
    exact ⟨Fin.snoc old c,by
      rw [primeColumnSumAppend]
      simpa only [Fin.snoc_castSucc,Fin.snoc_last] using eq⟩

private theorem phExColumnSumWithRedundantLast {n k : ℕ} (cols : Fin k → PhExPrimePower p n)
    (last : PhExPrimePower p n) (inOld : last ∈ (primeColumnSum p (phExPrimePowerKilled p n) cols).range) :
    (primeColumnSum p (phExPrimePowerKilled p n) (Fin.snoc cols last)).range =
      (primeColumnSum p (phExPrimePowerKilled p n) cols).range := by
  ext x
  rw [phExColumnSumAppendRange]
  constructor
  · rintro ⟨old,hOld,c,rfl⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective c
    rw [primeResidueCopiesOnInteger]
    exact (AddMonoidHom.range _).add_mem hOld ((AddMonoidHom.range _).zsmul_mem inOld z)
  · intro h
    exact ⟨x,h,0,by rw [map_zero,add_zero]⟩

theorem productHomsEx09RemoveRedundantColumn {n : ℕ} :
    ∀ k (cols : Fin (k+1) → PhExPrimePower p n),
      ¬ goodPrimeColumns p (phExPrimePowerKilled p n) cols →
      ∃ shortened : Fin k → PhExPrimePower p n,
        (primeColumnSum p (phExPrimePowerKilled p n) cols).range =
          (primeColumnSum p (phExPrimePowerKilled p n) shortened).range := by
  classical
  intro k
  induction k with
  | zero =>
      intro cols bad
      let earlier := Fin.init cols
      let last := cols (Fin.last 0)
      have inOld : last ∈ (primeColumnSum p (phExPrimePowerKilled p n) earlier).range :=
        by_contra fun notIn => bad ⟨trivial,notIn⟩
      exact ⟨earlier,by
        conv_lhs => rw [← Fin.snoc_init_self cols]
        exact phExColumnSumWithRedundantLast p earlier last inOld⟩
  | succ k ih =>
      intro cols bad
      let earlier := Fin.init cols
      let last := cols (Fin.last (k+1))
      by_cases lastIn : last ∈ (primeColumnSum p (phExPrimePowerKilled p n) earlier).range
      · exact ⟨earlier,by
          conv_lhs => rw [← Fin.snoc_init_self cols]
          exact phExColumnSumWithRedundantLast p earlier last lastIn⟩
      · have badPrefix : ¬ goodPrimeColumns p (phExPrimePowerKilled p n) earlier :=
          fun good => bad ⟨good,lastIn⟩
        obtain ⟨shorter,hshort⟩ := ih earlier badPrefix
        refine ⟨Fin.snoc shorter last,?_⟩
        conv_lhs => rw [← Fin.snoc_init_self cols]
        change (primeColumnSum p (phExPrimePowerKilled p n) (Fin.snoc earlier last)).range = _
        ext x
        rw [phExColumnSumAppendRange,phExColumnSumAppendRange,hshort]

theorem productHomsEx09BadTupleGeneratesAtMost {n : ℕ} (k : ℕ)
    (cols : Fin (k+1) → PhExPrimePower p n) (bad : ¬ goodPrimeColumns p (phExPrimePowerKilled p n) cols) :
    Nat.card (primeColumnSum p (phExPrimePowerKilled p n) cols).range ≤ p^k := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  obtain ⟨shorter,h⟩ := productHomsEx09RemoveRedundantColumn p k cols bad
  rw [h,← phExPrimePowerCard p k]
  let f := primeColumnSum p (phExPrimePowerKilled p n) shorter
  exact Nat.card_le_card_of_surjective f.rangeRestrict f.rangeRestrict_surjective

private theorem phExGoodColumnsIffGenerating {n : ℕ} (cols : Fin n → PhExPrimePower p n) :
    goodPrimeColumns p (phExPrimePowerKilled p n) cols ↔
      (primeColumnSum p (phExPrimePowerKilled p n) cols).range = ⊤ := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  constructor
  · intro good
    apply (AddSubgroup.card_eq_iff_eq_top _).mp
    rw [phExPrimePowerCard]
    exact goodPrimeColumnsPrefixSize p (phExPrimePowerKilled p n) cols good
  · intro full
    cases n with
    | zero => trivial
    | succ k =>
        by_contra bad
        have h := productHomsEx09BadTupleGeneratesAtMost p k cols bad
        rw [full,AddSubgroup.card_top,phExPrimePowerCard] at h
        exact (not_le_of_gt (Nat.pow_lt_pow_right (Fact.out (p:=p.Prime)).one_lt (Nat.lt_succ_self k))) h

private noncomputable def phExAutFromGoodColumns {n : ℕ} (cols : Fin n → PhExPrimePower p n)
    (good : goodPrimeColumns p (phExPrimePowerKilled p n) cols) :
    PhExPrimePower p n ≃+ PhExPrimePower p n :=
  AddEquiv.ofBijective (primeColumnSum p (phExPrimePowerKilled p n) cols)
    ⟨(goodPrimeColumnsByDistinctSums _ _ _).mp good,
      AddMonoidHom.range_eq_top.mp ((phExGoodColumnsIffGenerating p cols).mp good)⟩

private theorem phExAutFromGoodColumnsApplies {n : ℕ} (cols : Fin n → PhExPrimePower p n)
    (good : goodPrimeColumns p (phExPrimePowerKilled p n) cols) (i : Fin n) :
    phExAutFromGoodColumns p cols good (Pi.single i 1) = cols i := by
  change primeColumnSum p (phExPrimePowerKilled p n) cols (Pi.single i 1) = cols i
  rw [primeColumnSumOnSingle,primeResidueCopiesOne]

theorem productHomsEx09AutomorphismOfTwoNonzeroFromExtensions (n : ℕ) (positive : 0<n)
    (v w : PhExPrimePower p n) (hv : v≠0) (hw : w≠0) :
    ∃ e : PhExPrimePower p n ≃+ PhExPrimePower p n, e v=w := by
  obtain ⟨xs,gx,eqx⟩ := productHomsEx09ExtendNonzeroByFreshColumns p n positive v hv
  obtain ⟨ys,gy,eqy⟩ := productHomsEx09ExtendNonzeroByFreshColumns p n positive w hw
  let ex := phExAutFromGoodColumns p xs gx
  let ey := phExAutFromGoodColumns p ys gy
  let i : Fin n := ⟨0,positive⟩
  have one : ex (Pi.single i 1)=v := (phExAutFromGoodColumnsApplies p xs gx i).trans eqx
  have two : ey (Pi.single i 1)=w := (phExAutFromGoodColumnsApplies p ys gy i).trans eqy
  refine ⟨ex.symm.trans ey,?_⟩
  change ey (ex.symm v)=w
  rw [← one,ex.symm_apply_apply,two]

theorem productHomsEx09UniqueAutomorphismOfGeneratingColumns {n : ℕ}
    (xs ys : Fin n → PhExPrimePower p n)
    (hx : (primeColumnSum p (phExPrimePowerKilled p n) xs).range=⊤)
    (hy : (primeColumnSum p (phExPrimePowerKilled p n) ys).range=⊤) :
    ∃! e : PhExPrimePower p n ≃+ PhExPrimePower p n, ∀ i, e (xs i)=ys i := by
  let gx := (phExGoodColumnsIffGenerating p xs).mpr hx
  let gy := (phExGoodColumnsIffGenerating p ys).mpr hy
  let ex := phExAutFromGoodColumns p xs gx
  let ey := phExAutFromGoodColumns p ys gy
  let e := ex.symm.trans ey
  have xa (i : Fin n) : ex (Pi.single i 1)=xs i := phExAutFromGoodColumnsApplies p xs gx i
  have ya (i : Fin n) : ey (Pi.single i 1)=ys i := phExAutFromGoodColumnsApplies p ys gy i
  have works (i : Fin n) : e (xs i)=ys i := by
    change ey (ex.symm (xs i))=ys i
    rw [← xa i,ex.symm_apply_apply,ya]
  refine ⟨e,works,fun f hf => ?_⟩
  have same : primeColumnSum p (phExPrimePowerKilled p n) (fun i => f (xs i)) =
      primeColumnSum p (phExPrimePowerKilled p n) (fun i => e (xs i)) := by
    congr 1
    funext i
    exact (hf i).trans (works i).symm
  have keyf := primeColumnSumUnique p (phExPrimePowerKilled p n) (f.toAddMonoidHom.comp ex.toAddMonoidHom)
  have keye := primeColumnSumUnique p (phExPrimePowerKilled p n) (e.toAddMonoidHom.comp ex.toAddMonoidHom)
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,xa] at keyf keye
  rw [keyf,keye] at same
  apply AddEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := ex.surjective z
  exact DFunLike.congr_fun same x

end PrimeColumnExercises

end

section

section PrimeLineCountingExercise

variable (p : ℕ) [Fact p.Prime] (n : ℕ)

private abbrev PhExLineSpace := PhExPrimePower p n

private abbrev PhExPrimeLines := {H : AddSubgroup (PhExLineSpace p n) // Nat.card H=p}

private theorem phExLineGeneratedByNonzero (x : PhExLineSpace p n) (hne : x≠0) :
    Nat.card (AddSubgroup.zmultiples x)=p := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let f := primeResidueCopies p (phExPrimePowerKilled p n) x
  have inj := primeResidueCopiesInjective p (phExPrimePowerKilled p n) x hne
  let iso := AddMonoidHom.ofInjective (f:=f) inj
  rw [← primeResidueCopiesRange p (phExPrimePowerKilled p n) x]
  exact (Nat.card_congr iso.toEquiv).symm.trans (Nat.card_zmod p)

private theorem phExPrimeLineUniqueThroughNonzero (H : PhExPrimeLines p n)
    (x : PhExLineSpace p n) (hx : x∈H.val) (hne : x≠0) :
    AddSubgroup.zmultiples x=H.val := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr hx)
    (H.property.trans (phExLineGeneratedByNonzero p n x hne).symm).le

theorem productHomsEx09PrimeLinesMeetTrivially (H K : PhExPrimeLines p n) (ne : H≠K) :
    H.val ⊓ K.val = ⊥ := by
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  have prime := Fact.out (p:=p.Prime)
  have div := AddSubgroup.card_dvd_of_le (inf_le_left : H.val ⊓ K.val ≤ H.val)
  rw [H.property] at div
  rcases (Nat.dvd_prime prime).mp div with one|whole
  · exact (H.val ⊓ K.val).eq_bot_of_card_eq one
  · have eqH : H.val ⊓ K.val = H.val :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_left (H.property.trans whole.symm).le
    have eqK : H.val ⊓ K.val = K.val :=
      AddSubgroup.eq_of_le_of_card_ge inf_le_right (K.property.trans whole.symm).le
    exact False.elim (ne (Subtype.ext (eqH.symm.trans eqK)))

private noncomputable def phExPrimeLinePartition :
    ((H : PhExPrimeLines p n) × {x : H.val // x≠0}) ≃ {x : PhExLineSpace p n // x≠0} := by
  let f (z : (H : PhExPrimeLines p n) × {x : H.val // x≠0}) : {x : PhExLineSpace p n // x≠0} :=
    ⟨z.2.val.val,fun h => z.2.property (Subtype.ext h)⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨H,x⟩ ⟨K,y⟩ he
    have same : x.val.val = y.val.val := congrArg Subtype.val he
    have xne : x.val.val ≠ 0 := fun h => x.property (Subtype.ext h)
    have yne : y.val.val ≠ 0 := same ▸ xne
    have hs := phExPrimeLineUniqueThroughNonzero p n H x.val.val x.val.property xne
    have ks := phExPrimeLineUniqueThroughNonzero p n K y.val.val y.val.property yne
    have equal : H=K := Subtype.ext (hs.symm.trans ((congrArg AddSubgroup.zmultiples same).trans ks))
    subst K
    have hxy : x=y := Subtype.ext (Subtype.ext same)
    rw [hxy]
  · intro x
    let H : PhExPrimeLines p n :=
      ⟨AddSubgroup.zmultiples x.val,phExLineGeneratedByNonzero p n x.val x.property⟩
    refine ⟨⟨H,⟨⟨x.val,AddSubgroup.mem_zmultiples x.val⟩,?_⟩⟩,rfl⟩
    intro hz
    exact x.property (congrArg Subtype.val hz)

private theorem phExCardRemovingZero (V : Type*) [AddGroup V] [Finite V] :
    Nat.card {x : V // x≠0} = Nat.card V-1 := by
  classical
  let : Fintype V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_subtype_eq,← Nat.card_eq_fintype_card]

theorem productHomsEx09CountPrimeOrderSubgroups :
    Nat.card (PhExPrimeLines p n) = (p^n-1)/(p-1) := by
  classical
  let : NeZero p := ⟨(Fact.out (p:=p.Prime)).ne_zero⟩
  let : Fintype (PhExPrimeLines p n) := Fintype.ofFinite _
  have split := Nat.card_congr (phExPrimeLinePartition p n)
  rw [Nat.card_sigma,phExCardRemovingZero,phExPrimePowerCard] at split
  have fiber (H : PhExPrimeLines p n) : Nat.card {x : H.val // x≠0} = p-1 := by
    rw [phExCardRemovingZero,H.property]
  simp_rw [fiber,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card] at split
  exact Nat.eq_div_of_mul_eq_right (Nat.sub_pos_of_lt (Fact.out (p:=p.Prime)).one_lt).ne' ((mul_comm _ _).trans split)

end PrimeLineCountingExercise

end

section

section NamedOpening

abbrev ProductHomsC (n : ℕ) := Multiplicative (ZMod n)
abbrev ProductHomsSmallPlane := ZMod 2 × ZMod 2

private theorem productHomsPairByGenerators {m n : ℕ} [NeZero m] [NeZero n] {A : Type*}
    [AddGroup A] (f : ZMod m × ZMod n →+ A) (s : ZMod m) (t : ZMod n) :
    f (s,t) = s.val • f (1,0) + t.val • f (0,1) := by
  have split : (s,t) = s.val • ((1,0) : ZMod m × ZMod n) +
      t.val • ((0,1) : ZMod m × ZMod n) := by
    ext <;> simp [nsmul_eq_mul]
  calc
    f (s,t) = f (s.val • ((1,0) : ZMod m × ZMod n) +
        t.val • ((0,1) : ZMod m × ZMod n)) := congrArg f split
    _ = _ := by rw [map_add, map_nsmul, map_nsmul]

private def productHomsPlaneValue (x y : ProductHomsSmallPlane) (p : ProductHomsSmallPlane) :
    ProductHomsSmallPlane :=
  (p.1*x.1+p.2*y.1,p.1*x.2+p.2*y.2)

private def productHomsPlaneMap (x y : ProductHomsSmallPlane) :
    ProductHomsSmallPlane →+ ProductHomsSmallPlane where
  toFun := productHomsPlaneValue x y
  map_zero' := by simp [productHomsPlaneValue]
  map_add' a b := by
    apply Prod.ext <;> simp only [productHomsPlaneValue, Prod.fst_add, Prod.snd_add] <;> ring

private theorem productHomsPlaneGeneratorImages (x y : ProductHomsSmallPlane) :
    productHomsPlaneMap x y (1,0)=x ∧ productHomsPlaneMap x y (0,1)=y :=
  (by decide : ∀ x y, productHomsPlaneMap x y (1,0)=x ∧ productHomsPlaneMap x y (0,1)=y) x y

theorem productHomsPlaneEndomorphismFormula (f : ProductHomsSmallPlane →+ ProductHomsSmallPlane) :
    f = productHomsPlaneMap (f (1,0)) (f (0,1)) := by
  apply AddMonoidHom.ext
  rintro ⟨s,t⟩
  have eval := productHomsPairByGenerators f s t
  change f (s,t) = productHomsPlaneValue (f (1,0)) (f (0,1)) (s,t)
  rw [eval]
  apply Prod.ext <;> simp [productHomsPlaneValue, nsmul_eq_mul]

theorem productHomsPlaneAutomorphismCriterion (x y : ProductHomsSmallPlane) :
    Function.Bijective (productHomsPlaneMap x y) ↔ x≠0 ∧ y≠0 ∧ x≠y := by
  have surjective :
      ∀ x y : ProductHomsSmallPlane, x≠0 → y≠0 → x≠y →
        ∀ p : ProductHomsSmallPlane, ∃ q : ProductHomsSmallPlane, productHomsPlaneMap x y q = p :=
    by decide
  obtain ⟨hx,hy⟩ := productHomsPlaneGeneratorImages x y
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro zero
      have same : productHomsPlaneMap x y (1,0) = productHomsPlaneMap x y 0 :=
        hx.trans (zero.trans (map_zero _).symm)
      exact (by decide : ((1,0) : ProductHomsSmallPlane)≠0) (h.1 same)
    · intro zero
      have same : productHomsPlaneMap x y (0,1) = productHomsPlaneMap x y 0 :=
        hy.trans (zero.trans (map_zero _).symm)
      exact (by decide : ((0,1) : ProductHomsSmallPlane)≠0) (h.1 same)
    · intro e
      exact (by decide : ((1,0) : ProductHomsSmallPlane)≠(0,1)) (h.1 (hx.trans (e.trans hy.symm)))
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨Finite.injective_iff_surjective.mpr (surjective x y hx hy hxy),
      surjective x y hx hy hxy⟩

private def productHomsPlaneColumnList : List (ProductHomsSmallPlane × ProductHomsSmallPlane) :=
  [((1,0),(0,1)),((0,1),(1,0)),((1,0),(1,1)),
    ((1,1),(0,1)),((0,1),(1,1)),((1,1),(1,0))]

theorem productHomsPlaneSixArrays :
    productHomsPlaneColumnList.Nodup ∧ productHomsPlaneColumnList.length=6 ∧
    (∀ x y : ProductHomsSmallPlane, (x,y)∈productHomsPlaneColumnList ↔
      Function.Bijective (productHomsPlaneMap x y)) ∧
    (∀ x y : ProductHomsSmallPlane, (x,y)∈productHomsPlaneColumnList ↔ x.1*y.2-x.2*y.1=1) ∧
    (∀ x y : ProductHomsSmallPlane, (x,y)∈productHomsPlaneColumnList →
      x.2=0 → y.1=0 → x=(1,0) ∧ y=(0,1)) := by
  refine ⟨by decide, rfl, ?_, by decide, by decide⟩
  intro x y
  rw [productHomsPlaneAutomorphismCriterion]
  exact (by decide : ∀ x y : ProductHomsSmallPlane, (x,y)∈productHomsPlaneColumnList ↔
    x≠0 ∧ y≠0 ∧ x≠y) x y

theorem productHomsPlaneSwapAndShear :
    (∀ p : ProductHomsSmallPlane, productHomsPlaneMap (0,1) (1,0) p=(p.2,p.1)) ∧
    (productHomsPlaneMap (1,0) (1,1) (1,0)=(1,0)) ∧
    (productHomsPlaneMap (1,0) (1,1) (0,1)=(1,1)) := by decide

private abbrev ProductHomsSix := ZMod 2 × ZMod 3

private def productHomsInvertSecond : ProductHomsSix ≃+ ProductHomsSix where
  toFun p := (p.1,-p.2)
  invFun p := (p.1,-p.2)
  left_inv _ := Prod.ext rfl (neg_neg _)
  right_inv _ := Prod.ext rfl (neg_neg _)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)

theorem productHomsSixHasOnlyTwoAutomorphisms (f : ProductHomsSix ≃+ ProductHomsSix) :
    f (1,0)=(1,0) ∧ (f (0,1)=(0,1) ∨ f (0,1)=(0,2)) ∧
    (f=AddEquiv.refl _ ∨ f=productHomsInvertSecond) := by
  have killed2 : (2 : ℕ) • f (1,0)=0 := by
    rw [← map_nsmul, show (2 : ℕ) • ((1,0) : ProductHomsSix) = 0 by decide, map_zero]
  have killed3 : (3 : ℕ) • f (0,1)=0 := by
    rw [← map_nsmul, show (3 : ℕ) • ((0,1) : ProductHomsSix) = 0 by decide, map_zero]
  have nonzero (x : ProductHomsSix) (h : x≠0) : f x≠0 :=
    fun e => h (f.injective (e.trans f.map_zero.symm))
  have a :=
    (by decide : ∀ x : ProductHomsSix, x≠0 → 2 • x=0 → x=(1,0)) _
      (nonzero _ (by decide : ((1,0) : ProductHomsSix)≠0)) killed2
  have b :=
    (by decide : ∀ x : ProductHomsSix, x≠0 → 3 • x=0 → x=(0,1) ∨ x=(0,2)) _
      (nonzero _ (by decide : ((0,1) : ProductHomsSix)≠0)) killed3
  refine ⟨a,b,?_⟩
  have unique (g : ProductHomsSix ≃+ ProductHomsSix)
      (ga : f (1,0)=g (1,0)) (gb : f (0,1)=g (0,1)) : f=g := by
    apply AddEquiv.ext
    rintro ⟨s,t⟩
    exact (productHomsPairByGenerators f.toAddMonoidHom s t).trans
      ((congrArg₂ (·+·) (congrArg (s.val • ·) ga) (congrArg (t.val • ·) gb)).trans
        (productHomsPairByGenerators g.toAddMonoidHom s t).symm)
  rcases b with b|b
  · exact Or.inl (unique _ a b)
  · exact Or.inr (unique _ (a.trans (by decide)) (b.trans (by decide)))

theorem productHomsSixOffDiagonalTrivial :
    (∀ f : ZMod 2 →+ ZMod 3, f=0) ∧ (∀ f : ZMod 3 →+ ZMod 2, f=0) := by
  have trivial {m n : ℕ} [NeZero m] [NeZero n] (f : ZMod m →+ ZMod n)
      (kill : ∀ y : ZMod n, m • y=0 → y=0) : f=0 := by
    have root : m • f 1=0 := by rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
    apply AddMonoidHom.ext
    intro x
    calc
      f x = f (x.val • (1 : ZMod m)) := by simp [nsmul_eq_mul]
      _ = 0 := by rw [map_nsmul, kill _ root, nsmul_zero]
  exact ⟨fun f => trivial f (by decide : ∀ y : ZMod 3, (2 : ℕ) • y=0 → y=0),
    fun f => trivial f (by decide : ∀ y : ZMod 2, (3 : ℕ) • y=0 → y=0)⟩

end NamedOpening

end

section

section NamedS3Example

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.SimpleGroups (simpleExamplesS3NormalsAndMaximal simpleExamplesS3Alternating)
open Arche.Lessons.Products.DirectProduct (firstFactor secondFactor placeFirst placeSecond centreByTestingTheFactors)

private abbrev PhS3 := Equiv.Perm (Fin 3)
private abbrev PhC2 := ProductHomsC 2
private abbrev PhW := PhS3 × PhC2
private def phS3signValue (g : PhS3) : PhC2 :=
  if Equiv.Perm.sign g = 1 then 1 else Multiplicative.ofAdd 1

def productHomsS3Sign : PhS3 →* PhC2 where
  toFun := phS3signValue
  map_one' := by decide
  map_mul' := (by decide : ∀ a b : PhS3, phS3signValue (a*b)=phS3signValue a * phS3signValue b)

private def phS3a := automorphismsS3t12
private def phS3r := automorphismsS3cycle

private theorem phS3card : Nat.card PhS3=6 := Nat.card_eq_fintype_card.trans (by decide)

private theorem phS3rootsC2 : ∀ x : PhC2, x^2=1 := by decide
private theorem phS3twoCases : ∀ x : PhC2, x=1 ∨ x=Multiplicative.ofAdd 1 := by decide

theorem productHomsS3OnlyTrivialAndSign (f : PhS3 →* PhC2) :
    f=1 ∨ f=productHomsS3Sign := by
  have cube : f phS3r ^ 3=1 := by rw [← map_pow, show phS3r^3=1 by decide, map_one]
  have killed : f phS3r=1 := by
    have d := phS3rootsC2 (f phS3r)
    rwa [pow_succ, d, one_mul] at cube
  have unique (g : PhS3 →* PhC2) (ha : f phS3a=g phS3a) (hr : f phS3r=g phS3r) : f=g := by
    apply MonoidHom.ext
    intro x
    have catalog : x=1 ∨ x=phS3r ∨ x=phS3r^2 ∨ x=phS3a ∨ x=phS3a*phS3r ∨ x=phS3a*phS3r^2 :=
      (by decide : ∀ x : PhS3,
        x=1 ∨ x=phS3r ∨ x=phS3r^2 ∨ x=phS3a ∨ x=phS3a*phS3r ∨ x=phS3a*phS3r^2) x
    rcases catalog with e|e|e|e|e|e <;> rw [e] <;> simp only [map_one,map_mul,map_pow,ha,hr]
  rcases phS3twoCases (f phS3a) with h|h
  · exact Or.inl (unique 1 h killed)
  · exact Or.inr (unique productHomsS3Sign (h.trans (by decide)) (killed.trans (by decide)))

private theorem phS3signOpenOrders (g : PhS3) :
    productHomsS3Sign g=Multiplicative.ofAdd (1 : ZMod 2) ↔ orderOf g=2 := by
  have cases : (phS3signValue g=Multiplicative.ofAdd 1 ↔ g^2=1 ∧ g≠1) :=
    (by decide : ∀ x : PhS3, phS3signValue x=Multiplicative.ofAdd 1 ↔ x^2=1 ∧ x≠1) g
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact cases.trans orderOf_eq_prime_iff.symm

theorem productHomsS3AutomorphismsKeepSign (a : MulAut PhS3) (g : PhS3) :
    productHomsS3Sign (a g) = productHomsS3Sign g := by
  have e : productHomsS3Sign (a g) = Multiplicative.ofAdd (1 : ZMod 2) ↔
      productHomsS3Sign g = Multiplicative.ofAdd (1 : ZMod 2) := by
    simp only [phS3signOpenOrders, a.orderOf_eq]
  rcases phS3twoCases (productHomsS3Sign (a g)) with h|h
  · rcases phS3twoCases (productHomsS3Sign g) with h'|h'
    · exact h.trans h'.symm
    · exact False.elim ((by decide : (1 : PhC2) ≠ Multiplicative.ofAdd 1)
        (h.symm.trans (e.mpr h')))
  · exact h.trans (e.mp h).symm

def productHomsS3SignShear : MulAut PhW where
  toFun p := (p.1, p.2 * productHomsS3Sign p.1)
  invFun p := (p.1, p.2 * productHomsS3Sign p.1)
  left_inv p := by
    refine Prod.ext rfl ?_
    change p.2*productHomsS3Sign p.1*productHomsS3Sign p.1=p.2
    rw [mul_assoc, ← pow_two, phS3rootsC2, mul_one]
  right_inv p := by
    refine Prod.ext rfl ?_
    change p.2*productHomsS3Sign p.1*productHomsS3Sign p.1=p.2
    rw [mul_assoc, ← pow_two, phS3rootsC2, mul_one]
  map_mul' a b := Prod.ext rfl (by
    change a.2*b.2*productHomsS3Sign (a.1*b.1) =
      a.2*productHomsS3Sign a.1*(b.2*productHomsS3Sign b.1)
    rw [map_mul]
    ac_rfl)

def productHomsS3SignGraph : Subgroup PhW :=
  (firstFactor PhS3 PhC2).map productHomsS3SignShear.toMonoidHom

theorem productHomsS3SignGraphMembership (p : PhW) :
    p ∈ productHomsS3SignGraph ↔ p.2=productHomsS3Sign p.1 := by
  constructor
  · rintro ⟨q,hq,e⟩
    have qone := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hq).2
    have explicit : (q.1,q.2*productHomsS3Sign q.1)=p := e
    have first := congrArg (fun z : PhW => z.1) explicit
    have second := congrArg (fun z : PhW => z.2) explicit
    change q.1=p.1 at first
    change q.2*productHomsS3Sign q.1=p.2 at second
    simpa only [first,qone,one_mul] using second.symm
  · intro h
    exact ⟨(p.1,1),Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _,Subgroup.mem_bot.mpr rfl⟩,
      Prod.ext rfl (by change 1*productHomsS3Sign p.1=p.2; rw [one_mul,h])⟩

theorem productHomsS3GraphDiffers :
    productHomsS3SignGraph ≠ firstFactor PhS3 PhC2 := by
  intro e
  have h : (phS3a, Multiplicative.ofAdd (1 : ZMod 2)) ∈ productHomsS3SignGraph :=
    (productHomsS3SignGraphMembership _).mpr (by decide)
  rw [e] at h
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : PhC2)≠1) (Subgroup.mem_bot.mp (Subgroup.mem_prod.mp h).2)

private theorem phS3FactorCentre : Subgroup.center PhW = secondFactor PhS3 PhC2 := by
  rw [centreByTestingTheFactors, automorphismsS3CentreTrivial, Subgroup.center_eq_top]
  rfl

private theorem phS3PreservesSecond (f : MulAut PhW) (x : PhC2) :
    f (1,x)=(1,x) := by
  have central : (1,x) ∈ Subgroup.center PhW := by
    rw [phS3FactorCentre]
    exact Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl,Subgroup.mem_top _⟩
  have keep : f (1,x) ∈ Subgroup.center PhW := by
    rw [← centrePreservedByAutomorphisms f]
    exact ⟨(1,x),central,rfl⟩
  rw [phS3FactorCentre] at keep
  have f1 : (f (1,x)).1=1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp keep).1
  rcases phS3twoCases x with h|h
  · rw [h]
    exact f.map_one
  · have ne : f (1,x) ≠ (1,1) := fun e => (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : PhC2)≠1)
      (h.symm.trans (congrArg Prod.snd (f.injective (e.trans f.map_one.symm))))
    rcases phS3twoCases (f (1,x)).2 with e|e
    · exact False.elim (ne (Prod.ext f1 e))
    · exact Prod.ext f1 (e.trans h.symm)

private theorem phS3SmallNormalIsTrivial {K : Subgroup PhS3} (normal : K.Normal)
    (bound : Nat.card K ≤ 2) : K=⊥ := by
  rcases (simpleExamplesS3NormalsAndMaximal K).1.mp normal with eq|eq|eq
  · exact eq
  · rw [eq] at bound
    have r : Nat.card simpleExamplesS3Alternating=3 := by
      classical
      let S : Finset PhS3 := {1,phS3r,phS3r⁻¹}
      have e : simpleExamplesS3Alternating ≃ S :=
        Equiv.subtypeEquivProp (funext fun x => propext (by rfl))
      exact (Nat.card_congr e).trans ((Nat.card_eq_finsetCard S).trans (by decide))
    rw [r] at bound
    omega
  · rw [eq,Subgroup.card_top,phS3card] at bound
    omega

private def phS3Projection (f : MulAut PhW) : PhS3 →* PhS3 :=
  (MonoidHom.fst _ _).comp (f.toMonoidHom.comp placeFirst)

private theorem phS3ProjectionInjective (f : MulAut PhW) : Function.Injective (phS3Projection f) := by
  let k := (phS3Projection f).ker
  let second : k → PhC2 := fun x => (f (x.val,1)).2
  have inj : Function.Injective second := by
    intro x y he
    have same : f (x.val,1) = f (y.val,1) :=
      Prod.ext (x.property.trans y.property.symm) he
    exact Subtype.ext (congrArg Prod.fst (f.injective same))
  have card : Nat.card k ≤ 2 :=
    (Nat.card_le_card_of_injective second inj).trans_eq (Nat.card_zmod 2)
  exact (MonoidHom.ker_eq_bot_iff _).mp (phS3SmallNormalIsTrivial inferInstance card)

private noncomputable def phS3ProjectionAut (f : MulAut PhW) : MulAut PhS3 :=
  MulEquiv.ofBijective (phS3Projection f)
    ⟨phS3ProjectionInjective f,Finite.injective_iff_surjective.mp (phS3ProjectionInjective f)⟩

private noncomputable def phS3GraphFunction (f : MulAut PhW) : PhS3 →* PhC2 :=
  (MonoidHom.snd _ _).comp (f.toMonoidHom.comp
    (placeFirst.comp (phS3ProjectionAut f).symm.toMonoidHom))

private theorem phS3FirstGraphFormula (f : MulAut PhW) (g : PhS3) :
    f (g,1) = (phS3ProjectionAut f g, phS3GraphFunction f (phS3ProjectionAut f g)) := by
  refine Prod.ext ?_ ?_
  · rfl
  change (f (g,1)).2 = (f (((phS3ProjectionAut f).symm) (phS3ProjectionAut f g),1)).2
  rw [MulEquiv.symm_apply_apply]

private theorem phS3NormalizedFormula (f : MulAut PhW) (g : PhS3) (c : PhC2) :
    f (g,c) = (phS3ProjectionAut f g, c*phS3GraphFunction f (phS3ProjectionAut f g)) := by
  calc
    f (g,c) = f (g,1)*f (1,c) := by rw [← map_mul]; simp
    _ = _ := by
      rw [phS3FirstGraphFormula,phS3PreservesSecond]
      apply Prod.ext
      · exact mul_one _
      · exact mul_comm _ _

private def phS3FactorAutomorphism (a : MulAut PhS3) : MulAut PhW :=
  MulEquiv.prodCongr a (MulEquiv.refl _)

theorem productHomsS3TimesC2OnlyThese (f : MulAut PhW) :
    ∃ a : MulAut PhS3, f=phS3FactorAutomorphism a ∨
      f=productHomsS3SignShear * phS3FactorAutomorphism a := by
  refine ⟨phS3ProjectionAut f,?_⟩
  rcases productHomsS3OnlyTrivialAndSign (phS3GraphFunction f) with h|h
  · left
    apply MulEquiv.ext
    rintro ⟨g,c⟩
    rw [phS3NormalizedFormula, h]
    exact Prod.ext rfl (mul_one _)
  · right
    apply MulEquiv.ext
    rintro ⟨g,c⟩
    rw [phS3NormalizedFormula, h]
    rfl

private theorem phS3ShearCommutes (a : MulAut PhS3) :
    productHomsS3SignShear * phS3FactorAutomorphism a =
      phS3FactorAutomorphism a * productHomsS3SignShear := by
  apply MulEquiv.ext
  rintro ⟨g,c⟩
  exact Prod.ext rfl (congrArg (c*·) (productHomsS3AutomorphismsKeepSign a g))

private def phS3ShearPart (c : PhC2) : MulAut PhW :=
  if c=1 then 1 else productHomsS3SignShear

private theorem phS3ShearPartOne : phS3ShearPart 1=1 := by simp [phS3ShearPart]

private theorem phS3ShearPartOther :
    phS3ShearPart (Multiplicative.ofAdd (1 : ZMod 2))=productHomsS3SignShear := by
  simp [phS3ShearPart, show (Multiplicative.ofAdd (1 : ZMod 2) : PhC2)≠1 by decide]

private theorem phS3ShearSquares : productHomsS3SignShear * productHomsS3SignShear=1 := by
  apply MulEquiv.ext
  intro x
  exact productHomsS3SignShear.left_inv x

private def phS3ShearAndFactor : (MulAut PhS3 × PhC2) →* MulAut PhW where
  toFun p := phS3ShearPart p.2 * phS3FactorAutomorphism p.1
  map_one' := by
    change phS3ShearPart 1 * phS3FactorAutomorphism 1=1
    rw [phS3ShearPartOne,one_mul]
    rfl
  map_mul' a b := by
    change phS3ShearPart (a.2*b.2) * phS3FactorAutomorphism (a.1*b.1) =
      (phS3ShearPart a.2 * phS3FactorAutomorphism a.1) * (phS3ShearPart b.2 * phS3FactorAutomorphism b.1)
    have factors : phS3FactorAutomorphism (a.1*b.1) =
        phS3FactorAutomorphism a.1 * phS3FactorAutomorphism b.1 := by
      apply MulEquiv.ext
      intro x
      rfl
    have swap : phS3FactorAutomorphism a.1 * phS3ShearPart b.2 =
        phS3ShearPart b.2 * phS3FactorAutomorphism a.1 := by
      rcases phS3twoCases b.2 with e|e
      · rw [e,phS3ShearPartOne,mul_one,one_mul]
      · rw [e,phS3ShearPartOther,phS3ShearCommutes]
    have shear : phS3ShearPart (a.2*b.2) = phS3ShearPart a.2 * phS3ShearPart b.2 := by
      rcases phS3twoCases a.2 with e|e <;> rcases phS3twoCases b.2 with h|h
      · simp [e,h,phS3ShearPartOne]
      · simp [e,h,phS3ShearPartOne]
      · simp [e,h,phS3ShearPartOne]
      · rw [e,h,show (Multiplicative.ofAdd (1 : ZMod 2) : PhC2)*Multiplicative.ofAdd 1=1 by decide,
          phS3ShearPartOne,phS3ShearPartOther,phS3ShearSquares]
    rw [shear,factors]
    calc
      _ = phS3ShearPart a.2 * (phS3ShearPart b.2 * phS3FactorAutomorphism a.1) *
          phS3FactorAutomorphism b.1 := by simp only [mul_assoc]
      _ = _ := by rw [← swap]; simp only [mul_assoc]

private theorem phS3ShearAndFactorFirst (p : MulAut PhS3 × PhC2) (g : PhS3) :
    (phS3ShearAndFactor p (g,1)).1=p.1 g := by
  rcases phS3twoCases p.2 with e|e
  · change ((phS3ShearPart p.2 * phS3FactorAutomorphism p.1) (g,1)).1=_
    rw [e,phS3ShearPartOne,one_mul]
    rfl
  · change ((phS3ShearPart p.2 * phS3FactorAutomorphism p.1) (g,1)).1=_
    rw [e,phS3ShearPartOther]
    rfl

noncomputable def productHomsS3TimesC2AutIso :
    (MulAut PhS3 × PhC2) ≃* MulAut PhW := by
  apply MulEquiv.ofBijective phS3ShearAndFactor
  constructor
  · intro a b eq
    have first : a.1=b.1 := by
      apply MulEquiv.ext
      intro g
      simpa only [phS3ShearAndFactorFirst] using congrArg (fun f : MulAut PhW => (f (g,1)).1) eq
    have second : a.2=b.2 := by
      have e : phS3ShearPart a.2 * phS3FactorAutomorphism a.1 =
          phS3ShearPart b.2 * phS3FactorAutomorphism a.1 := by
        change phS3ShearPart a.2 * phS3FactorAutomorphism a.1 =
          phS3ShearPart b.2 * phS3FactorAutomorphism b.1 at eq
        rwa [← first] at eq
      have eqShear := mul_right_cancel e
      have distinct : (1 : MulAut PhW) ≠ productHomsS3SignShear := by
        intro h
        have v := congrArg (fun f : MulAut PhW => (f (phS3a,1)).2) h
        exact (by decide : (1 : PhC2) ≠ (1 : PhC2)*productHomsS3Sign phS3a) v
      rcases phS3twoCases a.2 with e|e <;> rcases phS3twoCases b.2 with h|h
      · exact e.trans h.symm
      · rw [e,h,phS3ShearPartOne,phS3ShearPartOther] at eqShear
        exact False.elim (distinct eqShear)
      · rw [e,h,phS3ShearPartOne,phS3ShearPartOther] at eqShear
        exact False.elim (distinct eqShear.symm)
      · exact e.trans h.symm
    exact Prod.ext first second
  · intro f
    obtain ⟨a,exactForm⟩ := productHomsS3TimesC2OnlyThese f
    rcases exactForm with h|h
    · refine ⟨(a,1),?_⟩
      change phS3ShearPart 1 * phS3FactorAutomorphism a=f
      rw [phS3ShearPartOne,one_mul,h]
    · refine ⟨(a,Multiplicative.ofAdd 1),?_⟩
      change phS3ShearPart (Multiplicative.ofAdd 1) * phS3FactorAutomorphism a=f
      rw [phS3ShearPartOther,h]

noncomputable def productHomsS3TimesC2Automorphisms : MulAut PhW ≃* PhW :=
  productHomsS3TimesC2AutIso.symm.trans (MulEquiv.prodCongr automorphismsS3AllConjugations.symm (MulEquiv.refl _))

theorem productHomsS3TimesC2AutOrder : Nat.card (MulAut PhW)=12 :=
  (Nat.card_congr productHomsS3TimesC2Automorphisms.toEquiv).trans
    ((Nat.card_prod _ _).trans (congrArg₂ (·*·) phS3card (Nat.card_zmod 2)))

end NamedS3Example

end

section

section NamedLinearExamples

open Arche.Lessons.Homomorphisms.Automorphisms

private def phNamedAdditiveToLinear (p d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod p)) ≃* ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) where
  toFun f :=
    let add : (Fin d → ZMod p) ≃+ (Fin d → ZMod p) := f.toAdditive
    { add with map_smul' := ZMod.map_smul add.toAddMonoidHom }
  invFun f := f.toAddEquiv.toMultiplicative
  left_inv _ := MulEquiv.ext fun _ => rfl
  right_inv _ := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

private def phNamedLinearToMatrix (p d : ℕ) :
    ((Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
  ((Matrix.GeneralLinearGroup.toLin).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).symm

def productHomsNamedAutMatrix (p d : ℕ) :
    MulAut (Multiplicative (Fin d → ZMod p)) ≃* Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
  (phNamedAdditiveToLinear p d).trans (phNamedLinearToMatrix p d)

theorem productHomsNamedGeneralLinearOrders :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))=6 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))=48 ∧
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2))=168 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  constructor
  · rw [Matrix.card_GL_field, ZMod.card]
    decide
  · constructor
    · rw [Matrix.card_GL_field, ZMod.card]
      decide
    · rw [Matrix.card_GL_field, ZMod.card]
      decide

theorem productHomsNamedElementaryAutCounts :
    Nat.card (MulAut (Multiplicative (Fin 2 → ZMod 2)))=6 ∧
    Nat.card (MulAut (Multiplicative (Fin 2 → ZMod 3)))=48 ∧
    Nat.card (MulAut (Multiplicative (Fin 3 → ZMod 2)))=168 := by
  rcases productHomsNamedGeneralLinearOrders with ⟨a,b,c⟩
  exact ⟨(Nat.card_congr (productHomsNamedAutMatrix 2 2).toEquiv).trans a,
    (Nat.card_congr (productHomsNamedAutMatrix 3 2).toEquiv).trans b,
    (Nat.card_congr (productHomsNamedAutMatrix 2 3).toEquiv).trans c⟩

noncomputable def productHomsNamedKleinToS3 :
    MulAut (ProductHomsC 2 × ProductHomsC 2) ≃* Equiv.Perm (Fin 3) :=
  (MulAut.congr (MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).symm).trans automorphismsV4ByLinearCount

private abbrev phNamedTernaryPlane := ZMod 3 × ZMod 3
private def phNamedNonlinearSwap : Equiv.Perm phNamedTernaryPlane :=
  Equiv.swap (1,0) (2,0)

theorem productHomsNamedZeroFixingPermutationFails :
    phNamedNonlinearSwap 0=0 ∧
    phNamedNonlinearSwap (1,0)+phNamedNonlinearSwap (0,1)=(2,1) ∧
    phNamedNonlinearSwap ((1,0)+(0,1))=(1,1) ∧
    ¬ ∃ f : phNamedTernaryPlane →+ phNamedTernaryPlane, ∀ x, f x=phNamedNonlinearSwap x := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨f,h⟩
  have eq := f.map_add (1,0) (0,1)
  rw [h,h,h] at eq
  exact (by decide : phNamedNonlinearSwap ((1,0)+(0,1)) ≠
    phNamedNonlinearSwap (1,0)+phNamedNonlinearSwap (0,1)) eq

private abbrev PhV3 := ZMod 3 × ZMod 3
private abbrev PhLin3 := PhV3 ≃ₗ[ZMod 3] PhV3
private def phLineV (i : Fin 4) : PhV3 := ![(1,0),(0,1),(1,1),(1,2)] i

private theorem phZModThreeScalar {H : AddSubgroup PhV3} {v : PhV3}
    (hv : v∈H) (a : ZMod 3) : a • v∈H := by
  have cases : a=0 ∨ a=1 ∨ a=2 :=
    (by decide : ∀ a : ZMod 3, a=0 ∨ a=1 ∨ a=2) a
  rcases cases with a0|a1|a2
  · rw [a0,zero_smul]; exact H.zero_mem
  · rw [a1,one_smul]; exact hv
  · rw [a2,two_smul]; exact H.add_mem hv hv

def productHomsNamedTernaryLine (i : Fin 4) : AddSubgroup PhV3 where
  carrier := {x | ∃ a : ZMod 3, a • phLineV i=x}
  zero_mem' := ⟨0,zero_smul _ _⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,add_smul a b _⟩
  neg_mem' := by
    rintro _ ⟨a,rfl⟩
    exact ⟨-a,neg_smul a _⟩

private theorem phTernaryLineGen (i : Fin 4) : phLineV i ∈ productHomsNamedTernaryLine i :=
  ⟨1,one_smul _ _⟩

private theorem phTernaryLineCard (i : Fin 4) : Nat.card (productHomsNamedTernaryLine i)=3 := by
  let map (a : ZMod 3) : productHomsNamedTernaryLine i := ⟨a • phLineV i,a,rfl⟩
  have inj : Function.Injective map := by
    intro a b h
    exact (by decide : ∀ i : Fin 4, ∀ a b : ZMod 3, a • phLineV i=b • phLineV i → a=b)
      i a b (congrArg Subtype.val h)
  have onto : Function.Surjective map := by
    rintro ⟨x,a,h⟩
    exact ⟨a,Subtype.ext h⟩
  exact (Nat.card_congr (Equiv.ofBijective map ⟨inj,onto⟩)).symm.trans (Nat.card_zmod 3)

private theorem phTernaryLineNamesDistinct (i j : Fin 4)
    (h : productHomsNamedTernaryLine i=productHomsNamedTernaryLine j) : i=j := by
  have mem : phLineV i ∈ productHomsNamedTernaryLine j := h ▸ phTernaryLineGen i
  exact (by decide : ∀ i j : Fin 4, (∃ a : ZMod 3, a • phLineV j=phLineV i) → i=j) i j mem

private theorem phTernaryLineClassification (H : AddSubgroup PhV3) (card : Nat.card H=3) :
    ∃ i : Fin 4, H=productHomsNamedTernaryLine i := by
  have nz : ∃ v ∈ H, v≠0 := by
    by_contra! h
    have e : H=⊥ := le_bot_iff.mp (fun x hx => AddSubgroup.mem_bot.mpr (h x hx))
    rw [e,AddSubgroup.card_bot] at card
    omega
  obtain ⟨v,hv,nv⟩ := nz
  have names : ∃ i : Fin 4, ∃ a : ZMod 3, a • v=phLineV i :=
    (by decide : ∀ v : PhV3, v≠0 → ∃ i : Fin 4, ∃ a : ZMod 3, a • v=phLineV i) v nv
  obtain ⟨i,a,ha⟩ := names
  have gen : phLineV i∈H := ha ▸ phZModThreeScalar hv a
  have below : productHomsNamedTernaryLine i ≤ H := by
    rintro x ⟨b,rfl⟩
    exact phZModThreeScalar gen b
  refine ⟨i,(AddSubgroup.eq_of_le_of_card_ge below ?_).symm⟩
  rw [card,phTernaryLineCard]

private abbrev PhAllLines := {H : AddSubgroup PhV3 // Nat.card H=3}
private noncomputable def phTernaryLineLabels : Fin 4 ≃ PhAllLines :=
  Equiv.ofBijective (fun i => ⟨productHomsNamedTernaryLine i,phTernaryLineCard i⟩)
    ⟨fun i j h => phTernaryLineNamesDistinct i j (congrArg Subtype.val h),
     fun H => by obtain ⟨i,e⟩ := phTernaryLineClassification H.val H.property
                 exact ⟨i,Subtype.ext e.symm⟩⟩

theorem productHomsNamedFourTernaryLines : Nat.card PhAllLines=4 :=
  (Nat.card_congr phTernaryLineLabels).symm.trans (Nat.card_fin 4)

private def phLinActionOne (f : PhLin3) (H : PhAllLines) : PhAllLines :=
  ⟨H.val.map f.toLinearMap.toAddMonoidHom,
    (Nat.card_congr
      (H.val.equivMapOfInjective f.toLinearMap.toAddMonoidHom f.injective).toEquiv).symm.trans
      H.property⟩

private noncomputable def phLinAction : PhLin3 →* Equiv.Perm PhAllLines where
  toFun f :=
    { toFun := phLinActionOne f
      invFun := phLinActionOne f.symm
      left_inv := fun H => Subtype.ext (by
        change (H.val.map f.toLinearMap.toAddMonoidHom).map f.symm.toLinearMap.toAddMonoidHom=_
        rw [AddSubgroup.map_map]
        have id : f.symm.toLinearMap.toAddMonoidHom.comp f.toLinearMap.toAddMonoidHom = AddMonoidHom.id PhV3 :=
          AddMonoidHom.ext f.symm_apply_apply
        rw [id,AddSubgroup.map_id])
      right_inv := fun H => Subtype.ext (by
        change (H.val.map f.symm.toLinearMap.toAddMonoidHom).map f.toLinearMap.toAddMonoidHom=_
        rw [AddSubgroup.map_map]
        have id : f.toLinearMap.toAddMonoidHom.comp f.symm.toLinearMap.toAddMonoidHom = AddMonoidHom.id PhV3 :=
          AddMonoidHom.ext f.apply_symm_apply
        rw [id,AddSubgroup.map_id]) }
  map_one' := Equiv.ext fun H => Subtype.ext (AddSubgroup.map_id H.val)
  map_mul' f g := Equiv.ext fun H => Subtype.ext
    (by change H.val.map (f.toLinearMap.toAddMonoidHom.comp g.toLinearMap.toAddMonoidHom) =
         (H.val.map g.toLinearMap.toAddMonoidHom).map f.toLinearMap.toAddMonoidHom
        rw [AddSubgroup.map_map])

private theorem phLinFixedScalar (f : PhLin3) (fixed : phLinAction f=1) (i : Fin 4) :
    ∃ a : ZMod 3, a • phLineV i=f (phLineV i) := by
  let H : PhAllLines := ⟨productHomsNamedTernaryLine i,phTernaryLineCard i⟩
  have e : H.val.map f.toLinearMap.toAddMonoidHom=H.val :=
    congrArg (fun p : Equiv.Perm PhAllLines => (p H).val) fixed
  have mem : f (phLineV i) ∈ H.val.map f.toLinearMap.toAddMonoidHom :=
    AddSubgroup.mem_map.mpr ⟨phLineV i,phTernaryLineGen i,rfl⟩
  rw [e] at mem
  exact mem

private def phLinNegate : PhLin3 :=
  LinearEquiv.neg _

private theorem phLinKerIdentityOrNegation (f : PhLin3) :
    phLinAction f=1 ↔ f=1 ∨ f=phLinNegate := by
  constructor
  · intro h
    obtain ⟨a,h0⟩ := phLinFixedScalar f h 0
    obtain ⟨b,h1⟩ := phLinFixedScalar f h 1
    obtain ⟨c,h2⟩ := phLinFixedScalar f h 2
    have ha : (a,0)=f (1,0) := by
      simpa [show phLineV 0=(1,0) from rfl] using h0
    have hb : (0,b)=f (0,1) := by
      simpa [show phLineV 1=(0,1) from rfl] using h1
    have hc : (c,c)=f (1,1) := by
      simpa [show phLineV 2=(1,1) from rfl] using h2
    have add := f.map_add ((1,0) : PhV3) (0,1)
    change f (1,1)=f (1,0)+f (0,1) at add
    rw [← ha,← hb,← hc] at add
    have av : c=a := by simpa using congrArg Prod.fst add
    have bv : c=b := by simpa using congrArg Prod.snd add
    have aNe : a≠0 := by
      intro za
      rw [za] at ha
      exact (by decide : ((1,0) : PhV3)≠0) (f.injective (ha.symm.trans f.map_zero.symm))
    have eval (q : PhV3) : f q=a • q := by
      obtain ⟨s,t⟩ := q
      have form : ((s,t) : PhV3) = s • (1,0) + t • (0,1) := by simp
      calc
        f (s,t) = f (s • (1,0) + t • (0,1)) := congrArg f form
        _ = a • (s,t) := by
          rw [map_add, f.map_smul, f.map_smul, ← ha, ← hb, ← av, ← bv]
          apply Prod.ext <;> simp [mul_comm]
    have ca : a=1 ∨ a=2 := (by decide : ∀ a : ZMod 3, a≠0 → a=1 ∨ a=2) a aNe
    rcases ca with e|e
    · left
      apply LinearEquiv.ext
      intro q
      change f q=q
      simpa only [e,one_smul] using eval q
    · right
      apply LinearEquiv.ext
      intro q
      rw [eval,e]
      exact (by decide : ∀ q : PhV3, (2 : ZMod 3) • q = phLinNegate q) q
  · rintro (rfl|rfl)
    · exact phLinAction.map_one
    · apply Equiv.ext
      intro H
      apply Subtype.ext
      change H.val.map phLinNegate.toLinearMap.toAddMonoidHom = H.val
      ext q
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact H.val.neg_mem hx
      · intro h
        exact ⟨-q,H.val.neg_mem h,neg_neg q⟩

private theorem phLinKernelCard : Nat.card phLinAction.ker=2 := by
  have ne : (1 : PhLin3)≠phLinNegate :=
    fun e => (by decide : ((1,0) : PhV3) ≠ -(1,0))
      (congrArg (fun f : PhLin3 => f (1,0)) e)
  let f (i : Fin 2) : phLinAction.ker :=
    if i=0 then ⟨1,phLinAction.map_one⟩ else
      ⟨phLinNegate,(phLinKerIdentityOrNegation _).mpr (Or.inr rfl)⟩
  have choices : ∀ i : Fin 2, i=0 ∨ i=1 := by decide
  have inj : Function.Injective f := by
    intro i j h
    rcases choices i with rfl|rfl <;> rcases choices j with rfl|rfl
    · rfl
    · exact False.elim (ne (congrArg Subtype.val h))
    · exact False.elim (ne (congrArg Subtype.val h).symm)
    · rfl
  have surj : Function.Surjective f := by
    rintro ⟨g,hg⟩
    rcases (phLinKerIdentityOrNegation g).mp hg with h|h
    · exact ⟨0,Subtype.ext h.symm⟩
    · exact ⟨1,Subtype.ext h.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans (Nat.card_fin 2)

private def phPlanePiEquiv : PhV3 ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) where
  toFun p := ![p.1,p.2]
  invFun f := (f 0,f 1)
  left_inv _ := rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

private def phLinToGL : PhLin3 ≃* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
  ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 3) PhV3).symm.trans
    (LinearMap.GeneralLinearGroup.congrLinearEquiv phPlanePiEquiv)).trans
    Matrix.GeneralLinearGroup.toLin.symm

private theorem phLinActionSurjective : Function.Surjective phLinAction := by
  have card : Nat.card PhLin3=48 :=
    (Nat.card_congr phLinToGL.toEquiv).trans productHomsNamedGeneralLinearOrders.2.1
  have size := Subgroup.card_mul_index phLinAction.ker
  rw [phLinKernelCard, card] at size
  have target : Nat.card (Equiv.Perm PhAllLines)=24 :=
    (Nat.card_congr phTernaryLineLabels.symm.permCongrHom.toEquiv).trans
      (Nat.card_eq_fintype_card.trans (by decide))
  have rangeCard : Nat.card phLinAction.range=phLinAction.ker.index :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange phLinAction).symm.toEquiv
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  rw [rangeCard,target]
  omega

noncomputable def productHomsExercise16Action :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* Equiv.Perm (Fin 4) :=
  phTernaryLineLabels.symm.permCongrHom.toMonoidHom.comp
    (phLinAction.comp phLinToGL.symm.toMonoidHom)

theorem productHomsExercise16ActionKernelAndImage :
    (∀ M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3),
      productHomsExercise16Action M=1 ↔ phLinToGL.symm M=1 ∨ phLinToGL.symm M=phLinNegate) ∧
    Function.Surjective productHomsExercise16Action := by
  refine ⟨?_, phTernaryLineLabels.symm.permCongrHom.surjective.comp
    (phLinActionSurjective.comp phLinToGL.symm.surjective)⟩
  intro M
  rw [← phLinKerIdentityOrNegation]
  exact ⟨fun h => phTernaryLineLabels.symm.permCongrHom.injective
    (h.trans phTernaryLineLabels.symm.permCongrHom.map_one.symm),
    fun h => (congrArg phTernaryLineLabels.symm.permCongrHom h).trans
      phTernaryLineLabels.symm.permCongrHom.map_one⟩

noncomputable def productHomsExercise16ProjectiveQuotient :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) ⧸ productHomsExercise16Action.ker ≃*
      Equiv.Perm (Fin 4) :=
  QuotientGroup.quotientKerEquivOfSurjective productHomsExercise16Action
    productHomsExercise16ActionKernelAndImage.2

end NamedLinearExamples

end

section

section NamedHomCountsAndFalseNeighbours

open Arche.Lessons.Homomorphisms.Automorphisms
open Arche.Lessons.Homomorphisms.MapsFromCyclic (cyclicHomCountByUniqueSubgroup)
open Arche.Lessons.Products.DirectProduct
  (IntegerSequences prependIntegerSequence prependIntegerSequence_head prependIntegerSequence_tail
    prependIntegerSequence_inverse exercise16IntegerAndTrivialCancellation)

private def phNamedCyclicGenerator (m : ℕ) : ProductHomsC m := Multiplicative.ofAdd 1

private theorem phNamedGeneratorOrder (m : ℕ) :
    orderOf (phNamedCyclicGenerator m)=m :=
  (orderOf_ofAdd_eq_addOrderOf _).trans (ZMod.addOrderOf_one m)

private theorem phNamedGeneratorZpowers (m : ℕ) [NeZero m] :
    Subgroup.zpowers (phNamedCyclicGenerator m)=⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers,phNamedGeneratorOrder]
  exact (Nat.card_zmod m).symm

private def phNamedHomProductComm {A B C : Type*} [Group A] [Group B] [CommGroup C] :
    (A × B →* C) ≃ (A →* C) × (B →* C) where
  toFun f := (f.comp (MonoidHom.inl _ _),f.comp (MonoidHom.inr _ _))
  invFun f := f.1.coprod f.2
  left_inv f := MonoidHom.coprod_unique f
  right_inv _ := Prod.ext (MonoidHom.coprod_comp_inl _ _) (MonoidHom.coprod_comp_inr _ _)

theorem productHomsNamedCyclicProductHomCount (m n k : ℕ) [NeZero m] [NeZero n] [NeZero k] :
    Nat.card (ProductHomsC m × ProductHomsC n →* ProductHomsC k) =
      Nat.gcd m k * Nat.gcd n k := by
  have cyc (a : ℕ) [NeZero a] :
      Nat.card (ProductHomsC a →* ProductHomsC k) = Nat.gcd a k := by
    have e := cyclicHomCountByUniqueSubgroup (H := ProductHomsC k)
      (phNamedCyclicGenerator a) (phNamedGeneratorZpowers a)
    rwa [phNamedGeneratorOrder, show Nat.card (ProductHomsC k)=k from Nat.card_zmod k] at e
  rw [Nat.card_congr phNamedHomProductComm,Nat.card_prod,cyc m,cyc n]

theorem productHomsNamedCyclicConcreteCount :
    Nat.card (ProductHomsC 4 × ProductHomsC 6 →* ProductHomsC 8)=8 :=
  (productHomsNamedCyclicProductHomCount 4 6 8).trans (by decide)

theorem productHomsNamedSignEvenTripleRoots :
    ∀ x : PhS3, x^3=1 ↔ productHomsS3Sign x=1 := by decide

private def phNamedC3S3AllPairs :
    {u : PhS3 × PhS3 // u.1^3=1 ∧ u.2^3=1 ∧ u.1*u.2=u.2*u.1} ≃
      {x : PhS3 // x^3=1} × {x : PhS3 // x^3=1} where
  toFun u := (⟨u.val.1,u.property.1⟩,⟨u.val.2,u.property.2.1⟩)
  invFun u := ⟨(u.1.val,u.2.val),u.1.property,u.2.property,
    (by decide : ∀ a b : PhS3, productHomsS3Sign a=1 → productHomsS3Sign b=1 → a*b=b*a) _ _
      ((productHomsNamedSignEvenTripleRoots u.1.val).mp u.1.property)
      ((productHomsNamedSignEvenTripleRoots u.2.val).mp u.2.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem productHomsNamedTwoAndThreeProductsIntoS3 :
    Nat.card (ProductHomsC 2 × ProductHomsC 2 →* PhS3)=10 ∧
    Nat.card (ProductHomsC 3 × ProductHomsC 3 →* PhS3)=9 := by
  refine ⟨productHomsEx02KleinToS3Count,?_⟩
  have rootCount : Nat.card {x : PhS3 // x^3=1}=3 :=
    Nat.card_eq_fintype_card.trans (by decide)
  rw [Nat.card_congr (productHomsEx02ProductMapsByCommutingImages 3 3 PhS3)]
  change Nat.card {u : PhS3 × PhS3 // u.1^3=1 ∧ u.2^3=1 ∧ u.1*u.2=u.2*u.1}=9
  rw [Nat.card_congr phNamedC3S3AllPairs,Nat.card_prod,rootCount]

theorem productHomsNamedTwoTranspositionsCannotExtend :
    automorphismsS3t12*automorphismsS3t13=automorphismsS3cycle⁻¹ ∧
    automorphismsS3t13*automorphismsS3t12=automorphismsS3cycle ∧
    (¬ ∃ f : ProductHomsC 2 × ProductHomsC 2 →* PhS3,
      f (phNamedCyclicGenerator 2,1)=automorphismsS3t12 ∧
      f (1,phNamedCyclicGenerator 2)=automorphismsS3t13) := by
  obtain ⟨left,right⟩ := productHomsEx02DisplayedTranspositions _ _ rfl rfl
  refine ⟨left,right,?_⟩
  rintro ⟨f,ha,hb⟩
  have orderTwo : (phNamedCyclicGenerator 2,phNamedCyclicGenerator 2)^2 =
      (1 : ProductHomsC 2 × ProductHomsC 2) := by decide
  have mul := f.map_mul (phNamedCyclicGenerator 2,1) (1,phNamedCyclicGenerator 2)
  change f (phNamedCyclicGenerator 2,phNamedCyclicGenerator 2)=_ at mul
  rw [ha,hb,left] at mul
  have h : (automorphismsS3cycle⁻¹)^2=1 := by
    rw [← mul,← map_pow,orderTwo,map_one]
  exact (by decide : (automorphismsS3cycle⁻¹)^2≠1) h

theorem productHomsNamedInfiniteCancellationCounterexample :
    Nonempty (ℤ × IntegerSequences ≃+ PUnit × IntegerSequences) ∧ ¬ Nonempty (ℤ ≃+ PUnit) :=
  exercise16IntegerAndTrivialCancellation

private theorem phNamedTorsionFreeSequence {n : ℕ} (hn : 0<n) (s : IntegerSequences) :
    n • s=0 → s=0 := by
  intro h
  ext i
  have eq := congrArg (fun s : IntegerSequences => s i) h
  change n • s i=0 at eq
  have hnInt : (n : ℤ)≠0 := by exact_mod_cast hn.ne'
  exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using eq)).resolve_left hnInt

theorem productHomsNamedInfiniteHomCounts {L : Type*} [AddGroup L] [Finite L] :
    Nat.card (L →+ ℤ)=1 ∧ Nat.card (L →+ IntegerSequences)=1 ∧ Nat.card (L →+ PUnit)=1 := by
  have kill (x : L) : Nat.card L • x=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  have intZero (f : L →+ ℤ) : f=0 := by
    ext x
    have eq : Nat.card L • f x=0 := by rw [← map_nsmul,kill,map_zero]
    have hn : (Nat.card L : ℤ)≠0 := by exact_mod_cast Nat.card_pos.ne'
    exact (mul_eq_zero.mp (by simpa only [nsmul_eq_mul] using eq)).resolve_left hn
  have seqZero (f : L →+ IntegerSequences) : f=0 := by
    apply AddMonoidHom.ext
    intro x
    change f x=0
    apply phNamedTorsionFreeSequence (n:=Nat.card L) Nat.card_pos
    rw [← map_nsmul,kill,map_zero]
  refine ⟨Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => (intZero f).trans (intZero g).symm⟩,⟨0⟩⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => (seqZero f).trans (seqZero g).symm⟩,⟨0⟩⟩,
    Nat.card_eq_one_iff_unique.mpr ⟨?_,⟨0⟩⟩⟩
  exact ⟨fun f g => AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩

def productHomsNamedZeroPrefix (n : ℕ) : AddSubgroup IntegerSequences where
  carrier := {s | ∀ i<n, s i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; exact (congrArg₂ (·+·) (hx i hi) (hy i hi)).trans (zero_add _)
  neg_mem' := by intro x hx i hi; exact (congrArg Neg.neg (hx i hi)).trans neg_zero

theorem productHomsNamedInfiniteDescendingChain (n : ℕ) :
    productHomsNamedZeroPrefix (n+1) < productHomsNamedZeroPrefix n := by
  apply lt_of_le_not_ge
  · intro x hx i hi
    exact hx i (by omega)
  · intro h
    let x : IntegerSequences := Finsupp.single n 1
    have good : x ∈ productHomsNamedZeroPrefix n := by
      intro i hi
      exact Finsupp.single_eq_of_ne (by omega)
    have impossible := h good n (Nat.lt_succ_self _)
    change x n=0 at impossible
    exact (by decide : (1 : ℤ)≠0) ((Finsupp.single_eq_same).symm.trans impossible)

end NamedHomCountsAndFalseNeighbours

end

section

section NamedCyclicFourTimesTwo

private abbrev PhNamed42 := ProductHomsC4TimesC2

theorem productHomsNamedC4C2EndomorphismCount :
    Nat.card (PhNamed42 →* PhNamed42)=32 := by
  rw [Nat.card_congr (productHomsEx02ProductMapsByCommutingImages 4 2 PhNamed42)]
  change Nat.card {u : PhNamed42 × PhNamed42 // u.1^4=1 ∧ u.2^2=1 ∧ u.1*u.2=u.2*u.1}=32
  exact Nat.card_eq_fintype_card.trans (by decide)

theorem productHomsNamedC4C2AutomorphismEntryCriterion (f : PhNamed42 →* PhNamed42) :
    Function.Bijective f ↔
      ((f phEx42a).1.toAdd=1 ∨ (f phEx42a).1.toAdd=3) ∧ (f phEx42b).2.toAdd=1 := by
  have two : (f phEx42b)^2=1 := by
    rw [← map_pow,show phEx42b^2=1 by decide,map_one]
  constructor
  · intro bij
    let a := MulEquiv.ofBijective f bij
    have first := phEx42AutFirst a
    have second := phEx42AutSecond a
    exact ⟨(by decide : ∀ x : PhNamed42, x^2≠1 → x.1.toAdd=1 ∨ x.1.toAdd=3) _ first,
      (by decide : ∀ y : PhNamed42, y=phEx42b ∨ y=phEx42diag → y.2.toAdd=1) _ second⟩
  · rintro ⟨first,second⟩
    have xgood : (f phEx42a)^2≠1 :=
      (by decide : ∀ x : PhNamed42, x.1.toAdd=1 ∨ x.1.toAdd=3 → x^2≠1) _ first
    have ygood : f phEx42b=phEx42b ∨ f phEx42b=phEx42diag :=
      (by decide : ∀ y : PhNamed42, y^2=1 → y.2.toAdd=1 → y=phEx42b ∨ y=phEx42diag) _ two second
    let x : phEx42FirstCandidates := ⟨f phEx42a,xgood⟩
    let y : phEx42SecondCandidates := ⟨f phEx42b,ygood⟩
    have same : phEx42Candidate x y = f :=
      phExProductMapByCyclicGenerators 4 2 _ _ (phEx42CandidateGenerators x y).1
        (phEx42CandidateGenerators x y).2
    exact (Finite.surjective_iff_bijective).mp (same ▸ phEx42CandidateOntoByLagrange x y)

private def phNamed42Entries (f : MulAut PhNamed42) : ZMod 4 × ZMod 4 × ZMod 2 :=
  ((f phEx42a).1.toAdd, (f phEx42b).1.toAdd, (f phEx42a).2.toAdd)

private theorem phNamed42AutApply (f : MulAut PhNamed42) (p : PhNamed42) :
    f p = (Multiplicative.ofAdd
      ((phNamed42Entries f).1 * p.1.toAdd + (phNamed42Entries f).2.1 * (p.2.toAdd.val : ZMod 4)),
      Multiplicative.ofAdd ((phNamed42Entries f).2.2 * (p.1.toAdd.val : ZMod 2) + p.2.toAdd)) := by
  let e : (ZMod 4 × ZMod 2) ≃+ ZMod 4 × ZMod 2 :=
    (((MulEquiv.prodMultiplicative (ZMod 4) (ZMod 2)).trans f).trans
      (MulEquiv.prodMultiplicative (ZMod 4) (ZMod 2)).symm).toAdditive
  have calcEq := productHomsPairByGenerators e.toAddMonoidHom p.1.toAdd p.2.toAdd
  have second : (f phEx42b).2.toAdd=1 :=
    ((productHomsNamedC4C2AutomorphismEntryCriterion f.toMonoidHom).mp f.bijective).2
  have want := congrArg (fun z : ZMod 4 × ZMod 2 =>
    (Multiplicative.ofAdd z.1,Multiplicative.ofAdd z.2)) calcEq
  change f p = (Multiplicative.ofAdd
    (p.1.toAdd.val • (f phEx42a).1.toAdd + p.2.toAdd.val • (f phEx42b).1.toAdd),
    Multiplicative.ofAdd
    (p.1.toAdd.val • (f phEx42a).2.toAdd + p.2.toAdd.val • (f phEx42b).2.toAdd)) at want
  simpa only [phNamed42Entries, nsmul_eq_mul, ZMod.natCast_zmod_val, second, mul_one, one_mul, mul_comm] using want

private def phNamed42Value (u : ZMod 4 × ZMod 4 × ZMod 2) (p : PhNamed42) : PhNamed42 :=
  (Multiplicative.ofAdd (u.1*p.1.toAdd+u.2.1*(p.2.toAdd.val : ZMod 4)),
    Multiplicative.ofAdd (u.2.2*(p.1.toAdd.val : ZMod 2)+p.2.toAdd))

private theorem phNamed42OrderTwoIff (f : MulAut PhNamed42) :
    orderOf f=2 ↔ (f*f=1 ∧ f≠1) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [orderOf_eq_prime_iff,pow_two]

theorem productHomsNamedC4C2FiveInvolutions (f : MulAut PhNamed42) :
    orderOf f=2 ↔ phNamed42Entries f ∈
      ([(1,0,1),(1,2,0),(3,0,0),(3,0,1),(3,2,0)] : List (ZMod 4 × ZMod 4 × ZMod 2)) := by
  have inside (u : ZMod 4 × ZMod 4 × ZMod 2) :
      u.1=1 ∨ u.1=3 → u.2.1=0 ∨ u.2.1=2 →
      ((∀ p : PhNamed42, phNamed42Value u (phNamed42Value u p)=p) ∧
        (∃ p : PhNamed42, phNamed42Value u p≠p) ↔
          u ∈ ([(1,0,1),(1,2,0),(3,0,0),(3,0,1),(3,2,0)] :
            List (ZMod 4 × ZMod 4 × ZMod 2))) :=
    (by decide : ∀ u : ZMod 4 × ZMod 4 × ZMod 2,
      u.1=1 ∨ u.1=3 → u.2.1=0 ∨ u.2.1=2 →
        ((∀ p : PhNamed42, phNamed42Value u (phNamed42Value u p)=p) ∧
          (∃ p : PhNamed42, phNamed42Value u p≠p) ↔
            u ∈ ([(1,0,1),(1,2,0),(3,0,0),(3,0,1),(3,2,0)] :
              List (ZMod 4 × ZMod 4 × ZMod 2)))) u
  have formula (p : PhNamed42) : f p=phNamed42Value (phNamed42Entries f) p := phNamed42AutApply f p
  have x := ((productHomsNamedC4C2AutomorphismEntryCriterion f.toMonoidHom).mp f.bijective).1
  have y := phEx42AutSecond f
  have b : (phNamed42Entries f).2.1=0 ∨ (phNamed42Entries f).2.1=2 :=
    (by decide : ∀ y : PhNamed42, y=phEx42b ∨ y=phEx42diag → y.1.toAdd=0 ∨ y.1.toAdd=2) _ y
  rw [phNamed42OrderTwoIff,← inside _ x b]
  constructor
  · rintro ⟨sq,ne⟩
    refine ⟨?_,?_⟩
    · intro p
      rw [← formula, ← formula]
      exact congrArg (fun g : MulAut PhNamed42 => g p) sq
    · by_contra! h
      exact ne (MulEquiv.ext fun p => (formula p).trans (h p))
  · rintro ⟨sq,⟨p,hp⟩⟩
    refine ⟨MulEquiv.ext (fun v => ?_), fun e => hp ((formula p).symm.trans ?_)⟩
    · change f (f v)=v
      rw [formula,formula]
      exact sq v
    · exact congrArg (fun g : MulAut PhNamed42 => g p) e

end NamedCyclicFourTimesTwo

end

section

section Exercise12CountingGeneratedPairs

private def phResidueByMultiple {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n]
    (x : A) (kill : n • x=0) : ZMod n →+ A where
  toFun p := p.val • x
  map_zero' := by simp
  map_add' a b := by
    change (a+b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, ← add_nsmul]
    conv_rhs => rw [← Nat.mod_add_div (a.val+b.val) n]
    rw [add_nsmul, mul_nsmul, kill, nsmul_zero, add_zero]

private def phPairFromImages {A : Type*} [AddCommGroup A] {m n : ℕ} [NeZero m] [NeZero n]
    (x y : A) (hx : m • x=0) (hy : n • y=0) : ZMod m × ZMod n →+ A :=
  (phResidueByMultiple x hx).coprod (phResidueByMultiple y hy)

private theorem phPairFromImagesOnGenerators {A : Type*} [AddCommGroup A] {m n : ℕ}
    [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n) (x y : A) (hx : m • x=0) (hy : n • y=0) :
    phPairFromImages x y hx hy (1,0)=x ∧ phPairFromImages x y hx hy (0,1)=y := by
  let : Fact (1 < m) := ⟨hm⟩
  let : Fact (1 < n) := ⟨hn⟩
  constructor
  · change (1 : ZMod m).val • x + (0 : ZMod n).val • y=x
    rw [ZMod.val_one m,ZMod.val_zero,one_nsmul,zero_nsmul,add_zero]
  · change (0 : ZMod m).val • x + (1 : ZMod n).val • y=y
    rw [ZMod.val_one n,ZMod.val_zero,one_nsmul,zero_nsmul,zero_add]

private abbrev PhV44 := ZMod 4 × ZMod 4
private abbrev PhV22 := ZMod 2 × ZMod 2
private def phEx12ModTwoOne : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
private def phEx12ModTwo : PhV44 →+ PhV22 :=
  (phEx12ModTwoOne.comp (AddMonoidHom.fst _ _)).prod
    (phEx12ModTwoOne.comp (AddMonoidHom.snd _ _))

private theorem phEx12ModTwoImageTwoG (x : PhV44) :
    phEx12ModTwo x=0 ↔ ∃ y : PhV44, (2 : ℕ) • y=x :=
  (by decide : ∀ x : PhV44, phEx12ModTwo x=0 ↔ ∃ y : PhV44, (2 : ℕ) • y=x) x

private theorem phEx12Lifts (x : PhV22) :
    Nat.card {y : PhV44 // phEx12ModTwo y=x}=4 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide : ∀ x : PhV22, Fintype.card {y : PhV44 // phEx12ModTwo y=x}=4) x

private theorem phEx12All44Killed (x : PhV44) : 4 • x=0 :=
  (by decide : ∀ x : PhV44, 4 • x=0) x

private def phEx12F44 (x y : PhV44) : PhV44 →+ PhV44 :=
  phPairFromImages x y (phEx12All44Killed x) (phEx12All44Killed y)

private theorem phEx12F44ImageGenerators (x y : PhV44) :
    phEx12F44 x y (1,0)=x ∧ phEx12F44 x y (0,1)=y :=
  phPairFromImagesOnGenerators (by decide) (by decide) _ _ _ _

private theorem phEx12ReduceFormula (x y p : PhV44) :
    phEx12ModTwo (phEx12F44 x y p) =
      productHomsPlaneMap (phEx12ModTwo x) (phEx12ModTwo y) (phEx12ModTwo p) :=
  (by decide : ∀ x y p : PhV44, phEx12ModTwo (phEx12F44 x y p) =
      productHomsPlaneMap (phEx12ModTwo x) (phEx12ModTwo y) (phEx12ModTwo p)) x y p

private theorem phEx12ReductionIsOnto : Function.Surjective phEx12ModTwo := by decide

private theorem phEx12ModuloTwoCriterion (x y : PhV44) :
    Function.Bijective (phEx12F44 x y) ↔
      Function.Bijective (productHomsPlaneMap (phEx12ModTwo x) (phEx12ModTwo y)) := by
  constructor
  · intro h
    have onto : Function.Surjective (productHomsPlaneMap (phEx12ModTwo x) (phEx12ModTwo y)) := by
      intro q
      obtain ⟨v,hv⟩ := phEx12ReductionIsOnto q
      obtain ⟨w,hw⟩ := h.2 v
      exact ⟨phEx12ModTwo w, (phEx12ReduceFormula x y w).symm.trans (hw ▸ hv)⟩
    exact ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  · intro h
    let f := phEx12F44 x y
    have decompose (v : PhV44) : ∃ a b : PhV44, v=f a + 2 • b := by
      obtain ⟨q,hq⟩ := h.2 (phEx12ModTwo v)
      obtain ⟨a,ha⟩ := phEx12ReductionIsOnto q
      have even : phEx12ModTwo (v-f a)=0 := by
        rw [map_sub]
        change phEx12ModTwo v - phEx12ModTwo (phEx12F44 x y a)=0
        rw [phEx12ReduceFormula,ha,hq,sub_self]
      obtain ⟨b,hb⟩ := (phEx12ModTwoImageTwoG _).mp even
      exact ⟨a,b,by rw [hb]; abel⟩
    have double_mem (b : PhV44) : ∃ c : PhV44, 2 • b=f c := by
      obtain ⟨u,v,e⟩ := decompose b
      refine ⟨2 • u,?_⟩
      rw [e,nsmul_add,← mul_nsmul,show 2*2=4 by decide,phEx12All44Killed,add_zero,map_nsmul]
    have onto : Function.Surjective f := by
      intro p
      obtain ⟨a,b,e⟩ := decompose p
      obtain ⟨c,hc⟩ := double_mem b
      exact ⟨a+c,by rw [map_add,← hc,← e]⟩
    exact ⟨Finite.injective_iff_surjective.mpr onto,onto⟩

private abbrev PhEx12Basis22 :=
  {p : PhV22 × PhV22 // p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2}

private def phEx12BasisType (p : PhEx12Basis22) :=
  {x : PhV44 // phEx12ModTwo x=p.val.1} × {y : PhV44 // phEx12ModTwo y=p.val.2}

private noncomputable def phEx12Aut44ByImages :
    MulAut (Multiplicative PhV44) ≃ {p : PhV44 × PhV44 // Function.Bijective (phEx12F44 p.1 p.2)} where
  toFun f := by
    let e : PhV44 ≃+ PhV44 := f.toAdditive
    let x := e (1,0)
    let y := e (0,1)
    have same : phEx12F44 x y=e.toAddMonoidHom := by
      apply AddMonoidHom.ext
      rintro ⟨a,b⟩
      exact (productHomsPairByGenerators (phEx12F44 x y) a b).trans
        ((congrArg₂ (·+·) (congrArg (a.val • ·) (phEx12F44ImageGenerators x y).1)
          (congrArg (b.val • ·) (phEx12F44ImageGenerators x y).2)).trans
            (productHomsPairByGenerators e.toAddMonoidHom a b).symm)
    exact ⟨(x,y),by rw [same]; exact e.bijective⟩
  invFun p := (AddEquiv.ofBijective (phEx12F44 p.val.1 p.val.2) p.property).toMultiplicative
  left_inv f := by
    apply MulEquiv.ext
    intro w
    change phEx12F44 (f.toAdditive (1,0)) (f.toAdditive (0,1)) w.toAdd = f.toAdditive w.toAdd
    obtain ⟨a,b⟩ := w.toAdd
    exact (productHomsPairByGenerators (f.toAdditive.toAddMonoidHom :
      PhV44 →+ PhV44) a b).symm
  right_inv p := Subtype.ext (Prod.ext (phEx12F44ImageGenerators p.val.1 p.val.2).1
    (phEx12F44ImageGenerators p.val.1 p.val.2).2)

private def phEx12BasisLifts :
    {p : PhV44 × PhV44 // Function.Bijective (phEx12F44 p.1 p.2)} ≃
      Σ b : PhEx12Basis22, phEx12BasisType b where
  toFun p := ⟨⟨(phEx12ModTwo p.val.1,phEx12ModTwo p.val.2),
    (productHomsPlaneAutomorphismCriterion _ _).mp ((phEx12ModuloTwoCriterion _ _).mp p.property)⟩,
      ⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩⟩
  invFun q := ⟨(q.2.1.val,q.2.2.val),(phEx12ModuloTwoCriterion _ _).mpr
    ((productHomsPlaneAutomorphismCriterion _ _).mpr (by
      rw [q.2.1.property,q.2.2.property]; exact q.1.property))⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,hbasis⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    change phEx12ModTwo x=a at hx
    change phEx12ModTwo y=b at hy
    subst a
    subst b
    rfl

theorem productHomsExercise12AutFourTimesFour :
    Nat.card (MulAut (Multiplicative PhV44))=96 := by
  have : ∀ p : PhEx12Basis22, Finite (phEx12BasisType p) := fun p =>
    show Finite ({x : PhV44 // phEx12ModTwo x=p.val.1} ×
      {y : PhV44 // phEx12ModTwo y=p.val.2}) from inferInstance
  rw [Nat.card_congr (phEx12Aut44ByImages.trans phEx12BasisLifts),Nat.card_sigma]
  have count : ∀ p : PhEx12Basis22, Nat.card (phEx12BasisType p)=16 := by
    intro p
    change Nat.card ({x : PhV44 // phEx12ModTwo x=p.val.1} ×
        {y : PhV44 // phEx12ModTwo y=p.val.2}) = 16
    rw [Nat.card_prod, phEx12Lifts, phEx12Lifts]
  simp only [count, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  exact congrArg (·*16) (by decide : Fintype.card PhEx12Basis22=6)

end Exercise12CountingGeneratedPairs

end

section

section Exercise12PrimeAndItsSquare

variable (p : ℕ) [Fact (Nat.Prime p)]

private abbrev PhVPrime := ZMod p × ZMod (p^2)

private theorem phEx12Prime : Nat.Prime p := Fact.out
private theorem phEx12PrimeGtOne : 1 < p := (phEx12Prime p).one_lt
private theorem phEx12PrimeSquareGtOne : 1 < p^2 := by
  nlinarith [phEx12PrimeGtOne p]

omit [Fact (Nat.Prime p)] in
private theorem phEx12PrimeCard : Nat.card (PhVPrime p)=p*(p^2) := by
  simp only [PhVPrime, Nat.card_prod, Nat.card_zmod]

private theorem phEx12PrimeFirstKilled (x : ZMod p) : p • x=0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem phEx12PrimeSquareAllKilled (x : PhVPrime p) : p^2 • x=0 := by
  let a := x.1
  have one : (p^2 : ℕ) • a=0 := by
    rw [pow_two, mul_nsmul, phEx12PrimeFirstKilled p]
  have two : (p^2 : ℕ) • x.2=0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  exact Prod.ext one two

private theorem phEx12PrimeSquareDividesVal (t : ZMod (p^2)) :
    p • t=0 ↔ p ∣ t.val := by
  have convert : p • t = (p*t.val : ℕ) := by
    rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [convert, ZMod.natCast_eq_zero_iff]
  change p^2 ∣ p*t.val ↔ p ∣ t.val
  let b := t.val
  change p^2 ∣ p*b ↔ p ∣ b
  rw [pow_two]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (phEx12Prime p).pos, fun h => Nat.mul_dvd_mul_left p h⟩

private noncomputable def phEx12PrimeSquareTorsion :
    ZMod p ≃ {t : ZMod (p^2) // p • t=0} := by
  let f (s : ZMod p) : {t : ZMod (p^2) // p • t=0} :=
    ⟨(p*s.val : ℕ), by
      apply (phEx12PrimeSquareDividesVal p _).mpr
      have size : p*s.val < p^2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left s.val_lt (phEx12Prime p).pos
      rw [ZMod.val_natCast_of_lt size]
      exact dvd_mul_right _ _⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t e
    have size (a : ZMod p) : p*a.val<p^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left a.val_lt (phEx12Prime p).pos
    have e' := congrArg (fun q : {t : ZMod (p^2) // p • t=0} => q.val.val) e
    change ((p*s.val : ℕ) : ZMod (p^2)).val = ((p*t.val : ℕ) : ZMod (p^2)).val at e'
    rw [ZMod.val_natCast_of_lt (size s),ZMod.val_natCast_of_lt (size t)] at e'
    exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left (phEx12Prime p).pos e')
  · rintro ⟨t,ht⟩
    obtain ⟨y,e⟩ := (phEx12PrimeSquareDividesVal p t).mp ht
    have hy : y < p := by
      have lt := t.val_lt
      rw [e,pow_two] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    refine ⟨(y : ZMod p),Subtype.ext ?_⟩
    change ((p*(y : ZMod p).val : ℕ) : ZMod (p^2))=t
    rw [ZMod.val_natCast_of_lt hy, ← e, ZMod.natCast_zmod_val]

private noncomputable def phEx12PrimeRootProduct :
    {x : PhVPrime p // p • x=0} ≃ ZMod p × {t : ZMod (p^2) // p • t=0} where
  toFun x := (x.val.1, ⟨x.val.2, congrArg Prod.snd x.property⟩)
  invFun x := ⟨(x.1,x.2.val), Prod.ext (phEx12PrimeFirstKilled p _) x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem phEx12PrimeRootCount : Nat.card {x : PhVPrime p // p • x=0}=p^2 := by
  rw [Nat.card_congr (phEx12PrimeRootProduct p),Nat.card_prod,Nat.card_zmod,
    ← Nat.card_congr (phEx12PrimeSquareTorsion p),Nat.card_zmod,pow_two]

private theorem phEx12PrimeOrderCriterion (y : PhVPrime p) :
    addOrderOf y=p^2 ↔ ¬ (p • y=0) := by
  constructor
  · intro order kill
    have dvd : p^2 ∣ p := order ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr kill
    have sz := Nat.le_of_dvd (phEx12Prime p).pos dvd
    nlinarith [phEx12PrimeGtOne p]
  · intro h
    apply Nat.eq_prime_pow_of_dvd_least_prime_pow (phEx12Prime p) (k:=1)
    · simpa only [pow_one] using (fun d : addOrderOf y ∣ p => h (addOrderOf_dvd_iff_nsmul_eq_zero.mp d))
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (phEx12PrimeSquareAllKilled p y)

private theorem phEx12PrimeOrderCriterionVal (y : PhVPrime p) :
    addOrderOf y=p^2 ↔ ¬ p ∣ y.2.val := by
  rw [phEx12PrimeOrderCriterion]
  constructor
  · intro h dvd
    exact h (Prod.ext (phEx12PrimeFirstKilled p y.1) ((phEx12PrimeSquareDividesVal p y.2).mpr dvd))
  · intro h eq
    exact h ((phEx12PrimeSquareDividesVal p y.2).mp (congrArg Prod.snd eq))

private theorem phEx12ComplCount {A : Type*} [Finite A] (P : A → Prop) :
    Nat.card {x // ¬ P x} = Nat.card A - Nat.card {x // P x} := by
  classical
  have sum := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum] at sum
  omega

private theorem phEx12PrimeChoiceYCount :
    Nat.card {y : PhVPrime p // addOrderOf y=p^2}=p^3-p^2 := by
  let changeCondition : {y : PhVPrime p // addOrderOf y=p^2} ≃ {y : PhVPrime p // ¬ (p • y=0)} :=
    Equiv.subtypeEquivProp (funext fun y => propext (phEx12PrimeOrderCriterion p y))
  rw [Nat.card_congr changeCondition, phEx12ComplCount, phEx12PrimeCard,phEx12PrimeRootCount]
  ring_nf

private theorem phEx12PrimeInsideCount {y : PhVPrime p} (order : addOrderOf y=p^2) :
    Nat.card {x : {x : PhVPrime p // p • x=0} // x.val ∈ AddSubgroup.zmultiples y}=p := by
  let sub := AddSubgroup.zmultiples y
  let g : sub := ⟨y,AddSubgroup.mem_zmultiples y⟩
  have gen : ∀ x : sub, x∈AddSubgroup.zmultiples g := by
    intro x
    obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨z,Subtype.ext hz⟩
  have card : Nat.card sub=p^2 := (Nat.card_zmultiples y).trans order
  let e := zmodAddEquivOfGenerator gen card
  let a : {x : {x : PhVPrime p // p • x=0} // x.val ∈ AddSubgroup.zmultiples y} ≃
      {x : sub // p • x=0} :=
    { toFun := fun x => ⟨⟨x.val.val,x.property⟩,Subtype.ext x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val,congrArg Subtype.val x.property⟩,x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let b : {t : ZMod (p^2) // p • t=0} ≃ {x : sub // p • x=0} :=
    e.toEquiv.subtypeEquiv (fun t => by
      change p • t=0 ↔ p • e t=0
      rw [← map_nsmul, ← e.map_zero]
      exact e.injective.eq_iff.symm)
  exact (Nat.card_congr (a.trans b.symm)).trans
    ((Nat.card_congr (phEx12PrimeSquareTorsion p).symm).trans (Nat.card_zmod p))

private theorem phEx12PrimeChoiceXCount {y : PhVPrime p} (order : addOrderOf y=p^2) :
    Nat.card {x : {x : PhVPrime p // p • x=0} // x.val ∉ AddSubgroup.zmultiples y}=p^2-p := by
  rw [phEx12ComplCount,phEx12PrimeRootCount p,phEx12PrimeInsideCount p order]

private theorem phEx12PrimeSpanDisjoint {x y : PhVPrime p} (hx : p • x=0)
    (out : x∉AddSubgroup.zmultiples y) :
    AddSubgroup.zmultiples x ⊓ AddSubgroup.zmultiples y = ⊥ := by
  have order : addOrderOf x=p := by
    let : Fact (Nat.Prime p) := ⟨phEx12Prime p⟩
    exact addOrderOf_eq_prime hx (fun h => out (h.symm ▸ (AddSubgroup.zmultiples y).zero_mem))
  let C := AddSubgroup.zmultiples x
  let I := C ⊓ AddSubgroup.zmultiples y
  let : Fact (Nat.Prime (Nat.card C)) :=
    ⟨show Nat.Prime (Nat.card (AddSubgroup.zmultiples x)) by
      rw [Nat.card_zmultiples,order]; exact phEx12Prime p⟩
  let L : AddSubgroup C := I.comap C.subtype
  rcases L.eq_bot_or_eq_top_of_prime_card with bottom|top
  · apply le_bot_iff.mp
    intro z hz
    have inLower : (⟨z,hz.1⟩ : C) ∈ L := hz
    rw [bottom,AddSubgroup.mem_bot] at inLower
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val inLower)
  · have inLower : (⟨x,AddSubgroup.mem_zmultiples x⟩ : C) ∈ L :=
      top.symm ▸ AddSubgroup.mem_top _
    exact False.elim (out (show x∈I from inLower).2)

private def phEx12PrimeMap (x y : PhVPrime p) (hx : p • x=0) : PhVPrime p →+ PhVPrime p :=
  phPairFromImages x y hx (phEx12PrimeSquareAllKilled p y)

private theorem phEx12PrimeMapGenerators (x y : PhVPrime p) (hx : p • x=0) :
    phEx12PrimeMap p x y hx (1,0)=x ∧ phEx12PrimeMap p x y hx (0,1)=y :=
  phPairFromImagesOnGenerators (phEx12PrimeGtOne p) (phEx12PrimeSquareGtOne p) _ _ _ _

private theorem phEx12PrimeGeneratingPairCriterion (x y : PhVPrime p) (hx : p • x=0) :
    Function.Bijective (phEx12PrimeMap p x y hx) ↔
      addOrderOf y=p^2 ∧ x ∉ AddSubgroup.zmultiples y := by
  let f := phEx12PrimeMap p x y hx
  constructor
  · intro bij
    have yorder : addOrderOf y=p^2 := by
      have e := phEx12PrimeMapGenerators p x y hx
      have preserved : addOrderOf (f (0,1)) = addOrderOf ((0,1) : PhVPrime p) :=
        (AddEquiv.ofBijective f bij).addOrderOf_eq _
      rw [e.2] at preserved
      refine preserved.trans ?_
      apply (phEx12PrimeOrderCriterion p _).mpr
      intro killed
      have hf : (p : ZMod (p^2))=0 := by
        have second := congrArg (fun z : PhVPrime p => z.2) killed
        simpa [nsmul_eq_mul] using second
      have dvd := (ZMod.natCast_eq_zero_iff p (p^2)).mp hf
      nlinarith [Nat.le_of_dvd (phEx12Prime p).pos dvd,phEx12PrimeGtOne p]
    refine ⟨yorder,?_⟩
    intro bad
    have all (z : PhVPrime p) : z∈AddSubgroup.zmultiples y := by
      obtain ⟨⟨s,t⟩,rfl⟩ := bij.2 z
      exact (AddSubgroup.zmultiples y).add_mem
        ((AddSubgroup.zmultiples y).nsmul_mem bad _)
        ((AddSubgroup.zmultiples y).nsmul_mem (AddSubgroup.mem_zmultiples _) _)
    have full : AddSubgroup.zmultiples y=⊤ := eq_top_iff.mpr (fun z _ => all z)
    have same := Nat.card_zmultiples y
    rw [full,AddSubgroup.card_top,phEx12PrimeCard,yorder] at same
    have : p^2≠0 := pow_ne_zero _ (phEx12Prime p).ne_zero
    have eq : p=1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this) (by simpa using same)
    exact (phEx12Prime p).ne_one eq
  · rintro ⟨order,out⟩
    have split := phEx12PrimeSpanDisjoint p hx out
    have xorder : addOrderOf x=p := by
      let : Fact (Nat.Prime p) := ⟨phEx12Prime p⟩
      exact addOrderOf_eq_prime hx (fun e => out (e.symm ▸ (AddSubgroup.zmultiples y).zero_mem))
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨a,b⟩ e
      change a.val • x + b.val • y=0 at e
      have same := eq_neg_of_add_eq_zero_left e
      have both : a.val • x ∈ AddSubgroup.zmultiples x ⊓ AddSubgroup.zmultiples y :=
        ⟨(AddSubgroup.zmultiples x).nsmul_mem (AddSubgroup.mem_zmultiples _) _,
          same.symm ▸ (AddSubgroup.zmultiples y).neg_mem
            ((AddSubgroup.zmultiples y).nsmul_mem (AddSubgroup.mem_zmultiples _) _)⟩
      rw [split,AddSubgroup.mem_bot] at both
      have byZero : b.val • y=0 := by simpa only [both,zero_add] using e
      have adiv : p ∣ a.val := by
        have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr both
        exact (congrArg (fun n => n ∣ a.val) xorder).mp d
      have bdiv : p^2 ∣ b.val := by
        have d := addOrderOf_dvd_iff_nsmul_eq_zero.mpr byZero
        exact (congrArg (fun n => n ∣ b.val) order).mp d
      exact Prod.ext ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt adiv a.val_lt))
        ((ZMod.val_eq_zero b).mp (Nat.eq_zero_of_dvd_of_lt bdiv b.val_lt))
    exact ⟨inj,Finite.injective_iff_surjective.mp inj⟩

private abbrev PhEx12PrimeFullOrder := {y : PhVPrime p // addOrderOf y=p^2}
private abbrev PhEx12PrimeAdmissible (y : PhEx12PrimeFullOrder p) :=
  {x : {x : PhVPrime p // p • x=0} // x.val ∉ AddSubgroup.zmultiples y.val}

private noncomputable def phEx12PrimeAutFromImages :
    MulAut (Multiplicative (PhVPrime p)) ≃ Σ y : PhEx12PrimeFullOrder p, PhEx12PrimeAdmissible p y where
  toFun f := by
    let e : PhVPrime p ≃+ PhVPrime p := f.toAdditive
    let x := e (1,0)
    let y := e (0,1)
    have hx : p • x=0 := by
      change p • e (1,0)=0
      rw [← map_nsmul,show p • ((1,0) : PhVPrime p)=0 from
        Prod.ext (phEx12PrimeFirstKilled p 1) (nsmul_zero _),map_zero]
    have same : phEx12PrimeMap p x y hx=e.toAddMonoidHom := by
      apply AddMonoidHom.ext
      rintro ⟨a,b⟩
      exact (productHomsPairByGenerators (phEx12PrimeMap p x y hx) a b).trans
        ((congrArg₂ (·+·) (congrArg (a.val • ·) (phEx12PrimeMapGenerators p x y hx).1)
          (congrArg (b.val • ·) (phEx12PrimeMapGenerators p x y hx).2)).trans
            (productHomsPairByGenerators e.toAddMonoidHom a b).symm)
    have conditions := (phEx12PrimeGeneratingPairCriterion p x y hx).mp (by rw [same]; exact e.bijective)
    exact ⟨⟨y,conditions.1⟩,⟨⟨x,hx⟩,conditions.2⟩⟩
  invFun q := (AddEquiv.ofBijective (phEx12PrimeMap p q.2.val.val q.1.val q.2.val.property)
    ((phEx12PrimeGeneratingPairCriterion p _ _ _).mpr ⟨q.1.property,q.2.property⟩)).toMultiplicative
  left_inv f := by
    apply MulEquiv.ext
    intro w
    change w.toAdd.1.val • f.toAdditive (1,0) + w.toAdd.2.val • f.toAdditive (0,1) = f.toAdditive w.toAdd
    obtain ⟨a,b⟩ := w.toAdd
    exact (productHomsPairByGenerators (f.toAdditive.toAddMonoidHom :
      PhVPrime p →+ PhVPrime p) a b).symm
  right_inv := by
    rintro ⟨⟨y,hy⟩,⟨⟨x,hx⟩,out⟩⟩
    have hy' := (phEx12PrimeMapGenerators p x y hx).2
    have hx' := (phEx12PrimeMapGenerators p x y hx).1
    apply Sigma.ext
    · exact Subtype.ext hy'
    · apply (Subtype.heq_iff_coe_eq ?_).mpr
      · exact Subtype.ext hx'
      · intro z
        change z.val ∉ AddSubgroup.zmultiples (phEx12PrimeMap p x y hx (0,1)) ↔
          z.val ∉ AddSubgroup.zmultiples y
        rw [hy']

theorem productHomsExercise12AutPrimeTimesSquare :
    Nat.card (MulAut (Multiplicative (PhVPrime p)))=p^3*(p-1)^2 := by
  classical
  let : Fintype (PhEx12PrimeFullOrder p) := Fintype.ofFinite _
  rw [Nat.card_congr (phEx12PrimeAutFromImages p),Nat.card_sigma]
  have h (y : PhEx12PrimeFullOrder p) :
      Nat.card (PhEx12PrimeAdmissible p y)=p^2-p :=
    phEx12PrimeChoiceXCount p y.property
  simp only [h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ, ← Nat.card_eq_fintype_card,
    phEx12PrimeChoiceYCount]
  have pos : 1 ≤ p := (phEx12PrimeGtOne p).le
  have f : p^3-p^2=p^2*(p-1) := by
    rw [Nat.mul_sub_left_distrib,mul_one]
    congr 1
  have g : p^2-p=p*(p-1) := by rw [Nat.mul_sub_left_distrib,mul_one,pow_two]
  rw [f,g]
  norm_cast
  ring

end Exercise12PrimeAndItsSquare

end

section

section IntegerMatrices

private abbrev Ph11Matrix := Matrix (Fin 2) (Fin 2) ℤ

theorem exercise11IntegerHomEntry (f : ℤ →+ ℤ) (x : ℤ) : f x = f 1 * x := by
  calc
    f x = f (x • (1 : ℤ))  := by rw [Int.zsmul_eq_mul,mul_one]
    _ = x • f 1 := map_zsmul f x (1 : ℤ)
    _ = _ := by rw [Int.zsmul_eq_mul,mul_comm]

/-- The two columns are the images of the two coordinate generators. -/
def exercise11IntMatrix (f : ℤ × ℤ →+ ℤ × ℤ) : Ph11Matrix :=
  !![(f (1,0)).1, (f (0,1)).1; (f (1,0)).2, (f (0,1)).2]

def exercise11IntMatrixHom (M : Ph11Matrix) : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := (M 0 0*x.1 + M 0 1*x.2, M 1 0*x.1 + M 1 1*x.2)
  map_zero' := by simp
  map_add' x y := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    apply Prod.ext <;> dsimp <;> ring

theorem exercise11IntegerEndomorphismFormula (f : ℤ × ℤ →+ ℤ × ℤ) (m n : ℤ) :
    f (m,n) = ((f (1,0)).1*m + (f (0,1)).1*n,(f (1,0)).2*m + (f (0,1)).2*n) := by
  have e : (m,n) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by
    apply Prod.ext <;> dsimp <;> simp
  calc
    f (m,n) = f (m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ)) := congrArg f e
    _ = m • f (1,0)+n • f (0,1) := by rw [map_add,map_zsmul,map_zsmul]
    _ = _ := by apply Prod.ext <;> dsimp <;> ring

theorem exercise11MatrixRecoversHom (f : ℤ × ℤ →+ ℤ × ℤ) :
    exercise11IntMatrixHom (exercise11IntMatrix f) = f := by
  ext ⟨m,n⟩ <;> simp [exercise11IntMatrixHom,exercise11IntMatrix,exercise11IntegerEndomorphismFormula f m n]

theorem exercise11HomRecoversMatrix (M : Ph11Matrix) :
    exercise11IntMatrix (exercise11IntMatrixHom M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exercise11IntMatrix,exercise11IntMatrixHom]

theorem exercise11UniqueIntegerMatrix (f : ℤ × ℤ →+ ℤ × ℤ) :
    ∃! M : Ph11Matrix, exercise11IntMatrixHom M = f := by
  refine ⟨exercise11IntMatrix f,exercise11MatrixRecoversHom f,fun N h => ?_⟩
  rw [← h,exercise11HomRecoversMatrix]

theorem exercise11ComposeMatrices (f g : ℤ × ℤ →+ ℤ × ℤ) :
    exercise11IntMatrix (f.comp g) = exercise11IntMatrix f * exercise11IntMatrix g := by
  have a := exercise11IntegerEndomorphismFormula f (g (1,0)).1 (g (1,0)).2
  have b := exercise11IntegerEndomorphismFormula f (g (0,1)).1 (g (0,1)).2
  simp only [Prod.eta] at a b
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exercise11IntMatrix,Matrix.mul_apply,Fin.sum_univ_two,a,b]

private theorem ph11IdentityMatrix :
    exercise11IntMatrix (AddMonoidHom.id (ℤ × ℤ)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exercise11IntMatrix]

private theorem ph11UnitDetFromInverse (M : Ph11Matrix) (f : (ℤ × ℤ) ≃+ (ℤ × ℤ))
    (hf : f.toAddMonoidHom = exercise11IntMatrixHom M) : M.det = 1 ∨ M.det = -1 := by
  have e : f.toAddMonoidHom.comp f.symm.toAddMonoidHom = AddMonoidHom.id _ := by
    ext x <;> simp
  have one := congrArg exercise11IntMatrix e
  rw [exercise11ComposeMatrices,ph11IdentityMatrix,hf,exercise11HomRecoversMatrix] at one
  have t := congrArg Matrix.det one
  rw [Matrix.det_mul,Matrix.det_one] at t
  exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ t)

private theorem ph11InverseAdjugate (M : Ph11Matrix) (det : M.det = 1 ∨ M.det = -1) :
    let N := M.det • M.adjugate
    M*N=1 ∧ N*M=1 := by
  intro N
  have s : M.det*M.det=1 := by rcases det with d|d <;> rw [d] <;> decide
  constructor
  · change M*(M.det • M.adjugate)=1
    rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,s,one_smul]
  · change (M.det • M.adjugate)*M=1
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,s,one_smul]

theorem exercise11ExplicitInverseMatrix (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1) :
    let M : Ph11Matrix := !![a,b;c,d]
    let N : Ph11Matrix := (a*d-b*c) • !![d,-b;-c,a]
    M*N=1 ∧ N*M=1 := by
  simpa only [Matrix.det_fin_two_of,Matrix.adjugate_fin_two_of] using
    ph11InverseAdjugate !![a,b;c,d] (by rwa [Matrix.det_fin_two_of])

theorem exercise11AutomorphismIffDet (M : Ph11Matrix) :
    (∃ f : (ℤ × ℤ) ≃+ (ℤ × ℤ), f.toAddMonoidHom = exercise11IntMatrixHom M) ↔
      M.det = 1 ∨ M.det = -1 := by
  constructor
  · rintro ⟨f,h⟩
    exact ph11UnitDetFromInverse M f h
  · intro h
    let N := M.det • M.adjugate
    obtain ⟨mn,nm⟩ := ph11InverseAdjugate M h
    let f := exercise11IntMatrixHom M
    let g := exercise11IntMatrixHom N
    have comp (A B : Ph11Matrix) (e : A*B=1) :
        (exercise11IntMatrixHom A).comp (exercise11IntMatrixHom B) = AddMonoidHom.id _ := by
      have m := exercise11ComposeMatrices (exercise11IntMatrixHom A) (exercise11IntMatrixHom B)
      rw [exercise11HomRecoversMatrix,exercise11HomRecoversMatrix,e,← ph11IdentityMatrix] at m
      exact (congrArg exercise11IntMatrixHom m) |> fun e => by
        simpa only [exercise11MatrixRecoversHom] using e
    let equiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) :=
      { toFun := f
        invFun := g
        left_inv := fun x => congrArg (fun z : ℤ × ℤ →+ ℤ × ℤ => z x) (comp N M nm)
        right_inv := fun x => congrArg (fun z : ℤ × ℤ →+ ℤ × ℤ => z x) (comp M N mn)
        map_add' := f.map_add }
    exact ⟨equiv,rfl⟩

end IntegerMatrices

section

section FactorsOfProductMaps
open Subgroup
open scoped Pointwise
open Arche.Lessons.Products.DirectProduct

variable {G H S : Type*} [Group G] [Group H] [Group S]

theorem exercise13SimpleTargetImage {pi : G × H →* S} (surj : Function.Surjective pi)
    [IsSimpleGroup S] (noncomm : ¬ IsMulCommutative S) :
    let M := (firstFactor G H).map pi
    let N := (secondFactor G H).map pi
    M.Normal ∧ N.Normal ∧ (M : Set S) * (N : Set S) = Set.univ ∧
    ((M = ⊥ ∧ N = ⊤ ∧ pi = (pi.comp placeSecond).comp (MonoidHom.snd G H)) ∨
     (M = ⊤ ∧ N = ⊥ ∧ pi = (pi.comp placeFirst).comp (MonoidHom.fst G H))) := by
  intro M N
  let mN : M.Normal := (firstFactorNormalByRows (G := G) (H := H)).map pi surj
  let nN : N.Normal := (secondFactorNormalByColumns (G := G) (H := H)).map pi surj
  have commute (m : S) (hm : m ∈ M) (n : S) (hn : n ∈ N) : m*n=n*m := by
    obtain ⟨⟨g,h⟩,hm,rfl⟩ := hm
    obtain ⟨⟨w,z⟩,hn,rfl⟩ := hn
    obtain rfl : h = 1 := mem_bot.mp hm.2
    obtain rfl : w = 1 := mem_bot.mp hn.1
    rw [← map_mul,← map_mul]
    exact congrArg pi ((factorsCommuteAndMultiply g z).1.trans (factorsCommuteAndMultiply g z).2.symm)
  have full : (M : Set S) * (N : Set S) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    obtain ⟨⟨g,h⟩,rfl⟩ := surj s
    refine ⟨pi (g,1),⟨(g,1),⟨mem_top _,mem_bot.mpr rfl⟩,rfl⟩,
      pi (1,h),⟨(1,h),⟨mem_bot.mpr rfl,mem_top _⟩,rfl⟩,?_⟩
    change pi (g,1) * pi (1,h) = pi (g,h)
    rw [← map_mul]
    exact congrArg pi (Prod.ext (mul_one _) (one_mul _))
  have fact (m : M = ⊥) : pi = (pi.comp placeSecond).comp (MonoidHom.snd G H) := by
    ext ⟨g,h⟩
    have e : pi (g,1) ∈ M := ⟨(g,1),⟨mem_top _,mem_bot.mpr rfl⟩,rfl⟩
    rw [m] at e
    change pi (g,h) = pi (1,h)
    rw [← (show (g,1)*(1,h) = (g,h) by simp),map_mul,mem_bot.mp e,one_mul]
  have fact' (n : N = ⊥) : pi = (pi.comp placeFirst).comp (MonoidHom.fst G H) := by
    ext ⟨g,h⟩
    have e : pi (1,h) ∈ N := ⟨(1,h),⟨mem_bot.mpr rfl,mem_top _⟩,rfl⟩
    rw [n] at e
    change pi (g,h) = pi (g,1)
    rw [← (show (g,1)*(1,h) = (g,h) by simp),map_mul,mem_bot.mp e,mul_one]
  refine ⟨mN,nN,full,?_⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal M with ml|mt <;>
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with nl|nt
  · obtain ⟨s,hs⟩ := exists_ne (1 : S)
    have mem : s ∈ (M : Set S) * (N : Set S) := full ▸ Set.mem_univ s
    obtain ⟨m,hm,n,hn,e⟩ := mem
    rw [ml] at hm
    rw [nl] at hn
    change m*n=s at e
    rw [mem_bot.mp hm,mem_bot.mp hn,one_mul] at e
    exact (hs e.symm).elim
  · exact Or.inl ⟨ml,nt,fact ml⟩
  · exact Or.inr ⟨mt,nl,fact' nl⟩
  · exfalso
    apply noncomm
    exact ⟨⟨fun x y => commute x (mt ▸ mem_top _) y (nt ▸ mem_top _)⟩⟩

private def ph13Sum : ZMod 2 × ZMod 2 →+ ZMod 2 :=
  (AddMonoidHom.id _).coprod (AddMonoidHom.id _)

theorem exercise13CyclicTwoCounterexample :
    Function.Surjective ph13Sum ∧ ph13Sum (1,0) ≠ 0 ∧ ph13Sum (0,1) ≠ 0 := by
  exact ⟨fun z => ⟨(z,0),add_zero z⟩,by decide,by decide⟩

end FactorsOfProductMaps

section CharacteristicProductFactors
open Subgroup
open Arche.Lessons.Products.DirectProduct

variable {G H : Type*} [Group G] [Group H]

theorem exercise14CentreProductCharacteristic :
    ((center G).prod (center H)).Characteristic := by
  rw [← centreByTestingTheFactors]
  apply characteristic_iff_map_le.mpr
  rintro f _ ⟨z,hz,rfl⟩
  have central := mem_center_iff.mp hz
  apply mem_center_iff.mpr
  intro x
  obtain ⟨y,rfl⟩ := f.surjective x
  change f y * f z = f z * f y
  rw [← map_mul,← map_mul,central y]

theorem exercise14SwapCounterexample :
    ¬ (firstFactor (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).Characteristic := by
  intro ch
  let swap : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := MulEquiv.prodComm
  let a := (Multiplicative.ofAdd (1 : ZMod 2))
  have h : (a,1) ∈ firstFactor (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
    ⟨mem_top _,mem_bot.mpr rfl⟩
  have bad := (characteristic_iff_map_le.mp ch swap) (SetLike.mem_coe.mp (show swap (a,1) ∈ ((firstFactor _ _).map swap.toMonoidHom : Set _) from ⟨(a,1),h,rfl⟩))
  exact (by decide : a ≠ 1) (mem_bot.mp bad.2)

private theorem ph14FactorCard [Finite G] : Nat.card (firstFactor G H) = Nat.card G :=
  (Nat.card_congr (firstFactorIso (G := G) (H := H)).toEquiv).symm

theorem exercise14CoprimeFactorUniqueness [Finite G] [Finite H]
    (cp : (Nat.card G).Coprime (Nat.card H)) (U : Subgroup (G × H))
    (size : Nat.card U = Nat.card G) : U = firstFactor G H := by
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [ph14FactorCard,size])
  intro x hx
  have pow : (⟨x,hx⟩ : U)^Nat.card G = 1 := by rw [← size]; exact pow_card_eq_one'
  have powH : x.2 ^ Nat.card G = 1 := congrArg (fun y : U => (y : G × H).2) pow
  have o := Nat.eq_one_of_dvd_coprimes cp (orderOf_dvd_of_pow_eq_one powH)
    (orderOf_dvd_natCard x.2)
  exact ⟨mem_top _,mem_bot.mpr (orderOf_eq_one_iff.mp o)⟩

theorem exercise14CoprimeFactorCharacteristic [Finite G] [Finite H]
    (cp : (Nat.card G).Coprime (Nat.card H)) : (firstFactor G H).Characteristic := by
  apply characteristic_iff_map_eq.mpr
  intro f
  apply exercise14CoprimeFactorUniqueness cp
  exact (Nat.card_congr ((firstFactor G H).equivMapOfInjective f.toMonoidHom f.injective).symm.toEquiv).trans
    ph14FactorCard

theorem exercise14PerfectFirstFactor (perf : _root_.commutator G = ⊤) [IsMulCommutative H] :
    (firstFactor G H).Characteristic := by
  have eq : _root_.commutator (G × H) = (_root_.commutator G).prod (_root_.commutator H) := by
    rw [_root_.commutator_eq_closure,_root_.commutator_eq_closure,_root_.commutator_eq_closure]
    exact derivedByGeneratedCoordinateCommutators
  rw [perf,_root_.commutator_eq_bot H] at eq
  rw [firstFactor,← eq,← Subgroup.derivedSeries_one]
  infer_instance

private abbrev Ph14A5 := alternatingGroup (Fin 5)
private def ph14AltCycle (a b c : Fin 5) : Equiv.Perm (Fin 5) := Equiv.swap a b * Equiv.swap b c

theorem exercise14AlternatingFiveFactor :
    (firstFactor Ph14A5 (Multiplicative (ZMod 2))).Characteristic := by
  let si : IsSimpleGroup Ph14A5 := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
  have ne : ¬ IsMulCommutative Ph14A5 := by
    intro a
    let x : Ph14A5 := ⟨ph14AltCycle 0 1 2,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let y : Ph14A5 := ⟨ph14AltCycle 0 1 3,Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    exact (by decide : x*y ≠ y*x) (a.is_comm.comm x y)
  apply exercise14PerfectFirstFactor
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator Ph14A5)).resolve_left
    (fun e => ne ((_root_.commutator_eq_bot_iff Ph14A5).mp e))

end CharacteristicProductFactors

end

section

section ElementaryShears

private def ph15Shear {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    (i j : ι) (ne : i ≠ j) (h : V j →+ V i) : AddAut (∀ k, V k) where
  toFun x := Function.update x i (x i + h (x j))
  invFun x := Function.update x i (x i - h (x j))
  left_inv x := by
    funext k
    by_cases check : k=i
    · subst k
      simp only [Function.update_self,Function.update_of_ne ne.symm,add_sub_cancel_right]
    · simp only [Function.update_of_ne check]
  right_inv x := by
    funext k
    by_cases check : k=i
    · subst k
      simp only [Function.update_self,Function.update_of_ne ne.symm,sub_add_cancel]
    · simp only [Function.update_of_ne check]
  map_add' x y := by
    funext k
    by_cases check : k=i
    · subst k
      simp only [Function.update_self,Pi.add_apply, map_add]
      abel
    · simp only [Function.update_of_ne check,Pi.add_apply]

private theorem ph15ShearsDoNotCommute {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] (i j : ι) (ne : i≠j) (r : V j →+ V i) (s : V i →+ V j)
    (b : V j) (ob : s (r b) ≠ 0) : ¬ IsAddCommutative (AddAut (∀ k, V k)) := by
  let X := ph15Shear i j ne r
  let Y := ph15Shear j i ne.symm s
  let z : ∀ k, V k := Function.update 0 j b
  intro comm
  have same := congrArg (fun σ : AddAut (∀ k, V k) => σ z j) (comm.is_comm.comm X Y)
  change Function.update (Function.update z j (z j+s (z i))) i
      ((Function.update z j (z j+s (z i))) i+r ((Function.update z j (z j+s (z i))) j)) j =
    Function.update (Function.update z i (z i+r (z j))) j
      ((Function.update z i (z i+r (z j))) j+s ((Function.update z i (z i+r (z j))) i)) j at same
  have iZero : z i=0 := by simp [z,Function.update_of_ne ne]
  have jVal : z j=b := Function.update_self j b 0
  simp only [Function.update_of_ne ne,Function.update_of_ne ne.symm,Function.update_self,
    iZero,jVal,map_zero,zero_add,add_zero] at same
  exact ob (add_left_cancel (show b+ s (r b) = b+0 from same.symm.trans (add_zero _).symm))

private def ph15Multiplier (m n : ℕ) (u : ZMod n) (hu : m • u = 0) : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨zmultiplesHom (ZMod n) u,by
    change (m : ℤ) • u = 0
    simpa only [natCast_zsmul] using hu⟩

private theorem ph15MultiplierOne (m n : ℕ) (u : ZMod n) (hu : m • u=0) :
    ph15Multiplier m n u hu 1 = u := by
  rw [← Int.cast_one,ph15Multiplier,ZMod.lift_coe]
  exact one_zsmul u

private theorem ph15PrimePowerShears {ι : Type*} [DecidableEq ι] (p e : ι → ℕ)
    (pr : ∀ i, (p i).Prime) (i j : ι) (ij : i≠j) (pp : p i=p j)
    (small : 0 < e i) (le : e i ≤ e j) :
    ¬ IsAddCommutative (AddAut (∀ k, ZMod (p k ^ e k))) := by
  let q := p i ^ (e j - e i)
  have pd : p i ^ e i ∣ p j ^ e j := by rw [← pp]; exact pow_dvd_pow _ le
  let r := ZMod.castHom pd (ZMod (p i ^ e i))
  have rq : r 1=1 := map_one r
  have zero : (p i ^ e i) • (q : ZMod (p j ^ e j)) = 0 := by
    rw [nsmul_eq_mul,← Nat.cast_mul]
    have eq : p i ^ e i*q = p j ^ e j := by
      dsimp only [q]
      rw [← pow_add,Nat.add_sub_of_le le,pp]
    rw [eq,ZMod.natCast_self]
  let s := ph15Multiplier (p i ^ e i) (p j ^ e j) (q : ZMod (p j ^ e j)) zero
  have nonzero : (q : ZMod (p j ^ e j)) ≠ 0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff q (p j ^ e j)).mp z
    have lt : q < p j ^ e j := by
      dsimp only [q]
      rw [← pp]
      exact pow_lt_pow_right₀ (pr i).one_lt (by omega)
    have pos : 0 < q := pow_pos (pr i).pos _
    exact lt.not_ge (Nat.le_of_dvd pos d)
  apply ph15ShearsDoNotCommute (V := fun k => ZMod (p k ^ e k)) i j ij r.toAddMonoidHom s 1
  change s (r 1) ≠ 0
  rw [rq,ph15MultiplierOne]
  exact nonzero

end ElementaryShears

section FiniteAbelianClassification
open scoped BigOperators
open Arche.Lessons.Homomorphisms.AutOfCyclic

private theorem ph15CyclicOfCoprimePowers {ι : Type*} [Fintype ι] (p e : ι → ℕ)
    (pr : ∀ i, (p i).Prime) (separate : ∀ i j, i ≠ j → p i=p j → e i=0 ∨ e j=0) :
    IsAddCyclic (∀ i, ZMod (p i ^ e i)) := by
  let : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (pr i).ne_zero⟩
  let one : ∀ i, ZMod (p i ^ e i) := fun _ => 1
  have cop : Set.Pairwise (↑(Finset.univ : Finset ι)) (Nat.Coprime.onFun (fun i => p i ^ e i)) := by
    intro i _ j _ ij
    by_cases pEq : p i = p j
    · rcases separate i j ij pEq with h|h
      · change (p i ^ e i).Coprime (p j ^ e j)
        rw [h,pow_zero]
        exact Nat.coprime_one_left _
      · change (p i ^ e i).Coprime (p j ^ e j)
        rw [h,pow_zero]
        exact Nat.coprime_one_right _
    · exact Nat.coprime_pow_primes _ _ (pr i) (pr j) pEq
  have same : Nat.card (AddSubgroup.zmultiples one) = Nat.card (∀ i, ZMod (p i ^ e i)) := by
    rw [Nat.card_zmultiples,Pi.addOrderOf,Nat.card_pi]
    simp only [one,ZMod.addOrderOf_one,Nat.card_zmod]
    exact Finset.lcm_eq_prod cop
  exact isAddCyclic_iff_exists_zmultiples_eq_top.mpr
    ⟨one,AddSubgroup.eq_top_of_card_eq _ same⟩

private def ph15Conjugate {A B : Type*} [AddGroup A] [AddGroup B] (e : A ≃+ B) :
    AddAut A ≃+ AddAut B where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; simp

theorem exercise15FiniteAbelianAutIffCyclic (A : Type*) [AddCommGroup A] [Finite A] :
    IsAddCommutative (AddAut A) ↔ IsAddCyclic A := by
  classical
  constructor
  · intro ac
    obtain ⟨ι,fi,p,pr,e,⟨d⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite A
    let W := (∀ i, ZMod (p i ^ e i))
    let equiv : A ≃+ W := d.trans (DirectSum.addEquivProd _)
    let iso := ph15Conjugate equiv
    have aut : IsAddCommutative (AddAut W) := ⟨⟨fun f g => by
      obtain ⟨x,rfl⟩ := iso.surjective f
      obtain ⟨y,rfl⟩ := iso.surjective g
      rw [← map_add,← map_add,ac.is_comm.comm x y]⟩⟩
    have cp (i j : ι) (ij : i ≠ j) (pp : p i=p j) : e i=0 ∨ e j=0 := by
      by_contra evil
      push Not at evil
      rcases le_total (e i) (e j) with le|le
      · exact ph15PrimePowerShears p e pr i j ij pp (Nat.pos_of_ne_zero evil.1) le aut
      · exact ph15PrimePowerShears p e pr j i ij.symm pp.symm (Nat.pos_of_ne_zero evil.2) le aut
    let : IsAddCyclic W := ph15CyclicOfCoprimePowers p e pr cp
    exact isAddCyclic_of_surjective equiv.symm.toAddMonoidHom equiv.symm.surjective
  · intro cyc
    have mulcyc : IsCyclic (Multiplicative A) := isCyclic_multiplicative_iff.mpr cyc
    obtain ⟨a,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp mulcyc
    exact ⟨⟨fun f g => AddEquiv.ext (fun x =>
      congrArg (fun h : MulAut (Multiplicative A) => (h (Multiplicative.ofAdd x)).toAdd)
        (abelianAutomorphismGroupOfCyclic a gen f.toMultiplicative g.toMultiplicative))⟩⟩

private theorem ph15CyclicTwoResidues (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n) :
    IsAddCyclic (ZMod m × ZMod n) ↔ m.Coprime n := by
  let : NeZero m := ⟨m0.ne'⟩
  let : NeZero n := ⟨n0.ne'⟩
  constructor
  · intro h
    let : IsAddCyclic (ZMod m × ZMod n) := h
    have h' := coprime_card_of_isAddCyclic_prod (ZMod m) (ZMod n)
    rwa [Nat.card_zmod,Nat.card_zmod] at h'
  · intro cp
    let e := (ZMod.chineseRemainder cp).toAddEquiv
    exact isAddCyclic_of_surjective e.toAddMonoidHom e.surjective

theorem exercise15TwoCyclicFactors (m n : ℕ) (m0 : 0 < m) (n0 : 0 < n) :
    IsAddCommutative (AddAut (ZMod m × ZMod n)) ↔ m.Coprime n := by
  let : NeZero m := ⟨m0.ne'⟩
  let : NeZero n := ⟨n0.ne'⟩
  exact (exercise15FiniteAbelianAutIffCyclic _).trans (ph15CyclicTwoResidues m n m0 n0)

end FiniteAbelianClassification

end

section

section RationalsWithAbelianAutomorphisms

private theorem ph15RationalHomByOne (f : ℚ →+ ℚ) (q : ℚ) : f q = f 1 * q := by
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eq : (q.den : ℤ) • q = q.num • (1 : ℚ) := by
    rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,Int.cast_natCast]
    calc
      _ = q * q.den := mul_comm _ _
      _ = _ := ((div_eq_iff den).mp q.num_div_den).symm
  have ef := congrArg f eq
  rw [map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast] at ef
  apply mul_left_cancel₀ den
  calc
    _ = ↑q.num * f 1 := ef
    _ = (q * ↑q.den) * f 1 := by rw [(div_eq_iff den).mp q.num_div_den]
    _ = _ := by ring

theorem exercise15RationalAutomorphismsAbelian :
    ¬ IsAddCyclic ℚ ∧ IsAddCommutative (AddAut ℚ) ∧
      (∀ f : AddAut ℚ, ∃ q : ℚ, q ≠ 0 ∧ ∀ x : ℚ, f x = q*x) := by
  refine ⟨Arche.Lessons.Homomorphisms.Isomorphisms.isomorphismsRationalsNotAddCyclic,⟨⟨?_⟩⟩,?_⟩
  · intro f g
    apply AddEquiv.ext
    intro x
    change f (g x) = g (f x)
    calc
      _ = f 1 * g x := ph15RationalHomByOne f.toAddMonoidHom (g x)
      _ = f 1 * (g 1*x) := congrArg (f 1*·) (ph15RationalHomByOne g.toAddMonoidHom x)
      _ = g 1 * (f 1*x) := by ring
      _ = g 1 * f x := congrArg (g 1*·) (ph15RationalHomByOne f.toAddMonoidHom x).symm
      _ = _ := (ph15RationalHomByOne g.toAddMonoidHom (f x)).symm
  · intro f
    have nonzero : f 1 ≠ 0 := by
      intro z
      exact one_ne_zero (f.injective (z.trans (map_zero f).symm))
    exact ⟨f 1,nonzero,ph15RationalHomByOne f.toAddMonoidHom⟩

theorem exercise15RationalNoNontrivialSummands {A B : Type*} [AddGroup A] [AddGroup B]
    [Nontrivial A] [Nontrivial B] : ¬ Nonempty (ℚ ≃+ A × B) :=
  Arche.Lessons.Products.DirectProduct.directProductEx18AdditiveRationalsNotAProduct

end RationalsWithAbelianAutomorphisms

end

section

section CyclicAndKleinIntoOrderEight
open Subgroup
open Arche.Lessons.Homomorphisms.MapsFromCyclic

private abbrev Ph17C (n : ℕ) := Multiplicative (ZMod n)
private abbrev Ph17K := Ph17C 2 × Ph17C 2
private abbrev Ph17D := DihedralGroup 4
private abbrev Ph17Q := QuaternionGroup 2

private def ph17Gen (n : ℕ) : Ph17C n := Multiplicative.ofAdd 1

private theorem ph17FullGen (n : ℕ) : zpowers (ph17Gen n) = ⊤ := by
  rw [eq_top_iff']
  intro x
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
  refine ⟨k,?_⟩
  apply_fun Multiplicative.toAdd
  change k • (1 : ZMod n) = x.toAdd
  rwa [zsmul_eq_mul,mul_one]

private noncomputable def ph17CyclicImages (G : Type*) [Group G] (n : ℕ) :
    (Ph17C n →* G) ≃ {x : G // x^n=1} := by
  have ord : orderOf (ph17Gen n) = n := ZMod.addOrderOf_one n
  let e := generatorImageEquiv (H := G) (ph17Gen n) (ph17FullGen n)
  exact e.trans (Equiv.subtypeEquivRight (fun _ => by rw [ord]))

private theorem ph17CyclicImageVal (G : Type*) [Group G] (n : ℕ) (f : Ph17C n →* G) :
    (ph17CyclicImages G n f).val = f (ph17Gen n) := rfl

private theorem ph17CyclicInjective (G : Type*) [Group G] (n : ℕ) [NeZero n] (f : Ph17C n →* G) :
    Function.Injective f ↔ orderOf (f (ph17Gen n)) = n :=
  (finiteCyclicInjectiveIffImageOrder (ph17Gen n) (ph17FullGen n) f).trans
    (by rw [show orderOf (ph17Gen n) = n from ZMod.addOrderOf_one n])

private noncomputable def ph17InjectiveCyclicImages (G : Type*) [Group G] (n : ℕ) [NeZero n] :
    {f : Ph17C n →* G // Function.Injective f} ≃ {x : G // orderOf x=n} := by
  let e : {f : Ph17C n →* G // Function.Injective f} ≃
      {x : {g : G // g^n=1} // orderOf x.val = n} :=
    (ph17CyclicImages G n).subtypeEquiv (fun f => ph17CyclicInjective G n f)
  refine e.trans ?_
  refine { toFun := fun x => ⟨x.val.val,x.property⟩
           invFun := fun x => ⟨⟨x.val,(congrArg (fun k : ℕ => x.val^k) x.property).symm.trans (pow_orderOf_eq_one x.val)⟩,x.property⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl }

private theorem ph17TwoOrder {G : Type*} [Group G] (x : G) : orderOf x=2 ↔ x^2=1 ∧ x≠1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_iff

private theorem ph17FourOrder {G : Type*} [Group G] (x : G) : orderOf x=4 ↔ x^4=1 ∧ x^2≠1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro o
    exact ⟨o ▸ pow_orderOf_eq_one x,fun sq => (by decide : ¬ (4 : ℕ) ∣ 2)
      (o ▸ orderOf_dvd_of_pow_eq_one sq)⟩
  · rintro ⟨p,h⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h p

private abbrev Ph17KleinImages (G : Type*) [Group G] :=
  {z : G × G // z.1^2=1 ∧ z.2^2=1 ∧ z.1*z.2=z.2*z.1}

private def ph17X : Ph17K := (ph17Gen 2,1)
private def ph17Y : Ph17K := (1,ph17Gen 2)

private theorem ph17C2Cases (a : Ph17C 2) : a=1 ∨ a=ph17Gen 2 :=
  (by decide : ∀ a : Ph17C 2, a=1 ∨ a=ph17Gen 2) a

private theorem ph17KleinCases (a : Ph17K) : a=1 ∨ a=ph17X ∨ a=ph17Y ∨ a=ph17X*ph17Y :=
  (by decide : ∀ a : Ph17K, a=1 ∨ a=ph17X ∨ a=ph17Y ∨ a=ph17X*ph17Y) a

private theorem ph17KleinImageInjective {G : Type*} [Group G] (f : Ph17K →* G) :
    Function.Injective f ↔ f ph17X ≠ 1 ∧ f ph17Y ≠ 1 ∧ f ph17X ≠ f ph17Y := by
  constructor
  · intro h
    exact ⟨fun e => (by decide : ph17X ≠ 1) (h (e.trans (map_one f).symm)),
      fun e => (by decide : ph17Y ≠ 1) (h (e.trans (map_one f).symm)),
      fun e => (by decide : ph17X ≠ ph17Y) (h e)⟩
  · rintro ⟨nx,ny,nxy⟩
    apply f.ker_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro a ha
    apply mem_bot.mpr
    change f a=1 at ha
    rcases ph17KleinCases a with h|h|h|h
    · exact h
    · exact (nx (h ▸ ha)).elim
    · exact (ny (h ▸ ha)).elim
    · rw [h,map_mul] at ha
      have sq : f ph17X * f ph17X = 1 := by
        rw [← map_mul,(by decide : ph17X*ph17X=1),map_one]
      exact (nxy (mul_left_cancel (sq.trans ha.symm))).elim

private noncomputable def ph17KleinImages (G : Type*) [Group G] :
    (Ph17K →* G) ≃ Ph17KleinImages G := by
  let f : (Ph17K →* G) → Ph17KleinImages G := fun h =>
    ⟨(h ph17X,h ph17Y),by
      change h ph17X^2=1 ∧ h ph17Y^2=1 ∧ h ph17X*h ph17Y=h ph17Y*h ph17X
      rw [← map_pow,← map_pow,(by decide : ph17X^2=1),(by decide : ph17Y^2=1),map_one,
        ← map_mul,← map_mul,(by decide : ph17X*ph17Y=ph17Y*ph17X)]
      exact ⟨rfl,rfl,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro g h eq
    have eq1 : g ph17X=h ph17X := congrArg (fun z : Ph17KleinImages G => z.val.1) eq
    have eq2 : g ph17Y=h ph17Y := congrArg (fun z : Ph17KleinImages G => z.val.2) eq
    ext x
    rcases ph17KleinCases x with rfl|rfl|rfl|rfl
    · rw [map_one,map_one]
    · exact eq1
    · exact eq2
    · rw [map_mul,map_mul,eq1,eq2]
  · rintro ⟨⟨x,y⟩,hx,hy,hxy⟩
    let e := ph17CyclicImages G 2
    let u := e.symm ⟨x,hx⟩
    let v := e.symm ⟨y,hy⟩
    have ux : u (ph17Gen 2) = x := congrArg Subtype.val (e.apply_symm_apply _)
    have vy : v (ph17Gen 2) = y := congrArg Subtype.val (e.apply_symm_apply _)
    have c (a b : Ph17C 2) : v b * u a = u a * v b := by
      rcases ph17C2Cases a with rfl|rfl <;> rcases ph17C2Cases b with rfl|rfl <;>
        simp only [map_one,one_mul,mul_one,ux,vy,hxy]
    let m : Ph17K →* G := {
      toFun := fun z => u z.1 * v z.2
      map_one' := by change u 1 * v 1 = 1; simp
      map_mul' := fun a b => by
        change u (a.1*b.1) * v (a.2*b.2) = (u a.1*v a.2)*(u b.1*v b.2)
        rw [map_mul,map_mul,mul_assoc,← mul_assoc (u b.1),← c, mul_assoc]
        simp only [mul_assoc] }
    refine ⟨m,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change u (ph17Gen 2)*v 1=x
      rw [ux,map_one,mul_one]
    · change u 1*v (ph17Gen 2)=y
      rw [vy,map_one,one_mul]

private noncomputable def ph17InjectiveKleinImages (G : Type*) [Group G] :
    {f : Ph17K →* G // Function.Injective f} ≃
      {z : Ph17KleinImages G // z.val.1 ≠ 1 ∧ z.val.2 ≠ 1 ∧ z.val.1 ≠ z.val.2} := by
  apply (ph17KleinImages G).subtypeEquiv
  intro f
  exact ph17KleinImageInjective f

private theorem ph17D4CommuteRow (x : Ph17D) (sq : x^2=1) :
    Nat.card {y : Ph17D // y^2=1 ∧ x*y=y*x} =
      if x=1 ∨ x=DihedralGroup.r 2 then 6 else 4 := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide : ∀ x : Ph17D, x^2=1 →
    Fintype.card {y : Ph17D // y^2=1 ∧ x*y=y*x} =
      if x=1 ∨ x=DihedralGroup.r 2 then 6 else 4) x sq

private abbrev Ph17DihedralRoots := {x : Ph17D // x^2=1}

private def ph17DihedralPairsByFirst :
    Ph17KleinImages Ph17D ≃ Σ x : Ph17DihedralRoots, {y : Ph17D // y^2=1 ∧ x.val*y=y*x.val} where
  toFun z := ⟨⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩⟩
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem ph17DihedralPairCount :
    Nat.card (Ph17KleinImages Ph17D) = 28 := by
  rw [Nat.card_congr ph17DihedralPairsByFirst,Nat.card_sigma]
  have row (x : Ph17DihedralRoots) : Nat.card {y : Ph17D // y^2=1 ∧ x.val*y=y*x.val} =
      if x.val=1 ∨ x.val=DihedralGroup.r 2 then 6 else 4 := ph17D4CommuteRow x.val x.property
  simp_rw [row]
  decide

private def ph17KleinCarrier (i : Bool) : Finset Ph17D :=
  if i then {1,DihedralGroup.r 2,DihedralGroup.sr 0,DihedralGroup.sr 2}
  else {1,DihedralGroup.r 2,DihedralGroup.sr 1,DihedralGroup.sr 3}

private def ph17KleinD4Subgroup (i : Bool) : Subgroup Ph17D where
  carrier := ph17KleinCarrier i
  one_mem' := (by decide : ∀ i, 1 ∈ ph17KleinCarrier i) i
  mul_mem' := fun {a b} => (by decide : ∀ i a b, a ∈ ph17KleinCarrier i →
    b ∈ ph17KleinCarrier i → a*b ∈ ph17KleinCarrier i) i a b
  inv_mem' := fun {a} => (by decide : ∀ i a, a ∈ ph17KleinCarrier i →
    a⁻¹ ∈ ph17KleinCarrier i) i a

private abbrev Ph17InjectivePair (G : Type*) [Group G] :=
  {z : Ph17KleinImages G // z.val.1 ≠ 1 ∧ z.val.2 ≠ 1 ∧ z.val.1 ≠ z.val.2}

private def ph17PairImage (z : Ph17InjectivePair Ph17D) : Finset Ph17D :=
  {1,z.val.val.1,z.val.val.2,z.val.val.1*z.val.val.2}

private theorem ph17KleinD4ImageForms (z : Ph17InjectivePair Ph17D) :
    ph17PairImage z = ph17KleinCarrier true ∨ ph17PairImage z = ph17KleinCarrier false :=
  (by decide : ∀ z, ph17PairImage z = ph17KleinCarrier true ∨ ph17PairImage z = ph17KleinCarrier false) z

theorem exercise17EachDihedralKleinHasSixEmbeddings (i : Bool) :
    Nat.card {f : {f : Ph17K →* Ph17D // Function.Injective f} //
      f.val.range = ph17KleinD4Subgroup i} = 6 := by
  let e := ph17InjectiveKleinImages Ph17D
  have shape (f : {f : Ph17K →* Ph17D // Function.Injective f}) :
      (f.val.range : Set Ph17D) = (ph17PairImage (e f) : Set Ph17D) := by
    ext x
    change x ∈ f.val.range ↔ x ∈ ph17PairImage (e f)
    have mem : x ∈ ph17PairImage (e f) ↔ x=1 ∨ x=f.val ph17X ∨ x=f.val ph17Y ∨
        x=f.val ph17X*f.val ph17Y := by
      change x ∈ ({1,f.val ph17X,f.val ph17Y,f.val ph17X*f.val ph17Y} : Finset Ph17D) ↔ _
      simp only [Finset.mem_insert,Finset.mem_singleton]
    rw [mem]
    constructor
    · rintro ⟨a,rfl⟩
      rcases ph17KleinCases a with rfl|rfl|rfl|rfl
      · exact Or.inl (map_one _)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (map_mul _ _ _)))
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨1,map_one _⟩
      · exact ⟨ph17X,rfl⟩
      · exact ⟨ph17Y,rfl⟩
      · exact ⟨ph17X*ph17Y,map_mul _ _ _⟩
  let equiv : {f : {f : Ph17K →* Ph17D // Function.Injective f} // f.val.range = ph17KleinD4Subgroup i} ≃
      {z : Ph17InjectivePair Ph17D // ph17PairImage z = ph17KleinCarrier i} :=
    e.subtypeEquiv (fun f => show f.val.range = ph17KleinD4Subgroup i ↔
      ph17PairImage (e f) = ph17KleinCarrier i from by
    constructor
    · intro h
      exact Finset.coe_injective ((shape f).symm.trans (congrArg (fun S : Subgroup Ph17D => (S : Set Ph17D)) h))
    · intro h
      exact SetLike.coe_injective ((shape f).trans (congrArg (fun S : Finset Ph17D => (S : Set Ph17D)) h)))
  rw [Nat.card_congr equiv,Nat.card_eq_fintype_card]
  exact (by decide : ∀ b : Bool, Fintype.card {z : Ph17InjectivePair Ph17D //
    ph17PairImage z = ph17KleinCarrier b} = 6) i

private theorem ph17CyclicCount (G : Type*) [Group G] (n : ℕ) :
    Nat.card (Ph17C n →* G) = Nat.card {x : G // x^n=1} :=
  Nat.card_congr (ph17CyclicImages G n)

private theorem ph17CyclicInjectiveCountTwo (G : Type*) [Group G] :
    Nat.card {f : Ph17C 2 →* G // Function.Injective f} =
      Nat.card {x : G // x^2=1 ∧ x≠1} := by
  rw [Nat.card_congr (ph17InjectiveCyclicImages G 2),
    Nat.card_congr (Equiv.subtypeEquivRight ph17TwoOrder)]

private theorem ph17CyclicInjectiveCountFour (G : Type*) [Group G] :
    Nat.card {f : Ph17C 4 →* G // Function.Injective f} =
      Nat.card {x : G // x^4=1 ∧ x^2≠1} := by
  rw [Nat.card_congr (ph17InjectiveCyclicImages G 4),
    Nat.card_congr (Equiv.subtypeEquivRight ph17FourOrder)]

theorem exercise17CyclicAndKleinDihedralCounts :
    Nat.card (Ph17C 2 →* Ph17D) = 6 ∧
    Nat.card {f : Ph17C 2 →* Ph17D // Function.Injective f} = 5 ∧
    Nat.card (Ph17C 4 →* Ph17D) = 8 ∧
    Nat.card {f : Ph17C 4 →* Ph17D // Function.Injective f} = 2 ∧
    Nat.card (Ph17K →* Ph17D) = 28 ∧
    Nat.card {f : Ph17K →* Ph17D // Function.Injective f} = 12 := by
  rw [ph17CyclicCount,ph17CyclicCount,ph17CyclicInjectiveCountTwo,ph17CyclicInjectiveCountFour,
    Nat.card_congr (ph17KleinImages Ph17D),ph17DihedralPairCount,Nat.card_congr (ph17InjectiveKleinImages Ph17D)]
  simp only [Nat.card_eq_fintype_card]
  decide

theorem exercise17CyclicAndKleinQuaternionCounts :
    Nat.card (Ph17C 2 →* Ph17Q) = 2 ∧
    Nat.card {f : Ph17C 2 →* Ph17Q // Function.Injective f} = 1 ∧
    Nat.card (Ph17C 4 →* Ph17Q) = 8 ∧
    Nat.card {f : Ph17C 4 →* Ph17Q // Function.Injective f} = 6 ∧
    Nat.card (Ph17K →* Ph17Q) = 4 ∧
    Nat.card {f : Ph17K →* Ph17Q // Function.Injective f} = 0 := by
  rw [ph17CyclicCount,ph17CyclicCount,ph17CyclicInjectiveCountTwo,ph17CyclicInjectiveCountFour,
    Nat.card_congr (ph17KleinImages Ph17Q),Nat.card_congr (ph17InjectiveKleinImages Ph17Q)]
  simp only [Nat.card_eq_fintype_card]
  decide

theorem exercise18RejectedDivisibilityLine : ¬ Nat.card (Ph17C 2 →* Ph17D) ∣ Nat.card Ph17D := by
  rw [exercise17CyclicAndKleinDihedralCounts.1,DihedralGroup.nat_card]
  decide

end CyclicAndKleinIntoOrderEight

end

section

section RootAndRegroupedWitnesses
universe ph18U

private noncomputable def ph18Postcompose {T A B : Type*} [Group T] [Group A] [Group B]
    (e : A ≃* B) : (T →* A) ≃ (T →* B) where
  toFun f := e.toMonoidHom.comp f
  invFun f := e.symm.toMonoidHom.comp f
  left_inv f := by ext x; exact e.symm_apply_apply (f x)
  right_inv f := by ext x; exact e.apply_symm_apply (f x)

private def ph18CoordinateHoms (T A : Type*) [Group T] [Group A] (n : ℕ) :
    (T →* (Fin n → A)) ≃ (Fin n → T →* A) where
  toFun f := fun i =>
    { toFun := fun x => f x i
      map_one' := congrFun (f.map_one) i
      map_mul' := fun x y => congrFun (f.map_mul x y) i }
  invFun f := {
    toFun := fun x i => f i x
    map_one' := funext (fun i => (f i).map_one)
    map_mul' := fun x y => funext (fun i => (f i).map_mul x y) }
  left_inv _ := rfl
  right_inv _ := rfl

theorem exercise18RootCountsByCoordinates (A B T : Type*) [Group A] [Group B] [Group T]
    [Finite A] [Finite B] [Finite T] (n : ℕ) (np : 0 < n)
    (e : (Fin n → A) ≃* (Fin n → B)) : Nat.card (T →* A) = Nat.card (T →* B) := by
  let : Finite (T →* A) := FunLike.finite _
  let : Finite (T →* B) := FunLike.finite _
  have cs := Nat.card_congr (ph18Postcompose (T := T) e)
  rw [Nat.card_congr (ph18CoordinateHoms T A n),Nat.card_congr (ph18CoordinateHoms T B n),
    Nat.card_fun,Nat.card_fun,Nat.card_fin] at cs
  exact (Nat.pow_left_injective np.ne') cs

/-- Line E applies the incoming homomorphism-count theorem to the count equality. -/
noncomputable def exercise18RootIsomorphism (A B : Type ph18U) [Group A] [Group B] [Finite A] [Finite B]
    (n : ℕ) (np : 0 < n) (e : (Fin n → A) ≃* (Fin n → B)) : A ≃* B :=
  finiteGroupsIsoByKernelSortedHomCounts (fun T _ _ _ => exercise18RootCountsByCoordinates A B T n np e)

theorem exercise18RejectedSwapLine :
    let C := Multiplicative (ZMod 2)
    let e : C × C ≃* C × C := MulEquiv.prodComm
    (∀ x : C, (e (x,1)).1 = 1) ∧ ¬ Function.Injective (fun x : C => (e (x,1)).1) := by
  intro C e
  exact ⟨fun _ => rfl,fun inj => (by decide : (Multiplicative.ofAdd (1 : ZMod 2) : C) ≠ 1) (inj rfl)⟩

private def ph21BulkRegroup :
    (ZMod 2 × ZMod 3) × (ZMod 2 × ZMod 3) ≃+ (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

def exercise21TwoSixesRegroup :
    ZMod 6 × ZMod 6 ≃+ (ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3) :=
  let e := (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv
  (e.prodCongr e).trans ph21BulkRegroup

theorem exercise21TwoSixesFormula (x y : ℤ) :
    exercise21TwoSixesRegroup ((x : ZMod 6),(y : ZMod 6)) =
      (((x : ZMod 2),(y : ZMod 2)),((x : ZMod 3),(y : ZMod 3))) := by
  let e := ZMod.chineseRemainder (m := 2) (n := 3) (by decide)
  have ex := map_intCast e x
  have ey := map_intCast e y
  change (( (e (x : ZMod 6)).1,(e (y : ZMod 6)).1),((e (x : ZMod 6)).2,(e (y : ZMod 6)).2)) = _
  rw [ex,ey]
  rfl

theorem exercise21NeitherFactorIsSix :
    (¬ Nonempty (ZMod 6 ≃+ ZMod 2 × ZMod 2)) ∧ (¬ Nonempty (ZMod 6 ≃+ ZMod 3 × ZMod 3)) := by
  constructor <;> rintro ⟨e⟩ <;> have size := Nat.card_congr e.toEquiv <;>
    simp only [Nat.card_prod,Nat.card_zmod] at size <;> omega

end RootAndRegroupedWitnesses

end

section

section SequenceModels

abbrev Ph19Bit := ZMod 2
abbrev Ph19Sparse := ℕ →₀ Ph19Bit
abbrev Ph19Full := ℕ → Ph19Bit

private def ph19OptionNat : Option ℕ ≃ ℕ where
  toFun := fun o => o.elim 0 Nat.succ
  invFun := fun n => match n with
    | 0 => none
    | k+1 => some k
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

/-- Zero-based indices: the left summand has odd indices, hence even-numbered places. -/
private def ph19ParityNat : ℕ ⊕ ℕ ≃ ℕ where
  toFun := fun o => o.elim (fun n => 2*n+1) (fun n => 2*n)
  invFun := fun n => if n%2=0 then .inr (n/2) else .inl (n/2)
  left_inv := by
    rintro (n|n)
    · change (if (2*n+1)%2=0 then Sum.inr ((2*n+1)/2) else Sum.inl ((2*n+1)/2)) = Sum.inl n
      rw [ite_eq_right (by omega),show (2*n+1)/2=n by omega]
    · change (if (2*n)%2=0 then Sum.inr ((2*n)/2) else Sum.inl ((2*n)/2)) = Sum.inr n
      rw [ite_eq_left (by omega),show (2*n)/2=n by omega]
  right_inv := by
    intro n
    by_cases h : n%2=0
    · simp only [ite_eq_left h,Sum.elim_inr]
      omega
    · simp only [ite_eq_right h,Sum.elim_inl]
      omega

private def ph19SparseEval : Ph19Sparse →+ Ph19Full where
  toFun := fun f n => f n
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def ph19SparseConsOption : Ph19Bit × Ph19Sparse ≃+ (Option ℕ →₀ Ph19Bit) where
  toEquiv := Finsupp.optionEquiv.symm
  map_add' := by
    intro x y
    change (x.2+y.2).optionElim (x.1+y.1) = x.2.optionElim x.1+y.2.optionElim y.1
    exact Finsupp.optionElim_add _ _ _ _

noncomputable def exercise19SparseCons : Ph19Bit × Ph19Sparse ≃+ Ph19Sparse :=
  ph19SparseConsOption.trans (Finsupp.domCongr ph19OptionNat)

theorem exercise19SparseConsHead (x : Ph19Bit × Ph19Sparse) :
    exercise19SparseCons x 0 = x.1 := by
  change Finsupp.equivMapDomain ph19OptionNat (x.2.optionElim x.1) (ph19OptionNat none) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.optionElim_apply_none]

theorem exercise19SparseConsTail (x : Ph19Bit × Ph19Sparse) (n : ℕ) :
    exercise19SparseCons x (n+1) = x.2 n := by
  change Finsupp.equivMapDomain ph19OptionNat (x.2.optionElim x.1) (ph19OptionNat (some n)) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.optionElim_apply_some]

noncomputable def exercise19SparseInterleave : Ph19Sparse × Ph19Sparse ≃+ Ph19Sparse :=
  Finsupp.sumFinsuppAddEquivProdFinsupp.symm.trans (Finsupp.domCongr ph19ParityNat)

theorem exercise19SparseAtEvenPlace (x : Ph19Sparse × Ph19Sparse) (n : ℕ) :
    exercise19SparseInterleave x (2*n+1) = x.1 n := by
  change Finsupp.equivMapDomain ph19ParityNat (Finsupp.sumFinsuppAddEquivProdFinsupp.symm x)
    (ph19ParityNat (.inl n)) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl]

theorem exercise19SparseAtOddPlace (x : Ph19Sparse × Ph19Sparse) (n : ℕ) :
    exercise19SparseInterleave x (2*n) = x.2 n := by
  change Finsupp.equivMapDomain ph19ParityNat (Finsupp.sumFinsuppAddEquivProdFinsupp.symm x)
    (ph19ParityNat (.inr n)) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]

def exercise19FullCons : Ph19Bit × Ph19Full ≃+ Ph19Full where
  toFun x := fun n => match n with
    | 0 => x.1
    | k+1 => x.2 k
  invFun f := (f 0,fun n => f (n+1))
  left_inv _ := rfl
  right_inv _ := funext (fun n => by cases n <;> rfl)
  map_add' _ _ := funext (fun n => by cases n <;> rfl)

private def ph19FullSplitSum : Ph19Full × Ph19Full ≃+ (ℕ ⊕ ℕ → Ph19Bit) where
  toFun x := Sum.elim x.1 x.2
  invFun f := (fun n => f (.inl n),fun n => f (.inr n))
  left_inv _ := rfl
  right_inv _ := funext (by rintro (_|_) <;> rfl)
  map_add' _ _ := funext (by rintro (_|_) <;> rfl)

private def ph19Reindex (e : ℕ ⊕ ℕ ≃ ℕ) : (ℕ ⊕ ℕ → Ph19Bit) ≃+ Ph19Full where
  toFun f := f ∘ e.symm
  invFun f := f ∘ e
  left_inv f := funext (fun n => congrArg f (e.symm_apply_apply n))
  right_inv f := funext (fun n => congrArg f (e.apply_symm_apply n))
  map_add' _ _ := rfl

def exercise19FullInterleave : Ph19Full × Ph19Full ≃+ Ph19Full :=
  ph19FullSplitSum.trans (ph19Reindex ph19ParityNat)

theorem exercise19FullAtEvenPlace (x : Ph19Full × Ph19Full) (n : ℕ) :
    exercise19FullInterleave x (2*n+1) = x.1 n := by
  change Sum.elim x.1 x.2 (ph19ParityNat.symm (ph19ParityNat (.inl n))) = x.1 n
  rw [Equiv.symm_apply_apply]
  rfl

theorem exercise19FullAtOddPlace (x : Ph19Full × Ph19Full) (n : ℕ) :
    exercise19FullInterleave x (2*n) = x.2 n := by
  change Sum.elim x.1 x.2 (ph19ParityNat.symm (ph19ParityNat (.inr n))) = x.2 n
  rw [Equiv.symm_apply_apply]
  rfl

end SequenceModels

end

section

section SequenceDecompositions
open AddSubgroup
open scoped Pointwise

variable {W : Type*} [AddCommGroup W]

private def ph19Support (eval : W →+ Ph19Full) (allowed : ℕ → Prop) : AddSubgroup W where
  carrier := {x | ∀ n, ¬ allowed n → eval x n = 0}
  zero_mem' := fun n _ => congrFun eval.map_zero n
  add_mem' := by
    intro x y hx hy n hn
    change eval (x+y) n = 0
    rw [map_add,Pi.add_apply,hx n hn,hy n hn,add_zero]
  neg_mem' := by
    intro x hx n hn
    change eval (-x) n = 0
    rw [map_neg,Pi.neg_apply,hx n hn,neg_zero]

abbrev exercise19FirstLine (eval : W →+ Ph19Full) := ph19Support eval (· = 0)
abbrev exercise19ZeroHead (eval : W →+ Ph19Full) := ph19Support eval (· ≠ 0)
abbrev exercise19EvenPlaces (eval : W →+ Ph19Full) := ph19Support eval (fun n => n%2=1)
abbrev exercise19OddPlaces (eval : W →+ Ph19Full) := ph19Support eval (fun n => n%2=0)

private def ph19LeftFactor {U V : Type*} [AddGroup U] [AddGroup V] (e : U × V ≃+ W)
    (A : AddSubgroup W) (left : ∀ x : W, x ∈ A ↔ (e.symm x).2=0) : U ≃+ A where
  toFun := fun u => ⟨e (u,0),(left _).mpr (by rw [AddEquiv.symm_apply_apply])⟩
  invFun := fun x => (e.symm x.val).1
  left_inv u := by change (e.symm (e (u,0))).1 = u; rw [AddEquiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    have z := (left x.val).mp x.property
    change e ((e.symm x.val).1,0) = x.val
    rw [← z,Prod.eta,e.apply_symm_apply]
  map_add' u v := by
    apply Subtype.ext
    change e (u+v,0) = e (u,0)+e (v,0)
    rw [← map_add]
    exact congrArg e (Prod.ext rfl (zero_add 0).symm)

private def ph19RightFactor {U V : Type*} [AddGroup U] [AddGroup V] (e : U × V ≃+ W)
    (B : AddSubgroup W) (right : ∀ x : W, x ∈ B ↔ (e.symm x).1=0) : V ≃+ B :=
  ph19LeftFactor (AddEquiv.prodComm.trans e) B right

private theorem ph19InternalSplit {U V : Type*} [AddGroup U] [AddGroup V] (e : U × V ≃+ W)
    (A B : AddSubgroup W) (left : ∀ x : W, x ∈ A ↔ (e.symm x).2=0)
    (right : ∀ x : W, x ∈ B ↔ (e.symm x).1=0) :
    A ⊓ B = ⊥ ∧ (A : Set W) + (B : Set W) = Set.univ := by
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    apply mem_bot.mpr
    apply e.symm.injective
    rw [map_zero]
    exact Prod.ext ((right x).mp hx.2) ((left x).mp hx.1)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    refine ⟨e (u,0),(left _).mpr (by rw [AddEquiv.symm_apply_apply]),
      e (0,v),(right _).mpr (by rw [AddEquiv.symm_apply_apply]),?_⟩
    change e (u,0) + e (0,v) = e (u,v)
    rw [← map_add]
    exact congrArg e (Prod.ext (add_zero _) (zero_add _))

private theorem ph19Decomposition {W : Type*} [AddCommGroup W] [Infinite W]
    (eval : W →+ Ph19Full) (inj : Function.Injective eval)
    (first : Ph19Bit × W ≃+ W) (parity : W × W ≃+ W)
    (head : ∀ x : Ph19Bit × W, eval (first x) 0 = x.1)
    (tail : ∀ (x : Ph19Bit × W) (n : ℕ), eval (first x) (n+1) = eval x.2 n)
    (ev : ∀ (x : W × W) (n : ℕ), eval (parity x) (2*n+1) = eval x.1 n)
    (od : ∀ (x : W × W) (n : ℕ), eval (parity x) (2*n) = eval x.2 n) :
    let A := exercise19FirstLine eval
    let G := exercise19ZeroHead eval
    let B := exercise19EvenPlaces eval
    let H := exercise19OddPlaces eval
    A ⊓ G = ⊥ ∧ (A : Set W) + (G : Set W) = Set.univ ∧
      B ⊓ H = ⊥ ∧ (B : Set W) + (H : Set W) = Set.univ ∧
      Nonempty (G ≃+ H) ∧ Nonempty (A × G ≃+ B × H) ∧
      Nat.card A = 2 ∧ Infinite B ∧ ¬ Nonempty (A ≃+ B) := by
  intro A G B H
  have ah (x : W) : x ∈ A ↔ (first.symm x).2=0 := by
    obtain ⟨⟨a,t⟩,rfl⟩ := first.surjective x
    rw [AddEquiv.symm_apply_apply]
    change (∀ n, n ≠ 0 → eval (first (a,t)) n=0) ↔ t=0
    constructor
    · intro h
      apply inj
      funext n
      rw [map_zero,Pi.zero_apply,← tail (a,t)]
      exact h (n+1) (by omega)
    · rintro rfl (n|n) neq
      · exact (neq rfl).elim
      · rw [tail,map_zero,Pi.zero_apply]
  have gh (x : W) : x ∈ G ↔ (first.symm x).1=0 := by
    obtain ⟨⟨a,t⟩,rfl⟩ := first.surjective x
    rw [AddEquiv.symm_apply_apply]
    change (∀ n, ¬ n ≠ 0 → eval (first (a,t)) n=0) ↔ a=0
    constructor
    · intro h
      exact (head (a,t)).symm.trans (h 0 (by simp))
    · intro z n hn
      obtain rfl : n=0 := by omega
      exact (head (a,t)).trans z
  have bh (x : W) : x ∈ B ↔ (parity.symm x).2=0 := by
    obtain ⟨⟨a,t⟩,rfl⟩ := parity.surjective x
    rw [AddEquiv.symm_apply_apply]
    change (∀ n, n%2 ≠ 1 → eval (parity (a,t)) n=0) ↔ t=0
    constructor
    · intro h
      apply inj
      funext n
      rw [map_zero,Pi.zero_apply,← od (a,t)]
      exact h (2*n) (by omega)
    · rintro rfl n hn
      have even : n=2*(n/2) := by omega
      rw [even,od,map_zero,Pi.zero_apply]
  have hh (x : W) : x ∈ H ↔ (parity.symm x).1=0 := by
    obtain ⟨⟨a,t⟩,rfl⟩ := parity.surjective x
    rw [AddEquiv.symm_apply_apply]
    change (∀ n, n%2 ≠ 0 → eval (parity (a,t)) n=0) ↔ a=0
    constructor
    · intro h
      apply inj
      funext n
      rw [map_zero,Pi.zero_apply,← ev (a,t)]
      exact h (2*n+1) (by omega)
    · rintro rfl n hn
      have odd : n=2*(n/2)+1 := by omega
      rw [odd,ev,map_zero,Pi.zero_apply]
  let eA := ph19LeftFactor first A ah
  let eG := ph19RightFactor first G gh
  let eB := ph19LeftFactor parity B bh
  let eH := ph19RightFactor parity H hh
  have ag := ph19InternalSplit first A G ah gh
  have bh' := ph19InternalSplit parity B H bh hh
  let : Finite A := Finite.of_equiv Ph19Bit eA.toEquiv
  let infB : Infinite B := Infinite.of_injective eB eB.injective
  exact ⟨ag.1,ag.2,bh'.1,bh'.2,⟨eG.symm.trans eH⟩,⟨(eA.symm.prodCongr eG.symm).trans
    (first.trans (parity.symm.trans (eB.prodCongr eH)))⟩,
    (Nat.card_congr eA.symm.toEquiv).trans (Nat.card_zmod 2),infB,by
      rintro ⟨e⟩
      exact (not_finite_iff_infinite.mpr infB) (Finite.of_equiv A e.toEquiv)⟩

private abbrev ph19SparseConclusion :=
  let A := exercise19FirstLine ph19SparseEval
  let G := exercise19ZeroHead ph19SparseEval
  let B := exercise19EvenPlaces ph19SparseEval
  let H := exercise19OddPlaces ph19SparseEval
  A ⊓ G = ⊥ ∧ (A : Set Ph19Sparse) + (G : Set Ph19Sparse) = Set.univ ∧
    B ⊓ H = ⊥ ∧ (B : Set Ph19Sparse) + (H : Set Ph19Sparse) = Set.univ ∧
    Nonempty (G ≃+ H) ∧ Nonempty (A × G ≃+ B × H) ∧
    Nat.card A = 2 ∧ Infinite B ∧ ¬ Nonempty (A ≃+ B)

theorem exercise19SparseDecompositions : ph19SparseConclusion := by
  let : Infinite Ph19Sparse := Infinite.of_injective
    (fun n => Finsupp.single n (1 : Ph19Bit)) (Finsupp.single_left_injective (by decide))
  exact ph19Decomposition ph19SparseEval (fun _ _ h => Finsupp.ext (congrFun h))
    exercise19SparseCons exercise19SparseInterleave
    exercise19SparseConsHead exercise19SparseConsTail
    exercise19SparseAtEvenPlace exercise19SparseAtOddPlace

private abbrev ph19FullConclusion :=
  let A := exercise19FirstLine (AddMonoidHom.id Ph19Full)
  let G := exercise19ZeroHead (AddMonoidHom.id Ph19Full)
  let B := exercise19EvenPlaces (AddMonoidHom.id Ph19Full)
  let H := exercise19OddPlaces (AddMonoidHom.id Ph19Full)
  A ⊓ G = ⊥ ∧ (A : Set Ph19Full) + (G : Set Ph19Full) = Set.univ ∧
    B ⊓ H = ⊥ ∧ (B : Set Ph19Full) + (H : Set Ph19Full) = Set.univ ∧
    Nonempty (G ≃+ H) ∧ Nonempty (A × G ≃+ B × H) ∧
    Nat.card A = 2 ∧ Infinite B ∧ ¬ Nonempty (A ≃+ B)

theorem exercise19FullDecompositions : ph19FullConclusion := by
  let : Infinite Ph19Sparse := Infinite.of_injective
    (fun n => Finsupp.single n (1 : Ph19Bit)) (Finsupp.single_left_injective (by decide))
  let : Infinite Ph19Full := Infinite.of_injective ph19SparseEval (fun _ _ h => Finsupp.ext (congrFun h))
  exact ph19Decomposition (AddMonoidHom.id Ph19Full) (fun _ _ h => h)
    exercise19FullCons exercise19FullInterleave
    (fun _ => rfl) (fun _ _ => rfl) exercise19FullAtEvenPlace exercise19FullAtOddPlace

theorem exercise19SparseCyclicTwoHomomorphismsInfinite : Infinite (ZMod 2 →+ Ph19Sparse) := by
  let : Infinite Ph19Sparse := Infinite.of_injective
    (fun n => Finsupp.single n (1 : Ph19Bit)) (Finsupp.single_left_injective (by decide))
  let f (z : Ph19Sparse) : ZMod 2 →+ Ph19Sparse :=
    ZMod.lift 2 ⟨zmultiplesHom Ph19Sparse z,by
      change (2 : ℤ) • z = 0
      ext n
      exact (by decide : ∀ t : Ph19Bit, (2 : ℤ) • t = 0) (z n)⟩
  apply Infinite.of_injective f
  intro x y eq
  have value (w : Ph19Sparse) : f w 1 = w := by
    change ZMod.lift 2 _ 1 = w
    rw [← Int.cast_one,ZMod.lift_coe]
    exact one_zsmul w
  exact (value x).symm.trans ((congrArg (fun h : ZMod 2 →+ Ph19Sparse => h 1) eq).trans (value y))

end SequenceDecompositions

end

section

section CountHomomorphismsByImage
open Subgroup
open scoped BigOperators

universe u

private abbrev ProdHomSurjections (X T : Type*) [Group X] [Group T] :=
  {f : X →* T // Function.Surjective f}

private local instance ph20FiniteSurjections {X T : Type*} [Group X] [Group T]
    [Finite X] [Finite T] : Finite (ProdHomSurjections X T) := by
  let : Finite (X →* T) := FunLike.finite _
  exact Finite.of_injective Subtype.val Subtype.val_injective

/-- A homomorphism has one image, and its restriction to that image is onto. -/
private noncomputable def ph20SortByImage {X T : Type*} [Group X] [Group T] :
    (Σ K : Subgroup T, ProdHomSurjections X K) ≃ (X →* T) := by
  let f : (Σ K : Subgroup T, ProdHomSurjections X K) → (X →* T) :=
    fun z => z.1.subtype.comp z.2.val
  have ran (K : Subgroup T) (g : ProdHomSurjections X K) :
      (f ⟨K,g⟩).range = K := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact (g.val a).property
    · intro hx
      obtain ⟨a,e⟩ := g.property ⟨x,hx⟩
      exact ⟨a,congrArg Subtype.val e⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨S,g⟩ ⟨T,h⟩ eq
    have same := (ran S g).symm.trans ((congrArg MonoidHom.range eq).trans (ran T h))
    subst T
    congr 1
    apply Subtype.ext
    ext x
    exact congrArg (fun e : X →* _ => e x) eq
  · intro g
    refine ⟨⟨g.range,⟨g.rangeRestrict,g.rangeRestrict_surjective⟩⟩,?_⟩
    rfl

theorem exercise20HomCountByImage {X T : Type*} [Group X] [Group T] [Finite X] [Finite T]
    [Fintype (Subgroup T)] :
    Nat.card (X →* T) = ∑ K : Subgroup T, Nat.card (ProdHomSurjections X K) := by
  rw [← Nat.card_congr ph20SortByImage,Nat.card_sigma]

private noncomputable def ph20SurjectionsIso {X S T : Type*} [Group X] [Group S] [Group T]
    (e : S ≃* T) : ProdHomSurjections X S ≃ ProdHomSurjections X T where
  toFun f := ⟨e.toMonoidHom.comp f.val,e.surjective.comp f.property⟩
  invFun f := ⟨e.symm.toMonoidHom.comp f.val,e.symm.surjective.comp f.property⟩
  left_inv f := by apply Subtype.ext; ext x; exact e.symm_apply_apply (f.val x)
  right_inv f := by apply Subtype.ext; ext x; exact e.apply_symm_apply (f.val x)

private theorem ph20SortProperImage {X T : Type*} [Group X] [Group T] [Finite X] [Finite T]
    [Fintype (Subgroup T)] [DecidableEq (Subgroup T)] :
    Nat.card (X →* T) =
      (∑ K ∈ Finset.univ.erase (⊤ : Subgroup T), Nat.card (ProdHomSurjections X K)) +
        Nat.card (ProdHomSurjections X T) := by
  rw [exercise20HomCountByImage,← Finset.sum_erase_add _ _ (Finset.mem_univ (⊤ : Subgroup T))]
  congr 1
  exact Nat.card_congr (ph20SurjectionsIso Subgroup.topEquiv)

private theorem ph20CountOntoInduction (G H : Type u) [Group G] [Group H] [Finite G] [Finite H]
    (all : ∀ (T : Type u) [Group T] [Finite T], Nat.card (G →* T) = Nat.card (H →* T))
    (k : ℕ) : ∀ (T : Type u) [Group T] [Finite T], Nat.card T = k →
      Nat.card (ProdHomSurjections G T) = Nat.card (ProdHomSurjections H T) := by
  classical
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T _ _ hk
    let : Fintype (Subgroup T) := Fintype.ofFinite _
    have same := all T
    rw [ph20SortProperImage,ph20SortProperImage] at same
    have sum : (∑ K ∈ Finset.univ.erase (⊤ : Subgroup T), Nat.card (ProdHomSurjections G K)) =
        ∑ K ∈ Finset.univ.erase (⊤ : Subgroup T), Nat.card (ProdHomSurjections H K) := by
      apply Finset.sum_congr rfl
      intro K hK
      have pr := (Finset.mem_erase.mp hK).1
      have lt : Nat.card K < k := by
        have l := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr pr)
        rwa [Subgroup.card_top,hk] at l
      exact ih (Nat.card K) lt K rfl
    rw [sum] at same
    exact Nat.add_left_cancel same

theorem exercise20OutgoingHomCountsDetermineGroup (G H : Type u) [Group G] [Group H] [Finite G] [Finite H]
    (all : ∀ (T : Type u) [Group T] [Finite T], Nat.card (G →* T) = Nat.card (H →* T)) :
    Nonempty (G ≃* H) := by
  have same (T : Type u) [Group T] [Finite T] :=
    ph20CountOntoInduction G H all (Nat.card T) T rfl
  have count (T : Type u) [Group T] [Finite T] : 0 < Nat.card (ProdHomSurjections T T) := by
    let : Nonempty (ProdHomSurjections T T) := ⟨⟨MonoidHom.id T,fun x => ⟨x,rfl⟩⟩⟩
    exact Finite.card_pos
  have ng : Nonempty (ProdHomSurjections G H) := Finite.card_pos_iff.mp ((same H).symm ▸ count H)
  have nh : Nonempty (ProdHomSurjections H G) := Finite.card_pos_iff.mp ((same G) ▸ count G)
  obtain ⟨f,sf⟩ := ng
  obtain ⟨g,sg⟩ := nh
  have equal := le_antisymm (Nat.card_le_card_of_surjective g sg) (Nat.card_le_card_of_surjective f sf)
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sf,equal⟩)⟩

end CountHomomorphismsByImage

end

end

end Arche.Lessons.Products.ProductHomomorphisms
