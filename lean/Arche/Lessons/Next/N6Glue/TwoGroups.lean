import Arche.Lessons.Category.Pushouts
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Tactic

/-!
Groups and rings that are glued. `Pushout f g i j` is the universal property of `Universal`. The groups
of part (a) are written additively: `AddGrpCat` is the category of all groups in additive notation, and
its groups need not be commutative.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.TwoGroups

open CategoryTheory Arche.Lessons.Category Universal Equiv

universe u

/-! ### Step 1: two cyclic groups -/

/-- The projection from the integers. -/
abbrev proj (m : ℕ) : ℤ →+ ZMod m := Int.castAddHom (ZMod m)

/-- The projection from `ℤ/m` to `ℤ/d`, for a divisor `d` of `m`. -/
abbrev down {d m : ℕ} (h : d ∣ m) : ZMod m →+ ZMod d := (ZMod.castHom h (ZMod d)).toAddMonoidHom

theorem down_one {d m : ℕ} (h : d ∣ m) : down h 1 = 1 := map_one (ZMod.castHom h (ZMod d))

/-- A homomorphism out of `ℤ/m` is known from its value at `1`. -/
theorem fromOne {m : ℕ} {T : Type*} [AddGroup T] {a b : ZMod m →+ T} (h : a 1 = b 1) : a = b := by
  have same : a.comp (proj m) = b.comp (proj m) := AddMonoidHom.ext_int (by simpa using h)
  ext x
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  exact DFunLike.congr_fun same z

/-- Since `d` is a sum of multiples of `m` and `n`, an element killed by `m` and `n` is killed by `d`. -/
theorem killed {T : Type*} [AddGroup T] {m n : ℕ} {t : T} (hm : m • t = 0) (hn : n • t = 0) :
    (Nat.gcd m n : ℤ) • t = 0 := by
  rw [Nat.gcd_eq_gcd_ab, add_zsmul, mul_comm (m : ℤ), mul_comm (n : ℤ), mul_zsmul, mul_zsmul,
    natCast_zsmul, natCast_zsmul, hm, hn, zsmul_zero, zsmul_zero, add_zero]

theorem order {T : Type*} [AddGroup T] {m : ℕ} (a : ZMod m →+ T) : m • a 1 = 0 := by
  rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]

theorem cyclic_factor {T : Type*} [AddGroup T] (m n : ℕ) (a : ZMod m →+ T) (b : ZMod n →+ T)
    (h : a.comp (proj m) = b.comp (proj n)) :
    ∃! v : ZMod (Nat.gcd m n) →+ T,
      v.comp (down (Nat.gcd_dvd_left m n)) = a ∧ v.comp (down (Nat.gcd_dvd_right m n)) = b := by
  -- the class of `1` goes to one element `t`
  have same : a 1 = b 1 := by simpa using DFunLike.congr_fun h 1
  have kill : (Nat.gcd m n : ℤ) • a 1 = 0 := killed (order a) (same ▸ order b)
  let v : ZMod (Nat.gcd m n) →+ T :=
    ZMod.lift _ ⟨zmultiplesHom T (a 1), by simpa using kill⟩
  have v1 : v 1 = a 1 := by
    have := ZMod.lift_coe (Nat.gcd m n) ⟨zmultiplesHom T (a 1), by simpa using kill⟩ 1
    simpa using this
  refine ⟨v, ⟨fromOne ?_, fromOne ?_⟩, ?_⟩
  · exact (congrArg v (down_one _)).trans v1
  · exact (congrArg v (down_one _)).trans (v1.trans same)
  · rintro w ⟨hw, -⟩
    refine fromOne (Eq.trans ?_ v1.symm)
    exact (congrArg w (down_one _)).symm.trans (DFunLike.congr_fun hw 1)

theorem cyclic (m n : ℕ) :
    Pushout (AddGrpCat.ofHom (proj m)) (AddGrpCat.ofHom (proj n))
      (AddGrpCat.ofHom (down (Nat.gcd_dvd_left m n)))
      (AddGrpCat.ofHom (down (Nat.gcd_dvd_right m n))) := by
  refine ⟨AddGrpCat.hom_ext (AddMonoidHom.ext_int ?_), fun T a b h => ?_⟩
  · change down (Nat.gcd_dvd_left m n) ((1 : ℤ) : ZMod m) =
      down (Nat.gcd_dvd_right m n) ((1 : ℤ) : ZMod n)
    rw [Int.cast_one, Int.cast_one, down_one, down_one]
  obtain ⟨v, ⟨ha, hb⟩, only⟩ := cyclic_factor m n a.hom b.hom (congrArg AddGrpCat.Hom.hom h)
  exact ⟨AddGrpCat.ofHom v, ⟨AddGrpCat.hom_ext ha, AddGrpCat.hom_ext hb⟩, fun w hw =>
    AddGrpCat.hom_ext (only w.hom
      ⟨congrArg AddGrpCat.Hom.hom hw.1, congrArg AddGrpCat.Hom.hom hw.2⟩)⟩

/-- Nothing is left of `ℤ/2` and `ℤ/3`. -/
theorem two_three {Q : AddGrpCat.{0}} (i : AddGrpCat.of (ZMod 2) ⟶ Q) (j : AddGrpCat.of (ZMod 3) ⟶ Q)
    (h : Pushout (AddGrpCat.ofHom (proj 2)) (AddGrpCat.ofHom (proj 3)) i j) : Subsingleton Q := by
  obtain ⟨v, -, iso, -⟩ := (Pushouts.dual AddGrpCat).2.1 (cyclic 2 3) h
  have onto : Function.Surjective v.hom := (ConcreteCategory.bijective_of_isIso v).2
  have : Subsingleton (ZMod (Nat.gcd 2 3)) := (inferInstance : Subsingleton (ZMod 1))
  exact onto.subsingleton

/-! ### Step 2: the same maps among commutative rings -/

/-- `d` is `0` in `T` exactly if `m` and `n` are. -/
theorem zero_iff {T : Type*} [CommRing T] (m n : ℕ) :
    ((m : T) = 0 ∧ (n : T) = 0) ↔ ((Nat.gcd m n : ℕ) : T) = 0 := by
  constructor
  · rintro ⟨hm, hn⟩
    have := congrArg (Int.cast : ℤ → T) (Nat.gcd_eq_gcd_ab m n)
    push_cast at this
    rw [this, hm, hn, zero_mul, zero_mul, add_zero]
  · intro h
    constructor
    · obtain ⟨c, hc⟩ := Nat.gcd_dvd_left m n
      rw [hc, Nat.cast_mul, h, zero_mul]
    · obtain ⟨c, hc⟩ := Nat.gcd_dvd_right m n
      rw [hc, Nat.cast_mul, h, zero_mul]

/-- There is a homomorphism `ℤ/m → T` exactly if `m` is `0` in `T`, and at most one. -/
theorem ring_maps {T : Type*} [CommRing T] (m : ℕ) :
    (Nonempty (ZMod m →+* T) ↔ (m : T) = 0) ∧ Subsingleton (ZMod m →+* T) := by
  refine ⟨⟨fun ⟨a⟩ => ?_, fun h => ?_⟩, ⟨fun a b => ?_⟩⟩
  · rw [← map_natCast a, ZMod.natCast_self, map_zero]
  · let v : ZMod m →+ T := ZMod.lift m ⟨Int.castAddHom T, by simpa using h⟩
    have value (z : ℤ) : v (z : ZMod m) = (z : T) := ZMod.lift_coe m _ z
    refine ⟨{ v with map_one' := ?_, map_mul' := fun x y => ?_ }⟩
    · simpa using value 1
    · obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
      change v (x * y) = v x * v y
      rw [← Int.cast_mul, value, value, value, Int.cast_mul]
  · refine RingHom.ext fun x => ?_
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, map_intCast]

theorem rings (m n : ℕ) :
    Pushout (CommRingCat.ofHom (Int.castRingHom (ZMod m))) (CommRingCat.ofHom (Int.castRingHom (ZMod n)))
      (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))))
      (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)))) := by
  refine ⟨CommRingCat.hom_ext (RingHom.ext_int _ _), fun T a b _ => ?_⟩
  have hd : ((Nat.gcd m n : ℕ) : T) = 0 :=
    (zero_iff m n).mp ⟨(ring_maps m).1.mp ⟨a.hom⟩, (ring_maps n).1.mp ⟨b.hom⟩⟩
  obtain ⟨v⟩ := (ring_maps (Nat.gcd m n)).1.mpr hd
  exact ⟨CommRingCat.ofHom v, ⟨CommRingCat.hom_ext ((ring_maps m).2.elim _ _),
    CommRingCat.hom_ext ((ring_maps n).2.elim _ _)⟩,
    fun w _ => CommRingCat.hom_ext ((ring_maps _).2.elim _ _)⟩

/-! ### Step 3: gluing to the trivial group -/

/-- The smallest normal subgroup of `X` that contains `f(Z)`. -/
abbrev N {X Z : Type*} [Group X] [Group Z] (f : Z →* X) : Subgroup X :=
  Subgroup.normalClosure (Set.range f)

theorem toTrivial {X Z : Type u} [Group X] [Group Z] (f : Z →* X) :
    Pushout (GrpCat.ofHom f) (GrpCat.ofHom (1 : Z →* PUnit.{u + 1}))
      (GrpCat.ofHom (QuotientGroup.mk' (N f))) (GrpCat.ofHom (1 : PUnit.{u + 1} →* X ⧸ N f)) := by
  refine ⟨GrpCat.hom_ext (MonoidHom.ext fun z => ?_), fun T a b h => ?_⟩
  · exact (QuotientGroup.eq_one_iff (N := N f) (f z)).mpr (Subgroup.subset_normalClosure ⟨z, rfl⟩)
  -- `a` is trivial on `f(Z)`, so on the normal subgroup `N`
  have trivial (z : Z) : a.hom (f z) = 1 :=
    (DFunLike.congr_fun (congrArg GrpCat.Hom.hom h) z).trans (map_one b.hom)
  have le : N f ≤ a.hom.ker := Subgroup.normalClosure_le_normal (by
    rintro _ ⟨z, rfl⟩
    exact trivial z)
  refine ⟨GrpCat.ofHom (QuotientGroup.lift (N f) a.hom le), ⟨GrpCat.hom_ext ?_, GrpCat.hom_ext ?_⟩, ?_⟩
  · ext x
    rfl
  · ext x
    exact (map_one _).trans (map_one b.hom).symm
  · rintro w ⟨hw, -⟩
    refine GrpCat.hom_ext (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_))
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hw) x

/-- What a pushout with the trivial group looks like: `X` maps onto it, with the kernel `N`. -/
theorem left {X Z : Type u} [Group X] [Group Z] (f : Z →* X) {Q : GrpCat.{u}} (i : GrpCat.of X ⟶ Q)
    (j : GrpCat.of PUnit.{u + 1} ⟶ Q)
    (h : Pushout (GrpCat.ofHom f) (GrpCat.ofHom (1 : Z →* PUnit.{u + 1})) i j) :
    Nonempty (X ⧸ N f ≃* Q) := by
  obtain ⟨v, -, iso, -⟩ := (Pushouts.dual GrpCat).2.1 (toTrivial f) h
  exact ⟨(asIso v).groupIsoToMulEquiv⟩

/-! ### Step 4: the symmetric group -/

/-- The conjugates of `(1 2)` generate `S₃`, by cat.coequalisers.groups-and-sets. -/
theorem all : N Coequalisers.inc = ⊤ := by
  rw [← Coequalisers.closureAll]
  refine le_antisymm (Subgroup.normalClosure_mono ?_) (Subgroup.normalClosure_mono ?_)
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp [Coequalisers.one]⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp [Coequalisers.one]⟩

/-- The subgroup `A₃` is normal, so it is its own normal closure. -/
theorem normal : N (alternatingGroup (Fin 3)).subtype = alternatingGroup (Fin 3) := by
  have range : Set.range (alternatingGroup (Fin 3)).subtype = (alternatingGroup (Fin 3) : Set _) :=
    Subtype.range_coe
  rw [N, range]
  exact Subgroup.normalClosure_eq_self _

/-- x.cat.glue.two-groups.solution, parts (a) to (d). -/
theorem twoGroups :
    -- (a)
    ((∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        Pushout (AddGrpCat.ofHom (proj m)) (AddGrpCat.ofHom (proj n))
          (AddGrpCat.ofHom (down (Nat.gcd_dvd_left m n)))
          (AddGrpCat.ofHom (down (Nat.gcd_dvd_right m n)))) ∧
      ∀ {Q : AddGrpCat.{0}} (i : AddGrpCat.of (ZMod 2) ⟶ Q) (j : AddGrpCat.of (ZMod 3) ⟶ Q),
        Pushout (AddGrpCat.ofHom (proj 2)) (AddGrpCat.ofHom (proj 3)) i j → Subsingleton Q) ∧
    -- (b)
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      Pushout (CommRingCat.ofHom (Int.castRingHom (ZMod m)))
        (CommRingCat.ofHom (Int.castRingHom (ZMod n)))
        (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))))
        (CommRingCat.ofHom (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))))) ∧
    -- (c)
    (∀ {X Z : Type u} [Group X] [Group Z] (f : Z →* X),
      Pushout (GrpCat.ofHom f) (GrpCat.ofHom (1 : Z →* PUnit.{u + 1}))
        (GrpCat.ofHom (QuotientGroup.mk' (N f))) (GrpCat.ofHom (1 : PUnit.{u + 1} →* X ⧸ N f))) ∧
    -- (d)
    (∀ {Q : GrpCat.{0}} (i : GrpCat.of (Perm (Fin 3)) ⟶ Q) (j : GrpCat.of PUnit.{1} ⟶ Q),
      Pushout (GrpCat.ofHom Coequalisers.inc)
        (GrpCat.ofHom (1 : Coequalisers.Two →* PUnit.{1})) i j → Subsingleton Q) ∧
    ∀ {Q : GrpCat.{0}} (i : GrpCat.of (Perm (Fin 3)) ⟶ Q) (j : GrpCat.of PUnit.{1} ⟶ Q),
      Pushout (GrpCat.ofHom (alternatingGroup (Fin 3)).subtype)
        (GrpCat.ofHom (1 : alternatingGroup (Fin 3) →* PUnit.{1})) i j →
      Nonempty (Perm (Fin 3) ⧸ alternatingGroup (Fin 3) ≃* Q) ∧ Nat.card Q = 2 := by
  refine ⟨⟨fun m n _ _ => cyclic m n, two_three⟩, fun m n _ _ => rings m n, fun f => toTrivial f,
    fun {Q} i j h => ?_, fun {Q} i j h => ?_⟩
  · obtain ⟨e⟩ := left _ i j h
    have : Subsingleton (Perm (Fin 3) ⧸ N Coequalisers.inc) :=
      all ▸ QuotientGroup.subsingleton_quotient_top
    exact e.symm.toEquiv.subsingleton
  · obtain ⟨e⟩ := left _ i j h
    let e' := (QuotientGroup.quotientMulEquivOfEq normal).symm.trans e
    exact ⟨⟨e'⟩, (Nat.card_congr e'.toEquiv).symm.trans alternatingGroup.index_eq_two⟩

end Arche.Lessons.Next.N6Glue.TwoGroups
