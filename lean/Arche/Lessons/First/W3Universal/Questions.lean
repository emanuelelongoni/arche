import Arche.Lessons.First.W3Universal.Arrows
import Arche.Lessons.First.W3Natural.PowerMaps
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
Functors to sets as questions: five questions that one object answers, one question that no object
answers, and the symmetries of two questions. Groups are written multiplicatively and lie in any universe
`u`. The group of integers `Z`, its elements `num k`, the homomorphism `through b : num k ↦ b ^ k`, the
functor `U` (a group to its set of elements) and the power maps come from the file on
`cat.natural.power-maps`; the definition of a universal element comes from `Arrows`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Universal.Questions

open CategoryTheory Opposite Polynomial
open Arche.Lessons.First.W3Natural.PowerMaps
open Arche.Lessons.First.W3Universal.Arrows (IsUniversalElement IsUniversalElementOp)

universe u

/-! ### Elements of a group -/

/-- Every integer is a power of the number `1`. -/
theorem num_power (z : Z.{u}) : z = num 1 ^ value z := by
  have h : value ((num 1 : Z.{u}) ^ value z) = value z := one_pow (value z)
  exact ULift.ext h.symm

/-- A homomorphism with `h(1) = b` is `n ↦ b ^ n`. -/
theorem known {B : Type u} [Group B] {b : B} (h : Z.{u} →* B) (h1 : h (num 1) = b) (z : Z.{u}) :
    h z = b ^ value z := by
  conv_lhs => rw [num_power z]
  rw [map_zpow, h1]

theorem elements_universal : IsUniversalElement U.{u} (GrpCat.of Z.{u}) (num 1) := fun _ b =>
  ⟨GrpCat.ofHom (through b), through_one b, fun h h1 => GrpCat.hom_ext (MonoidHom.ext fun z =>
    known h.hom h1 z)⟩

/-! ### Solutions of an equation -/

/-- The functor `B ↦ {b ∈ B | b ^ n = e}`. -/
def roots (n : ℕ) : GrpCat.{u} ⥤ Type u where
  obj B := {b : B // b ^ n = 1}
  map f := TypeCat.ofHom fun b => ⟨f b.1, by
    have : f.hom (b.1 ^ n) = 1 := by rw [b.2, map_one]
    rwa [map_pow] at this⟩

/-- The group `ℤ/n`. -/
abbrev Zmod (n : ℕ) : Type u := ULift.{u} (Multiplicative (ZMod n))

/-- The class `k + nℤ`. -/
def cls (n : ℕ) (k : ℤ) : Zmod.{u} n := ⟨Multiplicative.ofAdd (k : ZMod n)⟩

theorem cls_power (n : ℕ) (k : ℤ) : cls.{u} n k = cls n 1 ^ k := by
  apply ULift.ext
  change ((k : ℤ) : ZMod n) = k • ((1 : ℤ) : ZMod n)
  simp

theorem cls_surjective (n : ℕ) (z : Zmod.{u} n) : ∃ k, z = cls n k := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective z.down.toAdd
  exact ⟨k, ULift.ext hk.symm⟩

/-- Classes are equal exactly if `n` divides the difference. -/
theorem cls_eq (n : ℕ) (k l : ℤ) : cls.{u} n k = cls n l ↔ (n : ℤ) ∣ l - k := by
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨fun h => congrArg (fun z : Zmod.{u} n => z.down.toAdd) h, fun h => ULift.ext h⟩

theorem cls_root (n : ℕ) : cls.{u} n 1 ^ n = 1 := by
  rw [← zpow_natCast, ← cls_power]
  exact ULift.ext (by change (((n : ℕ) : ℤ) : ZMod n) = 0; simp)

/-- For `b ^ n = e` the rule `k + nℤ ↦ b ^ k` is a homomorphism. -/
theorem exists_modHom {n : ℕ} {B : Type u} [Group B] {b : B} (hb : b ^ n = 1) :
    ∃ h : Zmod.{u} n →* B, ∀ k, h (cls n k) = b ^ k := by
  choose r hr using cls_surjective.{u} n
  have good : ∀ k l, cls.{u} n k = cls n l → b ^ k = b ^ l := fun k l h => by
    obtain ⟨m, hm⟩ := (cls_eq n k l).1 h
    rw [show l = k + n * m by omega, zpow_add, zpow_mul, zpow_natCast, hb, one_zpow, mul_one]
  refine ⟨MonoidHom.mk' (fun z => b ^ r z) fun x y => ?_, fun k => good _ _ (hr _).symm⟩
  rw [← zpow_add]
  refine good _ _ ?_
  rw [← hr, cls_power, zpow_add, ← cls_power, ← cls_power, ← hr, ← hr]

theorem roots_universal (n : ℕ) :
    IsUniversalElement (roots.{u} n) (GrpCat.of (Zmod.{u} n)) ⟨cls n 1, cls_root n⟩ := fun B b => by
  obtain ⟨h, hh⟩ := exists_modHom b.2
  refine ⟨GrpCat.ofHom h, Subtype.ext ((hh 1).trans (zpow_one _)), fun g hg => ?_⟩
  have g1 : g.hom (cls n 1) = b.1 := congrArg Subtype.val hg
  refine GrpCat.hom_ext (MonoidHom.ext fun z => ?_)
  obtain ⟨k, rfl⟩ := cls_surjective n z
  exact (by rw [cls_power, map_zpow, g1] : g.hom (cls n k) = b.1 ^ k).trans (hh k).symm

/-! ### Commuting pairs -/

/-- The functor `B ↦ {(b, c) ∈ B × B | bc = cb}`. -/
def pairs : GrpCat.{u} ⥤ Type u where
  obj B := {p : B × B // p.1 * p.2 = p.2 * p.1}
  map f := TypeCat.ofHom fun p => ⟨(f p.1.1, f p.1.2), by
    have := congrArg f.hom p.2
    rwa [map_mul, map_mul] at this⟩

/-- The pair `((1,0),(0,1))` in `ℤ × ℤ`. -/
def basis : pairs.{u}.obj (GrpCat.of (Z.{u} × Z.{u})) := ⟨((num 1, 1), (1, num 1)), mul_comm _ _⟩

/-- The homomorphism `(m, n) ↦ b ^ m c ^ n`. -/
def pairHom {B : Type u} [Group B] (b c : B) (h : b * c = c * b) : Z.{u} × Z.{u} →* B :=
  MonoidHom.mk' (fun z => b ^ value z.1 * c ^ value z.2) fun x y => by
    have swap : c ^ value x.2 * b ^ value y.1 = b ^ value y.1 * c ^ value x.2 :=
      ((show Commute b c from h).zpow_zpow (value y.1) (value x.2)).eq.symm
    change b ^ (value x.1 + value y.1) * c ^ (value x.2 + value y.2) = _
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (b ^ value y.1), ← swap]
    simp only [mul_assoc]

theorem known_pair {B : Type u} [Group B] {b c : B} (h : Z.{u} × Z.{u} →* B)
    (hb : h (num 1, 1) = b) (hc : h (1, num 1) = c) (z : Z.{u} × Z.{u}) :
    h z = b ^ value z.1 * c ^ value z.2 := by
  have split : z = (num 1, 1) ^ value z.1 * (1, num 1) ^ value z.2 := by
    refine Prod.ext ?_ ?_
    · change z.1 = num 1 ^ value z.1 * 1 ^ value z.2
      rw [one_zpow, mul_one, ← num_power]
    · change z.2 = 1 ^ value z.1 * num 1 ^ value z.2
      rw [one_zpow, one_mul, ← num_power]
  conv_lhs => rw [split]
  rw [map_mul, map_zpow, map_zpow, hb, hc]

theorem pairs_universal : IsUniversalElement pairs.{u} (GrpCat.of (Z.{u} × Z.{u})) basis :=
    fun B p => by
  refine ⟨GrpCat.ofHom (pairHom p.1.1 p.1.2 p.2), Subtype.ext (Prod.ext ?_ ?_), fun h hh => ?_⟩
  · change p.1.1 ^ (1 : ℤ) * p.1.2 ^ (0 : ℤ) = p.1.1
    rw [zpow_one, zpow_zero, mul_one]
  · change p.1.1 ^ (0 : ℤ) * p.1.2 ^ (1 : ℤ) = p.1.2
    rw [zpow_one, zpow_zero, one_mul]
  · have hv := congrArg Subtype.val hh
    exact GrpCat.hom_ext (MonoidHom.ext
      (known_pair h.hom (congrArg Prod.fst hv) (congrArg Prod.snd hv)))

/-! ### Elements of a commutative ring -/

/-- The ring `ℤ[T]`. -/
abbrev ZT : Type u := ULift.{u} ℤ[X]

/-- The homomorphism that replaces `T` by `b`. -/
noncomputable def replace {B : Type u} [CommRing B] (b : B) : ZT.{u} →+* B :=
  (eval₂RingHom (Int.castRingHom B) b).comp (ULift.ringEquiv : ZT.{u} ≃+* ℤ[X]).toRingHom

theorem replace_apply {B : Type u} [CommRing B] (b : B) (p : ZT.{u}) :
    replace b p = p.down.sum fun i a => (a : B) * b ^ i := eval₂_eq_sum

theorem ring_universal :
    IsUniversalElement (forget CommRingCat.{u}) (CommRingCat.of ZT.{u}) (ULift.up X) := fun B b => by
  have hX : replace b (ULift.up X) = b := eval₂_X _ _
  refine ⟨CommRingCat.ofHom (replace b), hX, fun h hh => CommRingCat.hom_ext ?_⟩
  have key : h.hom.comp (ULift.ringEquiv : ZT.{u} ≃+* ℤ[X]).symm.toRingHom =
      (replace b).comp (ULift.ringEquiv : ZT.{u} ≃+* ℤ[X]).symm.toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_int _ _) ((show h.hom (ULift.up X) = b from hh).trans hX.symm)
  exact RingHom.ext fun p => RingHom.congr_fun key p.down

/-! ### Subsets -/

/-- The functor `Setᵒᵖ → Set` of subsets and inverse images. -/
def subsets : (Type u)ᵒᵖ ⥤ Type u where
  obj B := Set B.unop
  map f := TypeCat.ofHom fun M => {x | f.unop x ∈ M}

/-- The set `{0, 1}`. -/
abbrev Two : Type u := ULift.{u} (Fin 2)

theorem two_cases (z : Two.{u}) : z = ⟨0⟩ ∨ z = ⟨1⟩ := by
  obtain ⟨z⟩ := z
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zero_ne_one : (⟨0⟩ : Two.{u}) ≠ ⟨1⟩ := fun h => by simpa using congrArg ULift.down h

open Classical in
/-- The map with value `1` on `M` and `0` elsewhere. -/
noncomputable def indicator {B : Type u} (M : Set B) (x : B) : Two.{u} := if x ∈ M then ⟨1⟩ else ⟨0⟩

/-- A map with `h⁻¹({1}) = M` has the value `1` on `M` and `0` elsewhere. -/
theorem known_subset {B : Type u} {M : Set B} (h : B → Two.{u}) (hM : {x | h x ∈ ({⟨1⟩} : Set Two)} = M)
    (x : B) : h x = indicator M x := by
  subst hM
  unfold indicator
  split_ifs with hx
  · exact hx
  · exact (two_cases (h x)).resolve_right hx

theorem subsets_universal : IsUniversalElementOp subsets.{u} Two.{u} ({⟨1⟩} : Set Two) :=
    fun B (M : Set B) => by
  refine ⟨TypeCat.ofHom (indicator M), Set.ext fun x => ?_, fun h hh => ?_⟩
  · change indicator M x = ⟨1⟩ ↔ x ∈ M
    unfold indicator
    split_ifs with hx
    · exact ⟨fun _ => hx, fun _ => rfl⟩
    · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h hx⟩
  · exact ConcreteCategory.hom_ext _ _ (known_subset (fun x => h x) hh)

/-- `cat.universal.eg-questions`. The universal elements of the five functors, each with the arrow that
belongs to an element. The functors act on arrows by `b ↦ f(b)`, `(b, c) ↦ (f(b), f(c))` and
`M ↦ f⁻¹(M)`. To replace `T` by `b` is `∑ aᵢ Tⁱ ↦ ∑ aᵢ bⁱ`. -/
theorem questions :
    (IsUniversalElement U.{u} (GrpCat.of Z.{u}) (num 1) ∧
      ∀ (B : GrpCat.{u}) (b : B) (h : Z.{u} →* B), h (num 1) = b ↔ ∀ n, h (num n) = b ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → IsUniversalElement (roots.{u} n) (GrpCat.of (Zmod.{u} n)) ⟨cls n 1, cls_root n⟩) ∧
    (IsUniversalElement pairs.{u} (GrpCat.of (Z.{u} × Z.{u})) basis ∧
      ∀ (B : GrpCat.{u}) (p : pairs.obj B) (h : GrpCat.of (Z.{u} × Z.{u}) ⟶ B), pairs.map h basis = p →
        ∀ m n, h (num m, num n) = p.1.1 ^ m * p.1.2 ^ n) ∧
    (IsUniversalElement (forget CommRingCat.{u}) (CommRingCat.of ZT.{u}) (ULift.up X) ∧
      ∀ (B : CommRingCat.{u}) (b : B) (h : ZT.{u} →+* B), h (ULift.up X) = b →
        ∀ p : ℤ[X], h (ULift.up p) = p.sum fun i a => (a : B) * b ^ i) ∧
    (IsUniversalElementOp subsets.{u} Two.{u} ({⟨1⟩} : Set Two) ∧
      ∀ (B : Type u) (M : Set B) (h : B ⟶ Two.{u}), subsets.map h.op ({⟨1⟩} : Set Two) = M →
        (∀ x ∈ M, h x = ⟨1⟩) ∧ ∀ x ∉ M, h x = ⟨0⟩) := by
  refine ⟨⟨elements_universal, fun B b h => ⟨fun h1 n => known h h1 (num n), fun hn => ?_⟩⟩,
    fun n _ => roots_universal n, ⟨pairs_universal, fun B p h hh m n => ?_⟩,
    ⟨ring_universal, fun B b h hh p => ?_⟩, subsets_universal, fun B M h hh => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · rw [hn, zpow_one]
  · have hv := congrArg Subtype.val hh
    exact known_pair h.hom (congrArg Prod.fst hv) (congrArg Prod.snd hv) (num m, num n)
  · obtain ⟨g, -, unique⟩ := ring_universal.{u} B b
    have e : CommRingCat.ofHom h = CommRingCat.ofHom (replace b) :=
      (unique (CommRingCat.ofHom h) hh).trans (unique (CommRingCat.ofHom (replace b)) (eval₂_X _ _)).symm
    have e' : h = replace b := congrArg CommRingCat.Hom.hom e
    rw [e', replace_apply]
  · rw [known_subset (fun x => h x) hh x, indicator, ite_eq_left hx]
  · rw [known_subset (fun x => h x) hh x, indicator, ite_eq_right hx]

/-! ### Elements of finite order -/

/-- `b` has finite order: `b ^ n = e` for some `n ≥ 1`. -/
def FiniteOrder {B : Type u} [Group B] (b : B) : Prop := ∃ n : ℕ, 1 ≤ n ∧ b ^ n = 1

/-- The functor `F` that sends a group to its set of elements of finite order. -/
def torsion : GrpCat.{u} ⥤ Type u where
  obj B := {b : B // FiniteOrder b}
  map f := TypeCat.ofHom fun b => ⟨f b.1, by
    obtain ⟨n, hn, h⟩ := b.2
    have : f.hom (b.1 ^ n) = 1 := by rw [h, map_one]
    exact ⟨n, hn, by rwa [map_pow] at this⟩⟩

/-- The generator of a cyclic group with `n + 1` elements is not killed by `n ≥ 1`. -/
theorem generator_power (n : ℕ) (hn : 1 ≤ n) : cls.{u} (n + 1) 1 ^ n ≠ 1 := fun h => by
  rw [← zpow_natCast, ← cls_power] at h
  have h' : cls.{u} (n + 1) n = cls (n + 1) 0 := h.trans (ULift.ext (by
    change (0 : ZMod (n + 1)) = ((0 : ℤ) : ZMod (n + 1)); simp))
  obtain ⟨m, hm⟩ := (cls_eq (n + 1) n 0).1 h'
  have : ((n + 1 : ℕ) : ℤ) ∣ (n : ℤ) := ⟨-m, by linarith⟩
  have := Nat.le_of_dvd hn (Int.natCast_dvd_natCast.1 this)
  omega

/-- `cat.universal.false-represented.witness`. The functor `F` of the elements of finite order has no
universal element, so not every functor from groups to sets has one. For each fixed `n ≥ 1` the elements
with `b ^ n = e` do have a universal element, the class of `1` in `ℤ/n`. -/
theorem falseRepresented :
    (¬ ∃ (X : GrpCat.{u}) (x : torsion.obj X), IsUniversalElement torsion X x) ∧
    (¬ ∀ F : GrpCat.{u} ⥤ Type u, ∃ (X : GrpCat.{u}) (x : F.obj X), IsUniversalElement F X x) ∧
    ∀ n : ℕ, 1 ≤ n → IsUniversalElement (roots.{u} n) (GrpCat.of (Zmod.{u} n)) ⟨cls n 1, cls_root n⟩ := by
  have none : ¬ ∃ (X : GrpCat.{u}) (x : torsion.obj X), IsUniversalElement torsion X x := by
    rintro ⟨X, ⟨x, n, hn, hx⟩, universal⟩
    let c : torsion.obj (GrpCat.of (Zmod.{u} (n + 1))) :=
      ⟨cls (n + 1) 1, n + 1, Nat.le_add_left 1 n, cls_root (n + 1)⟩
    obtain ⟨h, hh, -⟩ := universal (GrpCat.of (Zmod.{u} (n + 1))) c
    have hc : h.hom x = cls (n + 1) 1 := congrArg Subtype.val hh
    have : cls.{u} (n + 1) 1 ^ n = 1 := by rw [← hc, ← map_pow, hx, map_one]
    exact generator_power n hn this
  exact ⟨none, fun all => none (all torsion), fun n _ => roots_universal n⟩

/-! ### Symmetries -/

/-- `p_n` is a natural isomorphism only for `n = 1` and `n = -1`: in `ℤ` it is `k ↦ nk`. -/
theorem power_iso (n : ℤ) : IsIso (power.{u} n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro hn
    have surj : Function.Surjective ((power.{u} n).app (GrpCat.of Z.{u})) :=
      ((isIso_iff_bijective _).1 inferInstance).2
    obtain ⟨k, hk⟩ := surj (num 1)
    have hk' : n * value k = 1 := congrArg value hk
    exact Int.eq_one_or_neg_one_of_mul_eq_one hk'
  · intro hn
    have : ∀ G : GrpCat.{u}, IsIso ((power.{u} n).app G) := fun G => by
      rw [isIso_iff_bijective]
      rcases hn with rfl | rfl
      · exact ⟨fun x y (h : (x : G) ^ (1 : ℤ) = y ^ (1 : ℤ)) => by simpa using h, fun y => ⟨y, zpow_one y⟩⟩
      · exact ⟨fun x y (h : (x : G) ^ (-1 : ℤ) = y ^ (-1 : ℤ)) => by simpa using h,
          fun y => ⟨(y⁻¹ : G), show (y⁻¹ : G) ^ (-1 : ℤ) = y by simp⟩⟩
    exact NatIso.isIso_of_isIso_app _

/-- The maps `αⁿ : (b, c) ↦ (b cⁿ, c)`. -/
def shear (n : ℤ) : pairs.{u} ⟶ pairs.{u} where
  app B := TypeCat.ofHom fun p => ⟨(p.1.1 * p.1.2 ^ n, p.1.2),
    ((show Commute p.1.1 p.1.2 from p.2).mul_left ((Commute.refl p.1.2).zpow_left n)).eq⟩
  naturality B C f := by
    ext p
    refine Subtype.ext (Prod.ext ?_ rfl)
    change f.hom p.1.1 * f.hom p.1.2 ^ n = f.hom (p.1.1 * p.1.2 ^ n)
    rw [map_mul, map_zpow]

theorem shear_apply (n : ℤ) (B : GrpCat.{u}) (p : pairs.obj B) :
    ((shear n).app B p).1 = (p.1.1 * p.1.2 ^ n, p.1.2) := rfl

/-- `αⁿ` and `α⁻ⁿ` undo each other. -/
theorem shear_undo {m n : ℤ} (h : m + n = 0) : shear.{u} m ≫ shear n = 𝟙 _ := by
  ext B p
  refine Subtype.ext (Prod.ext ?_ rfl)
  change p.1.1 * p.1.2 ^ m * p.1.2 ^ n = p.1.1
  rw [mul_assoc, ← zpow_add, h, zpow_zero, mul_one]

/-- In `ℤ` we have `αⁿ(0, 1) = (n, 1)`. -/
theorem shear_value (n : ℤ) :
    ((shear.{u} n).app (GrpCat.of Z.{u}) ⟨(num 0, num 1), mul_comm _ _⟩).1 = (num n, num 1) := by
  refine Prod.ext (ULift.ext ?_) rfl
  change (0 : ℤ) + n • (1 : ℤ) = n
  rw [smul_eq_mul, mul_one, zero_add]

/-- `x.cat.universal.symmetries.solution`.
(a) The natural isomorphisms `U ⇒ U` are `x ↦ x` and `x ↦ x⁻¹`, and these are different.
(b) For every integer `n` the maps `(b, c) ↦ (b cⁿ, c)` form a natural isomorphism `F ⇒ F`, and different
`n` give different ones, so there are infinitely many. -/
theorem symmetries :
    ((∀ α : U.{u} ⟶ U.{u}, IsIso α ↔ (∀ (G : GrpCat.{u}) (x : G), α.app G x = x) ∨
        ∀ (G : GrpCat.{u}) (x : G), α.app G x = x⁻¹) ∧
      IsIso (power.{u} 1) ∧ IsIso (power.{u} (-1)) ∧ power.{u} 1 ≠ power (-1)) ∧
    ((∀ (n : ℤ) (B : GrpCat.{u}) (p : pairs.obj B),
        ((shear n).app B p).1 = (p.1.1 * p.1.2 ^ n, p.1.2)) ∧
      (∀ n : ℤ, IsIso (shear.{u} n)) ∧ Function.Injective shear.{u} ∧
      Infinite (pairs.{u} ≅ pairs.{u})) := by
  have inj : Function.Injective shear.{u} := fun m n h => by
    have := shear_value.{u} m
    rw [h, shear_value] at this
    exact (congrArg (fun q : Z.{u} × Z.{u} => value q.1) this).symm
  refine ⟨⟨fun α => ?_, (power_iso 1).2 (Or.inl rfl), (power_iso (-1)).2 (Or.inr rfl), fun h => ?_⟩,
    shear_apply, fun n => ⟨shear (-n), shear_undo (by ring), shear_undo (by ring)⟩, inj, ?_⟩
  · constructor
    · intro hα
      obtain ⟨n, rfl, -⟩ := powerMaps.1.2 α
      rcases (power_iso n).1 hα with rfl | rfl
      · exact Or.inl fun G x => zpow_one x
      · exact Or.inr fun G x => zpow_neg_one x
    · rintro (h | h)
      · have : α = power 1 := by
          ext G x
          exact (h G x).trans (zpow_one x).symm
        rw [this]; exact (power_iso 1).2 (Or.inl rfl)
      · have : α = power (-1) := by
          ext G x
          exact (h G x).trans (zpow_neg_one x).symm
        rw [this]; exact (power_iso (-1)).2 (Or.inr rfl)
  · have := (powerMaps.1.2 (power 1)).unique rfl h
    omega
  · exact Infinite.of_injective
      (fun n : ℤ => (⟨shear n, shear (-n), shear_undo (by ring), shear_undo (by ring)⟩ : pairs.{u} ≅ pairs))
      fun m n h => inj (congrArg Iso.hom h)

end Arche.Lessons.First.W3Universal.Questions
