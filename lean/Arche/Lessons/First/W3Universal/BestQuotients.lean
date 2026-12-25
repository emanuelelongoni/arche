import Arche.Lessons.First.W3Universal.Arrows
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Which classes of groups have best quotients. A class of groups is a predicate on the groups of one
universe that is invariant under isomorphism. Families are indexed by the types of the same universe,
the empty family included. A universal arrow from `G` to the inclusion of the class into the category of
groups is written out: a member `X` and `u : G → X` such that every homomorphism `f` from `G` to a member
is `h ∘ u` for exactly one `h`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Universal.BestQuotients

universe u

/-- A predicate on the groups of one universe. -/
abbrev Class := ∀ (G : Type u) [Group G], Prop

/-- The class contains with a group every group isomorphic to it. -/
def Invariant (P : Class.{u}) : Prop :=
  ∀ (G H : Type u) [Group G] [Group H], (G ≃* H) → P G → P H

/-- The class contains every subgroup of its members. -/
def HasSubgroups (P : Class.{u}) : Prop :=
  ∀ (B : Type u) [Group B], P B → ∀ H : Subgroup B, P H

/-- The class contains the product of every family of its members. -/
def HasProducts (P : Class.{u}) : Prop :=
  ∀ (J : Type u) (B : J → Type u) [∀ j, Group (B j)], (∀ j, P (B j)) → P (∀ j, B j)

/-- `(X, u)` is a universal arrow from `G` to the inclusion of the class into the groups. -/
def UniversalArrow (P : Class.{u}) (G : Type u) [Group G] (X : Type u) [Group X] (q : G →* X) : Prop :=
  P X ∧ ∀ (B : Type u) [Group B], P B → ∀ f : G →* B, ∃! h : X →* B, f = h.comp q

/-- The class as a full subcategory of the category of groups. -/
def members (P : Class.{u}) : CategoryTheory.ObjectProperty GrpCat.{u} := fun G => P G

open CategoryTheory in
/-- `UniversalArrow` is the definition of `cat.universal.arrow` for the inclusion `I` of the class, with
all homomorphisms between its members, into the category of groups. -/
theorem universalArrow_iff (P : Class.{u}) (G X : Type u) [Group G] [Group X] (hX : P X) (q : G →* X) :
    UniversalArrow P G X q ↔ Arrows.IsUniversalArrow (members P).ι (GrpCat.of G)
      (⟨GrpCat.of X, hX⟩ : (members P).FullSubcategory) (GrpCat.ofHom q) := by
  constructor
  · rintro ⟨-, universal⟩ B f
    obtain ⟨h, hh, unique⟩ := universal B.obj B.property f.hom
    exact ⟨ObjectProperty.homMk (GrpCat.ofHom h), GrpCat.hom_ext hh, fun k hk =>
      ObjectProperty.hom_ext _ (GrpCat.hom_ext (unique k.hom.hom (congrArg GrpCat.Hom.hom hk)))⟩
  · refine fun universal => ⟨hX, fun B _ hB f => ?_⟩
    obtain ⟨h, hh, unique⟩ := universal ⟨GrpCat.of B, hB⟩ (GrpCat.ofHom f)
    exact ⟨h.hom.hom, congrArg GrpCat.Hom.hom hh, fun k hk =>
      congrArg (fun m => m.hom.hom) (unique (ObjectProperty.homMk (GrpCat.ofHom k)) (GrpCat.hom_ext hk))⟩

variable {P : Class.{u}} {G : Type u} [Group G]

/-- The set `ℳ` of the normal subgroups `M` of `G` with `G/M` in the class. -/
def quotientsIn (P : Class.{u}) (G : Type u) [Group G] : Set (Subgroup G) :=
  {M | ∃ _ : M.Normal, P (G ⧸ M)}

/-- The intersection `N` of all members of `ℳ`. -/
def smallest (P : Class.{u}) (G : Type u) [Group G] : Subgroup G := sInf (quotientsIn P G)

instance smallest_normal : (smallest P G).Normal :=
  ⟨fun n hn g => Subgroup.mem_sInf.2 fun M hM => hM.1.conj_mem n (Subgroup.mem_sInf.1 hn M hM) g⟩

/-! ### Step 1. The quotient belongs to the class -/

/-- `ℳ` is not empty: the group with one element is the empty product, so `G ∈ ℳ`. -/
theorem top_mem (iso : Invariant P) (products : HasProducts P) : ⊤ ∈ quotientsIn P G := by
  refine ⟨inferInstance, ?_⟩
  have empty : P (PEmpty.{u + 1} → PUnit.{u + 1}) :=
    products PEmpty (fun _ => PUnit) fun j => j.elim
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact iso _ _
    { toFun := fun _ => 1, invFun := fun _ => 1, left_inv := fun _ => Subsingleton.elim _ _,
      right_inv := fun _ => Subsingleton.elim _ _, map_mul' := fun _ _ => (mul_one 1).symm } empty

instance member_normal (M : quotientsIn P G) : (M : Subgroup G).Normal := M.2.1

/-- The projections give a homomorphism from `G` to the product of all `G/M`. -/
def toProduct (P : Class.{u}) (G : Type u) [Group G] :
    G →* ∀ M : quotientsIn P G, G ⧸ (M : Subgroup G) :=
  MonoidHom.pi fun M => QuotientGroup.mk' (M : Subgroup G)

theorem toProduct_ker : (toProduct P G).ker = smallest P G := by
  ext g
  rw [MonoidHom.mem_ker, smallest, Subgroup.mem_sInf, funext_iff]
  constructor
  · intro h M hM
    have : M.Normal := hM.1
    exact (QuotientGroup.eq_one_iff g).1 (h ⟨M, hM⟩)
  · intro h M
    exact (QuotientGroup.eq_one_iff (N := (M : Subgroup G)) g).2 (h M M.2)

/-- `G/N` is isomorphic to a subgroup of the product, so it belongs to the class. -/
theorem smallest_mem (iso : Invariant P) (subgroups : HasSubgroups P) (products : HasProducts P) :
    P (G ⧸ smallest P G) := by
  have whole : P (∀ M : quotientsIn P G, G ⧸ (M : Subgroup G)) := products _ _ fun M => M.2.2
  exact iso _ _ ((QuotientGroup.quotientKerEquivRange (toProduct P G)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq toProduct_ker)) (subgroups _ whole (toProduct P G).range)

/-! ### Step 2. The projection is universal -/

/-- `G/ker f` is isomorphic to a subgroup of `B`, so `ker f ∈ ℳ` and `N ⊆ ker f`. -/
theorem smallest_le_ker (iso : Invariant P) (subgroups : HasSubgroups P) {B : Type u} [Group B]
    (hB : P B) (f : G →* B) : smallest P G ≤ f.ker :=
  sInf_le ⟨inferInstance, iso _ _ (QuotientGroup.quotientKerEquivRange f).symm (subgroups B hB f.range)⟩

theorem projection_universal (iso : Invariant P) (subgroups : HasSubgroups P) (products : HasProducts P) :
    UniversalArrow P G (G ⧸ smallest P G) (QuotientGroup.mk' (smallest P G)) := by
  refine ⟨smallest_mem iso subgroups products, fun B _ hB f => ?_⟩
  refine ⟨QuotientGroup.lift (smallest P G) f fun _ hx => smallest_le_ker iso subgroups hB f hx,
    MonoidHom.ext fun _ => rfl, fun h hh => ?_⟩
  exact QuotientGroup.monoidHom_ext _ (hh.symm.trans (MonoidHom.ext fun _ => rfl))

/-! ### Steps 3 and 4. Closure under subgroups and products -/

/-- Every group has a surjective universal arrow. -/
def HasBestQuotients (P : Class.{u}) : Prop :=
  ∀ (G : Type u) [Group G], ∃ (X : Type u) (_ : Group X) (q : G →* X),
    UniversalArrow P G X q ∧ Function.Surjective q

/-- Step 3. The inclusion of a subgroup factors through `u`, so `u` is injective. -/
theorem has_subgroups (iso : Invariant P) (best : HasBestQuotients P) : HasSubgroups P := by
  intro B _ hB H
  obtain ⟨Q, _, q, ⟨hQ, universal⟩, onto⟩ := best H
  obtain ⟨h, hh, -⟩ := universal B hB H.subtype
  have injective : Function.Injective q := fun a b hab => by
    have : H.subtype a = H.subtype b := by rw [hh, MonoidHom.comp_apply, hab, MonoidHom.comp_apply]
    exact H.subtype_injective this
  exact iso _ _ (MulEquiv.ofBijective q ⟨injective, onto⟩).symm hQ

/-- Step 4. The projections of a product factor through `u`, so `u` is injective. -/
theorem has_products (iso : Invariant P) (best : HasBestQuotients P) : HasProducts P := by
  intro J B _ hB
  obtain ⟨Q, _, q, ⟨hQ, universal⟩, onto⟩ := best (∀ j, B j)
  have injective : Function.Injective q := (injective_iff_map_eq_one q).2 fun b hb => funext fun j => by
    obtain ⟨h, hh, -⟩ := universal (B j) (hB j) (Pi.evalMonoidHom B j)
    have : Pi.evalMonoidHom B j b = h (q b) := by rw [hh]; rfl
    rw [hb, map_one] at this
    exact this
  exact iso _ _ (MulEquiv.ofBijective q ⟨injective, onto⟩).symm hQ

/-! ### Step 5. Universal arrows are surjective -/

theorem universal_surjective (subgroups : HasSubgroups P) {X : Type u} [Group X] {q : G →* X}
    (universal : UniversalArrow P G X q) : Function.Surjective q := by
  obtain ⟨hX, factor⟩ := universal
  obtain ⟨h, hh, -⟩ := factor q.range (subgroups X hX q.range) q.rangeRestrict
  have keeps : q = (q.range.subtype.comp h).comp q := by
    rw [MonoidHom.comp_assoc, ← hh, MonoidHom.subtype_comp_rangeRestrict]
  have one : q.range.subtype.comp h = MonoidHom.id X :=
    (factor X hX q).unique keeps (MonoidHom.id_comp q).symm
  intro x
  have hx : ((h x : q.range) : X) = x := DFunLike.congr_fun one x
  exact hx ▸ (h x).2

/-! ### The classes of the remark -/

/-- The abelian groups. -/
def Abelian : Class.{u} := fun G _ => ∀ x y : G, x * y = y * x

/-- The groups in which `x ^ n = e` for all `x`. -/
def Exponent (n : ℕ) : Class.{u} := fun G _ => ∀ x : G, x ^ n = 1

/-- The groups in which `e` is the only element of finite order. -/
def TorsionFree : Class.{u} := fun G _ => ∀ (x : G) (n : ℕ), 1 ≤ n → x ^ n = 1 → x = 1

theorem abelian_closed : Invariant Abelian.{u} ∧ HasSubgroups Abelian.{u} ∧ HasProducts Abelian.{u} :=
  ⟨fun _ _ _ _ e h x y => e.symm.injective (by rw [map_mul, map_mul, h]),
    fun _ _ h _ x y => Subtype.ext (h x y), fun _ _ _ h x y => funext fun j => h j (x j) (y j)⟩

theorem exponent_closed (n : ℕ) :
    Invariant (Exponent.{u} n) ∧ HasSubgroups (Exponent.{u} n) ∧ HasProducts (Exponent.{u} n) :=
  ⟨fun _ _ _ _ e h x => e.symm.injective (by rw [map_pow, h, map_one]),
    fun _ _ h _ x => Subtype.ext (h x), fun _ _ _ h x => funext fun j => h j (x j)⟩

/-- An element of finite order in a product has components of finite order. -/
theorem torsionFree_closed :
    Invariant TorsionFree.{u} ∧ HasSubgroups TorsionFree.{u} ∧ HasProducts TorsionFree.{u} :=
  ⟨fun _ _ _ _ e h x n hn hx => e.symm.injective (by
      rw [map_one]; exact h _ n hn (by rw [← map_pow, hx, map_one])),
    fun _ _ h _ x n hn hx => Subtype.ext (h x n hn (congrArg Subtype.val hx)),
    fun _ _ _ h x n hn hx => funext fun j => h j (x j) n hn (congrFun hx j)⟩

/-- `cat.universal.best-quotient.proof`, for a class `P` that is invariant under isomorphism.
(a) If `P` contains the subgroups and the products of its members, then `G/N` is a member, for the
intersection `N` of all normal `M` with `G/M` in `P`, and the projection is a universal arrow.
(b) If every group has a surjective universal arrow, then `P` contains subgroups and products.
(c) If `P` contains the subgroups of its members, then every universal arrow is surjective.
The remarks: for a class with subgroups, every group has a universal arrow if and only if the class
contains all products; and three classes with both properties. -/
theorem best_quotient (P : Class.{u}) (iso : Invariant P) :
    (HasSubgroups P → HasProducts P → ∀ (G : Type u) [Group G],
      (∀ g : G, g ∈ smallest P G ↔ ∀ (M : Subgroup G) (_ : M.Normal), P (G ⧸ M) → g ∈ M) ∧
      P (G ⧸ smallest P G) ∧
      UniversalArrow P G (G ⧸ smallest P G) (QuotientGroup.mk' (smallest P G))) ∧
    ((∀ (G : Type u) [Group G], ∃ (X : Type u) (_ : Group X) (q : G →* X),
      UniversalArrow P G X q ∧ Function.Surjective q) → HasSubgroups P ∧ HasProducts P) ∧
    (HasSubgroups P → ∀ (G X : Type u) [Group G] [Group X] (q : G →* X),
      UniversalArrow P G X q → Function.Surjective q) ∧
    (HasSubgroups P → ((∀ (G : Type u) [Group G], ∃ (X : Type u) (_ : Group X) (q : G →* X),
      UniversalArrow P G X q) ↔ HasProducts P)) ∧
    (HasSubgroups Abelian.{u} ∧ HasProducts Abelian.{u}) ∧
    (∀ n : ℕ, HasSubgroups (Exponent.{u} n) ∧ HasProducts (Exponent.{u} n)) ∧
    (HasSubgroups TorsionFree.{u} ∧ HasProducts TorsionFree.{u}) := by
  refine ⟨fun subgroups products G _ => ⟨fun g => ?_, smallest_mem iso subgroups products,
      projection_universal iso subgroups products⟩,
    fun best => ⟨has_subgroups iso best, has_products iso best⟩,
    fun subgroups G X _ _ q universal => universal_surjective subgroups universal,
    fun subgroups => ⟨fun all => has_products iso fun G _ => ?_, fun products G _ =>
      ⟨_, _, _, projection_universal iso subgroups products⟩⟩,
    abelian_closed.2, fun n => (exponent_closed n).2, torsionFree_closed.2⟩
  · exact Subgroup.mem_sInf.trans ⟨fun h M hM hP => h M ⟨hM, hP⟩, fun h M hM => h M hM.1 hM.2⟩
  · obtain ⟨X, _, q, universal⟩ := all G
    exact ⟨X, _, q, universal, universal_surjective subgroups universal⟩

end Arche.Lessons.First.W3Universal.BestQuotients
