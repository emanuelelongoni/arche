import Mathlib
import Arche.Lessons.Products.OrderPQ

namespace Arche.Lessons.Products.OrderPQClasses

open OrderPQ Multiplicative ConjClasses
open scoped SemidirectProduct

/-- grp.products.affine-subgroup-conjugacy-classes and
grp.products.nonabelian-order-pq-class-equation. Exactly n distinct classes
meet S, and each lies in S and has m elements. Since x belongs to its own
class, this expresses the union assertion too. -/
def Family {G : Type*} [Group G] (S : Set G) (n m : ℕ) : Prop :=
  (ConjClasses.mk '' S).ncard = n ∧
    ∀ x ∈ S, (ConjClasses.mk x).carrier ⊆ S ∧ (ConjClasses.mk x).carrier.ncard = m

/-- grp.products.affine-subgroup-conjugacy-classes, using the definition
in grp.actions.conjugacy-class via Mathlib isConj_iff. -/
theorem memClass {G : Type*} [Group G] {x y : G} :
    y ∈ (ConjClasses.mk x).carrier ↔ ∃ g, g*x*g⁻¹ = y :=
  isConj_iff

/-- grp.products.affine-subgroup-conjugacy-classes, formulas (identity). -/
theorem identityClass (G : Type*) [Group G] :
    (ConjClasses.mk (1 : G)).carrier = {1} ∧ Family ({1} : Set G) 1 1 := by
  have e : (ConjClasses.mk (1 : G)).carrier = {1} := by
    ext x
    simp [memClass, eq_comm]
  refine ⟨e, by simp, ?_⟩
  rintro x (rfl : x = 1)
  simp [e]

variable {q : ℕ}

/-- grp.products.affine-subgroup-conjugacy-classes, affine coordinates. -/
abbrev Aff (U : Subgroup (ZMod q)ˣ) :=
  Multiplicative (ZMod q) ⋊[affineMultiplierAction U] U

/-- grp.products.affine-subgroup-conjugacy-classes, f(c,k). -/
def f {U : Subgroup (ZMod q)ˣ} (c : U) (k : ZMod q) : Aff U := ⟨ofAdd k, c⟩

/-- grp.products.affine-subgroup-conjugacy-classes, translation by s. -/
def t (U : Subgroup (ZMod q)ˣ) (s : ZMod q) : Aff U := f (U := U) 1 s

variable [Fact q.Prime] (U : Subgroup (ZMod q)ˣ)

/-- quoted result: grp.zoo.affine-group-of-fp, formulas F3 and F4 for
grp.products.affine-subgroup-conjugacy-classes. Cancel the trailing inverse
and compute the two products in coordinates. -/
theorem formulas (c : U) (k s : ZMod q) :
    f c k * t U s * (f c k)⁻¹ = t U ((c.val : ZMod q)*s) ∧
    t U s * f c k * (t U s)⁻¹ = f c (k + (1 - (c.val : ZMod q))*s) := by
  simp only [mul_inv_eq_iff_eq_mul]
  constructor
  · apply SemidirectProduct.ext
    · change ofAdd (k + (c.val : ZMod q)*s) = ofAdd ((c.val : ZMod q)*s + 1*k)
      rw [one_mul, add_comm]
    · exact mul_comm c 1
  · apply SemidirectProduct.ext
    · change ofAdd (s + 1*k) = ofAdd (k + (1 - (c.val : ZMod q))*s + (c.val : ZMod q)*s)
      congr 1
      ring
    · exact mul_comm 1 c

/-- grp.products.affine-subgroup-conjugacy-classes, translations:
the displayed range writes sU as the products c*s. -/
theorem translations (s : ZMod q) (hs : s ≠ 0) :
    (ConjClasses.mk (t U s)).carrier = Set.range (fun c : U => t U ((c.val : ZMod q)*s)) ∧
    (ConjClasses.mk (t U s)).carrier.ncard = Nat.card U := by
  have e : (ConjClasses.mk (t U s)).carrier =
      Set.range (fun c : U => t U ((c.val : ZMod q)*s)) := by
    ext y
    rw [memClass]
    constructor
    · rintro ⟨⟨k,c⟩, rfl⟩
      exact ⟨c, (formulas U c k.toAdd s).1.symm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨f c 0, (formulas U c 0 s).1⟩
  refine ⟨e, ?_⟩
  rw [e]
  apply Set.ncard_range_of_injective
  intro c b h
  exact Subtype.ext (Units.ext (mul_right_cancel₀ hs
    (congrArg (fun z : Aff U => z.left.toAdd) h)))

/-- grp.products.affine-subgroup-conjugacy-classes, translations.
The classes indexed by units have exactly the fibres of the coset projection. -/
theorem translationFamily :
    Family {x : Aff U | x.right = 1 ∧ x ≠ 1} ((q-1)/Nat.card U) (Nat.card U) := by
  let T : (ZMod q)ˣ → ConjClasses (Aff U) := fun s => ConjClasses.mk (t U s)
  have step (x : Aff U) (h : x.right = 1 ∧ x ≠ 1) :
      ∃ s : (ZMod q)ˣ, t U s = x := by
    obtain ⟨k,c⟩ := x
    change c = 1 ∧ _ at h
    obtain ⟨rfl,ne⟩ := h
    have nz : k.toAdd ≠ 0 := fun e => ne (SemidirectProduct.ext (congrArg ofAdd e) rfl)
    exact ⟨Units.mk0 _ nz, rfl⟩
  have nz (s : (ZMod q)ˣ) : t U s ≠ 1 :=
    fun e => s.ne_zero (congrArg (fun z : Aff U => z.left.toAdd) e)
  constructor
  · have fibres (s r : (ZMod q)ˣ) : T r = T s ↔ (s : (ZMod q)ˣ ⧸ U) = r := by
      rw [QuotientGroup.eq, ← mem_carrier_iff_mk_eq (a := t U r) (b := T s)]
      change t U r ∈ (ConjClasses.mk (t U s)).carrier ↔ _
      rw [(translations U s s.ne_zero).1]
      constructor
      · rintro ⟨c,h⟩
        have eq : c.val * s = r := Units.ext (congrArg (fun z : Aff U => z.left.toAdd) h)
        rw [← eq, mul_comm c.val, inv_mul_cancel_left]
        exact c.property
      · intro h
        refine ⟨⟨_,h⟩, congrArg (t U) ?_⟩
        exact congrArg Units.val (show s⁻¹*r*s = r by rw [mul_comm _ s, mul_inv_cancel_left])
    let rep := Function.surjInv (QuotientGroup.mk_surjective (s := U))
    have sectionEq (z : (ZMod q)ˣ ⧸ U) : (rep z : (ZMod q)ˣ ⧸ U) = z :=
      Function.surjInv_eq _ _
    have inj : Function.Injective (T ∘ rep) := by
      intro a b h
      simpa only [sectionEq] using ((fibres (rep b) (rep a)).mp h).symm
    have im : ConjClasses.mk '' {x : Aff U | x.right = 1 ∧ x ≠ 1} = Set.range (T ∘ rep) := by
      ext z
      constructor
      · rintro ⟨x,h,rfl⟩
        obtain ⟨s,rfl⟩ := step x h
        exact ⟨s, (fibres s _).mpr (sectionEq s).symm⟩
      · rintro ⟨a,rfl⟩
        exact ⟨t U (rep a), ⟨rfl,nz _⟩, rfl⟩
    -- grp.cosets.lagrange: Mathlib Subgroup.card_eq_card_quotient_mul_card_subgroup
    rw [im, Set.ncard_range_of_injective inj, ← ZMod.card_units q,
      ← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup U,
      Nat.mul_div_cancel _ Nat.card_pos]
  · intro x hx
    obtain ⟨s,rfl⟩ := step x hx
    refine ⟨?_, (translations U s s.ne_zero).2⟩
    rw [(translations U s s.ne_zero).1]
    rintro _ ⟨c,rfl⟩
    exact ⟨rfl, nz (c.val*s)⟩

/-- grp.products.affine-subgroup-conjugacy-classes, sweep (core).
The multiplier homomorphism of grp.zoo.affine-group-of-fp is
SemidirectProduct.rightHom, with codomain restricted to U. -/
theorem sweep (c : U) (hc : c ≠ 1) (k : ZMod q) :
    (ConjClasses.mk (f c k)).carrier = Set.range (f c) ∧
    (ConjClasses.mk (f c k)).carrier.ncard = q := by
  have e : (ConjClasses.mk (f c k)).carrier = Set.range (f c) := by
    ext y
    rw [memClass]
    constructor
    · rintro ⟨g,rfl⟩
      let m : Aff U →* U := SemidirectProduct.rightHom
      have fixed : m (g * f c k * g⁻¹) = c := by
        rw [map_mul, map_mul, map_inv, mul_comm (m g), mul_assoc, mul_inv_cancel, mul_one]
        rfl
      exact ⟨_, SemidirectProduct.ext rfl fixed.symm⟩
    · rintro ⟨b,rfl⟩
      have nz : 1 - (c.val : ZMod q) ≠ 0 :=
        sub_ne_zero.mpr fun h => hc (Subtype.ext (Units.ext h.symm))
      let s := (1 - (c.val : ZMod q))⁻¹ * (b-k)
      refine ⟨t U s, (formulas U c k s).2.trans ?_⟩
      rw [show k + (1 - (c.val : ZMod q))*s = b by
        unfold s
        rw [mul_inv_cancel_left₀ nz, add_sub_cancel]]
  refine ⟨e, ?_⟩
  have inj : Function.Injective (f c) :=
    fun _ _ h => congrArg (fun z : Aff U => z.left.toAdd) h
  rw [e, Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, ZMod.card]

/-- grp.products.affine-subgroup-conjugacy-classes, sweep: index the
nontranslation classes by the nonidentity multipliers. -/
theorem sweepFamily : Family {x : Aff U | x.right ≠ 1} (Nat.card U - 1) q := by
  let S : Set U := Set.univ \ {1}
  let j : U → ConjClasses (Aff U) := fun c => ConjClasses.mk (f c 0)
  have fixed (c : U) (hc : c ≠ 1) (k : ZMod q) {y : Aff U}
      (hy : y ∈ (ConjClasses.mk (f c k)).carrier) : y.right = c := by
    rw [(sweep U c hc k).1] at hy
    obtain ⟨b,rfl⟩ := hy
    rfl
  constructor
  · have inj : Set.InjOn j S := by
      intro c _ b hb h
      exact fixed b hb.2 0 (y := f c 0) (mem_carrier_iff_mk_eq.mpr h)
    have im : ConjClasses.mk '' {x : Aff U | x.right ≠ 1} = j '' S := by
      ext z
      constructor
      · rintro ⟨⟨k,c⟩,hc,rfl⟩
        refine ⟨c,⟨Set.mem_univ _,hc⟩, Eq.symm (mem_carrier_iff_mk_eq.mp ?_)⟩
        change f c k.toAdd ∈ (ConjClasses.mk (f c 0)).carrier
        rw [(sweep U c hc 0).1]
        exact ⟨_,rfl⟩
      · rintro ⟨c,hc,rfl⟩
        exact ⟨f c 0,hc.2,rfl⟩
    rw [im, inj.ncard_image, Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ]
  · rintro ⟨k,c⟩ hc
    exact ⟨fun y hy => (fixed c hc k.toAdd hy).trans_ne hc, (sweep U c hc k.toAdd).2⟩

/-- grp.products.affine-subgroup-conjugacy-classes, count: disjoint
unions of whole classes give disjoint sets of class labels. -/
private theorem separate {G : Type*} [Group G] {S T : Set G} {n m : ℕ}
    (h : Family S n m) (d : Disjoint S T) :
    Disjoint (ConjClasses.mk '' S) (ConjClasses.mk '' T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact Set.disjoint_left.mp d ((h.2 x hx).1 (mem_carrier_iff_mk_eq.mpr e)) hy

/-- grp.products.affine-subgroup-conjugacy-classes.proof-conjugate-by-multipliers-and-by-translations.
Family counts distinct class labels and asserts exact coverage and uniform size. -/
theorem conjugateByMultipliersAndByTranslations :
    let d := Nat.card U
    (ConjClasses.mk (1 : Aff U)).carrier = {1} ∧ Family ({1} : Set (Aff U)) 1 1 ∧
    (∀ s : ZMod q, s ≠ 0 →
      (ConjClasses.mk (t U s)).carrier = Set.range (fun c : U => t U ((c.val : ZMod q)*s)) ∧
      (ConjClasses.mk (t U s)).carrier.ncard = d) ∧
    Family {x : Aff U | x.right = 1 ∧ x ≠ 1} ((q-1)/d) d ∧
    (∀ c : U, c ≠ 1 → ∀ k : ZMod q,
      (ConjClasses.mk (f c k)).carrier = Set.range (f c) ∧
      (ConjClasses.mk (f c k)).carrier.ncard = q) ∧
    Family {x : Aff U | x.right ≠ 1} (d-1) q ∧
    Nat.card (ConjClasses (Aff U)) = (q-1)/d + d ∧ Nat.card (Aff U) = q*d ∧
    q*d = 1 + ((q-1)/d)*d + (d-1)*q := by
  -- formulas (F3 and F4 are used below in translations and sweep)
  have i := identityClass (Aff U)
  -- translations
  have a := translationFamily U
  -- sweep (core)
  have b := sweepFamily U
  -- count
  refine ⟨i.1,i.2,translations U,a,sweep U,b,?_,?_,?_⟩
  · let S := {x : Aff U | x.right = 1 ∧ x ≠ 1}
    let T := {x : Aff U | x.right ≠ 1}
    have cover : ({1} : Set (Aff U)) ∪ (S ∪ T) = Set.univ := by
      ext x
      by_cases h : x = 1 <;> simp [S,T,h, Classical.em]
    have dis : Disjoint ({1} : Set (Aff U)) (S ∪ T) := by simp [S,T]
    have st : Disjoint S T := Set.disjoint_left.mpr fun _ h n => n h.1
    have fin : Finite (Aff U) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    have fc : Finite (ConjClasses (Aff U)) := Finite.of_surjective _ mk_surjective
    have e := separate i.2 dis
    rw [Set.image_union] at e
    rw [← Set.ncard_univ, ← Set.range_eq_univ.mpr
      (mk_surjective (α := Aff U)), ← Set.image_univ, ← cover, Set.image_union,
      Set.image_union, Set.ncard_union_eq e, Set.ncard_union_eq (separate a st),
      i.2.1, a.1, b.1]
    have : 0 < Nat.card U := Nat.card_pos
    omega
  · -- quoted result: grp.zoo.affine-group-of-fp, part 3
    rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card (α := ZMod q), ZMod.card]
  · have dvd : Nat.card U ∣ q-1 := by
      rw [← ZMod.card_units q, ← Nat.card_eq_fintype_card]
      exact U.card_subgroup_dvd_card
    rw [Nat.div_mul_cancel dvd, Nat.sub_mul, one_mul, mul_comm q]
    have hq := (Fact.out : q.Prime).pos
    have h : q ≤ Nat.card U * q := Nat.le_mul_of_pos_left q Nat.card_pos
    omega

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]

/-- quoted result: grp.sylow.order-pq-structure, parts 1 and 3, for
grp.products.nonabelian-order-pq-class-equation. The quotient detects
elements outside Q. Order pq would make the whole group cyclic. -/
private theorem structurePQ (lt : p < q) (size : Nat.card G = p*q)
    (nonab : ∃ a b : G, a*b ≠ b*a) :
    ∃ Q P : Subgroup G, Nat.card Q = q ∧ Q.Normal ∧
      (∀ L : Subgroup G, Nat.card L = q → L = Q) ∧
      (∀ x : G, orderOf x = q ↔ x ∈ Q ∧ x ≠ 1) ∧
      (∀ x : G, orderOf x = p ↔ x ∉ Q) ∧
      Nat.card P = p ∧ Q.IsComplement' P := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  obtain ⟨Q,hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q (n := 1)
    (by rw [pow_one,size]; exact dvd_mul_left _ _)
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 1)
    (by rw [pow_one,size]; exact dvd_mul_right _ _)
  rw [pow_one] at hQ hP
  have idx : Q.index = p := by
    rw [Q.index_eq_card_div,size,hQ,Nat.mul_div_cancel _ hq.pos]
  have norm : Q.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [idx,size]
    apply le_antisymm _ (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right _ _))
    apply (Nat.le_minFac.mpr ?_).resolve_left (by exact (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le).ne')
    intro r hr hd
    rcases hr.dvd_or_dvd hd with a | b
    · exact le_of_eq ((Nat.dvd_prime hp).mp a |>.resolve_left hr.ne_one).symm
    · exact lt.le.trans (le_of_eq ((Nat.dvd_prime hq).mp b |>.resolve_left hr.ne_one).symm)
  have outside (x : G) (hx : x ∉ Q) : orderOf x = p := by
    let π := QuotientGroup.mk' Q
    have ne : π x ≠ 1 := fun e => hx ((QuotientGroup.eq_one_iff _).mp e)
    have div := orderOf_dvd_natCard (π x)
    rw [← Q.index_eq_card,idx] at div
    have ep := ((Nat.dvd_prime hp).mp div).resolve_left (mt orderOf_eq_one_iff.mp ne)
    obtain ⟨n,hn⟩ := (show p ∣ orderOf x by rw [← ep]; exact orderOf_map_dvd π x)
    have d := orderOf_dvd_natCard x
    rw [hn,size] at d
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos d) with rfl | rfl
    · simpa using hn
    · have := isCyclic_of_orderOf_eq_card x (hn.trans size.symm)
      obtain ⟨a,b,h⟩ := nonab
      exact (h (IsCyclic.commGroup.mul_comm a b)).elim
  have inside (L : Subgroup G) (hl : Nat.card L = q) (x : G) (hx : x ∈ L) (ne : x ≠ 1) :
      orderOf x = q :=
    ((Nat.dvd_prime hq).mp (hl ▸ L.orderOf_dvd_natCard hx : orderOf x ∣ q)).resolve_left
      (mt orderOf_eq_one_iff.mp ne)
  have belongs (x : G) (e : orderOf x = q) : x ∈ Q := by
    by_contra n
    exact lt.ne ((outside x n).symm.trans e)
  refine ⟨Q,P,hQ,norm,?_,?_,?_,hP,Subgroup.isComplement'_of_coprime
    (by rw [hQ,hP,size,mul_comm]) (by rw [hQ,hP]; exact (Nat.coprime_primes hq hp).mpr lt.ne')⟩
  · intro L hl
    apply Subgroup.eq_of_le_of_card_ge _ (by rw [hl,hQ])
    intro x hx
    by_cases ne : x = 1
    · exact ne.symm ▸ Q.one_mem
    exact belongs x (inside L hl x hx ne)
  · intro x
    exact ⟨fun e => ⟨belongs x e, fun h => hq.ne_one (e.symm.trans (orderOf_eq_one_iff.mpr h))⟩,
      fun h => inside Q hQ x h.1 h.2⟩
  · intro x
    refine ⟨fun e h => ?_, outside x⟩
    exact lt.ne (e.symm.trans (inside Q hQ x h fun hx =>
      hp.ne_one (e.symm.trans (orderOf_eq_one_iff.mpr hx))))

/-- quoted result: grp.sylow.roots-of-one-mod-q, the subgroup c^p = 1. -/
abbrev roots (p q : ℕ) := (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).ker

omit [Fact p.Prime] in
/-- quoted result: grp.sylow.roots-of-one-mod-q, by
Mathlib IsCyclic.card_powMonoidHom_ker. -/
theorem rootsCard (dvd : p ∣ q-1) : Nat.card (roots p q) = p := by
  rw [roots, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
    ZMod.card_units, Nat.gcd_eq_right dvd]

omit [Finite G] in
/-- quoted result: grp.sylow.nonabelian-order-pq-is-affine and
grp.sylow.order-pq-structure part 4. Transport the action to the units
using OrderPQ.unitAut. Its kernel is proper by noncommutativity, hence
trivial by prime order. Its image therefore exhausts the p-th roots. -/
private theorem model (Q P : Subgroup G) [Q.Normal] (hQ : Nat.card Q = q)
    (hP : Nat.card P = p) (comp : Q.IsComplement' P)
    (nonab : ∃ a b : G, a*b ≠ b*a) :
    p ∣ q-1 ∧ ∃ F : G ≃* Aff (roots p q), ∀ x, x ∈ Q ↔ (F x).right = 1 := by
  let φ : P →* MulAut Q := Q.normalizerMonoidHom.comp
    (Subgroup.inclusion (Q.normalizer_eq_top ▸ le_top))
  let D : Q ⋊[φ] P ≃* G := SemidirectProduct.mulEquivSubgroup comp
  let e : Q ≃* Multiplicative (ZMod q) := mulEquivOfPrimeCardEq hQ
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,ZMod.card])
  let u := (MulAut.congr e).trans (unitAut q).symm
  let ρ := u.toMonoidHom.comp φ
  have faithful : Function.Injective ρ := by
    have : Fact (Nat.card P).Prime := ⟨hP.symm ▸ (Fact.out : p.Prime)⟩
    apply (MonoidHom.ker_eq_bot_iff ρ).mp
    apply ρ.ker.eq_bot_or_eq_top_of_prime_card.resolve_right
    intro top
    have trivial : φ = 1 := by
      ext g : 1
      apply u.injective
      exact (DFunLike.congr_fun (MonoidHom.ker_eq_top_iff.mp top) g).trans (map_one u).symm
    have := isCyclic_of_prime_card hQ
    have := isCyclic_of_prime_card hP
    let _ : CommGroup Q := IsCyclic.commGroup
    let _ : CommGroup P := IsCyclic.commGroup
    obtain ⟨a,b,bad⟩ := nonab
    apply bad
    apply D.symm.injective
    rw [map_mul,map_mul]
    exact (semidirectCommutative_iff φ).mpr trivial _ _
  have dvd : p ∣ q-1 := by
    have card : Nat.card ρ.range = p := (Nat.card_range_of_injective faithful).trans hP
    rw [← ZMod.card_units q, ← Nat.card_eq_fintype_card, ← card]
    exact ρ.range.card_subgroup_dvd_card
  let r : P →* roots p q := ρ.codRestrict _ (fun x => by
    change ρ x ^ p = 1
    rw [← map_pow, ← hP, pow_card_eq_one', map_one])
  let j := MulEquiv.ofBijective r ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => faithful (congrArg Subtype.val h), hP.trans (rootsCard dvd).symm⟩)
  have compat (g : P) : (φ g).trans e = e.trans (affineMultiplierAction (roots p q) (j g)) := by
    have eq : affineMultiplierAction (roots p q) (j g) = MulAut.congr e (φ g) :=
      (unitAut q).apply_symm_apply _
    rw [eq,MulAut.congr_apply]
    ext x
    simp
  let F := D.symm.trans (SemidirectProduct.congr e j compat)
  refine ⟨dvd,F,fun x => ?_⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := D.surjective x
  change D ⟨a,b⟩ ∈ Q ↔ j (D.symm (D ⟨a,b⟩)).right = 1
  rw [D.symm_apply_apply, map_eq_one_iff j j.injective]
  change (a : G) * (b : G) ∈ Q ↔ b = 1
  rw [Q.mul_mem_cancel_left a.property]
  exact ⟨fun h => Subtype.ext (Subgroup.mem_bot.mp
    (comp.disjoint.eq_bot ▸ (show (b : G) ∈ Q ⊓ P from ⟨h,b.property⟩))),
    fun h => by rw [h]; exact Q.one_mem⟩

/-- quoted result: grp.sylow.affine-group-of-order-pq for
grp.products.nonabelian-order-pq-class-equation. Translations are precisely
the powers of α, by writing a residue as its natural representative. -/
theorem translationPowers (x : Aff U) :
    x.right = 1 ↔ x ∈ Subgroup.zpowers (t U 1) := by
  let i : Multiplicative (ZMod q) →* Aff U := SemidirectProduct.inl
  constructor
  · obtain ⟨k,c⟩ := x
    change c = 1 → _
    rintro rfl
    refine ⟨(k.toAdd.val : ℤ), ?_⟩
    change i (ofAdd 1) ^ (k.toAdd.val : ℤ) = i k
    rw [← map_zpow]
    change i (ofAdd ((k.toAdd.val : ℤ) • (1 : ZMod q))) = i k
    rw [zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  · rintro ⟨n,rfl⟩
    change (SemidirectProduct.rightHom : Aff U →* U) (t U 1 ^ n) = 1
    rw [map_zpow]
    exact one_zpow n

section Transport
variable {X Y : Type*} [Group X] [Group Y]

/-- grp.products.nonabelian-order-pq-class-equation.proof-transport-from-the-affine-model,
transport (core). No finiteness is needed for the bijections. -/
theorem transport (F : X ≃* Y) :
    (∀ x, F '' (ConjClasses.mk x).carrier = (ConjClasses.mk (F x)).carrier ∧
      (ConjClasses.mk x).carrier.ncard = (ConjClasses.mk (F x)).carrier.ncard) ∧
    ∃ E : ConjClasses X ≃ ConjClasses Y,
      ∀ x, E (ConjClasses.mk x) = ConjClasses.mk (F x) := by
  have image (x : X) : F '' (ConjClasses.mk x).carrier = (ConjClasses.mk (F x)).carrier := by
    ext y
    constructor
    · rintro ⟨z,h,rfl⟩
      obtain ⟨g,rfl⟩ := memClass.mp h
      exact memClass.mpr ⟨F g, by rw [map_mul,map_mul,map_inv]⟩
    · intro hy
      obtain ⟨h,rfl⟩ := memClass.mp hy
      obtain ⟨g,rfl⟩ := F.surjective h
      exact ⟨_,memClass.mpr ⟨g,rfl⟩,by rw [map_mul,map_mul,map_inv]⟩
  refine ⟨fun x => ⟨image x, by rw [← image, Set.ncard_image_of_injective _ F.injective]⟩,?_⟩
  let j := ConjClasses.map F.toMonoidHom
  have bij : Function.Bijective j := by
    constructor
    · intro a b h
      obtain ⟨x,rfl⟩ := mk_surjective a
      obtain ⟨y,rfl⟩ := mk_surjective b
      have m : F x ∈ (ConjClasses.mk (F y)).carrier := mem_carrier_iff_mk_eq.mpr h
      rw [← image] at m
      obtain ⟨z,hz,e⟩ := m
      exact mem_carrier_iff_mk_eq.mp (F.injective e ▸ hz)
    · intro b
      obtain ⟨y,rfl⟩ := mk_surjective b
      obtain ⟨x,rfl⟩ := F.surjective y
      exact ⟨ConjClasses.mk x,rfl⟩
  exact ⟨Equiv.ofBijective j bij,fun _ => rfl⟩

/-- grp.products.nonabelian-order-pq-class-equation, read-off. Restrict
the class bijection to the given sets of representatives. -/
private theorem pullFamily (F : X ≃* Y) (E : ConjClasses X ≃ ConjClasses Y)
    (labels : ∀ x, E (ConjClasses.mk x) = ConjClasses.mk (F x))
    (classes : ∀ x, F '' (ConjClasses.mk x).carrier = (ConjClasses.mk (F x)).carrier ∧
      (ConjClasses.mk x).carrier.ncard = (ConjClasses.mk (F x)).carrier.ncard)
    {S : Set X} {T : Set Y} {n m : ℕ} (matchSets : ∀ x, x ∈ S ↔ F x ∈ T)
    (h : Family T n m) : Family S n m := by
  constructor
  · have eq : E '' (ConjClasses.mk '' S) = ConjClasses.mk '' T := by
      ext z
      constructor
      · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨F x,(matchSets x).mp hx,(labels x).symm⟩
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨x,rfl⟩ := F.surjective y
        exact ⟨_,⟨x,(matchSets x).mpr hy,rfl⟩,labels x⟩
    rw [← Set.ncard_image_of_injective _ E.injective,eq,h.1]
  · intro x hx
    obtain ⟨sub,sz⟩ := h.2 _ ((matchSets x).mp hx)
    refine ⟨fun y hy => (matchSets y).mpr (sub ?_), (classes x).2.trans sz⟩
    rw [← (classes x).1]
    exact ⟨_,hy,rfl⟩

/-- quoted result: grp.actions.conjugacy-class for
grp.products.nonabelian-order-pq-class-equation, centre. -/
theorem centralSingleton (x : X) :
    x ∈ Subgroup.center X ↔ (ConjClasses.mk x).carrier = {x} := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr mem_carrier_mk)
    intro y hy
    obtain ⟨g,rfl⟩ := memClass.mp hy
    exact mul_inv_eq_iff_eq_mul.mpr (h g)
  · intro h g
    apply mul_inv_eq_iff_eq_mul.mp
    have m := (memClass (x := x) (y := g*x*g⁻¹)).mpr ⟨g,rfl⟩
    rwa [h,Set.mem_singleton_iff] at m

end Transport

/-- grp.products.nonabelian-order-pq-class-equation.proof-transport-from-the-affine-model.
The unique Q, both order loci and their class families, total, equation and centre. -/
theorem transportFromTheAffineModel (lt : p < q) (size : Nat.card G = p*q)
    (nonab : ∃ a b : G, a*b ≠ b*a) :
    p ∣ q-1 ∧ ∃ Q : Subgroup G, Nat.card Q = q ∧ Q.Normal ∧
      (∀ L : Subgroup G, Nat.card L = q → L = Q) ∧
      (∀ x : G, orderOf x = q ↔ x ∈ Q ∧ x ≠ 1) ∧
      (∀ x : G, orderOf x = p ↔ x ∉ Q) ∧
      (ConjClasses.mk (1 : G)).carrier = {1} ∧ Family ({1} : Set G) 1 1 ∧
      Family {x : G | x ∈ Q ∧ x ≠ 1} ((q-1)/p) p ∧
      Family {x : G | x ∉ Q} (p-1) q ∧
      Nat.card (ConjClasses G) = (q-1)/p + p ∧
      p*q = 1 + ((q-1)/p)*p + (p-1)*q ∧ Subgroup.center G = ⊥ := by
  -- model
  obtain ⟨Q,P,hQ,norm,unique,oq,op,hP,comp⟩ := structurePQ lt size nonab
  obtain ⟨dvd,F,translationsQ⟩ := model Q P hQ hP comp nonab
  have hr := rootsCard dvd
  -- transport (core)
  obtain ⟨classes,E,labels⟩ := transport F
  -- read-off: with a = F⁻¹(α), Q = ⟨a⟩ and F(Q) = ⟨α⟩.
  let R := roots p q
  let a₀ := F.symm (t R 1)
  have gen : Q = Subgroup.zpowers a₀ := by
    ext x
    rw [translationsQ,translationPowers]
    constructor
    · rintro ⟨n,h⟩
      exact ⟨n,by apply F.injective; unfold a₀; rwa [map_zpow,F.apply_symm_apply]⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n,by unfold a₀; rw [map_zpow,F.apply_symm_apply]⟩
  have image : Q.map F.toMonoidHom = Subgroup.zpowers (t R 1) := by
    rw [gen, MonoidHom.map_zpowers]
    exact congrArg Subgroup.zpowers (F.apply_symm_apply _)
  have locus (x : G) : x ∈ Q ↔ (F x).right = 1 := by
    rw [translationPowers, ← image]
    exact ⟨fun h => ⟨x,h,rfl⟩, fun ⟨_,h,e⟩ => F.injective e ▸ h⟩
  have A := conjugateByMultipliersAndByTranslations R
  dsimp only at A
  change Nat.card R = p at hr
  rw [hr] at A
  obtain ⟨_,idFamily,_,tr,_,sw,total,_,eq⟩ := A
  have pullId : Family ({1} : Set G) 1 1 :=
    pullFamily F E labels classes (T := {1}) (fun x => (F.map_eq_one_iff (x := x)).symm) idFamily
  have singleton : (ConjClasses.mk (1 : G)).carrier = {1} := by
    apply Set.Subset.antisymm (pullId.2 1 rfl).1
    exact Set.singleton_subset_iff.mpr mem_carrier_mk
  have a : Family {x : G | x ∈ Q ∧ x ≠ 1} ((q-1)/p) p :=
    pullFamily F E labels classes (fun x =>
      and_congr (locus x) (not_congr F.map_eq_one_iff.symm)) tr
  have b : Family {x : G | x ∉ Q} (p-1) q :=
    pullFamily F E labels classes (fun x => not_congr (locus x)) sw
  refine ⟨dvd,Q,hQ,norm,unique,oq,op,singleton,pullId,a,b,
    (Nat.card_congr E).trans total,(mul_comm p q).trans eq,?_⟩
  -- centre
  apply bot_unique
  intro x hx
  have one : (ConjClasses.mk x).carrier.ncard = 1 := by
    rw [(centralSingleton x).mp hx, Set.ncard_singleton]
  rw [Subgroup.mem_bot]
  by_contra ne
  by_cases h : x ∈ Q
  · exact (Fact.out : p.Prime).ne_one ((a.2 x ⟨h,ne⟩).2.symm.trans one)
  · exact (Fact.out : q.Prime).ne_one ((b.2 x h).2.symm.trans one)

end Arche.Lessons.Products.OrderPQClasses
