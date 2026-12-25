import Arche.Lessons.Linear.FiniteSubgroupsOfSO3

/-!
`grp.zoo.five-triples.proof`: a rotation group with 60 elements whose poles have stabilisers of the
orders 2, 3 and 5 is found to be `A₅` by asking which half turns commute.

The first part of the file is about abstract groups: it uses only the numbers of the elements of
each order, and that the half turns, and the subgroups of order 3, are conjugate. The second part
reads these facts from the poles and shows that commuting half turns have perpendicular axes.
-/

namespace Arche.Lessons.Zoo.FiveTriples

open Matrix MulAction
open Arche.Lessons.Linear.PolesOfRotationGroup Arche.Lessons.Linear.PoleCountingEquation
open Arche.Lessons.Linear.FiniteSubgroupsOfSO3 (dot ends pick atPole perpendicular)

/-! ### The triples in an abstract group -/

section Abstract
variable {G : Type*} [Group G]

/-- What Step 1 gives about the elements of the group. -/
structure Census (G : Type*) [Group G] : Prop where
  size : Nat.card G = 60
  orders : ∀ g : G, g ≠ 1 → orderOf g = 2 ∨ orderOf g = 3 ∨ orderOf g = 5
  two : {g : G | orderOf g = 2}.ncard = 15
  three : {g : G | orderOf g = 3}.ncard = 20
  five : {g : G | orderOf g = 5}.ncard = 24
  conj : ∀ g h : G, orderOf g = orderOf h → orderOf g ≠ 1 → ∃ a, h ∈ Subgroup.zpowers (a * g * a⁻¹)

/-- The elements of order 2 that commute with `t`; `t` is one of them. -/
def triple (t : G) : Set G := {s | orderOf s = 2 ∧ Commute t s}

/-- The set of the triples. -/
def Triples (G : Type*) [Group G] : Set (Set G) := triple '' {t : G | orderOf t = 2}

/-- A group of order 2 has only one element besides the identity. -/
lemma eq_of_mem_zpowers {x y : G} (sq : x * x = 1) (h : y ∈ Subgroup.zpowers x) (h1 : y ≠ 1) :
    y = x := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have even : ∀ l : ℤ, x ^ (2 * l) = 1 := fun l => by
    rw [_root_.zpow_mul, zpow_ofNat, pow_two, sq, _root_.one_zpow]
  rcases Int.even_or_odd' m with ⟨l, rfl | rfl⟩
  · exact absurd (even l) h1
  · rw [_root_.zpow_add, even, one_mul, zpow_one]

variable (C : Census G)
include C

/-- All elements of order 2 are conjugate. -/
lemma Census.isConj {t u : G} (ht : orderOf t = 2) (hu : orderOf u = 2) :
    ∃ a, u = a * t * a⁻¹ := by
  obtain ⟨a, ha⟩ := C.conj t u (ht.trans hu.symm) (by omega)
  refine ⟨a, ?_⟩
  have o : orderOf (a * t * a⁻¹) = 2 := by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ht]
  have sq : (a * t * a⁻¹) * (a * t * a⁻¹) = 1 := by
    rw [← pow_two, ← o, pow_orderOf_eq_one]
  exact eq_of_mem_zpowers sq ha (by rintro rfl; simp at hu)

/-- Step 2: exactly `60 / 15 = 4` elements commute with `t`. -/
lemma Census.centralizer {t : G} (ht : orderOf t = 2) :
    Nat.card (Subgroup.centralizer {t}) = 4 := by
  have cls : conjugatesOf t = {g : G | orderOf g = 2} := by
    ext u
    change IsConj t u ↔ orderOf u = 2
    rw [isConj_iff]
    constructor
    · rintro ⟨a, rfl⟩
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ht]
    · exact fun hu => (C.isConj ht hu).imp fun _ h => h.symm
  have := (Subgroup.centralizer {t}).index_mul_card
  rw [Subgroup.index_centralizer_eq_ncard, cls, C.two, C.size] at this
  omega

/-- None of the four has order 4, and 3 and 5 do not divide 4. -/
lemma Census.square {t x : G} (ht : orderOf t = 2) (hx : Commute t x) : x * x = 1 := by
  by_cases h1 : x = 1
  · simp [h1]
  have mem : x ∈ Subgroup.centralizer {t} := Subgroup.mem_centralizer_singleton_iff.mpr hx.symm
  have d : orderOf x ∣ 4 := C.centralizer ht ▸ Subgroup.orderOf_dvd_natCard _ mem
  rcases C.orders x h1 with h | h | h
  · rw [← pow_two, ← h, pow_orderOf_eq_one]
  · rw [h] at d; omega
  · rw [h] at d; omega

/-- The elements that commute with `t` commute with each other. -/
lemma Census.commute {t x y : G} (ht : orderOf t = 2) (hx : Commute t x) (hy : Commute t y) :
    Commute x y := by
  have a := C.square ht hx
  have b := C.square ht hy
  have c := C.square ht (hx.mul_right hy)
  calc x * y = (x * y)⁻¹ := (inv_eq_of_mul_eq_one_right c).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev _ _
    _ = y * x := by rw [inv_eq_of_mul_eq_one_right a, inv_eq_of_mul_eq_one_right b]

lemma Census.finite : Finite G := Nat.finite_of_card_ne_zero (by rw [C.size]; decide)

/-- With the identity, a triple is the group of the elements that commute with `t`. -/
lemma Census.triple_card {t : G} (ht : orderOf t = 2) : (triple t).ncard = 3 := by
  have := C.finite
  have e : triple t = (Subgroup.centralizer {t} : Set G) \ {1} := by
    ext x
    simp only [triple, Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe,
      Subgroup.mem_centralizer_singleton_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, c⟩
      exact ⟨c.symm, fun k => by simp [k] at h⟩
    · rintro ⟨c, k⟩
      have c : Commute t x := Commute.symm c
      exact ⟨orderOf_eq_prime (by rw [pow_two, C.square ht c]) k, c⟩
  rw [e, Set.ncard_sdiff_singleton_of_mem (Subgroup.one_mem _)]
  change Nat.card (Subgroup.centralizer {t}) - 1 = 3
  rw [C.centralizer ht]

lemma Census.triple_eq {s t : G} (ht : orderOf t = 2) (h : s ∈ triple t) : triple s = triple t := by
  ext x
  exact ⟨fun k => ⟨k.1, C.commute h.1 h.2.symm k.2⟩, fun k => ⟨k.1, C.commute ht h.2 k.2⟩⟩

omit C in
lemma self_mem {t : G} (ht : orderOf t = 2) : t ∈ triple t := ⟨ht, Commute.refl t⟩

/-- Each element of order 2 lies in one triple. -/
lemma Census.unique {t : G} (ht : orderOf t = 2) : ∃! T, T ∈ Triples G ∧ t ∈ T := by
  refine ⟨triple t, ⟨⟨t, ht, rfl⟩, self_mem ht⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, h⟩
  exact (C.triple_eq hs h).symm

/-- There are `15 / 3 = 5` triples. -/
lemma Census.five_triples : Nat.card (Triples G) = 5 := by
  have := C.finite
  let f : {t : G // orderOf t = 2} → Triples G := fun t => ⟨triple t.1, t.1, t.2, rfl⟩
  have fib : ∀ T : Triples G, Nat.card {t // f t = T} = 3 := by
    rintro ⟨_, t, ht, rfl⟩
    rw [← C.triple_card ht, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun s => ⟨s.1.1, by
          have h : triple s.1.1 = triple t := congrArg Subtype.val s.2
          have m : s.1.1 ∈ triple s.1.1 := self_mem s.1.2
          rwa [h] at m⟩
        invFun := fun s => ⟨⟨s.1, s.2.1⟩, Subtype.ext (C.triple_eq ht s.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have e := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  have : Fintype (Triples G) := Fintype.ofFinite _
  rw [Nat.card_sigma, Finset.sum_congr rfl fun T _ => fib T, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, smul_eq_mul] at e
  have two := C.two
  rw [← Nat.card_coe_set_eq] at two
  have e' : Nat.card (Triples G) * 3 = 15 := e.trans two
  omega

omit C in
lemma conj_triple (g t : G) : MulAut.conj g '' triple t = triple (g * t * g⁻¹) := by
  ext x
  constructor
  · rintro ⟨s, ⟨hs, c⟩, rfl⟩
    exact ⟨by rw [MulEquiv.orderOf_eq, hs], c.map (MulAut.conj g)⟩
  · rintro ⟨hx, c⟩
    refine ⟨MulAut.conj g⁻¹ x, ⟨by rw [MulEquiv.orderOf_eq, hx], ?_⟩, by simp [mul_assoc]⟩
    have := c.map (MulAut.conj g⁻¹)
    simpa [mul_assoc] using this

omit C in
/-- The group permutes the triples by conjugation. -/
@[reducible] def conjugation : MulAction G (Triples G) where
  smul g T := ⟨MulAut.conj g '' T.1, by
    obtain ⟨_, t, ht, rfl⟩ := T
    refine ⟨g * t * g⁻¹, ?_, (conj_triple g t).symm⟩
    change orderOf _ = 2
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact ht⟩
  one_smul T := Subtype.ext (by
    change MulAut.conj (1 : G) '' T.1 = T.1
    simp)
  mul_smul g h T := Subtype.ext (by
    change MulAut.conj (g * h) '' T.1 = MulAut.conj g '' (MulAut.conj h '' T.1)
    rw [map_mul, ← Set.image_comp]
    rfl)

attribute [local instance] conjugation

/-- Step 3: only the identity keeps all five triples. -/
lemma Census.kernel : (toPermHom G (Triples G)).ker = ⊥ := by
  have := C.finite
  set K := (toPermHom G (Triples G)).ker with hK
  obtain ⟨t, ht⟩ : {g : G | orderOf g = 2}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [C.two]; decide)
  let T : Triples G := ⟨triple t, t, ht, rfl⟩
  have trans : IsPretransitive G (Triples G) := by
    refine ⟨?_⟩
    rintro ⟨_, s, hs, rfl⟩ ⟨_, u, hu, rfl⟩
    obtain ⟨a, rfl⟩ := C.isConj hs hu
    exact ⟨a, Subtype.ext (conj_triple a s)⟩
  have stab : Nat.card (stabilizer G T) = 12 := by
    have := (stabilizer G T).index_mul_card
    rw [index_stabilizer_of_transitive, C.five_triples, C.size] at this
    omega
  have dvd : Nat.card K ∣ 12 := by
    rw [← stab]
    refine Subgroup.card_dvd_of_le fun g hg => ?_
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) T
  have small := Nat.le_of_dvd (by decide) dvd
  -- a normal subgroup contains with `g` every element of the same order
  have all : ∀ g ∈ K, g ≠ 1 → {h : G | orderOf h = orderOf g}.ncard ≤ 12 := by
    intro g hg h1
    refine le_trans (Set.ncard_le_ncard (t := (K : Set G)) fun h hh => ?_) small
    obtain ⟨a, ha⟩ := C.conj g h (Eq.symm hh) (by rwa [Ne, orderOf_eq_one_iff])
    exact (Subgroup.zpowers_le.mpr ((inferInstance : K.Normal).conj_mem g hg a)) ha
  rw [eq_bot_iff]
  intro g hg
  by_contra h1
  have a := all g hg h1
  rcases C.orders g h1 with h | h | h
  · rw [h, C.two] at a; omega
  · rw [h, C.three] at a; omega
  · have : orderOf g ∣ 12 := (Subgroup.orderOf_dvd_natCard K hg).trans dvd
    rw [h] at this
    omega

/-- Step 4: the image has index 2 in the group of all permutations of the triples. -/
lemma Census.image [Fintype (Triples G)] [DecidableEq (Triples G)] :
    (toPermHom G (Triples G)).range = alternatingGroup (Triples G) := by
  have inj := (MonoidHom.ker_eq_bot_iff _).mp C.kernel
  apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
  have h := (toPermHom G (Triples G)).range.index_mul_card
  rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, C.size, Nat.card_perm,
    C.five_triples, show Nat.factorial 5 = 120 from rfl] at h
  omega

end Abstract

/-! ### Step 1: the elements, read from the poles -/

section Rotations
local notation "SO" => specialOrthogonalGroup (Fin 3) ℝ
local notation "V" => Fin 3 → ℝ

attribute [local instance] poleAction finitePoles orbitEnum conjugation

lemma act_mul (g h : SO) (p : V) : act (g * h) p = act g (act h p) := (mulVec_mulVec _ _ _).symm

variable (G : Subgroup SO) [Finite G]

/-- The last row of the table of pole orders. -/
def LastRow : Prop := Nat.card G = 60 ∧ sortedOrders G = [2, 3, 5]

variable {G}

lemma pole_of {g : SO} (hg : g ∈ G) (h1 : g ≠ 1) : ∃ p, p ∈ fixed g := by
  obtain ⟨u, -, hu⟩ := (polesOfRotationGroup G).2.1.1 g hg h1
  exact ⟨u, by rw [hu]; simp⟩

/-- The stabiliser of a pole has 2, 3 or 5 elements. -/
lemma stab_order (L : LastRow G) {p : V} (hp : p ∈ poles G) :
    Nat.card (stab G p) = 2 ∨ Nat.card (stab G p) = 3 ∨ Nat.card (stab G p) = 5 := by
  have mem : Nat.card (stab G p) ∈ sortedOrders G := by
    rw [atPole G (by rw [L.1]; decide) ⟨p, hp⟩, sortedOrders, Multiset.mem_sort, Multiset.mem_map]
    exact ⟨_, by simp, rfl⟩
  simpa [L.2] using mem

/-- As the orders of the stabilisers are prime, a rotation has the order of the stabiliser of each
of its poles. -/
lemma order_eq (L : LastRow G) {g : SO} (hg : g ∈ G) (h1 : g ≠ 1) {p : V} (hp : p ∈ fixed g) :
    orderOf g = Nat.card (stab G p) := by
  have d : orderOf g ∣ Nat.card (stab G p) := Subgroup.orderOf_dvd_natCard _ ⟨hg, hp.2⟩
  have ne : orderOf g ≠ 1 := by rwa [Ne, orderOf_eq_one_iff]
  have pr : (Nat.card (stab G p)).Prime := by
    rcases stab_order L ⟨g, hg, h1, hp⟩ with h | h | h <;> rw [h] <;> decide
  exact (pr.eq_one_or_self_of_dvd _ d).resolve_left ne

/-- Poles with stabilisers of the same order lie in one orbit. -/
lemma same_orbit (L : LastRow G) {p x : V} (hp : p ∈ poles G) (hx : x ∈ poles G)
    (h : Nat.card (stab G x) = Nat.card (stab G p)) : ∃ a ∈ G, act a p = x := by
  have two : 2 ≤ Nat.card G := by rw [L.1]; decide
  have nm : ((sortedOrders G : List ℕ) : Multiset ℕ).Nodup := by rw [L.2]; decide
  rw [sortedOrders, Multiset.sort_eq] at nm
  have same : (⟦⟨x, hx⟩⟧ : orbitRel.Quotient G (poles G)) = ⟦⟨p, hp⟩⟧ :=
    Multiset.inj_on_of_nodup_map nm _ (by simp) _ (by simp)
      ((atPole G two ⟨x, hx⟩).symm.trans (h.trans (atPole G two ⟨p, hp⟩)))
  obtain ⟨g, hg⟩ := (show (⟨x, hx⟩ : poles G) ∈ orbit G ⟨p, hp⟩ from Quotient.exact same)
  exact ⟨g, g.2, congrArg Subtype.val hg⟩

/-- The poles whose stabiliser has `n` elements form one orbit with `60 / n` points. -/
lemma pole_count (L : LastRow G) {n : ℕ} (hn : n ∈ [2, 3, 5]) :
    {p : V | p ∈ poles G ∧ Nat.card (stab G p) = n}.ncard = 60 / n := by
  have two : 2 ≤ Nat.card G := by rw [L.1]; decide
  obtain ⟨p, hp, hs⟩ := pick G (n := n) (by rwa [L.2])
  let q : orbitRel.Quotient G (poles G) := ⟦⟨p, hp⟩⟧
  have orb : orbit G q.out = orbit G (⟨p, hp⟩ : poles G) :=
    orbit_eq_iff.mpr (Quotient.exact q.out_eq)
  have e : {x : V | x ∈ poles G ∧ Nat.card (stab G x) = n} =
      Subtype.val '' orbit G (⟨p, hp⟩ : poles G) := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨a, ha, rfl⟩ := same_orbit L hp hx (h.trans hs.symm)
      exact ⟨⟨_, hx⟩, ⟨⟨a, ha⟩, Subtype.ext rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.2, ?_⟩
      have : (⟦y⟧ : orbitRel.Quotient G (poles G)) = ⟦⟨p, hp⟩⟧ := Quotient.sound hy
      rw [atPole G two y, this, ← atPole G two ⟨p, hp⟩, hs]
  rw [e, Set.ncard_image_of_injective _ Subtype.val_injective, ← orb, ← Nat.card_coe_set_eq,
    ((poleCountingEquation G two).1 q).2.2.2.2, ← atPole G two ⟨p, hp⟩, hs, L.1]

/-- Count the pairs of a rotation of order `n` and one of its two poles. -/
lemma order_count (L : LastRow G) {n : ℕ} (hn : n ∈ [2, 3, 5]) :
    {g : G | orderOf g = n}.ncard * 2 = 60 / n * (n - 1) := by
  classical
  have n1 : n ≠ 1 := by rintro rfl; simp at hn
  have : Fintype G := Fintype.ofFinite G
  have fin : {p : V | p ∈ poles G ∧ Nat.card (stab G p) = n}.Finite :=
    (polesOfRotationGroup G).2.1.2.1.subset fun _ h => h.1
  have ne : ∀ g : G, orderOf g = n → g.1 ≠ 1 := by
    intro g hg h
    rw [← Subgroup.orderOf_coe, h, orderOf_one] at hg
    exact n1 hg.symm
  have key := Finset.card_mul_eq_card_mul (s := (Finset.univ.filter fun g : G => orderOf g = n))
    (t := fin.toFinset) (fun g p => act g.1 p = p) (m := 2) (n := n - 1) ?_ ?_
  · rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      pole_count L hn] at key
    simpa using key
  · intro g hg
    have hg : orderOf g = n := by simpa using hg
    obtain ⟨u, hu, e⟩ := (polesOfRotationGroup G).2.1.1 g.1 g.2 (ne g hg)
    rw [← Set.ncard_coe_finset, ← Set.ncard_pair hu, ← e]
    congr 1
    ext p
    simp only [Finset.coe_bipartiteAbove, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨_, _, _, h, _⟩, _⟩, k⟩
      exact ⟨h, k⟩
    · intro h
      refine ⟨⟨⟨g.1, g.2, ne g hg, h⟩, ?_⟩, h.2⟩
      rw [← order_eq L g.2 (ne g hg) h, Subgroup.orderOf_coe, hg]
  · intro p hp
    obtain ⟨hp, hs⟩ := (Set.Finite.mem_toFinset fin).mp hp
    obtain ⟨_, _, _, unit, _⟩ := id hp
    have : Finite (stab G p) := Nat.finite_of_card_ne_zero (by rw [hs]; rintro rfl; simp at hn)
    have c : ((stab G p : Set SO) \ {1}).ncard = n - 1 := by
      rw [Set.ncard_sdiff_singleton_of_mem (Subgroup.one_mem _), ← hs]
      rfl
    rw [← c, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext g
    simp only [Finset.coe_bipartiteBelow, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, ⟨h, k⟩, rfl⟩
      exact ⟨⟨g.2, k⟩, ne g h⟩
    · rintro ⟨⟨h, k⟩, h1⟩
      refine ⟨⟨g, h⟩, ⟨?_, k⟩, rfl⟩
      rw [← Subgroup.orderOf_coe, order_eq L h h1 ⟨unit, k⟩, hs]

/-- Step 1. -/
theorem census (L : LastRow G) : Census G where
  size := L.1
  orders g h1 := by
    have h1 : g.1 ≠ 1 := fun h => h1 (Subtype.ext h)
    obtain ⟨p, hp⟩ := pole_of g.2 h1
    rw [← Subgroup.orderOf_coe, order_eq L g.2 h1 hp]
    exact stab_order L ⟨g.1, g.2, h1, hp⟩
  two := by have := order_count L (n := 2) (by simp); omega
  three := by have := order_count L (n := 3) (by simp); omega
  five := by have := order_count L (n := 5) (by simp); omega
  conj g h e ne := by
    have g1 : g.1 ≠ 1 := fun k => ne (by rw [← Subgroup.orderOf_coe, k, orderOf_one])
    have h1 : h.1 ≠ 1 := fun k => ne (by rw [e, ← Subgroup.orderOf_coe, k, orderOf_one])
    obtain ⟨p, hp⟩ := pole_of g.2 g1
    obtain ⟨q, hq⟩ := pole_of h.2 h1
    have op := order_eq L g.2 g1 hp
    have oq := order_eq L h.2 h1 hq
    rw [Subgroup.orderOf_coe] at op oq
    obtain ⟨a, ha, rfl⟩ := same_orbit L ⟨g.1, g.2, g1, hp⟩ ⟨h.1, h.2, h1, hq⟩ (by omega)
    refine ⟨⟨a, ha⟩, ?_⟩
    -- the conjugate generates the stabiliser of the pole of `h`
    have mem : a * g.1 * a⁻¹ ∈ stab G (act a p) := by
      refine ⟨G.mul_mem (G.mul_mem ha g.2) (G.inv_mem ha), ?_⟩
      rw [← act_mul, inv_mul_cancel_right, act_mul, hp.2]
    have : Finite (stab G (act a p)) := Nat.finite_of_card_ne_zero (by
      rw [← oq, ← e, op]
      rcases stab_order L ⟨g.1, g.2, g1, hp⟩ with h | h | h <;> omega)
    have gen : Subgroup.zpowers (a * g.1 * a⁻¹) = stab G (act a p) := by
      refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr mem) (le_of_eq ?_)
      rw [Nat.card_zpowers, ← oq, ← e, ← MulAut.conj_apply, MulEquiv.orderOf_eq,
        Subgroup.orderOf_coe]
    have hh : h.1 ∈ Subgroup.zpowers (a * g.1 * a⁻¹) := gen ▸ ⟨h.2, hq.2⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext (by simpa using hk)⟩

/-! ### Step 2: commuting half turns have perpendicular axes -/

/-- Two half turns with a common pole are equal. -/
lemma eq_of_pole (L : LastRow G) {t s : SO} (ht : t ∈ G) (hs : s ∈ G) (ot : orderOf t = 2)
    (os : orderOf s = 2) {p : V} (hp : p ∈ fixed t) (k : act s p = p) : s = t := by
  have t1 : t ≠ 1 := by rintro rfl; simp at ot
  have s1 : s ≠ 1 := by rintro rfl; simp at os
  have c : Nat.card (stab G p) = 2 := by rw [← order_eq L ht t1 hp, ot]
  have : Finite (stab G p) := Nat.finite_of_card_ne_zero (by omega)
  have gen : Subgroup.zpowers t = stab G p :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ⟨ht, hp.2⟩)
      (by rw [Nat.card_zpowers, c, ot])
  have h : s ∈ Subgroup.zpowers t := gen ▸ ⟨hs, k⟩
  have sq : t * t = 1 := by rw [← pow_two, ← ot, pow_orderOf_eq_one]
  exact eq_of_mem_zpowers sq h s1

/-- A half turn reverses the directions perpendicular to its axis. -/
lemma reverses {t : SO} (ht : t ∈ G) (ot : orderOf t = 2) {p q : V} (hq : q ∈ fixed t)
    (perp : p ⬝ᵥ q = 0) : act t p = -p := by
  have t1 : t ≠ 1 := by rintro rfl; simp at ot
  have sq : t * t = 1 := by rw [← pow_two, ← ot, pow_orderOf_eq_one]
  set v := p + act t p with hv
  have fix : act t v = v := by
    have : act t (act t p) = p := by rw [← act_mul, sq]; exact one_mulVec _
    calc act t v = act t p + act t (act t p) := mulVec_add _ _ _
      _ = v := by rw [this, hv, add_comm]
  have vq : v ⬝ᵥ q = 0 := by
    have := dot t p q
    rw [hq.2] at this
    rw [hv, add_dotProduct, this, perp, add_zero]
  suffices v = 0 from (neg_eq_of_add_eq_zero_right this).symm
  by_contra v0
  have pos : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne ?_ fun h => v0 (dotProduct_self_eq_zero.mp h.symm)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  -- the unit vector in the direction of `v` would be a third pole
  let c := (√(v ⬝ᵥ v))⁻¹
  have c0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr pos).ne'
  have w : c • v ∈ fixed t := by
    constructor
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, Real.mul_self_sqrt pos.le, inv_mul_cancel₀ pos.ne']
    · unfold act at fix ⊢
      rw [mulVec_smul, fix]
  have z : (c • v) ⬝ᵥ q = 0 := by rw [smul_dotProduct, vq, smul_zero]
  have one := hq.1
  rcases ends ht t1 hq w with h | h
  · rw [h, one] at z; norm_num at z
  · rw [h, neg_dotProduct, one] at z; norm_num at z

/-- Two different half turns commute exactly when their axes are perpendicular. -/
theorem commute_iff (L : LastRow G) {t s : SO} (ht : t ∈ G) (hs : s ∈ G) (ot : orderOf t = 2)
    (os : orderOf s = 2) (ne : t ≠ s) {p q : V} (hp : p ∈ fixed t) (hq : q ∈ fixed s) :
    Commute t s ↔ p ⬝ᵥ q = 0 := by
  have t1 : t ≠ 1 := by rintro rfl; simp at ot
  constructor
  · intro c
    -- `s` carries the axis of `t` to itself, and turns it around
    have im : act s p ∈ fixed t := by
      refine ⟨(dot s p p).trans hp.1, ?_⟩
      rw [← act_mul, c.eq, act_mul, hp.2]
    rcases ends ht t1 hp im with h | h
    · exact absurd (eq_of_pole L ht hs ot os hp h).symm ne
    · exact perpendicular h hq.2
  · intro h
    have rev := reverses hs os hq h
    have sq : s * s = 1 := by rw [← pow_two, ← os, pow_orderOf_eq_one]
    have inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right sq
    have e : s * t * s⁻¹ = t := by
      refine eq_of_pole L ht (G.mul_mem (G.mul_mem hs ht) (G.inv_mem hs)) ot
        (by rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, ot]) hp ?_
      have neg : ∀ (g : SO) (x : V), act g (-x) = -act g x := fun g x => mulVec_neg _ _
      rw [inv, act_mul, act_mul, rev, neg, hp.2, neg, rev, neg_neg]
    exact (mul_inv_eq_iff_eq_mul.mp e).symm

/-! ### The theorem -/

/-- `grp.zoo.five-triples` by `grp.zoo.five-triples.proof`. The group `G` belongs to the last row
of the table of pole orders. The half turns are its elements of order 2, and `triple t` consists of
the half turns that commute with `t`, with `t` among them. The unit vectors `p` and `q` are poles of
`t` and `s`, so they span the axes. -/
theorem fiveTriples (G : Subgroup SO) [Finite G] (size : Nat.card G = 60)
    (row : sortedOrders G = [2, 3, 5]) :
    -- (a)
    ({t : G | orderOf t = 2}.ncard = 15 ∧
      ∀ t s : G, orderOf t = 2 → orderOf s = 2 → IsConj t s) ∧
    -- (b)
    ((∀ t s : G, orderOf t = 2 → orderOf s = 2 → t ≠ s →
        ∀ p ∈ fixed t.1, ∀ q ∈ fixed s.1, (Commute t s ↔ p ⬝ᵥ q = 0)) ∧
      (∀ t : G, orderOf t = 2 → ∃ u v : G, u ≠ v ∧ Commute u v ∧
        {s : G | orderOf s = 2 ∧ s ≠ t ∧ Commute t s} = {u, v}) ∧
      Nat.card (Triples G) = 5 ∧
      (∀ T ∈ Triples G, T.ncard = 3 ∧ (∀ t ∈ T, orderOf t = 2) ∧
        ∀ t ∈ T, ∀ s ∈ T, t ≠ s → ∀ p ∈ fixed t.1, ∀ q ∈ fixed s.1, p ⬝ᵥ q = 0) ∧
      ∀ t : G, orderOf t = 2 → ∃! T, T ∈ Triples G ∧ t ∈ T) ∧
    -- (c)
    (∀ [Fintype (Triples G)] [DecidableEq (Triples G)],
      ∃ f : G →* Equiv.Perm (Triples G),
        (∀ g T, (f g T : Set G) = (fun x => g * x * g⁻¹) '' T) ∧ Function.Injective f ∧
          f.range = alternatingGroup (Triples G)) ∧
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have L : LastRow G := ⟨size, row⟩
  have C := census L
  have perp : ∀ t s : G, orderOf t = 2 → orderOf s = 2 → t ≠ s →
      ∀ p ∈ fixed t.1, ∀ q ∈ fixed s.1, (Commute t s ↔ p ⬝ᵥ q = 0) := by
    intro t s ht hs ne p hp q hq
    rw [← commute_iff L t.2 s.2 (by rwa [Subgroup.orderOf_coe]) (by rwa [Subgroup.orderOf_coe])
      (fun h => ne (Subtype.ext h)) hp hq]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have inj := (MonoidHom.ker_eq_bot_iff _).mp C.kernel
  refine ⟨⟨C.two, fun t s ht hs => isConj_iff.mpr ((C.isConj ht hs).imp fun _ h => h.symm)⟩,
    ⟨perp, fun t ht => ?_, C.five_triples, ?_, fun t => C.unique⟩, ?_, ?_⟩
  · have e : {s : G | orderOf s = 2 ∧ s ≠ t ∧ Commute t s} = triple t \ {t} := by
      ext s
      simp only [triple, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      tauto
    have two : (triple t \ {t}).ncard = 2 := by
      rw [Set.ncard_sdiff_singleton_of_mem (self_mem ht), C.triple_card ht]
    obtain ⟨u, v, uv, h⟩ := Set.ncard_eq_two.mp two
    have hu : u ∈ triple t \ {t} := h ▸ by simp
    have hv : v ∈ triple t \ {t} := h ▸ by simp
    exact ⟨u, v, uv, C.commute ht hu.1.2 hv.1.2, e.trans h⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨C.triple_card hr, fun t h => h.1, fun t ht s hs ne p hp q hq => ?_⟩
    exact (perp t s ht.1 hs.1 ne p hp q hq).mp (C.commute hr ht.2 hs.2)
  · intro _ _
    exact ⟨toPermHom G (Triples G), fun g T => rfl, inj, C.image⟩
  · classical
    have : Fintype (Triples G) := Fintype.ofFinite _
    have e : Triples G ≃ Fin 5 := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, C.five_triples])
    exact ⟨(MonoidHom.ofInjective inj).trans
      ((MulEquiv.subgroupCongr C.image).trans e.altCongrHom)⟩

end Rotations

end Arche.Lessons.Zoo.FiveTriples
