import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared
import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic

/-! # Every simple group of order `60` is isomorphic to `A₅` -/

namespace Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty

open Subgroup Equiv
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared
open Arche.Lessons.Catalogue.Sylow.SimpleInAlternating (EvenAction signOfTheAction)

variable {G : Type*} [Group G]

/-- A simple group of order `60` is not abelian: a Sylow `5`-subgroup would be normal. -/
lemma nonabelian [IsSimpleGroup G] (hG : Nat.card G = 60) : ∃ a b : G, a * b ≠ b * a := by
  by_contra! h
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have P : Sylow 5 G := default
  have c : Nat.card (P : Subgroup G) = 5 := card5 hG P
  have n : (P : Subgroup G).Normal := ⟨fun x hx g => by rwa [h g x, mul_inv_cancel_right]⟩
  rcases n.eq_bot_or_eq_top with e | e
  · rw [e, card_bot] at c; omega
  · rw [e, card_top] at c; omega

/-! ### Proof A -/

/-- Step 0: there is no subgroup of index `2`, `3` or `4`. -/
lemma no_small_index [IsSimpleGroup G] (hG : Nat.card G = 60) (H : Subgroup G) :
    H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · have d := dvdFactorial H (by omega)
    rw [h, hG] at d
    exact absurd d (by decide)

/-- Step 1: the number of Sylow `2`-subgroups is `5` or `15`. -/
lemma five_or_fifteen [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have P : Sylow 2 G := default
  have several := severalOfSimple (G := G) (p := 2) (hG ▸ by decide) fun P e => by
    rw [card2 hG P, hG] at e; omega
  have a := (allowed (p := 2) (G := G)).2
  have i : (P : Subgroup G).index = 15 := by
    have h := (P : Subgroup G).card_mul_index
    rw [show Nat.card (P : Subgroup G) = 4 from card2 hG P, hG] at h
    omega
  have d := P.card_dvd_index
  rw [i] at d
  have three : Nat.card (Sylow 2 G) ≠ 3 := by
    rw [P.card_eq_index_normalizer]
    exact (no_small_index hG _).2.1
  have key : ∀ k ∈ List.range 16, k ∣ 15 → k % 2 = 1 → 1 < k → k ≠ 3 → k = 5 ∨ k = 15 := by decide
  exact key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d; omega)) d a several three

/-- Step 2, the count: if there are fifteen Sylow `2`-subgroups, two of them meet in more than the
identity, since otherwise there would be `45 + 24 + 1 = 70` elements. -/
lemma overlap [IsSimpleGroup G] (hG : Nat.card G = 60) (fifteen : Nat.card (Sylow 2 G) = 15) :
    ∃ S T : Sylow 2 G, S ≠ T ∧ (S : Subgroup G) ⊓ T ≠ ⊥ := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Sylow 2 G)
  by_contra! h
  let A : Set G := {g | orderOf g ≠ 1 ∧ orderOf g ∣ 4}
  let B : Set G := {g | orderOf g = 5}
  have cB : B.ncard = 24 := by
    change {g : G | orderOf g = 5}.ncard = 24
    rw [elementsOfOrder (card5 hG), six hG]
  let f : (Σ P : Sylow 2 G, {x : P // x ≠ 1}) → A := fun s => ⟨s.2.1,
    fun e => s.2.2 (Subtype.ext (orderOf_eq_one_iff.mp e)), by
      rw [Subgroup.orderOf_coe]
      exact (_root_.orderOf_dvd_natCard _).trans (dvd_of_eq (card2 hG s.1))⟩
  have inj : Function.Injective f := by
    rintro ⟨P, ⟨⟨x, hx⟩, hx1⟩⟩ ⟨Q, ⟨⟨y, hy⟩, hy1⟩⟩ e
    have e : x = y := congrArg Subtype.val e
    subst e
    have PQ : P = Q := by
      by_contra ne
      have m : x ∈ (P : Subgroup G) ⊓ Q := ⟨hx, hy⟩
      rw [h P Q ne, mem_bot] at m
      exact hx1 (Subtype.ext m)
    subst PQ
    rfl
  have each : ∀ P : Sylow 2 G, Nat.card {x : P // x ≠ 1} = 3 := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (card2 hG P)
  have cA := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, Nat.card_sigma, Finset.sum_congr rfl fun P _ => each P,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, fifteen] at cA
  have cA : 45 ≤ A.ncard := cA
  have d : Disjoint A B := Set.disjoint_left.2 fun g (h : _ ∧ orderOf g ∣ 4) (h' : orderOf g = 5) => by
    rw [h'] at h; exact absurd h.2 (by decide)
  have d1 : Disjoint (A ∪ B) {1} := by
    rw [Set.disjoint_singleton_right]
    rintro (h | h)
    · exact h.1 orderOf_one
    · have h : orderOf (1 : G) = 5 := h
      rw [orderOf_one] at h; omega
  have u := Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _)
  rw [Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _), cB, Set.ncard_singleton] at u
  have le := Set.ncard_le_card (A ∪ B ∪ {1})
  rw [hG] at le
  omega

/-- Step 2: there is a subgroup of index `5`. -/
lemma index_five [IsSimpleGroup G] (hG : Nat.card G = 60) : ∃ H : Subgroup G, H.index = 5 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  rcases five_or_fifteen hG with five | fifteen
  · have S : Sylow 2 G := default
    exact ⟨normalizer ((S : Subgroup G) : Set G), by rw [← five, S.card_eq_index_normalizer]; rfl⟩
  obtain ⟨S, T, ne, hD⟩ := overlap hG fifteen
  have cS : Nat.card (S : Subgroup G) = 4 := card2 hG S
  have cT : Nat.card (T : Subgroup G) = 4 := card2 hG T
  generalize hDD : (S : Subgroup G) ⊓ T = D at hD
  have DS : D ≤ S := hDD ▸ inf_le_left
  have DT : D ≤ T := hDD ▸ inf_le_right
  -- the intersection has two elements
  have cD : Nat.card D = 2 := by
    have d : Nat.card D ∣ 4 := cS ▸ card_dvd_of_le DS
    have key : ∀ k ∈ List.range 5, k ∣ 4 → k = 1 ∨ k = 2 ∨ k = 4 := by decide
    rcases key _ (List.mem_range.2 (by have := Nat.le_of_dvd (by decide) d; omega)) d with h | h | h
    · exact absurd (card_eq_one.1 h) hD
    · exact h
    · have eS := eq_of_le_of_card_ge DS (by rw [h, cS])
      have eT := eq_of_le_of_card_ge DT (by rw [h, cT])
      exact absurd (Sylow.ext (eS.symm.trans eT)) ne
  -- a group of order four is abelian, so it normalises its subgroups
  have norm : ∀ P : Sylow 2 G, D ≤ P → (P : Subgroup G) ≤ normalizer (D : Set G) := by
    intro P hP x hx
    refine centralizer_le_normalizer _ (mem_centralizer_iff.2 fun y hy => ?_)
    have c : IsMulCommutative P :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (card2 hG P)
    exact congrArg Subtype.val (c.is_comm.comm (⟨y, hP hy⟩ : P) ⟨x, hx⟩)
  have SM := norm S DS
  have TM := norm T DT
  have four : 4 ∣ Nat.card (normalizer (D : Set G)) := cS ▸ card_dvd_of_le SM
  have d : Nat.card (normalizer (D : Set G)) ∣ 60 := hG ▸ card_subgroup_dvd_card _
  have mul := index_mul_card (normalizer (D : Set G))
  rw [hG] at mul
  have key : ∀ m ∈ List.range 61, 4 ∣ m → m ∣ 60 → m = 4 ∨ m = 12 ∨ m = 20 ∨ m = 60 := by decide
  rcases key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) four d with
    c | c | c | c
  · have eS := eq_of_le_of_card_ge SM (by rw [c, cS])
    have eT := eq_of_le_of_card_ge TM (by rw [c, cT])
    exact absurd (Sylow.ext (eS.trans eT.symm)) ne
  · exact ⟨normalizer (D : Set G), by rw [c] at mul; omega⟩
  · exact absurd (by rw [c] at mul; omega) (no_small_index hG (normalizer (D : Set G))).2.1
  · have n : D.Normal := normalizer_eq_top_iff.1 (eq_top_of_card_eq _ (by rw [c, hG]))
    rcases n.eq_bot_or_eq_top with e | e
    · exact absurd e hD
    · rw [e, card_top, hG] at cD; omega

/-- Atom: `grp.sylow.simple-of-order-60.proof-index-five-subgroup`. Every simple group of order `60`
is isomorphic to `A₅`. -/
theorem indexFiveSubgroup (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨H, hH⟩ := index_five hG
  -- Step 3: the action on the five cosets is faithful, and by even permutations
  let := Fintype.ofFinite (G ⧸ H)
  have e : G ⧸ H ≃ Fin 5 := Finite.equivFinOfCardEq (by rw [← index_eq_card, hH])
  have inj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := cosetsFaithful H (by omega)
  have even : ∀ g, MulAction.toPermHom G (G ⧸ H) g ∈ alternatingGroup (G ⧸ H) := by
    intro g
    let s := (Perm.sign (α := G ⧸ H)).comp (MulAction.toPermHom G (G ⧸ H))
    have d : s.ker.index ∣ 2 := by
      rw [index_ker]
      have := card_subgroup_dvd_card s.range
      rwa [show Nat.card ℤˣ = 2 by simp] at this
    have top : s.ker = ⊤ := index_eq_one.1
      (((Nat.dvd_prime Nat.prime_two).1 d).resolve_right (no_small_index hG _).1)
    exact Perm.mem_alternatingGroup.2 (MonoidHom.mem_ker.1 (top ▸ mem_top g : g ∈ s.ker))
  let f : G →* alternatingGroup (Fin 5) :=
    (e.altCongrHom : _ →* _).comp ((MulAction.toPermHom G (G ⧸ H)).codRestrict _ even)
  have finj : Function.Injective f :=
    e.altCongrHom.injective.comp fun a b h => inj (congrArg Subtype.val h)
  have card : Nat.card G = Nat.card (alternatingGroup (Fin 5)) := by
    rw [hG, nat_card_alternatingGroup, Nat.card_fin]; rfl
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨finj, card⟩)⟩

/-! ### Proof B -/

/-- The point stabiliser: the even permutations of six points that fix the last one are the even
permutations of the other five. -/
lemma mem_five (x : alternatingGroup (Fin 6)) :
    x ∈ (alternatingGroup.ofSubtype (Finset.univ.erase (5 : Fin 6))).range ↔
      (x : Perm (Fin 6)) 5 = 5 := by
  rw [alternatingGroup.mem_range_ofSubtype_iff]
  constructor
  · intro h
    by_contra hx
    have := h ((by simpa using hx : (5 : Fin 6) ∈ (x : Perm (Fin 6)).supportFinset))
    simp at this
  · intro h y hy
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ y⟩
    rintro rfl
    simp [h] at hy

/-- The group `A₆` is not abelian. -/
lemma a6_nonabelian : ∃ a b : alternatingGroup (Fin 6), a * b ≠ b * a :=
  ⟨⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 1 2 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩,
    fun h => absurd (congrArg Subtype.val h) (by decide)⟩

/-- Atom: `grp.sylow.simple-of-order-60.proof-six-sylow-5-subgroups`. Every simple group of order
`60` is isomorphic to `A₅`. -/
theorem sixSylowFiveSubgroups (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- Step 1: `G` is a subgroup of `A₆` of index `6`
  have h6 : Nat.card (Sylow 5 G) = 6 := six hG
  have act := (signOfTheAction (nonabelian hG)).2.1 5 (by decide) (by omega)
  rw [h6] at act
  obtain ⟨φ, hφ, -⟩ := act.2.2.1 act.2.1.some
  obtain ⟨K, ⟨eK⟩⟩ : ∃ K : Subgroup (alternatingGroup (Fin 6)), Nonempty (G ≃* K) :=
    ⟨φ.range, ⟨MonoidHom.ofInjective hφ⟩⟩
  have cK : Nat.card K = 60 := by rw [← hG, Nat.card_congr eK.toEquiv]
  have cA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have iK : K.index = 6 := by
    have := K.index_mul_card
    rw [cK, cA] at this
    omega
  -- Step 2: `A₆` acts on the six cosets of `K`, numbered such that `K` is the last
  have : IsSimpleGroup (alternatingGroup (Fin 6)) := alternatingGroup.isSimpleGroup (by simp)
  have act' := (signOfTheAction a6_nonabelian).1 K (by omega)
  rw [iK] at act'
  let k : alternatingGroup (Fin 6) ⧸ K := ((1 : alternatingGroup (Fin 6)) : _ ⧸ K)
  let e₀ := act'.2.1.some
  let e : alternatingGroup (Fin 6) ⧸ K ≃ Fin 6 := e₀.trans (swap (e₀ k) 5)
  have ek : e k = 5 := by simp [e]
  obtain ⟨ψ, hψ, hact⟩ := act'.2.2.1 e
  have surj : Function.Surjective ψ := Finite.surjective_of_injective hψ
  -- Step 3: `K` becomes the stabiliser of the last point
  have fix : ∀ x, (ψ x : Perm (Fin 6)) 5 = 5 ↔ x ∈ K := by
    intro x
    have h := hact x k
    rw [ek] at h
    rw [h, ← ek, e.injective.eq_iff]
    change ((x * 1 : alternatingGroup (Fin 6)) : _ ⧸ K) = ((1 : alternatingGroup (Fin 6)) : _ ⧸ K) ↔ _
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  have image : K.map ψ = (alternatingGroup.ofSubtype (Finset.univ.erase (5 : Fin 6))).range := by
    ext y
    rw [mem_five]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (fix x).2 hx
    · intro hy
      obtain ⟨x, rfl⟩ := surj y
      exact ⟨x, (fix x).1 hy, rfl⟩
  have five : (Finset.univ.erase (5 : Fin 6) : Finset (Fin 6)) ≃ Fin 5 :=
    Finite.equivFinOfCardEq (by rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl)
  exact ⟨eK.trans <| (K.equivMapOfInjective ψ hψ).trans <| (MulEquiv.subgroupCongr image).trans <|
    (MonoidHom.ofInjective alternatingGroup.ofSubtype_injective).symm.trans five.altCongrHom⟩

end Arche.Lessons.Catalogue.Sylow.SimpleOfOrderSixty
