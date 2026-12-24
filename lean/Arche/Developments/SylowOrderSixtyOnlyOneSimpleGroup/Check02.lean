import Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared

namespace Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02

open Subgroup Shared
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

set_option linter.unusedSectionVars false

variable {G : Type*} [Group G] [IsSimpleGroup G]

/-- First step: fifteen elements are left when those of order `1`, `3` and `5` are counted. -/
theorem left (hG : Nat.card G = 60) :
    {g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 15 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have e5 : {g : G | orderOf g = 5}.ncard = 24 := by rw [elementsOfOrder (card5 hG), six hG]
  have e3 : {g : G | orderOf g = 3}.ncard = 20 := by rw [elementsOfOrder (card3 hG), ten hG]
  have e1 : {g : G | orderOf g = 1}.ncard = 1 := by
    have : {g : G | orderOf g = 1} = {1} := by ext g; simp
    rw [this, Set.ncard_singleton]
  have d1 : Disjoint {g : G | orderOf g = 1} {g : G | orderOf g = 3} :=
    Set.disjoint_left.mpr fun g (h : orderOf g = 1) (h' : orderOf g = 3) => by omega
  have d2 : Disjoint ({g : G | orderOf g = 1} ∪ {g : G | orderOf g = 3}) {g : G | orderOf g = 5} :=
    Set.disjoint_left.mpr fun g (h : orderOf g = 1 ∨ orderOf g = 3) (h' : orderOf g = 5) => by
      omega
  have u := Set.ncard_union_eq d2 (Set.toFinite _) (Set.toFinite _)
  rw [Set.ncard_union_eq d1 (Set.toFinite _) (Set.toFinite _), e1, e3, e5] at u
  have c := Set.ncard_add_ncard_compl
    ({g : G | orderOf g = 1} ∪ {g : G | orderOf g = 3} ∪ {g : G | orderOf g = 5})
  have s : {g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5} =
      ({g : G | orderOf g = 1} ∪ {g : G | orderOf g = 3} ∪ {g : G | orderOf g = 5})ᶜ := by
    ext g
    change (_ ∧ _ ∧ _) ↔ ¬ ((_ ∨ _) ∨ _)
    tauto
  rw [u, hG] at c
  rw [s]; omega

/-- Second step: fifteen Sylow `2`-subgroups do not fit there without sharing an element. -/
theorem overlap (hG : Nat.card G = 60)
    (room : {g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 15)
    (fifteen : Nat.card (Sylow 2 G) = 15) :
    ∃ S T : Sylow 2 G, S ≠ T ∧ ∃ z : G, z ≠ 1 ∧ z ∈ S ∧ z ∈ T := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (Sylow 2 G)
  by_contra! h
  let f : (Σ P : Sylow 2 G, {x : P // x ≠ 1}) →
      {g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5} := fun s => ⟨s.2.1, by
    have d : orderOf (s.2.1 : G) ∣ 4 := by
      rw [Subgroup.orderOf_coe]
      exact (_root_.orderOf_dvd_natCard _).trans (dvd_of_eq (card2 hG s.1))
    refine ⟨fun e => s.2.2 (Subtype.ext (orderOf_eq_one_iff.mp e)), fun e => ?_, fun e => ?_⟩ <;>
      rw [e] at d <;> exact absurd d (by decide)⟩
  have inj : Function.Injective f := by
    rintro ⟨P, ⟨⟨x, hx⟩, hx1⟩⟩ ⟨Q, ⟨⟨y, hy⟩, hy1⟩⟩ e
    have e : x = y := congrArg Subtype.val e
    subst e
    have PQ : P = Q := by
      by_contra ne
      exact h P Q ne x (fun e => hx1 (Subtype.ext e)) hx hy
    subst PQ
    rfl
  have each : ∀ P : Sylow 2 G, Nat.card {x : P // x ≠ 1} = 3 := by
    intro P
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (card2 hG P)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq, room, Nat.card_sigma, Finset.sum_congr rfl fun P _ => each P,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, fifteen] at le
  exact absurd le (by decide)

/-- Third step: the elements that commute with a shared element form a subgroup of index `5`. -/
theorem indexFive (hG : Nat.card G = 60) (S T : Sylow 2 G) (ne : S ≠ T) (z : G) (hz : z ≠ 1)
    (hS : z ∈ S) (hT : z ∈ T) : (centralizer {z}).index = 5 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- a group of order four is abelian
  have contains : ∀ P : Sylow 2 G, z ∈ P → (P : Subgroup G) ≤ centralizer {z} := by
    intro P hP x hx
    rw [mem_centralizer_singleton_iff]
    have c : IsMulCommutative P :=
      IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (card2 hG P)
    exact congrArg Subtype.val (c.is_comm.comm (⟨x, hx⟩ : P) ⟨z, hP⟩)
  have four : 4 ∣ Nat.card (centralizer {z}) :=
    (dvd_of_eq (card2 hG S).symm).trans (card_dvd_of_le (contains S hS))
  have d : Nat.card (centralizer {z}) ∣ 60 := hG ▸ card_subgroup_dvd_card _
  have key : ∀ m ∈ List.range 61, 4 ∣ m → m ∣ 60 → m = 4 ∨ m = 12 ∨ m = 20 ∨ m = 60 := by decide
  have mul := index_mul_card (centralizer {z})
  rw [hG] at mul
  rcases key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) four d with
    c | c | c | c
  · -- larger than four, since it contains both
    have eS := eq_of_le_of_card_ge (contains S hS) (by rw [c]; exact (card2 hG S).ge)
    have eT := eq_of_le_of_card_ge (contains T hT) (by rw [c]; exact (card2 hG T).ge)
    exact absurd (Sylow.ext (eS.trans eT.symm)) ne
  · rw [c] at mul; omega
  · -- index three would let `G` act on three things
    rw [c] at mul
    have three : (centralizer {z}).index = 3 := by omega
    have f := dvdFactorial (centralizer {z}) (by omega)
    rw [three, hG] at f
    exact absurd f (by decide)
  · -- otherwise the powers of `z` form a normal subgroup
    have top : centralizer {z} = ⊤ := eq_top_of_card_eq _ (by rw [c, hG])
    have normal : (zpowers z).Normal := by
      refine ⟨fun x hx g => ?_⟩
      have cz : Commute g z := mem_centralizer_singleton_iff.mp (top ▸ mem_top g)
      obtain ⟨k, rfl⟩ := hx
      have : g * z ^ k * g⁻¹ = z ^ k := by rw [(cz.zpow_right k).eq, mul_inv_cancel_right]
      change g * z ^ k * g⁻¹ ∈ _
      rw [this]
      exact zpow_mem (mem_zpowers z) k
    rcases normal.eq_bot_or_eq_top with e | e
    · exact absurd (zpowers_eq_bot.mp e) hz
    · have h := card_dvd_of_le (zpowers_le.mpr hS : zpowers z ≤ (S : Subgroup G))
      rw [e, card_top, hG] at h
      exact absurd (h.trans (dvd_of_eq (card2 hG S))) (by decide)

/-- Fourth step: `G` acts on the five cosets, and only the identity leaves them all in place. -/
theorem fiveCosets [Finite G] (H : Subgroup G) (h : H.index = 5) :
    Nat.card (G ⧸ H) = 5 ∧ ∀ g : G, (∀ x : G ⧸ H, g • x = x) → g = 1 := by
  refine ⟨by rw [← index_eq_card, h], fun g hg => ?_⟩
  apply cosetsFaithful H (by omega)
  rw [map_one]
  exact Equiv.ext hg

/-- Fifth step: so `G` is a subgroup of `A₅` with as many elements as `A₅`. -/
theorem insideA5 (hG : Nat.card G = 60) (H : Subgroup G) (h : Nat.card (G ⧸ H) = 5)
    (only : ∀ g : G, (∀ x : G ⧸ H, g • x = x) → g = 1) :
    ∃ f : G →* alternatingGroup (Fin 5), Function.Injective f ∧
      Nat.card G = Nat.card (alternatingGroup (Fin 5)) ∧ Function.Bijective f := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite (G ⧸ H)
  have e : G ⧸ H ≃ Fin 5 := Finite.equivFinOfCardEq h
  let f : G →* alternatingGroup (Fin 5) := (e.altCongrHom : _ →* _).comp
    ((MulAction.toPermHom G (G ⧸ H)).codRestrict _ (cosetsEven (by omega) H))
  have inj : Function.Injective f := by
    apply e.altCongrHom.injective.comp
    refine (injective_iff_map_eq_one _).mpr fun g hg => only g fun x => ?_
    have := congrArg Subtype.val hg
    exact Equiv.congr_fun this x
  have card : Nat.card G = Nat.card (alternatingGroup (Fin 5)) := by
    rw [hG, nat_card_alternatingGroup, Nat.card_fin]; rfl
  exact ⟨f, inj, card, (Nat.bijective_iff_injective_and_card f).mpr ⟨inj, card⟩⟩

/-- The steps of the proof in the keyed order, for a simple group of order `60`. Each is stated with
what the step before it gives:
fifteen elements are left when those of order `1`, `3` and `5` are counted;
if there are fifteen Sylow `2`-subgroups, two different ones share an element `z ≠ 1`;
the elements that commute with such a `z` form a subgroup of index `5`;
for a subgroup of index `5` the group acts on five cosets, and only `1` leaves them all in place;
hence `G` is embedded in `A₅`, which has as many elements.
The last line puts them together: with fifteen Sylow `2`-subgroups `G` is isomorphic to `A₅`. -/
theorem certificate (G : Type*) [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    {g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 15 ∧
    ({g : G | orderOf g ≠ 1 ∧ orderOf g ≠ 3 ∧ orderOf g ≠ 5}.ncard = 15 →
      Nat.card (Sylow 2 G) = 15 →
      ∃ S T : Sylow 2 G, S ≠ T ∧ ∃ z : G, z ≠ 1 ∧ z ∈ S ∧ z ∈ T) ∧
    (∀ S T : Sylow 2 G, S ≠ T → ∀ z : G, z ≠ 1 → z ∈ S → z ∈ T →
      (centralizer {z}).index = 5) ∧
    (∀ H : Subgroup G, H.index = 5 →
      Nat.card (G ⧸ H) = 5 ∧ ∀ g : G, (∀ x : G ⧸ H, g • x = x) → g = 1) ∧
    (∀ H : Subgroup G, Nat.card (G ⧸ H) = 5 → (∀ g : G, (∀ x : G ⧸ H, g • x = x) → g = 1) →
      ∃ f : G →* alternatingGroup (Fin 5), Function.Injective f ∧
        Nat.card G = Nat.card (alternatingGroup (Fin 5)) ∧ Function.Bijective f) ∧
    (Nat.card (Sylow 2 G) = 15 → Nonempty (G ≃* alternatingGroup (Fin 5))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨left hG, overlap hG, indexFive hG, fiveCosets, insideA5 hG, fun fifteen => ?_⟩
  obtain ⟨S, T, ne, z, hz, hS, hT⟩ := overlap hG (left hG) fifteen
  obtain ⟨five, only⟩ := fiveCosets _ (indexFive hG S T ne z hz hS hT)
  obtain ⟨f, -, -, bij⟩ := insideA5 hG _ five only
  exact ⟨MulEquiv.ofBijective f bij⟩

end Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Check02
