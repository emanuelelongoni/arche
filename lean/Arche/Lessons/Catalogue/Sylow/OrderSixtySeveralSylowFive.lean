import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Arche.Lessons.Catalogue.Sylow.OrderThirty
import Arche.Lessons.Catalogue.Sylow.SharedS04AlternatingFive

/-! A group of order 60 with more than one Sylow 5-subgroup is simple. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderSixtySeveralSylowFive

open Subgroup SharedS04 Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
open Arche.Developments.SylowOrderSixtyOnlyOneSimpleGroup.Shared (card5 oneOrSix six)
open scoped Pointwise

variable {G : Type*} [Group G] [Finite G]

/-- Step 1: with six Sylow `5`-subgroups, a normal subgroup of order divisible by `5` is `G`. -/
lemma stepOne (hG : Nat.card G = 60) (h6 : Nat.card (Sylow 5 G) = 6) (N : Subgroup G) [N.Normal]
    (h5 : 5 ∣ Nat.card N) : N = ⊤ := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 h5
  obtain ⟨Q, hQ⟩ := eqOfCard (p := 5) (k := 1) (G := G) (by simpa using card5 hG)
    (zpowers (x : G)) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]; rfl)
  have QN : Q.toSubgroup ≤ N := by rw [hQ, zpowers_le]; exact x.2
  -- all Sylow `5`-subgroups are conjugate to `Q`, so they lie in `N`
  have all : ∀ R : Sylow 5 G, R.toSubgroup ≤ N := by
    intro R
    obtain ⟨g, rfl⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy Q R
    intro y hy
    rw [Sylow.coe_subgroup_smul] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact (inferInstance : N.Normal).conj_mem q (QN hq) g
  -- so `N` has at least `25` elements
  have count := elementsOfOrder (p := 5) (G := G) (card5 hG)
  rw [h6] at count
  have sub : insert 1 {g : G | orderOf g = 5} ⊆ (N : Set G) := by
    rintro g (rfl | hg)
    · exact N.one_mem
    · obtain ⟨R, hR⟩ := memSome (p := 5) (k := 1) (by simpa using hg)
      exact all R hR
  have big := Set.ncard_le_ncard sub (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), count, ← Nat.card_coe_set_eq] at big
  change 25 ≤ Nat.card N at big
  have d : Nat.card N ∣ 60 := hG ▸ card_subgroup_dvd_card N
  have key : ∀ m ∈ List.range 61, m ∣ 60 → 5 ∣ m → 25 ≤ m → m = 30 ∨ m = 60 := by decide
  rcases key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) d h5 big with
    c | c
  · -- a group of order `30` has one Sylow `5`-subgroup, and `N` has six
    have one := (OrderThirty.byCounting N c).2.1
    have le := Nat.card_le_card_of_injective (fun R : Sylow 5 G => R.subtype (all R))
      fun R S h => Sylow.subtype_injective h
    omega
  · exact eq_top_of_card_eq _ (by rw [c, hG])

/-- Step 3: no normal subgroup of order `2`, `3`, `4` or `6`. -/
lemma stepThree (hG : Nat.card G = 60) (h6 : Nat.card (Sylow 5 G) = 6) (N : Subgroup G) [N.Normal]
    (h : Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4 ∨ Nat.card N = 6) : False := by
  have m := card_mul_index N
  rw [hG, index_eq_card] at m
  have quotient : Nat.card (G ⧸ N) = 30 ∨ Nat.card (G ⧸ N) = 20 ∨ Nat.card (G ⧸ N) = 15 ∨
      Nat.card (G ⧸ N) = 10 := by
    rcases h with h | h | h | h <;> rw [h] at m <;> omega
  -- the quotient has one Sylow `5`-subgroup, of order `5`
  have one : Nat.card (Sylow 5 (G ⧸ N)) = 1 := by
    rcases quotient with c | c | c | c
    · exact (OrderThirty.byCounting _ c).2.1
    all_goals exact values c (by decide) (· = 1) (by decide)
  obtain ⟨L'⟩ := Sylow.nonempty (p := 5) (G := G ⧸ N)
  have nL' := normalOfOne one L'
  have cL' : Nat.card L'.toSubgroup = 5 := by
    rcases quotient with c | c | c | c
    · simpa using sylowCard (p := 5) (n := 1) (m := 6) (by rw [c]; rfl) (by decide) L'
    · simpa using sylowCard (p := 5) (n := 1) (m := 4) (by rw [c]; rfl) (by decide) L'
    · simpa using sylowCard (p := 5) (n := 1) (m := 3) (by rw [c]; rfl) (by decide) L'
    · simpa using sylowCard (p := 5) (n := 1) (m := 2) (by rw [c]; rfl) (by decide) L'
  -- its preimage is a normal subgroup of order `5 |N|`
  let L := L'.toSubgroup.comap (QuotientGroup.mk' N)
  have ix : L.index = L'.toSubgroup.index :=
    index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)
  have mL' := card_mul_index L'.toSubgroup
  have mL := card_mul_index L
  rw [ix, hG] at mL
  rw [cL'] at mL'
  have cL : Nat.card L = 5 * Nat.card N := by
    have pos : 0 < L'.toSubgroup.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [mL, ← m, ← mL']
    ring
  have top := stepOne hG h6 L (cL ▸ Dvd.intro _ rfl)
  rw [top, card_top, hG] at cL
  omega

/-- A characteristic subgroup of order `3` or `4` in a normal subgroup is excluded by step 3. -/
lemma noCharacteristic (hG : Nat.card G = 60) (h6 : Nat.card (Sylow 5 G) = 6) (N : Subgroup G)
    [N.Normal] (M : Subgroup N) [M.Characteristic] (h : Nat.card M = 3 ∨ Nat.card M = 4) :
    False := by
  have c : Nat.card (M.map N.subtype) = Nat.card M := card_map_of_injective N.subtype_injective
  exact stepThree hG h6 (M.map N.subtype) (by omega)

/-- The three steps together: `G` is simple. -/
lemma simple (hG : Nat.card G = 60) (h6 : Nat.card (Sylow 5 G) = 6) : IsSimpleGroup G := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun N hN => ?_⟩
  by_cases h5 : 5 ∣ Nat.card N
  · exact Or.inr (stepOne hG h6 N h5)
  · refine Or.inl ?_
    have d : Nat.card N ∣ 60 := hG ▸ card_subgroup_dvd_card N
    have key : ∀ m ∈ List.range 61, m ∣ 60 → ¬ 5 ∣ m →
        m = 1 ∨ (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) ∨ m = 12 := by decide
    rcases key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) d; omega)) d h5 with
      c | c | c
    · exact eq_bot_of_card_eq _ c
    · exact (stepThree hG h6 N c).elim
    · -- step 2: a normal subgroup of order `12` contains a characteristic one of order `4` or `3`
      exfalso
      rcases (OrderTwelve.byFourSylows N c).1 with one | one
      · have := (Nat.card_eq_one_iff_unique.mp one).1
        obtain ⟨M⟩ := Sylow.nonempty (p := 2) (G := N)
        exact noCharacteristic hG h6 N M.toSubgroup (Or.inr (by
          simpa using sylowCard (p := 2) (n := 2) (m := 3) (by rw [c]; rfl) (by decide) M))
      · have := (Nat.card_eq_one_iff_unique.mp one).1
        obtain ⟨M⟩ := Sylow.nonempty (p := 3) (G := N)
        exact noCharacteristic hG h6 N M.toSubgroup (Or.inl (OrderTwelve.card3 c M))

/-- Atom: `grp.sylow.order-60-several-sylow-5.proof-orders-of-a-normal-subgroup`. -/
theorem severalSylowFive :
    (∀ (G : Type*) [Group G], Nat.card G = 60 →
      (Nat.card (Sylow 5 G) ≠ 1 → Nat.card (Sylow 5 G) = 6 ∧ IsSimpleGroup G) ∧
      (¬ IsSimpleGroup G →
        ∃ H : Subgroup G, Nat.card H = 5 ∧ H.Normal ∧ ∀ K : Subgroup G, Nat.card K = 5 → K = H) ∧
      (IsSimpleGroup G ↔ Nat.card (Sylow 5 G) = 6) ∧
      (IsSimpleGroup G → Nonempty (G ≃* alternatingGroup (Fin 5)))) ∧
    Nat.card (Sylow 5 (alternatingGroup (Fin 5))) = 6 ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) := by
  refine ⟨fun G _ hG => ?_, SharedS04AlternatingFive.sixA5,
    simple SharedS04AlternatingFive.cardA5 SharedS04AlternatingFive.sixA5⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  refine ⟨fun h => ?_, fun h => ?_, ⟨fun h => six hG, simple hG⟩, fun h =>
    SharedS04AlternatingFive.isoA5 G hG⟩
  · have h6 := (oneOrSix hG).resolve_left h
    exact ⟨h6, simple hG h6⟩
  · have one := (oneOrSix hG).resolve_right fun h6 => h (simple hG h6)
    have := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
    refine ⟨P.toSubgroup, card5 hG P, normalOfOne one P, fun K hK => ?_⟩
    obtain ⟨Q, rfl⟩ := eqOfCard (p := 5) (k := 1) (G := G) (by simpa using card5 hG) K
      (by simpa using hK)
    rw [Subsingleton.elim Q P]

end Arche.Lessons.Catalogue.Sylow.OrderSixtySeveralSylowFive
