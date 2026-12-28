import Arche.Lessons.Catalogue.Sylow.SimpleInAlternating
import Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser
import Arche.Lessons.Catalogue.Sylow.SylowSubgroupsAndNormalisers
import Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder
import Arche.Lessons.Catalogue.Sylow.OrderTwelve
import Arche.Lessons.Catalogue.Sylow.PrimePowerFactorialTest
import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign
import Arche.Lessons.SmallSimple.Alternating
import Mathlib

/-! Certificates for the worked solutions of exercises 7 to 16 on there being no simple group of
composite order below sixty. -/

namespace Arche.Lessons.Sol.L5.C7

open Subgroup Equiv
open scoped Nat

universe u

/-! ## Helpers -/

lemma nonab_of_not_prime {G : Type*} [Group G] [IsSimpleGroup G] (h : ¬ (Nat.card G).Prime) :
    ∃ a b : G, a * b ≠ b * a := by
  by_contra! c
  let : CommGroup G := { ‹Group G› with mul_comm := c }
  exact h IsSimpleGroup.prime_card

/-- A simple group of composite order with a subgroup of index `> 1` has order dividing
`index! / 2`. -/
lemma index_bound {G : Type*} [Group G] [IsSimpleGroup G] (h : ¬ (Nat.card G).Prime)
    (H : Subgroup G) (hH : 1 < H.index) : Nat.card G ∣ H.index ! / 2 :=
  ((Arche.Lessons.Catalogue.Sylow.SimpleInAlternating.perfectGroup
    (nonab_of_not_prime h)).1 H hH).2.2.2

lemma count_bound {G : Type*} [Group G] [Finite G] [IsSimpleGroup G] (h : ¬ (Nat.card G).Prime)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ Nat.card G) :
    1 < Nat.card (Sylow p G) ∧ Nat.card G ∣ (Nat.card (Sylow p G)) ! / 2 := by
  have c := Arche.Lessons.Catalogue.Sylow.SimpleInAlternating.perfectGroup
    (nonab_of_not_prime (G := G) h)
  have h1 := c.2.2.1 inferInstance p hp hd
  exact ⟨h1, (c.2.1 p hp h1).2.2.2⟩

lemma card_sylow {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (S : Sylow p G) :
    Nat.card (S : Subgroup G) = p ^ a :=
  have : Fact p.Prime := ⟨hp⟩
  Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser.card_eq hG hm S

lemma sylow_count {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card (Sylow p G) ∣ m ∧ Nat.card (Sylow p G) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  have iS : (S : Subgroup G).index = m := by
    have h := (S : Subgroup G).card_mul_index
    rw [card_sylow hp hG hm S, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos a) h
  have c : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  rw [Nat.mod_eq_of_lt hp.one_lt] at c
  exact ⟨iS ▸ S.card_dvd_index, c⟩

lemma elements {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (h1 : p ∣ Nat.card G)
    (h2 : ¬ p ^ 2 ∣ Nat.card G) :
    {x : G | orderOf x = p}.ncard = Nat.card (Sylow p G) * (p - 1) :=
  ((Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.certificate (G := G) hp).2.2.1 h1 h2).2

lemma finite_of {G : Type*} {n : ℕ} (hG : Nat.card G = n) (hn : n ≠ 0) : Finite G :=
  Nat.finite_of_card_ne_zero (hG ▸ hn)

/-! ## Exercise 7 -/

/-- A group of order `12` with three Sylow `2`-subgroups has a normal Sylow `3`-subgroup. -/
lemma twelve {M : Type*} [Group M] (hM : Nat.card M = 12) (h : Nat.card (Sylow 2 M) = 3) :
    Nat.card (Sylow 3 M) = 1 ∧ ∀ R : Sylow 3 M, (R : Subgroup M).Normal := by
  have : Finite M := finite_of hM (by decide)
  have h3 : Nat.card (Sylow 3 M) = 1 :=
    (Arche.Lessons.Catalogue.Sylow.OrderTwelve.byFourSylows M hM).1.resolve_left (by omega)
  refine ⟨h3, fun R => ?_⟩
  have := (Nat.card_eq_one_iff_unique.1 h3).1
  exact R.normal_of_subsingleton

lemma sixty {G : Type*} [Group G] [IsSimpleGroup G] (hG : Nat.card G = 60) :
    (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 10) ∧
    Nat.card (Sylow 3 G) = 10 ∧
    (∀ R : Sylow 3 G, Nat.card (normalizer ((R : Subgroup G) : Set G)) = 6) ∧
    (Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15) ∧
    (∀ P Q : Sylow 2 G, P ≠ Q → Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ≠ 2) ∧
    Nat.card (Sylow 2 G) ≠ 15 ∧ Nat.card (Sylow 2 G) = 5 ∧
    (∀ P Q : Sylow 2 G, P ≠ Q → (P : Subgroup G) ⊓ Q = ⊥) := by
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c3 := count_bound np 3 Nat.prime_three (by rw [hG]; decide)
  have d3 := sylow_count (G := G) (p := 3) (a := 1) (m := 20) Nat.prime_three (by rw [hG]; rfl)
    (by decide)
  have v3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 10 := by
    obtain ⟨d, c⟩ := d3
    have le := Nat.le_of_dvd (by decide) d
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have n3 : Nat.card (Sylow 3 G) = 10 := by
    rcases v3 with h | h | h
    · omega
    · have := c3.2
      rw [h, hG] at this
      exact absurd this (by decide)
    · exact h
  have N3 : ∀ R : Sylow 3 G, Nat.card (normalizer ((R : Subgroup G) : Set G)) = 6 := by
    intro R
    have h := (normalizer ((R : Subgroup G) : Set G)).card_mul_index
    have e : (normalizer ((R : Subgroup G) : Set G)).index = 10 :=
      R.card_eq_index_normalizer.symm.trans n3
    rw [e, hG] at h
    omega
  have c2 := count_bound np 2 Nat.prime_two (by rw [hG]; decide)
  have d2 := sylow_count (G := G) (p := 2) (a := 2) (m := 15) Nat.prime_two (by rw [hG]; rfl)
    (by decide)
  have v2 : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    obtain ⟨d, c⟩ := d2
    have le := Nat.le_of_dvd (by decide) d
    have h3 : Nat.card (Sylow 2 G) ≠ 3 := by
      intro h
      have := c2.2
      rw [h, hG] at this
      exact absurd this (by decide)
    have h1 := c2.1
    interval_cases h : Nat.card (Sylow 2 G) <;> omega
  have no2 : ∀ P Q : Sylow 2 G, P ≠ Q → Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ≠ 2 := by
    intro P Q hPQ hD
    have cP := card_sylow (G := G) (p := 2) (a := 2) (m := 15) Nat.prime_two (by rw [hG]; rfl)
      (by decide) P
    have rD : ((P : Subgroup G) ⊓ Q).relIndex P = 2 := by
      have := ((P : Subgroup G) ⊓ Q).relIndex_mul_card (P : Subgroup G)
      rw [inf_eq_left.2 (inf_le_left : (P : Subgroup G) ⊓ Q ≤ P), hD, cP] at this
      omega
    have main := (Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser.sylow_intersection_normaliser
      (G := G) (p := 2) (a := 2) (m := 15) (by decide) (by rw [hG]; rfl) (by decide)).1
      P Q _ _ hPQ rfl rD rfl
    obtain ⟨-, ⟨hP, hQ, -, h3, ht, hdvd, -⟩, -, hs⟩ := main
    obtain ⟨htop, hidx, -⟩ := hs inferInstance le_rfl
    set M := normalizer (((P : Subgroup G) ⊓ Q : Subgroup G) : Set G) with hM
    set t := (P : Subgroup G).relIndex M with htdef
    have cM : t * 4 = Nat.card M := by
      have := (P : Subgroup G).relIndex_mul_card M
      rwa [inf_eq_left.2 hP, cP] at this
    have tle := Nat.le_of_dvd (by decide) ht
    have tpos : 0 < t := Nat.pos_of_dvd_of_pos ht (by decide)
    have nle := Nat.le_of_dvd tpos hdvd
    have i1 : 1 < M.index := one_lt_index_of_ne_top htop
    have ib := index_bound np M i1
    have t3 : t = 3 := by
      rw [hidx, hG] at ib
      rw [hidx] at i1
      clear_value t
      interval_cases t <;> first | omega | exact absurd ib (by decide)
    have cM12 : Nat.card M = 12 := by omega
    have n2M : Nat.card (Sylow 2 M) = 3 := by
      have := Nat.le_of_dvd tpos hdvd
      omega
    obtain ⟨R⟩ := Sylow.nonempty (p := 3) (G := M)
    have nR := (twelve cM12 n2M).2 R
    have cR : Nat.card (R : Subgroup M) = 3 :=
      card_sylow (G := M) (p := 3) (a := 1) (m := 4) Nat.prime_three (by rw [cM12]; rfl)
        (by decide) R
    have cR' : Nat.card ((R : Subgroup M).map M.subtype) = 3 := by
      rw [card_map_of_injective M.subtype_injective, cR]
    have full : (Nat.card G).factorization 3 = 1 := by
      obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := G)
      have h1 := S.card_eq_multiplicity
      rw [card_sylow (G := G) (p := 3) (a := 1) (m := 20) Nat.prime_three (by rw [hG]; rfl)
        (by decide) S] at h1
      exact (Nat.pow_right_injective (by decide : 2 ≤ 3) h1).symm
    let S : Sylow 3 G := Sylow.ofCard ((R : Subgroup M).map M.subtype) (by rw [cR', full, pow_one])
    have SR : (S : Subgroup G) = (R : Subgroup M).map M.subtype := Sylow.coe_ofCard _ _
    have le : M ≤ normalizer ((S : Subgroup G) : Set G) := by
      have h := le_normalizer_map (H := (R : Subgroup M)) M.subtype
      rw [normalizer_eq_top_iff.2 nR, ← MonoidHom.range_eq_map, range_subtype] at h
      rwa [SR]
    have := card_dvd_of_le le
    rw [cM12, N3 S] at this
    exact absurd this (by decide)
  have n15 : Nat.card (Sylow 2 G) ≠ 15 := by
    intro h
    have mod : ¬ Nat.card (Sylow 2 G) ≡ 1 [MOD 2 ^ 2] := by rw [h]; decide
    obtain ⟨P, Q, hPQ, r⟩ :=
      (Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser.sylow_intersection_normaliser
        (G := G) (p := 2) (a := 2) (m := 15) (by decide) (by rw [hG]; rfl) (by decide)).2 mod
    have cP := card_sylow (G := G) (p := 2) (a := 2) (m := 15) Nat.prime_two (by rw [hG]; rfl)
      (by decide) P
    have := ((P : Subgroup G) ⊓ Q).relIndex_mul_card (P : Subgroup G)
    rw [inf_eq_left.2 (inf_le_left : (P : Subgroup G) ⊓ Q ≤ P), r, cP] at this
    exact no2 P Q hPQ (by omega)
  refine ⟨v3, n3, N3, v2, no2, n15, by omega, fun P Q hPQ => ?_⟩
  have cP := card_sylow (G := G) (p := 2) (a := 2) (m := 15) Nat.prime_two (by rw [hG]; rfl)
    (by decide) P
  have cQ := card_sylow (G := G) (p := 2) (a := 2) (m := 15) Nat.prime_two (by rw [hG]; rfl)
    (by decide) Q
  have d : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ∣ 2 ^ 2 :=
    cP ▸ card_dvd_of_le inf_le_left
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
  interval_cases k
  · exact card_eq_one.1 e
  · exact absurd e (no2 P Q hPQ)
  · exfalso
    have h1 : (P : Subgroup G) ⊓ Q = P := eq_of_le_of_card_ge inf_le_left (by rw [e, cP])
    have h2 : (P : Subgroup G) ⊓ Q = Q := eq_of_le_of_card_ge inf_le_right (by rw [e, cQ])
    exact hPQ (Sylow.ext (h1.symm.trans h2))

/-- Atom: `x.grp.sylow.no-simple-below-60.07.solution`. -/
theorem ex07 :
    (5 % 4 = 1 ∧ 15 % 4 ≠ 1) ∧
    (∀ (G : Type u) [Group G] [IsSimpleGroup G], Nat.card G = 60 →
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨ Nat.card (Sylow 3 G) = 10) ∧
      Nat.card (Sylow 3 G) = 10 ∧
      (∀ R : Sylow 3 G, Nat.card (normalizer ((R : Subgroup G) : Set G)) = 6) ∧
      (Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15) ∧
      (∀ P Q : Sylow 2 G, P ≠ Q → Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ≠ 2) ∧
      Nat.card (Sylow 2 G) ≠ 15 ∧ Nat.card (Sylow 2 G) = 5 ∧
      (∀ P Q : Sylow 2 G, P ≠ Q → (P : Subgroup G) ⊓ Q = ⊥)) ∧
    (∀ (M : Type u) [Group M], Nat.card M = 12 → Nat.card (Sylow 2 M) = 3 →
      Nat.card (Sylow 3 M) = 1 ∧ ∀ R : Sylow 3 M, (R : Subgroup M).Normal) ∧
    (IsSimpleGroup (alternatingGroup (Fin 5)) ∧ Nat.card (alternatingGroup (Fin 5)) = 60 ∧
      Nat.card (Sylow 2 (alternatingGroup (Fin 5))) = 5 ∧
      ∀ P Q : Sylow 2 (alternatingGroup (Fin 5)), P ≠ Q →
        (P : Subgroup (alternatingGroup (Fin 5))) ⊓ Q = ⊥) := by
  refine ⟨by decide, fun G _ _ hG => sixty hG, fun M _ hM h => twelve hM h, ?_⟩
  have s : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    Arche.Lessons.SmallSimple.Alternating.alternating_simple le_rfl
  have c : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  obtain ⟨-, -, -, -, -, -, h5, triv⟩ := sixty c
  exact ⟨s, c, h5, triv⟩

/-! ## Exercise 8 -/

/-- Atom: `x.grp.sylow.no-simple-below-60.08.solution`. -/
theorem ex08 (G : Type u) [Group G] (hG : Nat.card G = 132) : ¬ IsSimpleGroup G := by
  intro hs
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have c11 := count_bound np 11 (by decide) (by rw [hG]; decide)
  have c3 := count_bound np 3 (by decide) (by rw [hG]; decide)
  have n11 : Nat.card (Sylow 11 G) = 12 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 11) (a := 1) (m := 12) (by decide)
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have := c11.1
    interval_cases h : Nat.card (Sylow 11 G) <;> omega
  have n3 : Nat.card (Sylow 3 G) = 22 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 3) (a := 1) (m := 44) (by decide)
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have h4 : Nat.card (Sylow 3 G) ≠ 4 := by
      intro h
      have := c3.2
      rw [h, hG] at this
      exact absurd this (by decide)
    have := c3.1
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have e11 := elements (G := G) (p := 11) (by decide) (by rw [hG]; decide) (by rw [hG]; decide)
  have e3 := elements (G := G) (p := 3) (by decide) (by rw [hG]; decide) (by rw [hG]; decide)
  rw [n11] at e11
  rw [n3] at e3
  have dis : Disjoint {x : G | orderOf x = 11} {x : G | orderOf x = 3} :=
    Set.disjoint_left.2 fun x (h1 : orderOf x = 11) (h2 : orderOf x = 3) => by omega
  have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
  have le := Set.ncard_le_card ({x : G | orderOf x = 11} ∪ {x : G | orderOf x = 3})
  omega

/-! ## Exercise 9 -/

/-- Atom: `x.grp.sylow.no-simple-below-60.09.solution`. -/
theorem ex09 :
    (112 ∣ 7 ! ∧ ¬ 112 ∣ 7 ! / 2 ∧ 112 ∣ 8 ! / 2) ∧
    ∀ (G : Type u) [Group G], Nat.card G = 112 → ¬ IsSimpleGroup G := by
  refine ⟨by decide, fun G _ hG hs => ?_⟩
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have c2 := count_bound np 2 Nat.prime_two (by rw [hG]; decide)
  obtain ⟨d, c⟩ := sylow_count (G := G) (p := 2) (a := 4) (m := 7) Nat.prime_two
    (by rw [hG]; rfl) (by decide)
  have n2 : Nat.card (Sylow 2 G) = 7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 d).resolve_left (by have := c2.1; omega)
  have := c2.2
  rw [n2, hG] at this
  exact absurd this (by decide)

/-! ## Exercise 10 -/

/-- Atom: `x.grp.sylow.no-simple-below-60.10.solution`. -/
theorem ex10 :
    (¬ 144 ∣ 3 ! ∧ ¬ 144 ∣ 4 ! ∧ 144 ∣ 9 ! / 2 ∧ 144 ∣ 16 ! / 2 ∧ 16 ∣ 8 ! ∧ 9 ∣ 15 !) ∧
    ∀ (G : Type u) [Group G], Nat.card G = 144 → ¬ IsSimpleGroup G := by
  refine ⟨by decide, fun G _ hG hs => ?_⟩
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have c3 := count_bound np 3 Nat.prime_three (by rw [hG]; decide)
  have n3 : Nat.card (Sylow 3 G) = 16 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 3) (a := 2) (m := 16) Nat.prime_three
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have h4 : Nat.card (Sylow 3 G) ≠ 4 := by
      intro h
      have := c3.2
      rw [h, hG] at this
      exact absurd this (by decide)
    have := c3.1
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have I := Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser.sylow_intersection_normaliser
    (G := G) (p := 3) (a := 2) (m := 16) (by decide) (by rw [hG]; rfl) (by decide)
  obtain ⟨P, Q, hPQ, r⟩ := I.2 (by rw [n3]; decide)
  obtain ⟨-, -, -, hs'⟩ := I.1 P Q _ _ hPQ rfl r rfl
  obtain ⟨htop, -, hle⟩ := hs' hs le_rfl
  have i1 := one_lt_index_of_ne_top htop
  have ib := index_bound np _ i1
  rw [hG] at ib
  set i := (normalizer (((P : Subgroup G) ⊓ Q : Subgroup G) : Set G)).index
  have : i ≤ 4 := hle
  clear_value i
  interval_cases i <;> exact absurd ib (by decide)

/-! ## Exercise 11 -/

/-- Atom: `x.grp.sylow.no-simple-below-60.11.solution`. -/
theorem ex11 (G : Type u) [Group G] (hG : Nat.card G = 180) : ¬ IsSimpleGroup G := by
  intro hs
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have c5 := count_bound np 5 (by decide) (by rw [hG]; decide)
  have c3 := count_bound np 3 Nat.prime_three (by rw [hG]; decide)
  have v5 : Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 36 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 5) (a := 1) (m := 36) (by decide)
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have := c5.1
    interval_cases h : Nat.card (Sylow 5 G) <;> omega
  have n5 : Nat.card (Sylow 5 G) = 36 := by
    refine v5.resolve_left fun h6 => ?_
    have c := Arche.Lessons.Catalogue.Sylow.SimpleInAlternating.perfectGroup
      (nonab_of_not_prime (G := G) np)
    have key := c.2.1 5 (by decide) c5.1
    rw [h6] at key
    obtain ⟨-, ⟨e⟩, all, -⟩ := key
    obtain ⟨f, hf, -⟩ := all e
    have A : IsSimpleGroup (alternatingGroup (Fin 6)) :=
      Arche.Lessons.SmallSimple.Alternating.alternating_simple (by decide)
    have cA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have cr : Nat.card f.range = 180 := by
      rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
    have ir : f.range.index = 2 := by
      have := f.range.card_mul_index
      rw [cr, cA] at this
      omega
    have nr := normal_of_index_eq_two ir
    rcases nr.eq_bot_or_eq_top with e | e
    · rw [e, card_bot] at cr
      omega
    · rw [e, index_top] at ir
      omega
  have n3 : Nat.card (Sylow 3 G) = 10 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 3) (a := 2) (m := 20) Nat.prime_three
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have h4 : Nat.card (Sylow 3 G) ≠ 4 := by
      intro h
      have := c3.2
      rw [h, hG] at this
      exact absurd this (by decide)
    have := c3.1
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have cS (S : Sylow 3 G) : Nat.card (S : Subgroup G) = 9 :=
    card_sylow (G := G) (p := 3) (a := 2) (m := 20) Nat.prime_three (by rw [hG]; rfl)
      (by decide) S
  have meet : ∃ P Q : Sylow 3 G, P ≠ Q ∧ (P : Subgroup G) ⊓ Q ≠ ⊥ := by
    by_contra! triv
    classical
    have := Fintype.ofFinite G
    have := Fintype.ofFinite (Sylow 3 G)
    let B : Sylow 3 G → Finset G := fun S => (S : Set G).toFinset.erase 1
    have cB (S : Sylow 3 G) : (B S).card = 8 := by
      have h1 : (1 : G) ∈ (S : Set G).toFinset := Set.mem_toFinset.2 (one_mem (S : Subgroup G))
      have h9 : (S : Set G).toFinset.card = 9 := by
        rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
        exact cS S
      rw [Finset.card_erase_of_mem h1, h9]
    have pd : (↑(Finset.univ : Finset (Sylow 3 G)) : Set (Sylow 3 G)).PairwiseDisjoint B := by
      intro P _ Q _ hPQ
      refine Finset.disjoint_left.2 fun x hP hQ => ?_
      rw [Finset.mem_erase, Set.mem_toFinset] at hP hQ
      have : x ∈ (P : Subgroup G) ⊓ Q := ⟨hP.2, hQ.2⟩
      rw [triv P Q hPQ, mem_bot] at this
      exact hP.1 this
    have cU : (Finset.univ.biUnion B).card = 80 := by
      rw [Finset.card_biUnion pd, Finset.sum_congr rfl (fun S _ => cB S), Finset.sum_const,
        Finset.card_univ, ← Nat.card_eq_fintype_card, n3]
      rfl
    have e5 := elements (G := G) (p := 5) (by decide) (by rw [hG]; decide) (by rw [hG]; decide)
    rw [n5] at e5
    have dis : Disjoint (↑(Finset.univ.biUnion B) : Set G) {x : G | orderOf x = 5} := by
      refine Set.disjoint_left.2 fun x hx (h5 : orderOf x = 5) => ?_
      obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 hx
      rw [Finset.mem_erase, Set.mem_toFinset] at hS
      have := orderOf_dvd_natCard (S : Subgroup G) hS.2
      rw [h5, cS S] at this
      exact absurd this (by decide)
    have one : (1 : G) ∉ (↑(Finset.univ.biUnion B) : Set G) ∪ {x : G | orderOf x = 5} := by
      rintro (h | h)
      · obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 h
        exact (Finset.mem_erase.1 hS).1 rfl
      · change orderOf (1 : G) = 5 at h
        rw [orderOf_one] at h
        omega
    have u := Set.ncard_union_eq dis (Set.toFinite _) (Set.toFinite _)
    have lt : ((↑(Finset.univ.biUnion B) : Set G) ∪ {x : G | orderOf x = 5}).ncard < Nat.card G := by
      rw [← Set.ncard_univ]
      exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h => one (h (Set.mem_univ 1))⟩
    rw [u, Set.ncard_coe_finset, cU, e5, hG] at lt
    omega
  obtain ⟨P, Q, hPQ, hD⟩ := meet
  have r : ((P : Subgroup G) ⊓ Q).relIndex P = 3 := by
    have d : Nat.card ((P : Subgroup G) ⊓ Q : Subgroup G) ∣ 3 ^ 2 :=
      by
        rw [show (3 : ℕ) ^ 2 = Nat.card (P : Subgroup G) from (cS P).symm]
        exact card_dvd_of_le inf_le_left
    have mul := ((P : Subgroup G) ⊓ Q).relIndex_mul_card (P : Subgroup G)
    rw [inf_eq_left.2 (inf_le_left : (P : Subgroup G) ⊓ Q ≤ P), cS P] at mul
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 d
    interval_cases k
    · exact absurd (card_eq_one.1 e) hD
    · rw [e] at mul
      omega
    · have h1 : (P : Subgroup G) ⊓ Q = P := eq_of_le_of_card_ge inf_le_left (by rw [e, cS P]; rfl)
      have h2 : (P : Subgroup G) ⊓ Q = Q := eq_of_le_of_card_ge inf_le_right (by rw [e, cS Q]; rfl)
      exact absurd (Sylow.ext (h1.symm.trans h2)) hPQ
  have I := Arche.Lessons.Catalogue.Sylow.IntersectionNormaliser.sylow_intersection_normaliser
    (G := G) (p := 3) (a := 2) (m := 20) (by decide) (by rw [hG]; rfl) (by decide)
  obtain ⟨-, -, -, hs'⟩ := I.1 P Q _ _ hPQ rfl r rfl
  obtain ⟨htop, -, hle⟩ := hs' hs le_rfl
  have i1 := one_lt_index_of_ne_top htop
  have ib := index_bound np _ i1
  rw [hG] at ib
  set i := (normalizer (((P : Subgroup G) ⊓ Q : Subgroup G) : Set G)).index
  have : i ≤ 5 := hle
  clear_value i
  interval_cases i <;> exact absurd ib (by decide)

/-! ## Exercise 12 -/

/-- Atom: `x.grp.sylow.no-simple-below-60.12.solution`. -/
theorem ex12 :
    (∀ (G : Type u) [Group G], Nat.card G = 315 →
      (Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 7) ∧
      (Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21) ∧
      (Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15) ∧
      ((∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∨ (∀ Q : Sylow 5 G, (Q : Subgroup G).Normal))) ∧
    (15 * (7 - 1) = 90 ∧ 21 * (5 - 1) = 84 ∧ 90 + 84 = 174 ∧ 315 - 174 = 141 ∧ 9 ≤ 141) ∧
    (315 ∣ 7 ! / 2 ∧ 315 ∣ 15 ! / 2 ∧ 315 ∣ 21 ! / 2 ∧ 9 ∣ 34 ! ∧ 5 ∣ 62 ! ∧ 7 ∣ 44 !) := by
  refine ⟨fun G _ hG => ?_, by decide, by decide +kernel⟩
  have : Finite G := finite_of hG (by decide)
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨d3, c3⟩ := sylow_count (G := G) (p := 3) (a := 2) (m := 35) Nat.prime_three
    (by rw [hG]; rfl) (by decide)
  obtain ⟨d5, c5⟩ := sylow_count (G := G) (p := 5) (a := 1) (m := 63) (by decide)
    (by rw [hG]; rfl) (by decide)
  obtain ⟨d7, c7⟩ := sylow_count (G := G) (p := 7) (a := 1) (m := 45) (by decide)
    (by rw [hG]; rfl) (by decide)
  have v3 : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 7 := by
    have le := Nat.le_of_dvd (by decide) d3
    interval_cases h : Nat.card (Sylow 3 G) <;> omega
  have v5 : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 21 := by
    have le := Nat.le_of_dvd (by decide) d5
    interval_cases h : Nat.card (Sylow 5 G) <;> omega
  have v7 : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 := by
    have le := Nat.le_of_dvd (by decide) d7
    interval_cases h : Nat.card (Sylow 7 G) <;> omega
  refine ⟨v3, v5, v7, ?_⟩
  rcases v3 with h3 | h3
  · left
    intro P
    have := (Nat.card_eq_one_iff_unique.1 h3).1
    exact P.normal_of_subsingleton
  right
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  have cN : Nat.card (normalizer ((P : Subgroup G) : Set G)) = 45 := by
    have h := (normalizer ((P : Subgroup G) : Set G)).card_mul_index
    have e : (normalizer ((P : Subgroup G) : Set G)).index = 7 :=
      P.card_eq_index_normalizer.symm.trans h3
    rw [e, hG] at h
    omega
  have nQ : Nat.card (Sylow 5 (normalizer ((P : Subgroup G) : Set G))) = 1 := by
    obtain ⟨d, c⟩ := sylow_count (G := normalizer ((P : Subgroup G) : Set G)) (p := 5) (a := 1)
      (m := 9) (by decide) (by rw [cN]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    interval_cases h : Nat.card (Sylow 5 (normalizer ((P : Subgroup G) : Set G))) <;> omega
  obtain ⟨u, ⟨Q⟩⟩ := Nat.card_eq_one_iff_unique.1 nQ
  obtain ⟨-, -, -, dvd, -⟩ :=
    Arche.Lessons.Catalogue.Sylow.SylowSubgroupsAndNormalisers.normaliser_inside_normaliser
      (p := 3) (q := 5) (b := 1) (m := 63) Nat.prime_three (by decide) P (by rw [hG]; rfl)
      (by decide) (by rw [cN]; decide) Q (fun Q' => Subsingleton.elim _ _)
  rw [h3] at dvd
  have h5 : Nat.card (Sylow 5 G) = 1 := by
    rcases v5 with h | h
    · exact h
    · rw [h] at dvd
      exact absurd dvd (by decide)
  intro Q
  have := (Nat.card_eq_one_iff_unique.1 h5).1
  exact Q.normal_of_subsingleton

/-! ## Exercise 13 -/

/-- If `k` elements of `p`-power order pairwise generate no `p`-group, there are at least `k`
Sylow `p`-subgroups. -/
lemma sylow_ge {G : Type*} [Group G] [Finite G] {p a k : ℕ} [Fact p.Prime]
    (hS : ∀ S : Sylow p G, Nat.card (S : Subgroup G) = p ^ a) (f : Fin k → G)
    (h1 : ∀ i, f i ^ p ^ a = 1) (h2 : ∀ i j, i ≠ j → (f i * f j) ^ p ^ a ≠ 1) :
    k ≤ Nat.card (Sylow p G) := by
  have ex : ∀ i, ∃ S : Sylow p G, f i ∈ (S : Subgroup G) := by
    intro i
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
      (orderOf_dvd_of_pow_eq_one (h1 i))
    have : IsPGroup p (zpowers (f i)) := IsPGroup.of_card (by rw [Nat.card_zpowers, hj])
    obtain ⟨S, hS⟩ := this.exists_le_sylow
    exact ⟨S, hS (mem_zpowers _)⟩
  choose S hf using ex
  have inj : Function.Injective S := by
    intro i j e
    by_contra ne
    have hm : f i * f j ∈ (S i : Subgroup G) := mul_mem (hf i) (e ▸ hf j)
    have := orderOf_dvd_natCard (S i : Subgroup G) hm
    rw [hS] at this
    exact h2 i j ne (orderOf_dvd_iff_pow_eq_one.1 this)
  simpa using Nat.card_le_card_of_injective S inj

lemma symmetric_five : Nat.card (Perm (Fin 5)) = 120 ∧
    Nat.card (Sylow 5 (Perm (Fin 5))) = 6 ∧ Nat.card (Sylow 3 (Perm (Fin 5))) = 10 ∧
    Nat.card (Sylow 2 (Perm (Fin 5))) = 15 := by
  have c : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have f2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have f3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have f5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · have ge : 2 ≤ Nat.card (Sylow 5 (Perm (Fin 5))) :=
      sylow_ge (p := 5) (a := 1)
        (card_sylow (m := 24) (by decide) (by rw [c]; rfl) (by decide))
        ![swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4, swap 0 1 * swap 1 2 * swap 2 4 * swap 4 3]
        (by decide +kernel) (by decide +kernel)
    obtain ⟨d, m⟩ := sylow_count (G := Perm (Fin 5)) (p := 5) (a := 1) (m := 24) (by decide)
      (by rw [c]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    interval_cases h : Nat.card (Sylow 5 (Perm (Fin 5))) <;> omega
  · have ge : 5 ≤ Nat.card (Sylow 3 (Perm (Fin 5))) :=
      sylow_ge (p := 3) (a := 1)
        (card_sylow (m := 40) (by decide) (by rw [c]; rfl) (by decide))
        ![swap 2 3 * swap 3 4, swap 1 2 * swap 2 3, swap 0 1 * swap 1 2, swap 0 1 * swap 1 4,
          swap 0 3 * swap 3 4]
        (by decide +kernel) (by decide +kernel)
    have e := elements (G := Perm (Fin 5)) (p := 3) (by decide) (by rw [c]; decide)
      (by rw [c]; decide)
    have le : {x : Perm (Fin 5) | orderOf x = 3}.ncard ≤ 21 := by
      have sub : {x : Perm (Fin 5) | orderOf x = 3} ⊆
          ↑(Finset.univ.filter fun x : Perm (Fin 5) => x ^ 3 = 1) := by
        intro x (hx : orderOf x = 3)
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [← hx, pow_orderOf_eq_one]
      have := Set.ncard_le_ncard sub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at this
      have h21 : (Finset.univ.filter fun x : Perm (Fin 5) => x ^ 3 = 1).card = 21 := by
        decide +kernel
      omega
    obtain ⟨d, m⟩ := sylow_count (G := Perm (Fin 5)) (p := 3) (a := 1) (m := 40) (by decide)
      (by rw [c]; rfl) (by decide)
    have le' := Nat.le_of_dvd (by decide) d
    interval_cases h : Nat.card (Sylow 3 (Perm (Fin 5))) <;> omega
  · have ge : 6 ≤ Nat.card (Sylow 2 (Perm (Fin 5))) :=
      sylow_ge (p := 2) (a := 3)
        (card_sylow (m := 15) (by decide) (by rw [c]; rfl) (by decide))
        ![swap 0 3, swap 0 1 * swap 1 4 * swap 4 3, swap 0 1 * swap 1 4 * swap 4 2,
          swap 0 1 * swap 1 2 * swap 2 4, swap 3 4, swap 0 1 * swap 1 2 * swap 2 3]
        (by decide +kernel) (by decide +kernel)
    obtain ⟨d, m⟩ := sylow_count (G := Perm (Fin 5)) (p := 2) (a := 3) (m := 15) Nat.prime_two
      (by rw [c]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    interval_cases h : Nat.card (Sylow 2 (Perm (Fin 5))) <;> omega

/-- Atom: `x.grp.sylow.no-simple-below-60.13.solution`. -/
theorem ex13 :
    (∀ (G : Type u) [Group G], Nat.card G = 120 → ¬ IsSimpleGroup G) ∧
    (Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (Sylow 5 (Perm (Fin 5))) = 6 ∧
      Nat.card (Sylow 3 (Perm (Fin 5))) = 10 ∧ Nat.card (Sylow 2 (Perm (Fin 5))) = 15) := by
  refine ⟨fun G _ hG hs => ?_, symmetric_five⟩
  have : Finite G := finite_of hG (by decide)
  have np : ¬ (Nat.card G).Prime := by rw [hG]; norm_num
  have c5 := count_bound np 5 (by decide) (by rw [hG]; decide)
  have n5 : Nat.card (Sylow 5 G) = 6 := by
    obtain ⟨d, c⟩ := sylow_count (G := G) (p := 5) (a := 1) (m := 24) (by decide)
      (by rw [hG]; rfl) (by decide)
    have le := Nat.le_of_dvd (by decide) d
    have := c5.1
    interval_cases h : Nat.card (Sylow 5 G) <;> omega
  have c := Arche.Lessons.Catalogue.Sylow.SimpleInAlternating.perfectGroup
    (nonab_of_not_prime (G := G) np)
  have key := c.2.1 5 (by decide) c5.1
  rw [n5] at key
  obtain ⟨-, ⟨e⟩, all, -⟩ := key
  obtain ⟨f, hf, -⟩ := all e
  have A : IsSimpleGroup (alternatingGroup (Fin 6)) :=
    Arche.Lessons.SmallSimple.Alternating.alternating_simple (by decide)
  have cA : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have cr : Nat.card f.range = 120 := by
    rw [← hG]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have ir : f.range.index = 3 := by
    have := f.range.card_mul_index
    rw [cr, cA] at this
    omega
  have := index_bound (G := alternatingGroup (Fin 6)) (by rw [cA]; norm_num) f.range (by omega)
  rw [cA, ir] at this
  exact absurd this (by decide)

/-! ## Exercise 15 -/

lemma a4 :
    (¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2) ∧
    ∀ P : Sylow 2 (alternatingGroup (Fin 4)),
      Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 4 ∧
      ∀ x ∈ (P : Subgroup (alternatingGroup (Fin 4))), x ^ 2 = 1 := by
  have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  refine ⟨?_, fun P => ?_⟩
  · rintro ⟨H, hH⟩
    have cH : Nat.card H = 6 := by
      have := H.card_mul_index
      rw [hH, c] at this
      omega
    let sq := Finset.univ.image fun x : alternatingGroup (Fin 4) => x ^ 2
    have sub : (↑sq : Set (alternatingGroup (Fin 4))) ⊆ H := by
      intro y hy
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact sq_mem_of_index_two hH x
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    have h9 : sq.card = 9 := by decide +kernel
    rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
    change sq.card ≤ Nat.card H at this
    omega
  · have cP : Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 4 :=
      card_sylow (p := 2) (a := 2) (m := 3) Nat.prime_two (by rw [c]; rfl) (by decide) P
    refine ⟨cP, fun x hx => ?_⟩
    have d := orderOf_dvd_natCard _ hx
    rw [cP] at d
    have h4 : ∀ y : alternatingGroup (Fin 4), y ^ 4 = 1 → y ^ 2 = 1 := by decide +kernel
    exact h4 x (orderOf_dvd_iff_pow_eq_one.1 d)

/-- Atom: `x.grp.sylow.no-simple-below-60.15.solution`. -/
theorem ex15 :
    (∀ (G : Type u) [Group G] [Finite G], Even (Nat.card G) →
      ∀ P : Sylow 2 G, IsCyclic P →
        (∃ H : Subgroup G, H.Normal ∧ H.index = 2) ∧ (IsSimpleGroup G ↔ Nat.card G = 2)) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 2 → IsCyclic G ∧ IsSimpleGroup G) ∧
    ((¬ ∃ H : Subgroup (alternatingGroup (Fin 4)), H.index = 2) ∧
      ∀ P : Sylow 2 (alternatingGroup (Fin 4)),
        Nat.card (P : Subgroup (alternatingGroup (Fin 4))) = 4 ∧
        ∀ x ∈ (P : Subgroup (alternatingGroup (Fin 4))), x ^ 2 = 1) := by
  have two : ∀ (G : Type u) [Group G], Nat.card G = 2 → IsCyclic G ∧ IsSimpleGroup G := by
    intro G _ h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨isCyclic_of_prime_card h, isSimpleGroup_of_prime_card h⟩
  refine ⟨fun G _ _ ev P cy => ?_, two, a4⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥(P : Subgroup G))
  have og : orderOf (g : G) = Nat.card (P : Subgroup G) :=
    (orderOf_injective (P : Subgroup G).subtype Subtype.coe_injective g).trans
      (orderOf_eq_card_of_forall_mem_zpowers hg)
  have two_dvd : 2 ∣ Nat.card (P : Subgroup G) := P.dvd_card_of_dvd_card ev.two_dvd
  have ex : ∃ H : Subgroup G, H.Normal ∧ H.index = 2 := by
    refine Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign.halve (g : G)
      (by rw [og]; exact even_iff_two_dvd.2 two_dvd) ?_
    have : Nat.card G / orderOf (g : G) = (P : Subgroup G).index := by
      rw [og, ← (P : Subgroup G).card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [this]
    exact Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 P.not_dvd_index)
  refine ⟨ex, fun hs => ?_, fun h => (two G h).2⟩
  obtain ⟨H, hn, hi⟩ := ex
  rcases hn.eq_bot_or_eq_top with e | e
  · rwa [e, index_bot] at hi
  · rw [e, index_top] at hi
    omega

/-! ## Exercise 16 -/

/-- Part (b) of Exercise 16. -/
lemma not_simple {G : Type*} [Group G] {p k m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    (hk : m - 1 ≤ k * (p - 1)) (hG : Nat.card G = p ^ k * m) :
    1 ≤ k ∧ ¬ p ^ k ∣ (m - 1) ! ∧ ¬ IsSimpleGroup G := by
  have : Fact p.Prime := ⟨hp⟩
  have k1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hk
      omega
    · exact h
  have nd : ¬ p ^ k ∣ (m - 1) ! := by
    intro h
    have le : k ≤ multiplicity p (m - 1) ! :=
      (multiplicity_dvd_iff_le (Nat.factorial_ne_zero _)).1 h
    have lt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (n := m - 1) (by omega)
    have := Nat.mul_le_mul_left (p - 1) le
    rw [mul_comm] at hk
    omega
  exact ⟨k1, nd, Arche.Lessons.Catalogue.Sylow.PrimePowerFactorialTest.byCosets hp k1 hG hpm hm nd⟩

/-- Atom: `x.grp.sylow.no-simple-below-60.16.solution`. -/
theorem ex16 :
    -- (a)
    (∀ p : ℕ, p.Prime → ∀ N b : ℕ, Nat.log p N < b →
      p ^ (∑ i ∈ Finset.Ico 1 b, N / p ^ i) ∣ N ! ∧
      ¬ p ^ ((∑ i ∈ Finset.Ico 1 b, N / p ^ i) + 1) ∣ N ! ∧
      (1 ≤ N → (∑ i ∈ Finset.Ico 1 b, N / p ^ i) * (p - 1) < N)) ∧
    -- (b)
    (∀ (p k m : ℕ), p.Prime → 1 < m → ¬ p ∣ m → m - 1 ≤ k * (p - 1) →
      ¬ p ^ k ∣ (m - 1) ! ∧
      ∀ (G : Type) [Group G], Nat.card G = p ^ k * m → ¬ IsSimpleGroup G) ∧
    -- (c)
    (IsLeast {k : ℕ | 1 ≤ k ∧ ¬ 2 ^ k ∣ (3 - 1) !} 2 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ 2 ^ k ∣ (5 - 1) !} 4 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ 2 ^ k ∣ (7 - 1) !} 5 ∧
      IsLeast {k : ℕ | 1 ≤ k ∧ ¬ 2 ^ k ∣ (9 - 1) !} 8 ∧
      (2 = 3 - 1 ∧ 4 = 5 - 1 ∧ 5 < 7 - 1 ∧ 8 = 9 - 1)) ∧
    -- finiteness, for fixed `m`
    (∀ m : ℕ, 1 < m →
      (∀ p k : ℕ, p.Prime → m < p → 1 ≤ k → ¬ p ∣ (m - 1) ! ∧
        ∀ (G : Type) [Group G], Nat.card G = p ^ k * m → ¬ IsSimpleGroup G) ∧
      {n : ℕ | ∃ p k : ℕ, p.Prime ∧ ¬ p ∣ m ∧ 1 ≤ k ∧ n = p ^ k * m ∧
        ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ IsSimpleGroup G}.Finite) := by
  refine ⟨fun p hp N b hb => ?_, fun p k m hp hm hpm hk => ?_, ?_, fun m hm => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    rw [← multiplicity_factorial hb]
    refine ⟨pow_multiplicity_dvd _ _, pow_succ_multiplicity_not_dvd (Nat.factorial_ne_zero _),
      fun hN => ?_⟩
    rw [mul_comm]
    exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
  · refine ⟨?_, fun G _ hG => (not_simple hp hm hpm hk hG).2.2⟩
    have : Fact p.Prime := ⟨hp⟩
    intro h
    have le : k ≤ multiplicity p (m - 1) ! :=
      (multiplicity_dvd_iff_le (Nat.factorial_ne_zero _)).1 h
    have lt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (n := m - 1) (by omega)
    have := Nat.mul_le_mul_left (p - 1) le
    rw [mul_comm] at hk
    omega
  · have least : ∀ N v : ℕ, 1 ≤ v → ¬ 2 ^ v ∣ N ! → 2 ^ (v - 1) ∣ N ! →
        IsLeast {k : ℕ | 1 ≤ k ∧ ¬ 2 ^ k ∣ N !} v := by
      intro N v h1 h2 h3
      refine ⟨⟨h1, h2⟩, fun k hk => ?_⟩
      by_contra h
      exact hk.2 ((pow_dvd_pow 2 (by omega)).trans h3)
    exact ⟨least 2 2 (by decide) (by decide) (by decide),
      least 4 4 (by decide) (by decide) (by decide),
      least 6 5 (by decide) (by decide) (by decide),
      least 8 8 (by decide) (by decide) (by decide), by decide⟩
  · have big : ∀ p k : ℕ, p.Prime → m < p → 1 ≤ k → ¬ p ∣ m ∧ m - 1 ≤ k * (p - 1) := by
      intro p k _ hmp hk
      refine ⟨Nat.not_dvd_of_pos_of_lt (by omega) hmp, ?_⟩
      have := Nat.mul_le_mul_right (p - 1) hk
      omega
    refine ⟨fun p k hp hmp hk => ⟨?_, fun G _ hG =>
      (not_simple hp hm (big p k hp hmp hk).1 (big p k hp hmp hk).2 hG).2.2⟩, ?_⟩
    · rw [hp.dvd_factorial]
      omega
    refine (Set.finite_Iic (m ^ m * m)).subset ?_
    rintro n ⟨p, k, hp, hpm, hk, rfl, G, _, hG, hs⟩
    have pm : p ≤ m := by
      by_contra h
      exact (not_simple hp hm hpm (big p k hp (by omega) hk).2 hG).2.2 hs
    have km : k ≤ m := by
      by_contra h
      have h2 := hp.two_le
      have : m - 1 ≤ k * (p - 1) := by
        have := Nat.mul_le_mul_left k (show 1 ≤ p - 1 by omega)
        omega
      exact (not_simple hp hm hpm this hG).2.2 hs
    exact Nat.mul_le_mul_right m
      ((Nat.pow_le_pow_left pm k).trans (Nat.pow_le_pow_right (by omega) km))

end Arche.Lessons.Sol.L5.C7
