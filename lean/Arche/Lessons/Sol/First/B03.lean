import Mathlib
import Arche.Lessons.Cosets.CentreAndCentralisers

/-!
Certificates for worked solutions and witnesses of false claims (batch B03).
-/

namespace Arche.Lessons.Sol.First.B03

open Subgroup
open scoped Pointwise commutatorElement

/-! ### The dihedral groups with commuting proportion five eighths -/

/-- x.grp.cosets.quotient-by-centre.13.solution -/
theorem dihedral_five_eighths (n : ℕ) (hn : 3 ≤ n) :
    (8 * Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}
        = 5 * Nat.card (DihedralGroup n) ^ 2 ↔ n = 4) ∧
    (Odd n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2 ∧
        Nat.card (center (DihedralGroup n)) = 1 ∧ (center (DihedralGroup n)).index = 2 * n) ∧
    (Even n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 6) / 2 ∧
        Nat.card (center (DihedralGroup n)) = 2 ∧ (center (DihedralGroup n)).index = n) ∧
    ((center (DihedralGroup n)).index = 4 ↔ n = 4) := by
  have : NeZero n := ⟨by omega⟩
  have hG : Nat.card (DihedralGroup n) = 2 * n := DihedralGroup.nat_card
  have oddpart : Odd n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 3) / 2 ∧
      Nat.card (center (DihedralGroup n)) = 1 ∧ (center (DihedralGroup n)).index = 2 * n := by
    intro ho
    have hc : center (DihedralGroup n) = ⊥ :=
      DihedralGroup.center_eq_bot_of_odd_ne_one ho (by omega)
    refine ⟨Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise16OddClassCount ho, ?_, ?_⟩
    · rw [hc]; simp
    · rw [hc, index_bot, hG]
  have evenpart : Even n → Nat.card (ConjClasses (DihedralGroup n)) = (n + 6) / 2 ∧
      Nat.card (center (DihedralGroup n)) = 2 ∧ (center (DihedralGroup n)).index = n := by
    intro he
    have hc : center (DihedralGroup n) = zpowers (DihedralGroup.r ((n / 2 : ℕ) : ZMod n)) :=
      DihedralGroup.center_eq_closure_of_even_ne_two he (by omega)
    have h2 : Nat.card (center (DihedralGroup n)) = 2 := by
      rw [hc, Nat.card_zpowers, DihedralGroup.orderOf_r, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
      obtain ⟨m, rfl⟩ := he
      have e1 : (m + m) / 2 = m := by omega
      rw [e1, Nat.gcd_eq_right (Dvd.intro_left 2 (by omega))]
      exact Nat.div_eq_of_eq_mul_left (by omega) (by omega)
    refine ⟨Arche.Lessons.Cosets.CentreAndCentralisers.centreExercise16EvenClassCount hn he, h2, ?_⟩
    have := (center (DihedralGroup n)).card_mul_index
    rw [h2, hG] at this
    omega
  refine ⟨?_, oddpart, evenpart, ?_⟩
  · have hP : Nat.card {p : DihedralGroup n × DihedralGroup n // p.1 * p.2 = p.2 * p.1}
        = Nat.card (ConjClasses (DihedralGroup n)) * Nat.card (DihedralGroup n) :=
      card_comm_eq_card_conjClasses_mul_card (DihedralGroup n)
    rw [hP, hG]
    have key : 8 * (Nat.card (ConjClasses (DihedralGroup n)) * (2 * n)) = 5 * (2 * n) ^ 2 ↔
        4 * Nat.card (ConjClasses (DihedralGroup n)) = 5 * n := by
      constructor
      · intro h
        have h' : (4 * n) * (4 * Nat.card (ConjClasses (DihedralGroup n)))
            = (4 * n) * (5 * n) := by
          calc _ = 8 * (Nat.card (ConjClasses (DihedralGroup n)) * (2 * n)) := by ring
            _ = 5 * (2 * n) ^ 2 := h
            _ = _ := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega) h'
      · intro h
        calc _ = (4 * n) * (4 * Nat.card (ConjClasses (DihedralGroup n))) := by ring
          _ = (4 * n) * (5 * n) := by rw [h]
          _ = _ := by ring
    rw [key]
    rcases Nat.even_or_odd n with he | ho
    · rw [(evenpart he).1]
      obtain ⟨m, rfl⟩ := he
      omega
    · rw [(oddpart ho).1]
      obtain ⟨m, rfl⟩ := ho
      omega
  · rcases Nat.even_or_odd n with he | ho
    · rw [(evenpart he).2.2]
    · rw [(oddpart ho).2.2]
      obtain ⟨m, rfl⟩ := ho
      omega

/-! ### Same order, not isomorphic -/

theorem mulEquiv_of_card_lt_four (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (h : Nat.card G = Nat.card H) (h4 : Nat.card G < 4) : Nonempty (G ≃* H) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
  rcases cases with h1 | h2 | h3
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h1).1
    have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 (h ▸ h1)).1
    exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
             left_inv := fun x => Subsingleton.elim _ _,
             right_inv := fun x => Subsingleton.elim _ _,
             map_mul' := fun _ _ => (one_mul _).symm }⟩
  · exact ⟨mulEquivOfPrimeCardEq (p := 2) h2 (h ▸ h2)⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 3) h3 (h ▸ h3)⟩

/-- grp.homs.false-same-order-isomorphic.witness -/
theorem same_order_not_isomorphic :
    let C := Multiplicative (ZMod 4)
    let V := Multiplicative (ZMod 2 × ZMod 2)
    Nat.card C = 4 ∧ Nat.card V = 4 ∧
    (∀ x : C, orderOf x = 2 ↔ x = Multiplicative.ofAdd 2) ∧
    (∀ x : V, x ≠ 1 → orderOf x = 2) ∧ Nat.card {x : V // x ≠ 1} = 3 ∧
    ¬ Nonempty (C ≃* V) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        Nat.card G = Nat.card H → Nonempty (G ≃* H)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        Nat.card G = Nat.card H → Nat.card G < 4 → Nonempty (G ≃* H)) := by
  intro C V
  have cC : Nat.card C = 4 := by
    change Nat.card (ZMod 4) = 4
    simp
  have cV : Nat.card V = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    simp
  have oC : ∀ x : C, orderOf x = 2 ↔ x = Multiplicative.ofAdd 2 := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x
    change ∀ x : Multiplicative (ZMod 4), (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = Multiplicative.ofAdd 2
    decide
  have oV : ∀ x : V, x ≠ 1 → orderOf x = 2 := by
    intro x hx
    apply orderOf_eq_prime _ hx
    revert x
    change ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → x ^ 2 = 1
    decide
  have niso : ¬ Nonempty (C ≃* V) := by
    rintro ⟨e⟩
    have all : ∀ y : V, y ^ 2 = 1 := by
      change ∀ y : Multiplicative (ZMod 2 × ZMod 2), y ^ 2 = 1
      decide
    have : ∀ x : C, x ^ 2 = 1 := fun x => e.injective (by rw [map_pow, map_one]; exact all _)
    have bad : ¬ ∀ x : Multiplicative (ZMod 4), x ^ 2 = 1 := by decide
    exact bad this
  refine ⟨cC, cV, oC, oV, ?_, niso, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    change Fintype.card {x : Multiplicative (ZMod 2 × ZMod 2) // x ≠ 1} = 3
    decide
  · intro h
    exact niso (h C V (cC.trans cV.symm))
  · intro G H _ _ _ _ h h4
    exact mulEquiv_of_card_lt_four G H h h4

/-! ### The converse of Lagrange's theorem for finite abelian groups -/

universe u in
/-- x.grp.abelian.converse-of-lagrange.08.solution -/
theorem converse_of_lagrange_lines :
    -- line C
    (∀ (G : Type u) [CommGroup G] [Finite G] (d : ℕ), d ∣ Nat.card G → 0 < d →
        (d = 1 → Nat.card (⊥ : Subgroup G) = d) ∧ (d ≠ 1 → ∃ p, p.Prime ∧ p ∣ d)) ∧
    -- line F
    (∀ (G : Type u) [CommGroup G] [Finite G] (d p : ℕ), p.Prime → p ∣ d → d ∣ Nat.card G →
        ∃ N : Subgroup G, Nat.card N = p) ∧
    -- line H
    (∀ (G : Type u) [CommGroup G] [Finite G] (p : ℕ) (N : Subgroup G), Nat.card N = p →
        N.Normal ∧ Nat.card (G ⧸ N) * p = Nat.card G ∧ (∀ a b : G ⧸ N, a * b = b * a)) ∧
    -- line E, with the induction hypothesis
    (∀ (G : Type u) [CommGroup G] [Finite G] (d p : ℕ), p.Prime → p ∣ d → d ∣ Nat.card G →
        ∀ N : Subgroup G, Nat.card N = p →
        (∀ e, e ∣ Nat.card (G ⧸ N) → ∃ Q : Subgroup (G ⧸ N), Nat.card Q = e) →
        d / p ∣ Nat.card G / p ∧ Nat.card G / p < Nat.card G ∧
          ∃ Q : Subgroup (G ⧸ N), Nat.card Q = d / p) ∧
    -- lines A and D
    (∀ (G : Type u) [CommGroup G] [Finite G] (N : Subgroup G) (Q : Subgroup (G ⧸ N)),
        ∃ L : Subgroup G, (∀ g, g ∈ L ↔ QuotientGroup.mk' N g ∈ Q) ∧ N ≤ L ∧
          L.map (QuotientGroup.mk' N) = Q ∧ Nat.card L = Nat.card N * Nat.card Q) ∧
    -- line D, from line A
    (∀ (G : Type u) [CommGroup G] [Finite G] (d p : ℕ), p ∣ d → ∀ (N : Subgroup G)
        (Q : Subgroup (G ⧸ N)) (L : Subgroup G), Nat.card N = p → Nat.card Q = d / p →
        L.map (QuotientGroup.mk' N) = Q → Nat.card L = Nat.card N * Nat.card Q →
        Nat.card L = d) ∧
    -- the theorem the lines prove
    (∀ (G : Type u) [CommGroup G] [Finite G] (d : ℕ), 0 < d → d ∣ Nat.card G →
        ∃ L : Subgroup G, Nat.card L = d) ∧
    -- line B is false
    (Nat.card {N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // Nat.card N = 2} = 3) ∧
    -- line G is false
    (∃ N : Subgroup (Multiplicative (ZMod 4)), Nat.card N = 2 ∧
        Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 ∧
        ¬ ∀ x : Multiplicative (ZMod 4) ⧸ N, orderOf x ∣ 2 / 2) := by
  have lineF : ∀ (G : Type u) [CommGroup G] [Finite G] (d p : ℕ), p.Prime → p ∣ d →
      d ∣ Nat.card G → ∃ N : Subgroup G, Nat.card N = p := by
    intro G _ _ d p hp hpd hdG
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hpd.trans hdG)
    exact ⟨zpowers x, by rw [Nat.card_zpowers, hx]⟩
  have lineH : ∀ (G : Type u) [CommGroup G] [Finite G] (p : ℕ) (N : Subgroup G), Nat.card N = p →
      N.Normal ∧ Nat.card (G ⧸ N) * p = Nat.card G ∧ (∀ a b : G ⧸ N, a * b = b * a) := by
    intro G _ _ p N hN
    refine ⟨inferInstance, ?_, fun a b => mul_comm a b⟩
    rw [← hN]
    exact (card_eq_card_quotient_mul_card_subgroup N).symm
  have lineE : ∀ (G : Type u) [CommGroup G] [Finite G] (d p : ℕ), p.Prime → p ∣ d →
      d ∣ Nat.card G → ∀ N : Subgroup G, Nat.card N = p →
      (∀ e, e ∣ Nat.card (G ⧸ N) → ∃ Q : Subgroup (G ⧸ N), Nat.card Q = e) →
      d / p ∣ Nat.card G / p ∧ Nat.card G / p < Nat.card G ∧
        ∃ Q : Subgroup (G ⧸ N), Nat.card Q = d / p := by
    intro G _ _ d p hp hpd hdG N hN ih
    have h1 : d / p ∣ Nat.card G / p := Nat.div_dvd_div hpd hdG
    have h2 : Nat.card G / p < Nat.card G := Nat.div_lt_self Nat.card_pos hp.one_lt
    have h3 : Nat.card (G ⧸ N) = Nat.card G / p := by
      rw [← (lineH G p N hN).2.1, Nat.mul_div_cancel _ hp.pos]
    exact ⟨h1, h2, ih _ (h3 ▸ h1)⟩
  have lineAD : ∀ (G : Type u) [CommGroup G] [Finite G] (N : Subgroup G) (Q : Subgroup (G ⧸ N)),
      ∃ L : Subgroup G, (∀ g, g ∈ L ↔ QuotientGroup.mk' N g ∈ Q) ∧ N ≤ L ∧
        L.map (QuotientGroup.mk' N) = Q ∧ Nat.card L = Nat.card N * Nat.card Q := by
    intro G _ _ N Q
    refine ⟨Q.comap (QuotientGroup.mk' N), fun g => Iff.rfl, ?_, ?_, ?_⟩
    · intro x hx
      have : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).2 hx
      rw [mem_comap, this]
      exact one_mem _
    · exact map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Q
    · have e1 := (Q.comap (QuotientGroup.mk' N)).index_mul_card
      rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)] at e1
      have e2 := Q.index_mul_card
      have e3 := card_eq_card_quotient_mul_card_subgroup N
      have hi : 0 < Q.index := Nat.pos_of_ne_zero Q.index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_left hi
      rw [e1, e3, ← e2]
      ring
  have main : ∀ (n : ℕ) (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      ∀ d, 0 < d → d ∣ Nat.card G → ∃ L : Subgroup G, Nat.card L = d := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G _ _ hn d hd hdG
      by_cases h1 : d = 1
      · exact ⟨⊥, by rw [h1]; simp⟩
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨N, hN⟩ := lineF G d p hp hpd hdG
      have hq := (lineH G p N hN).2.1
      have hlt : Nat.card (G ⧸ N) < n := by
        have : 0 < Nat.card (G ⧸ N) := Nat.card_pos
        have := hp.one_lt
        rw [← hn, ← hq]
        nlinarith
      have hdp : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd hpd) hp.pos
      have h3 : Nat.card (G ⧸ N) = Nat.card G / p := by
        rw [← hq, Nat.mul_div_cancel _ hp.pos]
      obtain ⟨Q, hQ⟩ := ih _ hlt (G ⧸ N) rfl (d / p) hdp (h3 ▸ Nat.div_dvd_div hpd hdG)
      obtain ⟨L, -, -, -, hL⟩ := lineAD G N Q
      exact ⟨L, by rw [hL, hN, hQ, Nat.mul_div_cancel' hpd]⟩
  refine ⟨?_, lineF, lineH, lineE, lineAD, ?_, fun G _ _ d hd h => main _ G rfl d hd h, ?_, ?_⟩
  · intro G _ _ d _ _
    exact ⟨fun h => by rw [h]; simp, fun h => Nat.exists_prime_and_dvd h⟩
  · intro G _ _ d p hpd N Q L hN hQ _ hL
    rw [hL, hN, hQ, Nat.mul_div_cancel' hpd]
  · have o : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → orderOf x = 2 := fun x hx =>
      orderOf_eq_prime
        ((by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) x) hx
    have c : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ≠ 1 → Nat.card (zpowers x) = 2 :=
      fun x hx => by rw [Nat.card_zpowers, o x hx]
    let f : {x : Multiplicative (ZMod 2 × ZMod 2) // x ≠ 1} →
        {N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // Nat.card N = 2} :=
      fun x => ⟨zpowers x.1, c x.1 x.2⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
        have e' : zpowers x = zpowers y := congrArg Subtype.val e
        have : y ∈ zpowers x := e' ▸ mem_zpowers y
        obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
        apply Subtype.ext
        change x = y
        rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h2 : x ^ (2 : ℤ) = 1 := by
            rw [zpow_ofNat]
            exact (by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) x
          rw [← two_mul, zpow_mul, h2, one_zpow] at hk
          exact absurd hk.symm hy
        · have h2 : x ^ (2 : ℤ) = 1 := by
            rw [zpow_ofNat]
            exact (by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) x
          rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hk
          exact hk
      · rintro ⟨N, hN⟩
        have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.1 (by omega)
        obtain ⟨⟨x, hxN⟩, hx⟩ := exists_ne (1 : N)
        have hx1 : x ≠ 1 := fun h => hx (Subtype.ext h)
        refine ⟨⟨x, hx1⟩, Subtype.ext ?_⟩
        exact Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hxN) (by rw [c x hx1, hN])
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card]
    decide
  · let g : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    have hN : Nat.card (zpowers g) = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have hq : Nat.card (Multiplicative (ZMod 4) ⧸ zpowers g) = 2 := by
      have e := card_eq_card_quotient_mul_card_subgroup (zpowers g)
      have c4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
        change Nat.card (ZMod 4) = 4
        simp
      rw [c4, hN] at e
      omega
    refine ⟨zpowers g, hN, hq, fun h => ?_⟩
    have : Subsingleton (Multiplicative (ZMod 4) ⧸ zpowers g) := by
      refine ⟨fun a b => ?_⟩
      have ha := orderOf_eq_one_iff.1 (Nat.dvd_one.1 (h a))
      have hb := orderOf_eq_one_iff.1 (Nat.dvd_one.1 (h b))
      rw [ha, hb]
    rw [Nat.card_of_subsingleton (1 : Multiplicative (ZMod 4) ⧸ zpowers g)] at hq
    omega

/-! ### Affine maps of the integers modulo four -/

/-- grp.products.false-affine-fixed-point-over-rings.witness -/
theorem affine_fixed_points_mod_four :
    IsUnit (3 : ZMod 4) ∧ (3 : ZMod 4) ≠ 1 ∧
    (∀ x : ZMod 4, 3 * x + 1 ≠ x) ∧
    (∀ x : ZMod 4, 3 * x = x ↔ x = 0 ∨ x = 2) ∧ (0 : ZMod 4) ≠ 2 ∧
    (1 - 3 : ZMod 4) = 2 ∧ (2 : ZMod 4) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 4) ∧
    (∀ x : ZMod 4, 2 * x ≠ 1) ∧ (∀ x : ZMod 4, 2 * x = 0 ↔ x = 0 ∨ x = 2) ∧
    ¬ (∀ n : ℕ, 2 ≤ n → ∀ a b : ZMod n, IsUnit a → a ≠ 1 → ∃! x : ZMod n, a * x + b = x) := by
  have u3 : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.2 ⟨3, by decide⟩
  have nofix : ∀ x : ZMod 4, 3 * x + 1 ≠ x := by decide
  refine ⟨u3, by decide, nofix, by decide, by decide, by decide, by decide, ?_, by decide,
    by decide, ?_⟩
  · intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 h
    have : ∀ b : ZMod 4, 2 * b ≠ 1 := by decide
    exact this b hb
  · intro h
    obtain ⟨x, hx, -⟩ := h 4 (by norm_num) 3 1 u3 (by decide)
    exact nofix x hx

/-! ### Centralisers in groups of prime power order -/

theorem centre_lt_centralizer {G : Type*} [Group G] {x : G} (hx : x ∉ center G) :
    center G < centralizer {x} := by
  refine lt_of_le_of_ne (center_le_centralizer _) fun h => hx ?_
  rw [h]
  exact mem_centralizer_singleton_iff.2 rfl

theorem two_mul_card_center_le {G : Type*} [Group G] [Finite G] {x : G} (hx : x ∉ center G) :
    2 * Nat.card (center G) ≤ Nat.card (centralizer {x} : Subgroup G) := by
  have hlt := centre_lt_centralizer hx
  have hd : Nat.card (center G) ∣ Nat.card (centralizer {x} : Subgroup G) :=
    card_dvd_of_le hlt.le
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : 0 < Nat.card (centralizer {x} : Subgroup G) := Nat.card_pos
    omega
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hlt.ne (eq_of_le_of_card_ge hlt.le (by omega))
  rw [hk, mul_comm 2]
  exact Nat.mul_le_mul_left _ (by omega)

theorem centralizer_ne_top {G : Type*} [Group G] {x : G} (hx : x ∉ center G) :
    centralizer {x} ≠ (⊤ : Subgroup G) := by
  intro h
  refine hx (mem_center_iff.2 fun g => ?_)
  have : g ∈ centralizer {x} := h ▸ mem_top g
  exact mem_centralizer_singleton_iff.1 this

/-- In a group of order `p ^ 3` a non-central element has a centraliser of order `p ^ 2`. -/
theorem order_cubed {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p ^ 3)
    {x : G} (hx : x ∉ center G) :
    Nat.card (center G) = p ∧ Nat.card (centralizer {x} : Subgroup G) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
    (hG ▸ Nat.one_lt_pow (by norm_num) hp.one_lt)
  have hnt := hP.center_nontrivial
  obtain ⟨a, ha, hZ⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ (center G).card_subgroup_dvd_card)
  obtain ⟨b, hb, hC⟩ := (Nat.dvd_prime_pow hp).1
    (hG ▸ (centralizer {x} : Subgroup G).card_subgroup_dvd_card)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card_iff_nontrivial.2 hnt
    rw [hZ] at this
    simp at this
  have b3 : b ≠ 3 := by
    rintro rfl
    exact centralizer_ne_top hx (eq_top_of_card_eq _ (hC.trans hG.symm))
  have ab : a < b := by
    have h2 := two_mul_card_center_le hx
    rw [hZ, hC] at h2
    by_contra h
    have := Nat.pow_le_pow_right hp.pos (not_lt.1 h)
    have : 0 < p ^ a := pow_pos hp.pos _
    omega
  have a1 : a = 1 := by omega
  have b2 : b = 2 := by omega
  subst a1 b2
  exact ⟨by rw [hZ, pow_one], hC⟩

theorem ncard_conjClass {G : Type*} [Group G] (x : G) :
    {y : G | IsConj x y}.ncard = (centralizer {x} : Subgroup G).index := by
  have h1 : MulAction.orbit (ConjAct G) x = {y : G | IsConj x y} := by
    ext y
    rw [ConjAct.mem_orbit_conjAct, Set.mem_setOf_eq, isConj_comm]
  have h2 := MulAction.index_stabilizer (ConjAct G) x
  rw [h1] at h2
  rw [← h2, ConjAct.stabilizer_eq_centralizer]
  rfl

/-- x.grp.pgroups.order-p-squared.11.solution -/
theorem centralisers_true_false :
    -- (a)
    (∀ (G : Type*) [Group G] [Finite G] (x : G), x ∉ center G →
        2 * Nat.card (center G) ≤ Nat.card (centralizer {x} : Subgroup G)) ∧
    -- (b)
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p ^ 3 → ∀ x : G, x ∉ center G →
        {y : G | IsConj x y}.ncard = p) ∧
    -- (c) is false
    (¬ ∀ (G : Type) [Group G] (p : ℕ), p.Prime → Nat.card G = p ^ 4 → ∀ x : G, x ∉ center G →
        Nat.card (centralizer {x} : Subgroup G) = p ^ 3) ∧
    (Nat.card (DihedralGroup 8) = 2 ^ 4 ∧
      (DihedralGroup.sr 0 : DihedralGroup 8) ∉ center (DihedralGroup 8) ∧
      (∀ g : DihedralGroup 8, g ∈ centralizer {DihedralGroup.sr 0} ↔
        g = 1 ∨ g = DihedralGroup.r 4 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 4) ∧
      Nat.card (centralizer {(DihedralGroup.sr 0 : DihedralGroup 8)} : Subgroup _) = 2 ^ 2) ∧
    -- (d)
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → Nat.card G = p ^ 4 →
        Nat.card (center G) = p ^ 2 → ∀ x : G, x ∉ center G →
        Nat.card (centralizer {x} : Subgroup G) = p ^ 3) ∧
    -- the instance of (d)
    (let H := Multiplicative (ZMod 2) × DihedralGroup 4;
      Nat.card H = 16 ∧ Nat.card (center H) = 4 ∧
        ∀ x : H, x ∉ center H → Nat.card (centralizer {x} : Subgroup H) = 8) := by
  have c8 : Nat.card (DihedralGroup 8) = 2 ^ 4 := by
    rw [DihedralGroup.nat_card]
    norm_num
  have nc : (DihedralGroup.sr 0 : DihedralGroup 8) ∉ center (DihedralGroup 8) := by
    rw [mem_center_iff]
    decide
  have mem : ∀ g : DihedralGroup 8, g ∈ centralizer {DihedralGroup.sr 0} ↔
      g = 1 ∨ g = DihedralGroup.r 4 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.sr 4 := by
    intro g
    rw [mem_centralizer_singleton_iff]
    change g * DihedralGroup.sr 0 = DihedralGroup.sr 0 * g ↔ _
    revert g
    decide
  have cc : Nat.card (centralizer {(DihedralGroup.sr 0 : DihedralGroup 8)} : Subgroup _)
      = 2 ^ 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    decide
  refine ⟨?_, ?_, ?_, ⟨c8, nc, mem, cc⟩, ?_, ?_⟩
  · intro G _ _ x hx
    exact two_mul_card_center_le hx
  · intro G _ p hp hG x hx
    have : Fact p.Prime := ⟨hp⟩
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
    rw [ncard_conjClass]
    have h := (centralizer {x} : Subgroup G).card_mul_index
    rw [(order_cubed hG hx).2, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (h.trans (by ring))
  · intro h
    have := h (DihedralGroup 8) 2 Nat.prime_two c8 _ nc
    rw [cc] at this
    norm_num at this
  · intro G _ p hp hG hZ x hx
    have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨b, hb, hC⟩ := (Nat.dvd_prime_pow hp).1
      (hG ▸ (centralizer {x} : Subgroup G).card_subgroup_dvd_card)
    have b4 : b ≠ 4 := by
      rintro rfl
      exact centralizer_ne_top hx (eq_top_of_card_eq _ (hC.trans hG.symm))
    have b2 : 2 < b := by
      have h2 := two_mul_card_center_le hx
      rw [hZ, hC] at h2
      by_contra h
      have := Nat.pow_le_pow_right hp.pos (not_lt.1 h)
      have : 0 < p ^ 2 := pow_pos hp.pos _
      omega
    have : b = 3 := by omega
    rw [hC, this]
  · intro H
    have cH : Nat.card H = 16 := by
      rw [Nat.card_prod, DihedralGroup.nat_card]
      have : Nat.card (Multiplicative (ZMod 2)) = 2 := by
        change Nat.card (ZMod 2) = 2
        simp
      rw [this]
    have cZ : Nat.card (center H) = 4 := by
      have e : ∀ z : H, z ∈ center H ↔ ∀ g : H, g * z = z * g := fun z => mem_center_iff
      rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
      decide
    refine ⟨cH, cZ, fun x hx => ?_⟩
    have e : ∀ g : H, g ∈ centralizer {x} ↔ g * x = x * g := fun g =>
      mem_centralizer_singleton_iff
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    have all : ∀ x : H, (¬ ∀ g : H, g * x = x * g) →
        Fintype.card {g : H // g * x = x * g} = 8 := by decide
    exact all x fun h => hx (mem_center_iff.2 h)

/-! ### The abelianisation need not be a subgroup -/

theorem subgroup_iso_abelianization_small (G : Type*) [Group G] [Finite G]
    (h : Nat.card G ≤ 7) : ∃ H : Subgroup G, Nonempty (H ≃* Group.Abelianization G) := by
  by_cases hc : ∀ a b : G, a * b = b * a
  · letI : CommGroup G := { ‹Group G› with mul_comm := hc }
    exact ⟨⊤, ⟨topEquiv.trans Group.Abelianization.equivOfComm⟩⟩
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h6 : Nat.card G = 6 := by
    by_contra h6
    apply hc
    have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 ∨ Nat.card G = 7 := by omega
    have prime : ∀ p, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
      intro p hp e a b
      have : Fact p.Prime := ⟨hp⟩
      have := isCyclic_of_prime_card e
      letI := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    rcases cases with e | e | e | e | e | e
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 e).1
      exact fun a b => Subsingleton.elim _ _
    · exact prime 2 Nat.prime_two e
    · exact prime 3 Nat.prime_three e
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact fun a b => (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G)
        (by rw [e]; norm_num)).is_comm.comm a b
    · exact prime 5 (by norm_num) e
    · exact prime 7 (by norm_num) e
  have : Finite (Group.Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  have hd : Nat.card (Group.Abelianization G) ∣ 6 :=
    h6 ▸ (commutator G).card_quotient_dvd_card
  have hne : Nat.card (Group.Abelianization G) ≠ 6 := by
    intro e
    have e1 := card_eq_card_quotient_mul_card_subgroup (commutator G)
    change Nat.card G = Nat.card (Group.Abelianization G) * _ at e1
    rw [h6, e] at e1
    have : commutator G = ⊥ := card_eq_one.1 (by omega)
    apply hc
    intro a b
    have : ⁅a, b⁆ ∈ commutator G := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top a) (mem_top b)
    rw [‹commutator G = ⊥›, mem_bot] at this
    exact commutatorElement_eq_one_iff_mul_comm.1 this
  have hle : Nat.card (Group.Abelianization G) ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  have hA : 0 < Nat.card (Group.Abelianization G) := Nat.card_pos
  have cases : Nat.card (Group.Abelianization G) = 1 ∨ Nat.card (Group.Abelianization G) = 2 ∨
      Nat.card (Group.Abelianization G) = 3 := by
    have : Nat.card (Group.Abelianization G) ≠ 4 := by
      intro e; rw [e] at hd; omega
    have : Nat.card (Group.Abelianization G) ≠ 5 := by
      intro e; rw [e] at hd; omega
    omega
  have prime : ∀ p, p.Prime → p ∣ 6 → Nat.card (Group.Abelianization G) = p →
      ∃ H : Subgroup G, Nonempty (H ≃* Group.Abelianization G) := by
    intro p hp hp6 e
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (h6 ▸ hp6)
    exact ⟨zpowers x, ⟨mulEquivOfPrimeCardEq (p := p) (by rw [Nat.card_zpowers, hx]) e⟩⟩
  rcases cases with e | e | e
  · have : Subsingleton (Group.Abelianization G) := (Nat.card_eq_one_iff_unique.1 e).1
    have : Subsingleton (⊥ : Subgroup G) := inferInstance
    exact ⟨⊥, ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
                  left_inv := fun x => Subsingleton.elim _ _,
                  right_inv := fun x => Subsingleton.elim _ _,
                  map_mul' := fun _ _ => (one_mul _).symm }⟩⟩
  · exact prime 2 Nat.prime_two (by norm_num) e
  · exact prime 3 Nat.prime_three (by norm_num) e

/-- grp.solvable.false-abelianisation-is-a-subgroup.witness -/
theorem abelianization_not_a_subgroup :
    let Q := QuaternionGroup 2
    let D := DihedralGroup 4
    -- the abelianisation of Q8 is a Klein four-group
    (IsKleinFour (Group.Abelianization Q) ∧
      Nat.card {a : Group.Abelianization Q // orderOf a = 2} = 3) ∧
    -- Q8 has one element of order two and no Klein four subgroup
    ((∀ x : Q, orderOf x = 2 ↔ x = QuaternionGroup.a 2) ∧
      (∀ H : Subgroup Q, ¬ IsKleinFour H) ∧
      (∀ H : Subgroup Q, ¬ Nonempty (H ≃* Group.Abelianization Q))) ∧
    (¬ ∀ (G : Type) [Group G], ∃ H : Subgroup G, Nonempty (H ≃* Group.Abelianization G)) ∧
    -- smallest
    (Nat.card Q = 8 ∧ ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 7 →
      ∃ H : Subgroup G, Nonempty (H ≃* Group.Abelianization G)) ∧
    -- D4
    ((∃ H : Subgroup D, (∀ g, g ∈ H ↔
          g = 1 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 2) ∧
        IsKleinFour H ∧ Nonempty (H ≃* Group.Abelianization D)) ∧
      commutator D = zpowers (DihedralGroup.r 2) ∧
      (∀ H : Subgroup D, Nat.card H = 4 → DihedralGroup.r 2 ∈ H) ∧
      (∀ H : Subgroup D, ¬ Function.Bijective
        ((Group.Abelianization.of : D →* Group.Abelianization D).comp H.subtype)) ∧
      (¬ ∃ s : Group.Abelianization D →* D, (Group.Abelianization.of : D →* Group.Abelianization D).comp s
        = MonoidHom.id _)) := by
  intro Q D
  -- the quaternion group
  have cQ : Nat.card Q = 8 := by
    change Nat.card (QuaternionGroup 2) = 8
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have invQ : ∀ x : Q, orderOf x = 2 ↔ x = QuaternionGroup.a 2 := by
    intro x
    rw [orderOf_eq_prime_iff]
    revert x
    change ∀ x : QuaternionGroup 2, (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = QuaternionGroup.a 2
    decide
  have noK : ∀ (H : Subgroup Q), (∀ h : H, h ^ 2 = 1) → Nat.card H ≤ 2 := by
    intro H hH
    have sub : (H : Set Q) ⊆ {1, QuaternionGroup.a 2} := by
      intro x hx
      by_cases h1 : x = 1
      · exact Or.inl h1
      refine Or.inr ((invQ x).1 (orderOf_eq_prime ?_ h1))
      have := congrArg Subtype.val (hH ⟨x, hx⟩)
      simpa using this
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [← Nat.card_coe_set_eq] at this
    exact this.trans (Set.ncard_insert_le _ _ |>.trans (by rw [Set.ncard_singleton]))
  -- the commutator subgroup of Q8
  have comQ : commutator Q = zpowers (QuaternionGroup.a 2 : Q) := by
    have nrm : (zpowers (QuaternionGroup.a 2 : Q)).Normal := by
      have hc : (QuaternionGroup.a 2 : Q) ∈ center Q := by
        rw [mem_center_iff]
        change ∀ g : QuaternionGroup 2, g * QuaternionGroup.a 2 = QuaternionGroup.a 2 * g
        decide
      refine ⟨fun n hn g => ?_⟩
      have : n ∈ center Q := (zpowers_le.2 hc) hn
      rw [mem_center_iff.1 this g, mul_inv_cancel_right]
      exact hn
    have key : ∀ x y : Q, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = QuaternionGroup.a 2 := by
      change ∀ x y : QuaternionGroup 2, x * y * x⁻¹ * y⁻¹ = 1 ∨
        x * y * x⁻¹ * y⁻¹ = QuaternionGroup.a 2
      decide
    apply le_antisymm
    · rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      rcases key x y with h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers _
    · rw [zpowers_le]
      have : ⁅(QuaternionGroup.a 1 : Q), (QuaternionGroup.xa 0 : Q)⁆ = QuaternionGroup.a 2 := by
        change (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 *
          (QuaternionGroup.a 1)⁻¹ * (QuaternionGroup.xa 0)⁻¹ = QuaternionGroup.a 2
        decide
      rw [← this, commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  have cA : Nat.card (Group.Abelianization Q) = 4 := by
    have e1 := card_eq_card_quotient_mul_card_subgroup (commutator Q)
    change Nat.card Q = Nat.card (Group.Abelianization Q) * _ at e1
    have e2 : Nat.card (commutator Q) = 2 := by
      rw [comQ, Nat.card_zpowers]
      exact (invQ _).2 rfl
    rw [cQ, e2] at e1
    omega
  have sqA : ∀ a : Group.Abelianization Q, a ^ 2 = 1 := by
    intro a
    obtain ⟨x, rfl⟩ : ∃ x : Q, Group.Abelianization.of x = a := Quotient.exists_rep a
    rw [← map_pow]
    have : x ^ 2 ∈ commutator Q := by
      rw [comQ]
      have key : ∀ x : Q, x ^ 2 = 1 ∨ x ^ 2 = QuaternionGroup.a 2 := by
        change ∀ x : QuaternionGroup 2, x ^ 2 = 1 ∨ x ^ 2 = QuaternionGroup.a 2
        decide
      rcases key x with h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers _
    exact (QuotientGroup.eq_one_iff _).2 this
  have : Finite (Group.Abelianization Q) := Nat.finite_of_card_ne_zero (by omega)
  have kA : IsKleinFour (Group.Abelianization Q) := by
    refine ⟨cA, ?_⟩
    have : Nontrivial (Group.Abelianization Q) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    exact Monoid.exponent_eq_prime_iff Nat.prime_two |>.2 fun a ha => orderOf_eq_prime (sqA a) ha
  have three : Nat.card {a : Group.Abelianization Q // orderOf a = 2} = 3 := by
    have e : {a : Group.Abelianization Q | orderOf a = 2} = {1}ᶜ := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_singleton_iff,
        orderOf_eq_prime_iff]
      exact ⟨fun h => h.2, fun h => ⟨sqA a, h⟩⟩
    change Nat.card ({a : Group.Abelianization Q | orderOf a = 2} : Set _) = 3
    rw [Nat.card_coe_set_eq, e]
    have := Set.ncard_add_ncard_compl ({1} : Set (Group.Abelianization Q))
    rw [Set.ncard_singleton, cA] at this
    omega
  have noIso : ∀ H : Subgroup Q, ¬ Nonempty (H ≃* Group.Abelianization Q) := by
    rintro H ⟨e⟩
    have h1 := noK H fun h => e.injective (by rw [map_pow, map_one]; exact sqA _)
    rw [Nat.card_congr e.toEquiv, cA] at h1
    omega
  have noKlein : ∀ H : Subgroup Q, ¬ IsKleinFour H := by
    intro H hK
    have h1 := noK H fun h => by
      have := Monoid.pow_exponent_eq_one h
      rwa [hK.exponent_two] at this
    rw [hK.card_four] at h1
    omega
  -- the dihedral group of order eight
  have cD : Nat.card D = 8 := by
    change Nat.card (DihedralGroup 4) = 8
    rw [DihedralGroup.nat_card]
  have comD : commutator D = zpowers (DihedralGroup.r 2 : D) := by
    have nrm : (zpowers (DihedralGroup.r 2 : D)).Normal := by
      have hc : (DihedralGroup.r 2 : D) ∈ center D := by
        rw [mem_center_iff]
        change ∀ g : DihedralGroup 4, g * DihedralGroup.r 2 = DihedralGroup.r 2 * g
        decide
      refine ⟨fun n hn g => ?_⟩
      have : n ∈ center D := (zpowers_le.2 hc) hn
      rw [mem_center_iff.1 this g, mul_inv_cancel_right]
      exact hn
    have key : ∀ x y : D, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = DihedralGroup.r 2 := by
      change ∀ x y : DihedralGroup 4, x * y * x⁻¹ * y⁻¹ = 1 ∨
        x * y * x⁻¹ * y⁻¹ = DihedralGroup.r 2
      decide
    apply le_antisymm
    · rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      rcases key x y with h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers _
    · rw [zpowers_le]
      have : ⁅(DihedralGroup.r 1 : D), (DihedralGroup.sr 0 : D)⁆ = DihedralGroup.r 2 := by
        change (DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 *
          (DihedralGroup.r 1)⁻¹ * (DihedralGroup.sr 0)⁻¹ = DihedralGroup.r 2
        decide
      rw [← this, commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
  have ordr : orderOf (DihedralGroup.r 2 : D) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · change (DihedralGroup.r 2 : DihedralGroup 4) ^ 2 = 1
      decide
    · change (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1
      decide
  have cAD : Nat.card (Group.Abelianization D) = 4 := by
    have e1 := card_eq_card_quotient_mul_card_subgroup (commutator D)
    change Nat.card D = Nat.card (Group.Abelianization D) * _ at e1
    rw [cD, comD, Nat.card_zpowers, ordr] at e1
    omega
  have has : ∀ H : Subgroup D, Nat.card H = 4 → DihedralGroup.r 2 ∈ H := by
    intro H hH
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [hH, cD] at this
      omega
    have := sq_mem_of_index_two hi (DihedralGroup.r 1 : D)
    have e : (DihedralGroup.r 1 : D) ^ 2 = DihedralGroup.r 2 := by
      change (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 = DihedralGroup.r 2
      decide
    rwa [e] at this
  have nobij : ∀ H : Subgroup D, ¬ Function.Bijective
      ((Group.Abelianization.of : D →* Group.Abelianization D).comp H.subtype) := by
    intro H hb
    have hH : Nat.card H = 4 := (Nat.card_congr (Equiv.ofBijective _ hb)).trans cAD
    have mem := has H hH
    have h1 : Group.Abelianization.of (DihedralGroup.r 2 : D) = 1 := by
      apply (QuotientGroup.eq_one_iff _).2
      rw [comD]
      exact mem_zpowers _
    have : (⟨_, mem⟩ : H) = 1 := hb.1 (by simpa using h1)
    have := congrArg Subtype.val this
    have ne : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1 := by decide
    exact ne this
  have noSec : ¬ ∃ s : Group.Abelianization D →* D,
      (Group.Abelianization.of : D →* Group.Abelianization D).comp s = MonoidHom.id _ := by
    rintro ⟨s, hs⟩
    have left : ∀ a, Group.Abelianization.of (s a) = a := fun a => DFunLike.congr_fun hs a
    refine nobij s.range ⟨?_, ?_⟩
    · rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩ h
      change Group.Abelianization.of (s a) = Group.Abelianization.of (s b) at h
      rw [left, left] at h
      subst h
      rfl
    · intro a
      exact ⟨⟨s a, a, rfl⟩, left a⟩
  have klein : ∃ H : Subgroup D, (∀ g, g ∈ H ↔
        g = 1 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 2) ∧
      IsKleinFour H ∧ Nonempty (H ≃* Group.Abelianization D) := by
    let S : Finset (DihedralGroup 4) :=
      {1, DihedralGroup.sr 0, DihedralGroup.r 2, DihedralGroup.sr 2}
    have closed : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by decide
    have invc : ∀ a ∈ S, a⁻¹ ∈ S := by decide
    let H : Subgroup D :=
      { carrier := (S : Set (DihedralGroup 4))
        mul_mem' := fun ha hb => closed _ ha _ hb
        one_mem' := by change (1 : DihedralGroup 4) ∈ S; decide
        inv_mem' := fun ha => invc _ ha }
    have mem : ∀ g : D, g ∈ H ↔
        g = 1 ∨ g = DihedralGroup.sr 0 ∨ g = DihedralGroup.r 2 ∨ g = DihedralGroup.sr 2 := by
      intro g
      change g ∈ S ↔ _
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have cH : Nat.card H = 4 := by
      change Nat.card ((S : Set (DihedralGroup 4)) : Set _) = 4
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      decide
    have sqH : ∀ h : H, h ^ 2 = 1 := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      have key : ∀ a ∈ S, a ^ 2 = 1 := by decide
      exact key x hx
    have kH : IsKleinFour H := by
      refine ⟨cH, ?_⟩
      have : Finite H := Nat.finite_of_card_ne_zero (by omega)
      have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exact Monoid.exponent_eq_prime_iff Nat.prime_two |>.2 fun a ha => orderOf_eq_prime (sqH a) ha
    have kD : IsKleinFour (Group.Abelianization D) := by
      refine ⟨cAD, ?_⟩
      have : Finite (Group.Abelianization D) := Nat.finite_of_card_ne_zero (by omega)
      have : Nontrivial (Group.Abelianization D) := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      refine Monoid.exponent_eq_prime_iff Nat.prime_two |>.2 fun a ha => orderOf_eq_prime ?_ ha
      obtain ⟨x, rfl⟩ : ∃ x : D, Group.Abelianization.of x = a := Quotient.exists_rep a
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).2
      rw [comD]
      have key : ∀ x : D, x ^ 2 = 1 ∨ x ^ 2 = DihedralGroup.r 2 := by
        change ∀ x : DihedralGroup 4, x ^ 2 = 1 ∨ x ^ 2 = DihedralGroup.r 2
        decide
      rcases key x with h | h <;> rw [h]
      · exact one_mem _
      · exact mem_zpowers _
    exact ⟨H, mem, kH, IsKleinFour.nonempty_mulEquiv⟩
  refine ⟨⟨kA, three⟩, ⟨invQ, noKlein, noIso⟩, ?_,
    ⟨cQ, fun G _ _ h => subgroup_iso_abelianization_small G h⟩, klein, comD, has, nobij, noSec⟩
  intro h
  obtain ⟨H, hH⟩ := h (QuaternionGroup 2)
  exact noIso H hH

/-! ### Associativity on generators -/

/-- x.grp.free.words-and-relations.12.solution -/
theorem associative_from_generators {M : Type*} [Mul M] (T : Set M)
    (gen : ∀ S : Set M, T ⊆ S → (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S = Set.univ)
    (assoc : ∀ s ∈ T, ∀ x y : M, (s * x) * y = s * (x * y)) :
    let L : Set M := {s | ∀ x y : M, (s * x) * y = s * (x * y)}
    (∀ s ∈ L, ∀ t ∈ L, ∀ x y : M,
        ((s * t) * x) * y = (s * (t * x)) * y ∧
        (s * (t * x)) * y = s * ((t * x) * y) ∧
        s * ((t * x) * y) = s * (t * (x * y)) ∧
        s * (t * (x * y)) = (s * t) * (x * y)) ∧
    (∀ s ∈ L, ∀ t ∈ L, s * t ∈ L) ∧ L = Set.univ ∧
    (∀ z x y : M, (z * x) * y = z * (x * y)) := by
  intro L
  have chain : ∀ s ∈ L, ∀ t ∈ L, ∀ x y : M,
      ((s * t) * x) * y = (s * (t * x)) * y ∧
      (s * (t * x)) * y = s * ((t * x) * y) ∧
      s * ((t * x) * y) = s * (t * (x * y)) ∧
      s * (t * (x * y)) = (s * t) * (x * y) := by
    intro s hs t ht x y
    exact ⟨congrArg (· * y) (hs t x), hs (t * x) y, congrArg (s * ·) (ht x y),
      (hs t (x * y)).symm⟩
  have closed : ∀ s ∈ L, ∀ t ∈ L, s * t ∈ L := by
    intro s hs t ht x y
    obtain ⟨h1, h2, h3, h4⟩ := chain s hs t ht x y
    exact h1.trans (h2.trans (h3.trans h4))
  have all : L = Set.univ := gen L assoc closed
  refine ⟨chain, closed, all, fun z x y => ?_⟩
  have : z ∈ L := all ▸ Set.mem_univ z
  exact this x y

/-! ### A factorisation need not pass to a subgroup -/

/-- Every element is a product of an element of `H` and an element of `K`. -/
def Factorises {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∀ g : G, ∃ h ∈ H, ∃ k ∈ K, g = h * k

/-- The claim of the refuted atom, for one group. -/
def PassesDown (G : Type*) [Group G] : Prop :=
  ∀ H K : Subgroup G, Factorises H K → ∀ L : Subgroup G,
    (L : Set G) = ((H ⊓ L : Subgroup G) : Set G) * ((K ⊓ L : Subgroup G) : Set G)

theorem passesDown_of {G : Type*} [Group G]
    (h : ∀ H K : Subgroup G, Factorises H K → H = ⊤ ∨ K = ⊤) : PassesDown G := by
  intro H K hf L
  apply Set.Subset.antisymm
  · intro l hl
    rcases h H K hf with rfl | rfl
    · exact Set.mem_mul.2 ⟨l, ⟨mem_top _, hl⟩, 1, one_mem _, mul_one _⟩
    · exact Set.mem_mul.2 ⟨1, one_mem _, l, ⟨mem_top _, hl⟩, one_mul _⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem ha.2 hb.2

theorem passesDown_of_card_le_three (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 3) :
    PassesDown G := by
  apply passesDown_of
  intro H K hf
  have hpos : 0 < Nat.card G := Nat.card_pos
  have two : ∀ J : Subgroup G, J = ⊥ ∨ J = ⊤ := by
    intro J
    have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
    rcases cases with e | e | e
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 e).1
      exact Or.inl (Subsingleton.elim _ _)
    · have : Fact (Nat.card G).Prime := ⟨e ▸ Nat.prime_two⟩
      exact J.eq_bot_or_eq_top_of_prime_card
    · have : Fact (Nat.card G).Prime := ⟨e ▸ Nat.prime_three⟩
      exact J.eq_bot_or_eq_top_of_prime_card
  rcases two H with rfl | hH
  · refine Or.inr (eq_top_iff.2 fun g _ => ?_)
    obtain ⟨a, ha, b, hb, rfl⟩ := hf g
    rw [mem_bot.1 ha, one_mul]
    exact hb
  · exact Or.inl hH

theorem passesDown_of_cyclic_four (G : Type*) [Group G] [IsCyclic G] (h : Nat.card G = 4) :
    PassesDown G := by
  apply passesDown_of
  intro H K hf
  letI := IsCyclic.commGroup (α := G)
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  by_contra hc
  rw [not_or] at hc
  have sq : ∀ J : Subgroup G, J ≠ ⊤ → ∀ x ∈ J, x ^ 2 = 1 := by
    intro J hJ x hx
    have hd : Nat.card J ∣ 2 ^ 2 := by
      have := J.card_subgroup_dvd_card
      rwa [h] at this
    obtain ⟨a, ha, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have a2 : a ≠ 2 := by
      rintro rfl
      exact hJ (eq_top_of_card_eq _ (by rw [e, h]; norm_num))
    have hd2 : Nat.card J ∣ 2 := by
      rw [e]
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl <;> norm_num
    have : orderOf (⟨x, hx⟩ : J) ∣ 2 := (_root_.orderOf_dvd_natCard _).trans hd2
    have := orderOf_dvd_iff_pow_eq_one.1 this
    simpa using congrArg Subtype.val this
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  obtain ⟨a, ha, b, hb, e⟩ := hf g
  have : g ^ 2 = 1 := by
    rw [e, mul_pow, sq H hc.1 a ha, sq K hc.2 b hb, one_mul]
  have := orderOf_dvd_of_pow_eq_one this
  rw [hg, h] at this
  omega

/-- tech.apply-dedekind-modular-law.false-factorisation-passes-to-every-subgroup.witness -/
theorem factorisation_does_not_pass_down :
    let V := Multiplicative (ZMod 2 × ZMod 2)
    let a : V := Multiplicative.ofAdd (1, 0)
    let b : V := Multiplicative.ofAdd (0, 1)
    let H := zpowers a
    let K := zpowers b
    let L := zpowers (a * b)
    Nat.card V = 4 ∧ Factorises H K ∧ H.Normal ∧ K.Normal ∧ L.Normal ∧
    ((H ⊓ L : Subgroup V) : Set V) * ((K ⊓ L : Subgroup V) : Set V) = {1} ∧ L ≠ ⊥ ∧
    ¬ PassesDown V ∧
    (¬ ∀ (G : Type) [Group G], PassesDown G) ∧
    -- smallest
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → PassesDown G) ∧
    (∀ (G : Type) [Group G] [IsCyclic G], Nat.card G = 4 → PassesDown G) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 4 → ¬ PassesDown G → Nonempty (G ≃* V)) ∧
    -- the step that breaks
    a ∉ L ∧ b ∉ L ∧ a * b ∈ L ∧
    L ⊓ (H ⊔ K) ≠ (L ⊓ H) ⊔ (L ⊓ K) ∧
    (∀ (G : Type) [Group G] (H K L : Subgroup G), Factorises H K → H ≤ L →
      (L : Set G) = (H : Set G) * ((K ⊓ L : Subgroup G) : Set G)) := by
  intro V a b H K L
  have cV : Nat.card V = 4 := by
    change Nat.card (ZMod 2 × ZMod 2) = 4
    simp
  have sq : ∀ x : V, x ^ 2 = 1 := by
    change ∀ x : Multiplicative (ZMod 2 × ZMod 2), x ^ 2 = 1
    decide
  have mz : ∀ x y : V, x ∈ zpowers y → x = 1 ∨ x = y := by
    intro x y hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    have y2 : y ^ (2 : ℤ) = 1 := by exact_mod_cast sq y
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [zpow_mul, y2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, y2, one_zpow, one_mul, zpow_one]
  have ha1 : a ≠ 1 := by
    change Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ≠ 1
    decide
  have hb1 : b ≠ 1 := by
    change Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ≠ 1
    decide
  have hab1 : a * b ≠ 1 := by
    change Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (0, 1) ≠ 1
    decide
  have haab : a ≠ a * b := fun e => hb1 (by
    have := congrArg (a⁻¹ * ·) e
    simpa using this.symm)
  have hbab : b ≠ a * b := fun e => ha1 (by
    have := congrArg (· * b⁻¹) e
    simpa using this.symm)
  have naL : a ∉ L := fun h => (mz _ _ h).elim ha1 haab
  have nbL : b ∉ L := fun h => (mz _ _ h).elim hb1 hbab
  have abL : a * b ∈ L := mem_zpowers _
  have fac : Factorises H K := by
    intro g
    have key : ∀ g : V, g = 1 ∨ g = a ∨ g = b ∨ g = a * b := by
      change ∀ g : Multiplicative (ZMod 2 × ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd (1, 0) ∨
        g = Multiplicative.ofAdd (0, 1) ∨
        g = Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)
      decide
    rcases key g with h | h | h | h
    · exact ⟨1, one_mem _, 1, one_mem _, by rw [h, one_mul]⟩
    · exact ⟨a, mem_zpowers _, 1, one_mem _, by rw [h, mul_one]⟩
    · exact ⟨1, one_mem _, b, mem_zpowers _, by rw [h, one_mul]⟩
    · exact ⟨a, mem_zpowers _, b, mem_zpowers _, h⟩
  have bot : ∀ y : V, y ∉ L → zpowers y ⊓ L = ⊥ := by
    intro y hy
    rw [eq_bot_iff]
    intro x hx
    rcases mz x y hx.1 with h | h
    · exact mem_bot.2 h
    · exact absurd (h ▸ hx.2) hy
  have prod : ((H ⊓ L : Subgroup V) : Set V) * ((K ⊓ L : Subgroup V) : Set V) = {1} := by
    change ((zpowers a ⊓ L : Subgroup V) : Set V) * ((zpowers b ⊓ L : Subgroup V) : Set V) = {1}
    rw [bot a naL, bot b nbL, coe_bot, Set.singleton_mul_singleton, one_mul]
  have Lne : L ≠ ⊥ := fun h => hab1 (mem_bot.1 (h ▸ abL))
  have nPD : ¬ PassesDown V := by
    intro h
    have e := h H K fac L
    rw [prod] at e
    have : a * b ∈ (L : Set V) := abL
    rw [e] at this
    exact hab1 this
  have abel : ∀ J : Subgroup V, J.Normal := by
    intro J
    exact ⟨fun n hn g => by rwa [mul_comm g, mul_inv_cancel_right]⟩
  have lat : L ⊓ (H ⊔ K) ≠ (L ⊓ H) ⊔ (L ⊓ K) := by
    have top : H ⊔ K = ⊤ := by
      refine eq_top_iff.2 fun g _ => ?_
      obtain ⟨x, hx, y, hy, rfl⟩ := fac g
      exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
    have h1 : L ⊓ H = ⊥ := (inf_comm _ _).trans (bot a naL)
    have h2 : L ⊓ K = ⊥ := (inf_comm _ _).trans (bot b nbL)
    rw [top, inf_top_eq, h1, h2, sup_idem]
    exact Lne
  refine ⟨cV, fac, abel _, abel _, abel _, prod, Lne, nPD, fun h => nPD (h V),
    fun G _ _ h => passesDown_of_card_le_three G h,
    fun G _ _ h => passesDown_of_cyclic_four G h, ?_, naL, nbL, abL, lat, ?_⟩
  · intro G _ _ h4 hn
    have e4 : Nat.card G = 4 := by
      by_contra h
      exact hn (passesDown_of_card_le_three G (by omega))
    have nc : ¬ IsCyclic G := fun _ => hn (passesDown_of_cyclic_four G e4)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have kG : IsKleinFour G := by
      refine ⟨e4, ?_⟩
      refine Monoid.exponent_eq_prime_iff Nat.prime_two |>.2 fun x hx => ?_
      have hd : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [e4] at this
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      have k0 : k ≠ 0 := by
        rintro rfl
        exact hx (orderOf_eq_one_iff.1 e)
      have k2 : k ≠ 2 := by
        rintro rfl
        exact nc (isCyclic_of_orderOf_eq_card x (by rw [e, e4]; norm_num))
      have : k = 1 := by omega
      rw [e, this, pow_one]
    have kV : IsKleinFour V := by
      refine ⟨cV, ?_⟩
      have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.1 (by omega)
      exact Monoid.exponent_eq_prime_iff Nat.prime_two |>.2 fun x hx => orderOf_eq_prime (sq x) hx
    exact IsKleinFour.nonempty_mulEquiv
  · intro G _ H K L hf hHL
    apply Set.Subset.antisymm
    · intro l hl
      obtain ⟨x, hx, y, hy, e⟩ := hf l
      have hyL : y ∈ L := by
        have : x⁻¹ * l ∈ L := mul_mem (inv_mem (hHL hx)) hl
        rwa [e, inv_mul_cancel_left] at this
      exact Set.mem_mul.2 ⟨x, hx, y, ⟨hy, hyL⟩, e.symm⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      exact mul_mem (hHL hx) hy.2

end Arche.Lessons.Sol.First.B03
