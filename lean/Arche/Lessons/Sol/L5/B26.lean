import Mathlib
import Arche.Lessons.Catalogue.Sylow.OrderThirty
import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd

/-!
Witnesses of false claims about Sylow subgroups.
-/

namespace Arche.Lessons.Sol.L5.B26

open Subgroup
open scoped Nat

/-! ### Helpers -/

/-- When a Sylow `p`-subgroup has order `p`, the elements of order `p` number `n_p (p - 1)`. -/
lemma card_order_eq {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    Nat.card {x : G // orderOf x = p} = Nat.card (Sylow p G) * (p - 1) := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Sylow p G)
  have hp : p.Prime := Fact.out
  have key : ∀ x : {x : G // orderOf x = p}, ∃ P : Sylow p G, (P : Subgroup G) = zpowers x.1 := by
    intro x
    have hx : IsPGroup p (zpowers x.1) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, x.2, pow_one])
    obtain ⟨P, hP⟩ := hx.exists_le_sylow
    refine ⟨P, (Subgroup.eq_of_le_of_card_ge hP ?_).symm⟩
    rw [h P, Nat.card_zpowers, x.2]
  choose f hf using key
  have fib : ∀ P : Sylow p G, (Finset.univ.filter fun x => f x = P).card = p - 1 := by
    intro P
    have e : (Finset.univ.filter fun x => f x = P).map (Function.Embedding.subtype _)
        = ((P : Subgroup G) : Set G).toFinset.erase 1 := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.subtype_apply, Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun h1 => ?_, ?_⟩
        · have := x.2
          rw [h1, orderOf_one] at this
          exact hp.one_lt.ne this
        · rw [← hx, hf x]
          exact mem_zpowers _
      · rintro ⟨h1, hy⟩
        have ho : orderOf y = p := by
          have d : orderOf y ∣ p := by
            have := orderOf_dvd_natCard (⟨y, hy⟩ : (P : Subgroup G))
            rwa [h P, Subgroup.orderOf_mk] at this
          rcases (Nat.dvd_prime hp).1 d with d | d
          · exact absurd (orderOf_eq_one_iff.1 d) h1
          · exact d
        refine ⟨⟨y, ho⟩, ?_, rfl⟩
        apply Sylow.ext
        rw [hf]
        refine Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hy) ?_
        rw [h P, Nat.card_zpowers, ho]
    have := congrArg Finset.card e
    rw [Finset.card_map, Finset.card_erase_of_mem (by simp), Set.toFinset_card] at this
    rw [this, ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (h P)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Finset.sum_congr rfl (fun P _ => fib P), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A decidable count of the elements of a given order. -/
lemma card_orderOf {G : Type*} [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (hk : 0 < k) :
    Nat.card {x : G // orderOf x = k} =
      (Finset.univ.filter fun x : G => x ^ k = 1 ∧ ∀ m < k, 0 < m → x ^ m ≠ 1).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext x
  simp [orderOf_eq_iff hk]

lemma sylow_card_prime {G : Type*} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
    (hG : Nat.card G = p * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card (P : Subgroup G) = p := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.ne_zero hm0, add_apply,
    hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hm, add_zero, pow_one]

/-- `n_p` for a group of order `p m` with `p ∤ m`, from a count of elements of order `p`. -/
lemma card_sylow_of_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p m c : ℕ}
    [Fact p.Prime] (hG : Nat.card G = p * m) (hm : ¬ p ∣ m)
    (hc : (Finset.univ.filter fun x : G => x ^ p = 1 ∧ ∀ i < p, 0 < i → x ^ i ≠ 1).card
      = c * (p - 1)) : Nat.card (Sylow p G) = c := by
  have hp : p.Prime := Fact.out
  have h := card_order_eq (G := G) (p := p) (sylow_card_prime hG hm)
  rw [card_orderOf p hp.pos, hc] at h
  exact (Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) h).symm

lemma not_normal_of_card_ne_one {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (h : Nat.card (Sylow p G) ≠ 1) (P : Sylow p G) : ¬ (P : Subgroup G).Normal := by
  intro hn
  have := Sylow.unique_of_normal P hn
  exact h Nat.card_unique

/-! ### Every allowed count occurs -/

open Arche.Lessons.Catalogue.Sylow in
lemma order30 (G : Type*) [Group G] (hG : Nat.card G = 30) :
    Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 := by
  have h := OrderThirty.byCounting G hG
  exact ⟨h.1, h.2.1⟩

lemma two30 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {c : ℕ} (hG : Nat.card G = 30)
    (hc : (Finset.univ.filter fun x : G => x ^ 2 = 1 ∧ ∀ i < 2, 0 < i → x ^ i ≠ 1).card = c) :
    Nat.card (Sylow 2 G) = c ∧ Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 := by
  have := Fact.mk Nat.prime_two
  exact ⟨card_sylow_of_count (m := 15) hG (by decide) (by rw [hc]; omega), order30 G hG⟩

/-- The triple `(n_2, n_3, n_5)`. -/
noncomputable def counts (G : Type) [Group G] : ℕ × ℕ × ℕ :=
  (Nat.card (Sylow 2 G), Nat.card (Sylow 3 G), Nat.card (Sylow 5 G))

/-- Atom: `grp.sylow.false-every-allowed-count-occurs.witness`. -/
theorem every_allowed_count_occurs_false :
    (6 ∣ 6 ∧ 6 % 5 = 1) ∧
    (∀ (G : Type) [Group G], Nat.card G = 30 →
      Nat.card (Sylow 5 G) ≠ 6 ∧ Nat.card (Sylow 3 G) ≠ 10) ∧
    (¬ ∀ p n m k : ℕ, p.Prime → ¬ p ∣ m → k ∣ m → k % p = 1 →
      ∃ (G : Type) (_ : Group G), Nat.card G = p ^ n * m ∧ Nat.card (Sylow p G) = k) ∧
    (∀ G : Type, [Group G] → [Fintype G] → Nat.card G = 30 →
      Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1) ∧
    (counts (Multiplicative (ZMod 30)) = (1, 1, 1) ∧
      counts (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = (3, 1, 1) ∧
      counts (DihedralGroup 5 × Multiplicative (ZMod 3)) = (5, 1, 1) ∧
      counts (DihedralGroup 15) = (15, 1, 1)) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · intro G _ hG
    have h := order30 G hG
    omega
  · intro h
    obtain ⟨G, _, hG, h6⟩ := h 5 1 6 6 (by norm_num) (by decide) dvd_rfl (by decide)
    have := (order30 G (by simpa using hG)).2
    omega
  · intro G _ _ hG
    exact order30 G hG
  · have a := two30 (G := Multiplicative (ZMod 30)) (c := 1) (by simp) (by decide +kernel)
    have b := two30 (G := Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) (c := 3)
      (by simp [Fintype.card_perm]; rfl) (by decide +kernel)
    have c := two30 (G := DihedralGroup 5 × Multiplicative (ZMod 3)) (c := 5)
      (by rw [Nat.card_prod, DihedralGroup.nat_card]; simp) (by decide +kernel)
    have d := two30 (G := DihedralGroup 15) (c := 15) DihedralGroup.nat_card
      (by decide +kernel)
    simp only [counts, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, c.1, c.2.1, c.2.2, d.1, d.2.1, d.2.2,
      and_self]

/-! ### Every Sylow subgroup of a group of order pqr is normal -/

/-- The maps `x ↦ a x + b` modulo `7` with `a ≠ 0`. -/
def Aff := (ZMod 7)ˣ × ZMod 7

namespace Aff

instance : DecidableEq Aff := inferInstanceAs (DecidableEq ((ZMod 7)ˣ × ZMod 7))
instance : Fintype Aff := inferInstanceAs (Fintype ((ZMod 7)ˣ × ZMod 7))

instance : Group Aff where
  mul g h := (g.1 * h.1, (g.1 : ZMod 7) * h.2 + g.2)
  one := (1, 0)
  inv g := (g.1⁻¹, -(((g.1⁻¹ : (ZMod 7)ˣ) : ZMod 7) * g.2))
  mul_assoc a b c := by
    refine Prod.ext (mul_assoc a.1 b.1 c.1) ?_
    change ((a.1 * b.1 : (ZMod 7)ˣ) : ZMod 7) * c.2 + ((a.1 : ZMod 7) * b.2 + a.2)
      = (a.1 : ZMod 7) * ((b.1 : ZMod 7) * c.2 + b.2) + a.2
    push_cast; ring
  one_mul a := by
    refine Prod.ext (one_mul a.1) ?_
    change ((1 : (ZMod 7)ˣ) : ZMod 7) * a.2 + 0 = a.2
    simp
  mul_one a := by
    refine Prod.ext (mul_one a.1) ?_
    change (a.1 : ZMod 7) * 0 + a.2 = a.2
    simp
  inv_mul_cancel a := by
    refine Prod.ext (inv_mul_cancel a.1) ?_
    change ((a.1⁻¹ : (ZMod 7)ˣ) : ZMod 7) * a.2
      + -(((a.1⁻¹ : (ZMod 7)ˣ) : ZMod 7) * a.2) = 0
    ring

def app (g : Aff) (x : ZMod 7) : ZMod 7 := (g.1 : ZMod 7) * x + g.2

lemma app_mul (g h : Aff) (x : ZMod 7) : app (g * h) x = app g (app h x) := by
  change ((g.1 * h.1 : (ZMod 7)ˣ) : ZMod 7) * x + ((g.1 : ZMod 7) * h.2 + g.2)
    = (g.1 : ZMod 7) * ((h.1 : ZMod 7) * x + h.2) + g.2
  push_cast; ring

lemma card : Nat.card Aff = 42 := by
  rw [Nat.card_eq_fintype_card]; decide

end Aff

/-- Atom: `grp.sylow.false-every-sylow-of-pqr-normal.witness`. -/
theorem every_sylow_of_pqr_normal_false :
    -- the smallest prime
    (Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = 30 ∧
      Nat.card (Sylow 2 (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5))) = 3 ∧
      Nat.card (DihedralGroup 15) = 30 ∧ Nat.card (Sylow 2 (DihedralGroup 15)) = 15) ∧
    -- the middle prime
    (Nat.card Aff = 42 ∧ (∀ g h : Aff, (∀ x, g.app x = h.app x) → g = h) ∧
      (∀ g h : Aff, ∀ x, (g * h).app x = g.app (h.app x)) ∧
      (∀ g : Aff, orderOf g = 3 ↔ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4) ∧
      (∀ g : Aff, orderOf g = 3 → ∃! x, g.app x = x) ∧
      (∀ c : ZMod 7, ∃ H : Subgroup Aff, Nat.card H = 3 ∧ ∀ g : Aff, g ∈ H ↔
        g.app c = c ∧ ((g.1 : ZMod 7) = 1 ∨ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4)) ∧
      Nat.card (Sylow 3 Aff) = 7 ∧ Nat.card (Sylow 2 Aff) = 7 ∧
      Nat.card {g : Aff // orderOf g = 1} = 1 ∧ Nat.card {g : Aff // orderOf g = 2} = 7 ∧
      Nat.card {g : Aff // orderOf g = 3} = 14 ∧ Nat.card {g : Aff // orderOf g = 6} = 14 ∧
      Nat.card {g : Aff // orderOf g = 7} = 6) ∧
    -- 42 is the smallest witness at the middle prime
    ((∀ n < 42, (∃ p < 42, ∃ q < 42, ∃ r < 42, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
        n = p * q * r) → n = 30) ∧
      ∀ (G : Type) [Group G], Nat.card G = 30 → ∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧
    -- the claim is false
    ¬ (∀ (G : Type) [Group G] (p q r : ℕ), p.Prime → q.Prime → r.Prime → p < q → q < r →
        Nat.card G = p * q * r → ∀ s : ℕ, s.Prime → ∀ P : Sylow s G, (P : Subgroup G).Normal) := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  have h30 : Nat.card (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = 30 := by
    simp [Fintype.card_perm]; rfl
  have hD : Nat.card (DihedralGroup 15) = 30 := DihedralGroup.nat_card
  have h42 : Nat.card Aff = 2 * 21 := Aff.card
  have h42' : Nat.card Aff = 3 * 14 := Aff.card
  have c3 : Nat.card (Sylow 3 Aff) = 7 :=
    card_sylow_of_count h42' (by decide) (by decide +kernel)
  have c2 : Nat.card (Sylow 2 Aff) = 7 :=
    card_sylow_of_count h42 (by decide) (by decide +kernel)
  have ord3 : ∀ g : Aff, orderOf g = 3 ↔ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4 := by
    have d : ∀ g : Aff, (g ^ 3 = 1 ∧ g ^ 1 ≠ 1 ∧ g ^ 2 ≠ 1) ↔
        ((g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4) := by
      unfold Aff; decide +kernel
    intro g
    rw [← d g, orderOf_eq_iff (by norm_num)]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, b 1 (by norm_num) (by norm_num), b 2 (by norm_num) (by norm_num)⟩
    · rintro ⟨a, b, c⟩
      refine ⟨a, fun m hm hm0 => ?_⟩
      interval_cases m
      exacts [b, c]
  have d15 : Nat.card (Sylow 2 (DihedralGroup 15)) = 15 :=
    card_sylow_of_count (m := 15) hD (by decide) (by decide +kernel)
  refine ⟨⟨h30, ?_, hD, d15⟩, ⟨Aff.card, ?_, Aff.app_mul, ord3, ?_, ?_, c3, c2, ?_, ?_, ?_, ?_,
    ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · exact card_sylow_of_count (m := 15) h30 (by decide) (by decide +kernel)
  · unfold Aff Aff.app; decide +kernel
  · intro g hg
    have d : ∀ g : Aff, (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4 → ∃! x, g.app x = x := by
      unfold Aff Aff.app ExistsUnique; decide +kernel
    exact d g ((ord3 g).1 hg)
  · intro c
    let H : Subgroup Aff :=
      { carrier := {g | g.app c = c ∧
          ((g.1 : ZMod 7) = 1 ∨ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4)}
        one_mem' := by
          refine ⟨?_, Or.inl rfl⟩
          change (1 : ZMod 7) * c + 0 = c
          simp
        mul_mem' := by
          intro a b ha hb
          refine ⟨by rw [Aff.app_mul, hb.1, ha.1], ?_⟩
          have d : ∀ x y : ZMod 7, (x = 1 ∨ x = 2 ∨ x = 4) → (y = 1 ∨ y = 2 ∨ y = 4) →
              (x * y = 1 ∨ x * y = 2 ∨ x * y = 4) := by decide
          exact d _ _ ha.2 hb.2
        inv_mem' := by
          intro a ha
          refine ⟨?_, ?_⟩
          · have := Aff.app_mul a⁻¹ a c
            rw [inv_mul_cancel, ha.1] at this
            rw [← this]
            change (1 : ZMod 7) * c + 0 = c
            simp
          · have d : ∀ x : (ZMod 7)ˣ, ((x : ZMod 7) = 1 ∨ (x : ZMod 7) = 2 ∨ (x : ZMod 7) = 4) →
                (((x⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 ∨ ((x⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 2 ∨
                  ((x⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 4) := by decide +kernel
            exact d _ ha.2 }
    refine ⟨H, ?_, fun g => Iff.rfl⟩
    have d : ∀ c : ZMod 7, (Finset.univ.filter fun g : Aff => g.app c = c ∧
        ((g.1 : ZMod 7) = 1 ∨ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4)).card = 3 := by
      unfold Aff Aff.app; decide +kernel
    change Nat.card {g : Aff // g.app c = c ∧
      ((g.1 : ZMod 7) = 1 ∨ (g.1 : ZMod 7) = 2 ∨ (g.1 : ZMod 7) = 4)} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact d c
  · rw [card_orderOf 1 (by norm_num)]; decide +kernel
  · rw [card_orderOf 2 (by norm_num)]; decide +kernel
  · rw [card_orderOf 3 (by norm_num)]; decide +kernel
  · rw [card_orderOf 6 (by norm_num)]; decide +kernel
  · rw [card_orderOf 7 (by norm_num)]; decide +kernel
  · rintro n hn ⟨p, -, q, -, r, -, hp, hq, hr, hpq, hqr, rfl⟩
    have p2 := hp.two_le
    have q3 : 3 ≤ q := by omega
    have r5 : 5 ≤ r := by
      have h4 : r ≠ 4 := fun h => by rw [h] at hr; exact absurd hr (by decide)
      omega
    have e2 : p = 2 := by
      by_contra h
      have p3 : 3 ≤ p := by omega
      have q5 : 5 ≤ q := by
        have h4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
        omega
      have : 3 * 5 * 7 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul p3 q5) (by
          have h6 : r ≠ 6 := fun h => by rw [h] at hr; exact absurd hr (by decide)
          omega)
      omega
    subst e2
    have e3 : q = 3 := by
      by_contra h
      have q5 : 5 ≤ q := by
        have h4 : q ≠ 4 := fun h => by rw [h] at hq; exact absurd hq (by decide)
        omega
      have r7 : 7 ≤ r := by
        have h6 : r ≠ 6 := fun h => by rw [h] at hr; exact absurd hr (by decide)
        omega
      have : 2 * 5 * 7 ≤ 2 * q * r := Nat.mul_le_mul (Nat.mul_le_mul le_rfl q5) r7
      omega
    subst e3
    have r7 : r < 7 := by omega
    have h6 : r ≠ 6 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    omega
  · intro G _ hG P
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h1 := (order30 G hG).1
    have : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h1).1
    infer_instance
  · intro h
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 Aff))
    exact not_normal_of_card_ne_one (by rw [c3]; decide) P
      (h Aff 2 3 7 Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
        Aff.card 3 Nat.prime_three P)

/-! ### Every factorial test passed means simple -/

/-- `n = p ^ a * m` with `p ∤ m` passes the factorial test at `p`: some allowed value `k > 1`
of `n_p` has `n ∣ k!/2`, and `p ^ a ∣ (m - 1)!`. -/
def Passes (n p : ℕ) : Prop :=
  ∃ m ∈ n.divisors, ¬ p ∣ m ∧ (∃ a ∈ Finset.range (n + 1), n = p ^ a * m ∧ p ^ a ∣ (m - 1)!) ∧
    ∃ k ∈ m.divisors, 1 < k ∧ k % p = 1 ∧ n ∣ k ! / 2

instance (n p : ℕ) : Decidable (Passes n p) := by unfold Passes; infer_instance

def PassesAll (n : ℕ) : Prop := ∀ p < n + 1, p.Prime → p ∣ n → Passes n p

instance (n : ℕ) : Decidable (PassesAll n) := by unfold PassesAll; infer_instance

/-- `n` is `p ^ k` for some prime `p` and some `k ≥ 0`; so `1` counts. -/
def PrimePower (n : ℕ) : Prop := n = 1 ∨ IsPrimePow n

lemma not_simple_of_normal_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hn : (P : Subgroup G).Normal) (h1 : p ∣ Nat.card G)
    (h2 : Nat.card (P : Subgroup G) ≠ Nat.card G) : ¬ IsSimpleGroup G := by
  intro hs
  rcases hn.eq_bot_or_eq_top with h | h
  · exact P.ne_bot_of_dvd_card h1 h
  · exact h2 (by rw [h, card_top])

lemma no_simple_30 (G : Type*) [Group G] (hG : Nat.card G = 30) : ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fact.mk Nat.prime_five
  have h5 := (order30 G hG).2
  have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 h5).1
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 G))
  refine not_simple_of_normal_sylow P inferInstance (by rw [hG]; decide) ?_
  rw [sylow_card_prime (m := 6) hG (by decide) P, hG]; decide

lemma no_simple_56 (G : Type*) [Group G] (hG : Nat.card G = 56) : ¬ IsSimpleGroup G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_seven
  have h := (Arche.Lessons.Catalogue.Sylow.ForcedOrders.mersenne_order (G := G) (k := 3) (q := 7)
    (by norm_num) rfl Nat.prime_seven (by rw [hG]; norm_num)).2.2.1
  rcases h with ⟨P, hP⟩ | ⟨P, hP⟩
  · refine not_simple_of_normal_sylow P hP (by rw [hG]; decide) ?_
    rw [P.card_eq_multiplicity, hG]
    have : (56 : ℕ).factorization 2 = 3 := by
      rw [show (56 : ℕ) = 2 ^ 3 * 7 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 7)]
    rw [this]; norm_num
  · refine not_simple_of_normal_sylow P hP (by rw [hG]; decide) ?_
    rw [sylow_card_prime (m := 8) hG (by decide) P, hG]; decide

lemma no_simple_90 (G : Type*) [Group G] (hG : Nat.card G = 90) : ¬ IsSimpleGroup G := by
  have h := Arche.Lessons.Catalogue.Sylow.OrderTwiceOdd.by_normal_complement (G := G) (k := 45)
    hG (by decide)
  obtain ⟨_, _, _, _, hs⟩ := h
  exact hs (by norm_num)

/-- Atom: `grp.sylow.false-every-test-passed-means-simple.witness`. -/
theorem every_test_passed_means_simple_false :
    -- the three tests at 30
    ((5 ∣ 15 ∧ 5 % 2 = 1 ∧ 30 ∣ 5 ! / 2 ∧ 2 ∣ 14 !) ∧
      (10 ∣ 10 ∧ 10 % 3 = 1 ∧ 30 ∣ 10 ! / 2 ∧ 3 ∣ 9 !) ∧
      (6 ∣ 6 ∧ 6 % 5 = 1 ∧ 30 ∣ 6 ! / 2 ∧ 5 ∣ 5 !)) ∧
    (¬ PrimePower 30 ∧ PassesAll 30) ∧
    (∀ n < 30, 0 < n → ¬ PrimePower n → ¬ PassesAll n) ∧
    (∀ (G : Type) [Group G], Nat.card G = 30 → ¬ IsSimpleGroup G) ∧
    (∀ n < 100, 0 < n → ((¬ PrimePower n ∧ PassesAll n) ↔ n = 30 ∨ n = 56 ∨ n = 60 ∨ n = 90)) ∧
    (∀ (G : Type) [Group G], Nat.card G = 56 ∨ Nat.card G = 90 → ¬ IsSimpleGroup G) ∧
    (Nat.card (alternatingGroup (Fin 5)) = 60 ∧ IsSimpleGroup (alternatingGroup (Fin 5))) ∧
    ¬ (∀ n : ℕ, 0 < n → ¬ PrimePower n → PassesAll n →
        ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ IsSimpleGroup G) := by
  have pp : ∀ n < 100, 0 < n → (PrimePower n ↔
      n = 1 ∨ ∃ p ∈ Finset.range 100, ∃ k ∈ Finset.range 7, p.Prime ∧ 0 < k ∧ p ^ k = n) := by
    intro n hn _
    unfold PrimePower
    refine or_congr Iff.rfl ?_
    rw [isPrimePow_nat_iff]
    constructor
    · rintro ⟨p, k, hp, hk, h⟩
      have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have hk7 : k < 7 := by
        by_contra c
        have : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hp100 : p < 100 := lt_of_le_of_lt (Nat.le_self_pow hk.ne' p) (h ▸ hn)
      exact ⟨p, Finset.mem_range.2 hp100, k, Finset.mem_range.2 hk7, hp, hk, h⟩
    · rintro ⟨p, -, k, -, hp, hk, h⟩
      exact ⟨p, k, hp, hk, h⟩
  have main : ∀ n < 100, 0 < n →
      ((¬ (n = 1 ∨ ∃ p ∈ Finset.range 100, ∃ k ∈ Finset.range 7, p.Prime ∧ 0 < k ∧ p ^ k = n)
        ∧ PassesAll n) ↔ n = 30 ∨ n = 56 ∨ n = 60 ∨ n = 90) := by
    decide +kernel
  have main' : ∀ n < 100, 0 < n →
      ((¬ PrimePower n ∧ PassesAll n) ↔ n = 30 ∨ n = 56 ∨ n = 60 ∨ n = 90) := by
    intro n hn h0
    rw [pp n hn h0]
    exact main n hn h0
  have t30 := (main' 30 (by norm_num) (by norm_num)).2 (Or.inl rfl)
  refine ⟨by decide +kernel, t30, ?_, ?_, main', ?_, ⟨?_, alternatingGroup.isSimpleGroup (by simp)⟩, ?_⟩
  · intro n hn h0 h1 h2
    have := (main' n (by omega) h0).1 ⟨h1, h2⟩
    omega
  · intro G _ hG
    exact no_simple_30 G hG
  · rintro G _ (hG | hG)
    exacts [no_simple_56 G hG, no_simple_90 G hG]
  · rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  · intro h
    obtain ⟨G, _, hG, hs⟩ := h 30 (by norm_num) t30.1 t30.2
    exact no_simple_30 G hG hs

/-! ### The converse of the factorial test -/

/-- Atom: `grp.sylow.false-factorial-converse.witness`. -/
theorem factorial_converse_false :
    (∃ H : Subgroup (Multiplicative (ZMod 6)), Nat.card (Multiplicative (ZMod 6)) = 6 ∧
      Nat.card H = 2 ∧ H.index = 3 ∧ Nat.card (Multiplicative (ZMod 6)) ∣ H.index ! ∧
      H.normalCore = H ∧ H.normalCore ≠ ⊥) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ H : Subgroup G,
      Nat.card G ∣ H.index ! → H.normalCore = ⊥) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
      Nat.card G ∣ H.index ! → H.normalCore = ⊥) := by
  have wit : ∃ H : Subgroup (Multiplicative (ZMod 6)),
      Nat.card (Multiplicative (ZMod 6)) = 6 ∧
      Nat.card H = 2 ∧ H.index = 3 ∧ Nat.card (Multiplicative (ZMod 6)) ∣ H.index ! ∧
      H.normalCore = H ∧ H.normalCore ≠ ⊥ := by
    let t : Multiplicative (ZMod 6) := Multiplicative.ofAdd 3
    have ht : orderOf t = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      refine ⟨by decide, fun m hm h0 => ?_⟩
      interval_cases m; decide
    have h6 : Nat.card (Multiplicative (ZMod 6)) = 6 := by simp
    have h2 : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ht]
    have h3 : (zpowers t).index = 3 := by
      have := (zpowers t).card_mul_index
      rw [h2, h6] at this; omega
    have hc : (zpowers t).normalCore = zpowers t := Subgroup.normalCore_eq_self _
    refine ⟨zpowers t, h6, h2, h3, by rw [h6, h3]; decide, hc, ?_⟩
    rw [hc]
    intro h
    rw [h, card_bot] at h2
    omega
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 5 → ∀ H : Subgroup G,
      Nat.card G ∣ H.index ! → H.normalCore = ⊥ := by
    intro G _ _ h5 H hd
    have h0 : 0 < Nat.card G := Nat.card_pos
    have hmul := H.card_mul_index
    have hH : Nat.card H = 1 := by
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hi : 0 < H.index := Nat.pos_of_ne_zero H.index_ne_zero_of_finite
      generalize Nat.card H = a at *
      generalize H.index = i at *
      generalize Nat.card G = n at *
      subst hmul
      have ha : a ≤ 5 := le_trans (Nat.le_mul_of_pos_right a hi) h5
      have hi5 : i ≤ 5 := le_trans (Nat.le_mul_of_pos_left i hpos) h5
      interval_cases a <;> interval_cases i <;> simp_all [Nat.factorial]
    have : H = ⊥ := Subgroup.card_eq_one.1 hH
    subst this
    exact le_bot_iff.1 (Subgroup.normalCore_le _)
  refine ⟨wit, small, fun h => ?_⟩
  obtain ⟨H, _, _, _, hd, _, hne⟩ := wit
  exact hne (h _ H hd)

/-! ### The factorial test without `m > 1` -/

/-- Atom: `grp.sylow.false-factorial-test-without-m-above-one.witness`. -/
theorem factorial_test_without_m_above_one_false :
    (∀ p : ℕ, p.Prime → Nat.card (Multiplicative (ZMod p)) = p ^ 1 * 1 ∧ ¬ p ∣ 1 ∧
      ¬ p ^ 1 ∣ (1 - 1)! ∧ IsSimpleGroup (Multiplicative (ZMod p))) ∧
    ¬ (∀ (G : Type) [Group G] (p k m : ℕ), p.Prime → 1 ≤ k → ¬ p ∣ m → Nat.card G = p ^ k * m →
      ¬ p ^ k ∣ (m - 1)! → ¬ IsSimpleGroup G) := by
  have w : ∀ p : ℕ, p.Prime → Nat.card (Multiplicative (ZMod p)) = p ^ 1 * 1 ∧ ¬ p ∣ 1 ∧
      ¬ p ^ 1 ∣ (1 - 1)! ∧ IsSimpleGroup (Multiplicative (ZMod p)) := by
    intro p hp
    have := Fact.mk hp
    have hc : Nat.card (Multiplicative (ZMod p)) = p := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    refine ⟨by rw [hc, pow_one, mul_one], hp.not_dvd_one, ?_, isSimpleGroup_of_prime_card hc⟩
    rw [pow_one, Nat.sub_self, Nat.factorial_zero]
    exact hp.not_dvd_one
  refine ⟨w, fun h => ?_⟩
  obtain ⟨a, b, c, d⟩ := w 2 Nat.prime_two
  exact h _ 2 1 1 Nat.prime_two le_rfl b a c d

/-! ### Frattini -/

/-- Atom: `grp.sylow.false-frattini-for-any-p-subgroup.witness`. -/
theorem frattini_for_any_p_subgroup_false :
    (∃ N Q : Subgroup (alternatingGroup (Fin 4)), N.Normal ∧ Nat.card N = 4 ∧ N.index = 3 ∧
      (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ Q ≤ N ∧ Nat.card Q = 2 ∧ IsPGroup 2 Q ∧
      (∃ c t : alternatingGroup (Fin 4), (c : Equiv.Perm (Fin 4)) =
          Equiv.swap 0 1 * Equiv.swap 1 2 ∧
        (t : Equiv.Perm (Fin 4)) = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ Q = zpowers t ∧
        ((c * t * c⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4))
          = Equiv.swap 1 2 * Equiv.swap 0 3 ∧ c ∉ normalizer (Q : Set (alternatingGroup (Fin 4)))) ∧
      normalizer (Q : Set (alternatingGroup (Fin 4))) = N ∧
      N ⊔ normalizer (Q : Set (alternatingGroup (Fin 4))) = N ∧ N ≠ ⊤ ∧
      (∀ a ∈ N, ∀ b ∈ N, a ≠ 1 → b ≠ 1 → ∃ g, g * a * g⁻¹ = b) ∧
      (∀ a ∈ N, ∀ g ∈ N, g * a * g⁻¹ = a) ∧ Nat.card {a // a ∈ N ∧ a ≠ 1} = 3) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ N Q : Subgroup G, N.Normal →
      Q ≤ N → IsPGroup p Q → N ⊔ normalizer (Q : Set G) = ⊤) := by
  let N : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {g | g ^ 2 = 1}
      one_mem' := one_pow 2
      mul_mem' := by
        intro a b
        have d : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by
          decide +kernel
        exact d a b
      inv_mem' := by
        intro a (ha : a ^ 2 = 1)
        change a⁻¹ ^ 2 = 1
        rw [inv_pow, ha, inv_one] }
  have mem : ∀ g, g ∈ N ↔ g ^ 2 = 1 := fun _ => Iff.rfl
  let t : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c : alternatingGroup (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by
    rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have t2 : t ^ 2 = 1 := by decide +kernel
  have t1 : t ≠ 1 := by decide +kernel
  have ot : orderOf t = 2 := orderOf_eq_prime t2 t1
  have hQ : Nat.card (zpowers t) = 2 := by rw [Nat.card_zpowers, ot]
  have nQ : normalizer (zpowers t : Set (alternatingGroup (Fin 4))) = N := by
    have d : ∀ g : alternatingGroup (Fin 4), g * t * g⁻¹ = t ↔ g ^ 2 = 1 := by decide +kernel
    ext g
    rw [mem, ← d, Subgroup.mem_normalizer_iff]
    constructor
    · intro h
      have h1 := (h t).1 (mem_zpowers t)
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h1
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [zpow_mul, zpow_ofNat, t2, one_zpow] at hk
        exact absurd (conj_eq_one_iff.1 hk.symm) t1
      · rw [zpow_add_one, zpow_mul, zpow_ofNat, t2, one_zpow, one_mul] at hk
        exact hk.symm
    · intro h x
      have e : ∀ y, g * y * g⁻¹ = MulAut.conj g y := fun _ => rfl
      have hm : (zpowers t).map (MulAut.conj g).toMonoidHom = zpowers t := by
        rw [MonoidHom.map_zpowers]
        exact congrArg zpowers h
      rw [e]
      constructor
      · intro hx
        rw [← hm]; exact mem_map_of_mem _ hx
      · intro hx
        rw [← hm] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        have : y = x := (MulAut.conj g).injective hxy
        exact this ▸ hy
  have hN : N.Normal := ⟨fun a ha g => by
    change (g * a * g⁻¹) ^ 2 = 1
    rw [conj_pow, show a ^ 2 = 1 from ha, mul_one, mul_inv_cancel]⟩
  have cardN : Nat.card N = 4 := by
    have d : (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 2 = 1).card = 4 := by
      decide +kernel
    change Nat.card {g : alternatingGroup (Fin 4) // g ^ 2 = 1} = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, d]
  have card12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have idx : N.index = 3 := by
    have := N.card_mul_index
    rw [cardN, card12] at this; omega
  have le : zpowers t ≤ N := zpowers_le.2 t2
  have ne : N ≠ ⊤ := by
    intro h
    rw [h, index_top] at idx
    omega
  have pg : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) (by rw [hQ, pow_one])
  have sup : N ⊔ normalizer (zpowers t : Set (alternatingGroup (Fin 4))) = N := by
    rw [nQ, sup_idem]
  refine ⟨⟨N, zpowers t, hN, cardN, idx, ?_, le, hQ, pg,
    ⟨c, t, rfl, rfl, rfl, ?_, ?_⟩, nQ, sup, ne, ?_, ?_, ?_⟩, fun h => ?_⟩
  · have d : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a := by
      decide +kernel
    exact fun a ha b hb => d a b ha hb
  · decide +kernel
  · have d : c ^ 2 ≠ 1 := by decide +kernel
    rw [nQ]; exact d
  · have d : ∀ a b : alternatingGroup (Fin 4), a ^ 2 = 1 → b ^ 2 = 1 → a ≠ 1 → b ≠ 1 →
        ∃ g, g * a * g⁻¹ = b := by
      decide +kernel
    exact fun a ha b hb => d a b ha hb
  · have d : ∀ a g : alternatingGroup (Fin 4), a ^ 2 = 1 → g ^ 2 = 1 → g * a * g⁻¹ = a := by
      decide +kernel
    exact fun a ha g hg => d a g ha hg
  · have d : (Finset.univ.filter fun g : alternatingGroup (Fin 4) => g ^ 2 = 1 ∧ g ≠ 1).card
        = 3 := by decide +kernel
    change Nat.card {a : alternatingGroup (Fin 4) // a ^ 2 = 1 ∧ a ≠ 1} = 3
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, d]
  · have := h _ 2 Nat.prime_two N (zpowers t) hN le pg
    rw [sup] at this
    exact ne this

/-- Atom: `grp.sylow.false-frattini-without-normality.witness`. -/
theorem frattini_without_normality_false :
    (∃ H : Subgroup (Equiv.Perm (Fin 3)), H = zpowers (Equiv.swap 0 1) ∧ Nat.card H = 2 ∧
      (∃ S : Sylow 2 H, (S : Subgroup H).map H.subtype = H) ∧
      normalizer (H : Set (Equiv.Perm (Fin 3))) = H ∧
      H ⊔ normalizer (H : Set (Equiv.Perm (Fin 3))) = H ∧ H ≠ ⊤ ∧
      Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹
        = (Equiv.swap 2 1 : Equiv.Perm (Fin 3)) ∧
      Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ ∉ H) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ (H : Subgroup G) (P : Sylow p H),
      H ⊔ normalizer (((P : Subgroup H).map H.subtype : Subgroup G) : Set G) = ⊤) := by
  have := Fact.mk Nat.prime_two
  set s : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hs
  have so : orderOf s = 2 := orderOf_eq_prime (by decide) (by decide)
  have hH : Nat.card (zpowers s) = 2 := by rw [Nat.card_zpowers, so]
  have memH : ∀ x, x ∈ zpowers s ↔ x = 1 ∨ x = s := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hx
      have s2 : s ^ 2 = 1 := by decide
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · rw [zpow_mul, zpow_ofNat, s2, one_zpow] at hk
        exact Or.inl hk.symm
      · rw [zpow_add_one, zpow_mul, zpow_ofNat, s2, one_zpow, one_mul] at hk
        exact Or.inr hk.symm
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have nH : normalizer (zpowers s : Set (Equiv.Perm (Fin 3))) = zpowers s := by
    refine le_antisymm (fun g hg => ?_) le_normalizer
    have h1 := (Subgroup.mem_normalizer_iff.1 hg s).1 (mem_zpowers s)
    rw [memH] at h1 ⊢
    have d : ∀ g : Equiv.Perm (Fin 3), (g * Equiv.swap 0 1 * g⁻¹ = 1 ∨
        g * Equiv.swap 0 1 * g⁻¹ = Equiv.swap 0 1) → g = 1 ∨ g = Equiv.swap 0 1 := by decide
    exact d g h1
  have ne : zpowers s ≠ ⊤ := by
    intro h
    rw [h, card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hH
    exact absurd hH (by decide)
  have hsyl : ∃ S : Sylow 2 (zpowers s), (S : Subgroup (zpowers s)).map (zpowers s).subtype
      = zpowers s := by
    have htop : IsPGroup 2 (⊤ : Subgroup (zpowers s)) :=
      IsPGroup.of_card (n := 1) (by rw [card_top, hH, pow_one])
    obtain ⟨S, hS⟩ := htop.exists_le_sylow
    refine ⟨S, ?_⟩
    rw [top_le_iff.1 hS, ← MonoidHom.range_eq_map, range_subtype]
  have sup : zpowers s ⊔ normalizer (zpowers s : Set (Equiv.Perm (Fin 3))) = zpowers s := by
    rw [nH, sup_idem]
  refine ⟨⟨zpowers s, rfl, hH, hsyl, nH, sup, ne, by rw [hs]; decide, ?_⟩, fun h => ?_⟩
  · rw [memH, hs]; decide
  · obtain ⟨S, hS⟩ := hsyl
    have := h _ 2 Nat.prime_two (zpowers s) S
    rw [hS, sup] at this
    exact ne this

/-! ### Four Sylow 3-subgroups in order 24 -/

section Four

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- The elements that send each element of order dividing `3` into the subgroup it generates. -/
def ker3 (G : Type*) [Group G] [Fintype G] [DecidableEq G] : Finset G :=
  Finset.univ.filter fun g => ∀ x : G, x ^ 3 = 1 → g * x * g⁻¹ = 1 ∨ g * x * g⁻¹ = x
    ∨ g * x * g⁻¹ = x ^ 2

lemma mem_ker_iff (hG : Nat.card G = 24) (g : G) :
    g ∈ (MulAction.toPermHom G (Sylow 3 G)).ker ↔ g ∈ ker3 G := by
  have := Fact.mk Nat.prime_three
  have h3 : ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 3 :=
    sylow_card_prime (m := 8) hG (by decide)
  have gen : ∀ (P : Sylow 3 G) (x : G), x ∈ (P : Subgroup G) → x ≠ 1 →
      (P : Subgroup G) = zpowers x := by
    intro P x hx h1
    have d : orderOf x ∣ 3 := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : (P : Subgroup G))
      rwa [h3 P, Subgroup.orderOf_mk] at this
    have o : orderOf x = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).1 d with d | d
      · exact absurd (orderOf_eq_one_iff.1 d) h1
      · exact d
    refine (Subgroup.eq_of_le_of_card_ge (zpowers_le.2 hx) ?_).symm
    rw [h3 P, Nat.card_zpowers, o]
  have act : ∀ P : Sylow 3 G, ∀ y : G, y ∈ (P : Subgroup G) → g * y * g⁻¹ ∈ ((g • P : Sylow 3 G)
      : Subgroup G) := by
    intro P y hy
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul y (MulAut.conj g) _ hy
  rw [MonoidHom.mem_ker, ker3, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro h x hx
    by_cases h1 : x = 1
    · left; subst h1; group
    have hp : IsPGroup 3 (zpowers x) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, orderOf_eq_prime hx h1, pow_one])
    obtain ⟨P, hP⟩ := hp.exists_le_sylow
    have hxP : x ∈ (P : Subgroup G) := hP (mem_zpowers x)
    have fix : g • P = P := Equiv.Perm.ext_iff.1 h P
    have m := act P x hxP
    rw [fix, gen P x hxP h1] at m
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 m
    have e : x ^ k = x ^ (k % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 3]
      rw [zpow_add, zpow_mul, zpow_ofNat, hx, one_zpow, mul_one]
    rw [← hk, e]
    have r : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases r with r | r | r <;> rw [r]
    · exact Or.inl (zpow_zero x)
    · exact Or.inr (Or.inl (zpow_one x))
    · exact Or.inr (Or.inr (zpow_ofNat x 2))
  · intro h
    refine Equiv.Perm.ext fun P => ?_
    change g • P = P
    have : (P : Subgroup G) ≠ ⊥ := by
      intro hb
      have := h3 P
      rw [hb, card_bot] at this
      omega
    obtain ⟨x, hxP, h1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left this
    have hx3 : x ^ 3 = 1 := by
      have := pow_card_eq_one' (G := (P : Subgroup G)) (x := ⟨x, hxP⟩)
      rw [h3 P] at this
      exact congrArg Subtype.val this
    have m : g * x * g⁻¹ ∈ (P : Subgroup G) := by
      rcases h x hx3 with e | e | e <;> rw [e]
      exacts [one_mem _, hxP, pow_mem hxP 2]
    have ne : g * x * g⁻¹ ≠ 1 := fun c => h1 (conj_eq_one_iff.1 c)
    apply Sylow.ext
    rw [gen (g • P) _ (act P x hxP) ne, gen P _ m ne]

/-- What is shared by the two witnesses of order `24`. -/
lemma four (hG : Nat.card G = 24)
    (h8 : (Finset.univ.filter fun x : G => x ^ 3 = 1 ∧ ∀ i < 3, 0 < i → x ^ i ≠ 1).card = 8)
    (h2 : (ker3 G).card = 2) (hc : ∀ g ∈ ker3 G, ∀ x : G, x * g = g * x) :
    Nat.card (Sylow 3 G) = 4 ∧
    (∀ P : Sylow 3 G, Nat.card (normalizer ((P : Subgroup G) : Set G)) = 6) ∧
    Nat.card (MulAction.toPermHom G (Sylow 3 G)).ker = 2 ∧
    (MulAction.toPermHom G (Sylow 3 G)).ker ≤ center G ∧
    Nonempty ((MulAction.toPermHom G (Sylow 3 G)).range ≃* alternatingGroup (Fin 4)) := by
  have := Fact.mk Nat.prime_three
  have n4 : Nat.card (Sylow 3 G) = 4 :=
    card_sylow_of_count (m := 8) hG (by decide) h8
  have kc : Nat.card (MulAction.toPermHom G (Sylow 3 G)).ker = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_ker_iff hG)), Nat.card_eq_fintype_card,
      Fintype.card_coe, h2]
  refine ⟨n4, fun P => ?_, kc, fun g hg => ?_, ?_⟩
  · have a := P.card_eq_index_normalizer
    have b := (normalizer ((P : Subgroup G) : Set G)).card_mul_index
    rw [n4] at a
    rw [hG] at b
    have e : ((P : Subgroup G) : Set G) = (P : Set G) := rfl
    rw [e] at b ⊢
    rw [← a] at b
    omega
  · rw [mem_center_iff]
    exact hc g ((mem_ker_iff hG g).1 hg)
  · set f := MulAction.toPermHom G (Sylow 3 G)
    have := Fintype.ofFinite (Sylow 3 G)
    let e : Sylow 3 G ≃ Fin 4 := Finite.equivFinOfCardEq n4
    let F : G →* Equiv.Perm (Fin 4) := (Equiv.permCongrHom e).toMonoidHom.comp f
    have kF : F.ker = f.ker := by
      ext g
      simp only [F, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, MulEquiv.map_eq_one_iff]
    have rc : Nat.card F.range = 12 := by
      have a := F.ker.card_mul_index
      rw [index_ker, kF, kc, hG] at a
      omega
    have idx : F.range.index = 2 := by
      have a := F.range.card_mul_index
      rw [rc, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin 4)), Fintype.card_perm,
        Fintype.card_fin, show Nat.factorial 4 = 24 from rfl] at a
      omega
    have r : F.range = alternatingGroup (Fin 4) :=
      Equiv.Perm.eq_alternatingGroup_of_index_eq_two idx
    have m : f.range.map (Equiv.permCongrHom e).toMonoidHom = F.range :=
      MonoidHom.map_range _ _
    exact ⟨(f.range.equivMapOfInjective _ (Equiv.permCongrHom e).injective).trans
      (MulEquiv.subgroupCongr (m.trans r))⟩

end Four

lemma card_orderOf_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    Nat.card {x : G // orderOf x = k} = Nat.card {y : H // orderOf y = k} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change orderOf x = k ↔ orderOf (e x) = k
    rw [MulEquiv.orderOf_eq])

/-- Atom: `grp.sylow.false-four-sylow-3-means-s4.witness`. -/
theorem four_sylow_3_means_s4_false :
    let S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    let B := alternatingGroup (Fin 4) × Multiplicative (ZMod 2)
    let S4 := Equiv.Perm (Fin 4)
    let c (G : Type) [Group G] (k : ℕ) : ℕ := Nat.card {x : G // orderOf x = k}
    let f (G : Type) [Group G] := MulAction.toPermHom G (Sylow 3 G)
    (Nat.card S = 24 ∧ Nat.card B = 24 ∧ Nat.card S4 = 24 ∧ Nat.card (Sylow 3 S) = 4 ∧
      Nat.card (Sylow 3 B) = 4 ∧ Nat.card (Sylow 3 S4) = 4) ∧
    (c S4 1 = 1 ∧ c S4 2 = 9 ∧ c S4 3 = 8 ∧ c S4 4 = 6) ∧
    (c S 1 = 1 ∧ c S 2 = 1 ∧ c S 3 = 8 ∧ c S 4 = 6 ∧ c S 6 = 8) ∧
    (c B 1 = 1 ∧ c B 2 = 7 ∧ c B 3 = 8 ∧ c B 6 = 8) ∧
    (¬ Nonempty (S ≃* S4) ∧ ¬ Nonempty (B ≃* S4) ∧ ¬ Nonempty (S ≃* B)) ∧
    ((∀ P : Sylow 3 S, Nat.card (normalizer ((P : Subgroup S) : Set S)) = 6) ∧
      Nat.card (f S).ker = 2 ∧ (f S).ker ≤ center S ∧
      Nonempty ((f S).range ≃* alternatingGroup (Fin 4))) ∧
    ((∀ P : Sylow 3 B, Nat.card (normalizer ((P : Subgroup B) : Set B)) = 6) ∧
      Nat.card (f B).ker = 2 ∧ (f B).ker ≤ center B ∧
      Nonempty ((f B).range ≃* alternatingGroup (Fin 4))) ∧
    (f S4).ker = ⊥ ∧
    ¬ (∀ (G : Type) [Group G], Nat.card G = 24 → Nat.card (Sylow 3 G) = 4 →
      Nonempty (G ≃* S4)) := by
  intro S B S4 c f
  have := Fact.mk Nat.prime_three
  have hS : Nat.card S = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hB : Nat.card B = 24 := by
    rw [Nat.card_prod, nat_card_alternatingGroup, Nat.card_eq_fintype_card (α := Fin 4),
      Fintype.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rfl
  have h4 : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have FS := four (G := S) hS (by decide +kernel) (by unfold ker3; decide +kernel)
    (by unfold ker3; decide +kernel)
  have FB := four (G := B) hB (by decide +kernel) (by unfold ker3; decide +kernel)
    (by unfold ker3; decide +kernel)
  have n4 : Nat.card (Sylow 3 S4) = 4 :=
    card_sylow_of_count (m := 8) h4 (by decide) (by decide +kernel)
  have cnt : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k n : ℕ), 0 < k →
      (Finset.univ.filter fun x : G => x ^ k = 1 ∧ ∀ m < k, 0 < m → x ^ m ≠ 1).card = n →
      c G k = n := by
    intro G _ _ _ k n hk h
    exact (card_orderOf k hk).trans h
  have a2 : c S4 2 = 9 := cnt S4 2 9 (by norm_num) (by decide +kernel)
  have b2 : c S 2 = 1 := cnt S 2 1 (by norm_num) (by decide +kernel)
  have d2 : c B 2 = 7 := cnt B 2 7 (by norm_num) (by decide +kernel)
  have ne1 : ¬ Nonempty (S ≃* S4) := by
    rintro ⟨e⟩
    have : c S 2 = c S4 2 := card_orderOf_congr e 2
    omega
  have ne2 : ¬ Nonempty (B ≃* S4) := by
    rintro ⟨e⟩
    have : c B 2 = c S4 2 := card_orderOf_congr e 2
    omega
  have ne3 : ¬ Nonempty (S ≃* B) := by
    rintro ⟨e⟩
    have : c S 2 = c B 2 := card_orderOf_congr e 2
    omega
  refine ⟨⟨hS, hB, h4, FS.1, FB.1, n4⟩, ⟨?_, a2, ?_, ?_⟩, ⟨?_, b2, ?_, ?_, ?_⟩,
    ⟨?_, d2, ?_, ?_⟩, ⟨ne1, ne2, ne3⟩, FS.2, FB.2, ?_, fun h => ne1 (h S hS FS.1)⟩
  iterate 10 exact cnt _ _ _ (by norm_num) (by decide +kernel)
  have k1 : (ker3 S4).card = 1 := by unfold ker3; decide +kernel
  apply Subgroup.card_eq_one.1
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_ker_iff h4)), Nat.card_eq_fintype_card,
    Fintype.card_coe, k1]

end Arche.Lessons.Sol.L5.B26
