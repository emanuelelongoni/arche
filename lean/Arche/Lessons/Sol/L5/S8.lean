import Arche.Lessons.Sylow.SameCountAsCyclic
import Mathlib

/-!
# Certificates for two witnesses and six solutions about Sylow subgroups
-/

namespace Arche.Lessons.Sol.L5.S8

-- one declaration at a time: the kernel computations below would otherwise run side by side
set_option Elab.async false

open MulAction Set
open scoped Pointwise
open Arche.Lessons.Sylow.SameCountAsCyclic (count countTwo fourGroup oneCongruence inCyclic
  sameCountAsCyclic)

abbrev C2 := Multiplicative (ZMod 2)
abbrev V4 := C2 × C2

/-- A subgroup of the full `p`-power order is a Sylow subgroup. -/
lemma sylowOfCard {G : Type*} [Group G] [Finite G] {p k m : ℕ} [Fact p.Prime] (H : Subgroup G)
    (hH : Nat.card H = p ^ k) (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) :
    ∃ P : Sylow p G, (P : Subgroup G) = H := by
  have hp : p.Prime := Fact.out
  obtain ⟨P, hP⟩ := (IsPGroup.of_card hH).exists_le_sylow
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp P.isPGroup
  have d : p ^ j ∣ p ^ k * m := by
    rw [← hj, ← hG]; exact (P : Subgroup G).card_subgroup_dvd_card
  have d' : p ^ j ∣ p ^ k :=
    ((hp.coprime_iff_not_dvd.mpr hm).pow_left j).dvd_of_dvd_mul_right d
  refine ⟨P, (Subgroup.eq_of_le_of_card_ge hP ?_).symm⟩
  rw [hj, hH]
  exact Nat.le_of_dvd (pow_pos hp.pos k) d'

/-! ## The four-group has no element of order four -/

/-- The false claim of `grp.sylow.false-element-of-full-p-power-order`. -/
def FullOrderClaim : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G = p ^ n * m → ¬ p ∣ m →
    ∃ g : G, orderOf g = p ^ n

lemma smallExponent {G : Type*} [Group G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ n * m) (hn : n ≤ 1) : ∃ g : G, orderOf g = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  interval_cases n
  · exact ⟨1, by simp⟩
  · rw [pow_one] at hG ⊢
    exact exists_prime_orderOf_dvd_card' p (hG ▸ dvd_mul_right _ _)

lemma sqDvd {p n m N : ℕ} (hN : N = p ^ n * m) (hn : ¬ n ≤ 1) : p ^ 2 ∣ N :=
  hN ▸ dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) m

lemma v4card : Nat.card V4 = 4 := by
  rw [Nat.card_eq_fintype_card]; rfl

/-- `grp.sylow.false-element-of-full-p-power-order.witness`. -/
theorem fullOrderWitness :
    (Nat.card V4 = 2 ^ 2 * 1 ∧ (∀ g : V4, g ≠ 1 → orderOf g = 2) ∧ ¬ ∃ g : V4, orderOf g = 2 ^ 2) ∧
    (∀ (G : Type) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G < 4 →
      Nat.card G = p ^ n * m → n ≤ 1 ∧ ∃ g : G, orderOf g = p ^ n) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 2 ^ 2 * 3 ∧
      (¬ ∃ p, p.Prime ∧ IsPGroup p (alternatingGroup (Fin 4))) ∧
      (∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
      (∃ g : alternatingGroup (Fin 4), orderOf g = 2) ∧
      (∃ g : alternatingGroup (Fin 4), orderOf g = 3) ∧
      ¬ ∃ g : alternatingGroup (Fin 4), orderOf g = 2 ^ 2) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 12 → (¬ ∃ p, p.Prime ∧ IsPGroup p G) →
      ∀ p n m : ℕ, p.Prime → Nat.card G = p ^ n * m → ¬ p ∣ m → ∃ g : G, orderOf g = p ^ n) ∧
    (Nat.card (DihedralGroup 6) = 2 ^ 2 * 3 ∧ ¬ ∃ g : DihedralGroup 6, orderOf g = 2 ^ 2) ∧
    (∀ (G : Type) [Group G] (p n : ℕ), p.Prime → n ≤ 1 → ∀ H : Subgroup G,
      Nat.card H = p ^ n → IsCyclic H) ∧
    (∃ Z : Subgroup V4, Nat.card Z = 2 ∧ Z ≤ Subgroup.center V4 ∧
      (∀ _ : Z.Normal, Nat.card (V4 ⧸ Z) = 2 ∧ IsCyclic (V4 ⧸ Z)) ∧ ¬ IsCyclic V4) ∧
    ¬ FullOrderClaim := by
  have v2 : ∀ g : V4, g ^ 2 = 1 := by decide
  have vo : ∀ g : V4, g ≠ 1 → orderOf g = 2 := fun g h => orderOf_eq_prime (v2 g) h
  have v4no : ¬ ∃ g : V4, orderOf g = 2 ^ 2 := by
    rintro ⟨g, hg⟩
    have := orderOf_dvd_of_pow_eq_one (v2 g)
    rw [hg] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
  have acard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have a23 : ∀ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
  have ae2 : ∃ g : alternatingGroup (Fin 4), g ^ 2 = 1 ∧ g ≠ 1 := by decide
  have ae3 : ∃ g : alternatingGroup (Fin 4), g ^ 3 = 1 ∧ g ≠ 1 := by decide
  have aorder : ∀ g : alternatingGroup (Fin 4), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 := by
    intro g
    by_cases h : g = 1
    · exact Or.inl (orderOf_eq_one_iff.mpr h)
    rcases a23 g with e | e
    · exact Or.inr (Or.inl (orderOf_eq_prime e h))
    · exact Or.inr (Or.inr (orderOf_eq_prime e h))
  obtain ⟨g2, e2, n2⟩ := ae2
  obtain ⟨g3, e3, n3⟩ := ae3
  have o2 : orderOf g2 = 2 := orderOf_eq_prime e2 n2
  have o3 : orderOf g3 = 3 := orderOf_eq_prime e3 n3
  have dcard : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have d4 : ∀ g : DihedralGroup 6, g ^ 4 = 1 → g ^ 2 = 1 := by decide
  refine ⟨⟨by rw [v4card]; norm_num, vo, v4no⟩, ?_, ⟨by rw [acard]; norm_num, ?_, aorder,
    ⟨g2, o2⟩, ⟨g3, o3⟩, ?_⟩, ?_, ⟨by rw [dcard]; norm_num, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ _ p n m hp h4 hG
    have hn : n ≤ 1 := by
      by_contra hn
      have d := Nat.le_of_dvd Nat.card_pos (sqDvd hG hn)
      have := Nat.pow_le_pow_left hp.two_le 2
      omega
    exact ⟨hn, smallExponent hp hG hn⟩
  · rintro ⟨p, hp, h⟩
    have : Fact p.Prime := ⟨hp⟩
    have key : ∀ g : alternatingGroup (Fin 4), ∀ q, q.Prime → orderOf g = q → q = p := by
      intro g q hq hg
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp h g
      rw [hg] at hk
      exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (n := k) (by rw [← hk]))
    have a := key g2 2 Nat.prime_two o2
    have b := key g3 3 Nat.prime_three o3
    omega
  · rintro ⟨g, hg⟩
    rcases aorder g with h | h | h <;> rw [hg] at h <;> norm_num at h
  · intro G _ _ h12 hnp p n m hp hG _
    have hn : n ≤ 1 := by
      by_contra hn
      have d := sqDvd hG hn
      have le := Nat.le_of_dvd Nat.card_pos d
      have hp3 : p ≤ 3 := by
        by_contra h
        have := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
        omega
      have two := hp.two_le
      apply hnp
      have pos : 0 < Nat.card G := Nat.card_pos
      interval_cases p
      · have : Nat.card G = 2 ^ 2 ∨ Nat.card G = 2 ^ 3 := by omega
        rcases this with c | c <;> exact ⟨2, hp, IsPGroup.of_card c⟩
      · have : Nat.card G = 3 ^ 2 := by omega
        exact ⟨3, hp, IsPGroup.of_card this⟩
    exact smallExponent hp hG hn
  · rintro ⟨g, hg⟩
    have h4 : g ^ 4 = 1 := by
      have := pow_orderOf_eq_one g
      rwa [hg] at this
    have := orderOf_dvd_of_pow_eq_one (d4 g h4)
    rw [hg] at this
    exact absurd (Nat.le_of_dvd (by norm_num) this) (by norm_num)
  · intro G _ p n hp hn H hH
    have : Fact p.Prime := ⟨hp⟩
    interval_cases n
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (by simpa using hH)).1
      infer_instance
    · exact isCyclic_of_prime_card (p := p) (by simpa using hH)
  · let a : V4 := (Multiplicative.ofAdd 1, 1)
    have oa : orderOf a = 2 := vo a (by decide)
    have zc : Nat.card (Subgroup.zpowers a) = 2 := by rw [Nat.card_zpowers, oa]
    refine ⟨Subgroup.zpowers a, zc, fun x _ => Subgroup.mem_center_iff.mpr fun y => mul_comm _ _,
      fun _ => ?_, ?_⟩
    · have q : Nat.card (V4 ⧸ Subgroup.zpowers a) = 2 := by
        have := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers a)
        rw [v4card, zc] at this
        omega
      exact ⟨q, isCyclic_of_prime_card (p := 2) q⟩
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V4)
      rw [v4card] at hg
      exact v4no ⟨g, by rw [hg]; norm_num⟩
  · intro h
    exact v4no (h V4 2 2 1 Nat.prime_two (by rw [v4card]; norm_num) (by norm_num))

/-! ## Subgroups of equal order need not be conjugate -/

/-- The false claim of `grp.sylow.false-same-order-means-conjugate`. -/
def SameOrderClaim : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ A B : Subgroup G,
    IsPGroup p A → IsPGroup p B → Nat.card A = Nat.card B →
    ∃ g : G, A.map (MulAut.conj g).toMonoidHom = B

lemma abelianConj {G : Type*} [CommGroup G] (A : Subgroup G) (g : G) :
    A.map (MulAut.conj g).toMonoidHom = A := by
  have : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
    ext x; simp
  rw [this, Subgroup.map_id]

abbrev S4 := Equiv.Perm (Fin 4)
open Equiv (swap)

def vSet : Finset S4 := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
def wSet (k : Fin 3) : Finset S4 :=
  ![{1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}, {1, swap 0 2, swap 1 3, swap 0 2 * swap 1 3},
    {1, swap 0 3, swap 1 2, swap 0 3 * swap 1 2}] k

lemma vClosed : ∀ a ∈ vSet, ∀ b ∈ vSet, a * b ∈ vSet := by decide
lemma wClosed : ∀ k, ∀ a ∈ wSet k, ∀ b ∈ wSet k, a * b ∈ wSet k := by decide

def ofFinset (s : Finset S4) (one : (1 : S4) ∈ s) (mul : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s)
    (inv : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup S4 where
  carrier := s
  one_mem' := one
  mul_mem' := fun ha hb => mul _ ha _ hb
  inv_mem' := fun ha => inv _ ha

def V : Subgroup S4 := ofFinset vSet (by decide) vClosed (by decide)
def W (k : Fin 3) : Subgroup S4 :=
  ofFinset (wSet k) (by revert k; decide) (wClosed k) (by revert k; decide)

lemma cardOfFinset (s : Finset S4) (a b c) : Nat.card (ofFinset s a b c) = s.card := by
  change Nat.card (s : Set S4) = _
  rw [Nat.card_coe_set_eq, ncard_coe_finset]

lemma klein (s : Finset S4) (a b c) (h4 : s.card = 4) (h2 : ∀ x ∈ s, x * x = 1) :
    Nonempty (ofFinset s a b c ≃* V4) := by
  have v2 : ∀ g : V4, g * g = 1 := by decide
  have : IsKleinFour V4 := ⟨v4card, by
    refine (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg => ?_
    exact orderOf_eq_prime (by rw [pow_two]; exact v2 g) hg⟩
  have hc : Nat.card (ofFinset s a b c) = 4 := by rw [cardOfFinset, h4]
  have : Nontrivial (ofFinset s a b c) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsKleinFour (ofFinset s a b c) := ⟨hc, by
    refine (Monoid.exponent_eq_prime_iff Nat.prime_two).mpr fun g hg => ?_
    refine orderOf_eq_prime ?_ hg
    rw [pow_two]
    exact Subtype.ext (h2 g.1 g.2)⟩
  exact IsKleinFour.nonempty_mulEquiv

lemma wConj : ∀ g : S4, ∃ k : Fin 3, ∀ x : S4, x ∈ wSet k ↔ g⁻¹ * x * g ∈ wSet 0 := by decide
lemma wAll : ∀ k : Fin 3, ∃ g : S4, ∀ x : S4, x ∈ wSet k ↔ g⁻¹ * x * g ∈ wSet 0 := by decide

lemma mapW (g : S4) (k : Fin 3) (h : ∀ x : S4, x ∈ wSet k ↔ g⁻¹ * x * g ∈ wSet 0) :
    (W 0).map (MulAut.conj g).toMonoidHom = W k := by
  ext x
  rw [Subgroup.mem_map_equiv]
  change (MulAut.conj g).symm x ∈ wSet 0 ↔ x ∈ wSet k
  rw [MulAut.conj_symm_apply]
  exact (h x).symm

/-- `grp.sylow.false-same-order-means-conjugate.witness`. -/
theorem sameOrderWitness :
    (Nat.card V4 = 2 ^ 2 ∧ Nat.card {H : Subgroup V4 // Nat.card H = 2} = 3 ∧
      (∀ H : Subgroup V4, H.Normal) ∧
      ∀ A B : Subgroup V4, (∃ g : V4, A.map (MulAut.conj g).toMonoidHom = B) → A = B) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 → ∀ A B : Subgroup G,
      Nat.card A = Nat.card B → A = B) ∧
    (Nat.card S4 = 2 ^ 3 * 3 ∧ Nat.card V = 4 ∧ Nat.card (W 0) = 4 ∧
      (V : Set S4) = {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
      (W 0 : Set S4) = {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3} ∧
      Nonempty (V ≃* V4) ∧ Nonempty (W 0 ≃* V4) ∧ V.Normal ∧
      (∀ g : S4, V.map (MulAut.conj g).toMonoidHom = V) ∧
      Set.range (fun g : S4 => (W 0).map (MulAut.conj g).toMonoidHom) = Set.range W ∧
      Function.Injective W ∧ ∀ g : S4, (W 0).map (MulAut.conj g).toMonoidHom ≠ V) ∧
    (∀ (G : Type) [Group G] [Finite G] (p n m : ℕ), p.Prime → Nat.card G = p ^ n * m →
      ∀ P : Subgroup G, IsPGroup p P → Nat.card P < p ^ n → ¬ p ∣ m → p ∣ P.index) ∧
    (∀ P H : Subgroup V4, Nat.card P = 2 → Nat.card H = 2 → P ≠ H →
      (∀ x : V4 ⧸ P, ∃ h ∈ H, h • x ≠ x) ∧
      H ≤ Subgroup.normalizer (P : Set V4) ∧ ¬ H ≤ P ∧ H ≠ ⊤) ∧
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) (S : Subgroup G),
      IsPGroup p S → ∃ g : G, S ≤ (P : Subgroup G).map (MulAut.conj g).toMonoidHom) ∧
    ¬ SameOrderClaim := by
  have three : Nat.card {H : Subgroup V4 // Nat.card H = 2} = 3 := fourGroup.1
  have conjEq : ∀ A B : Subgroup V4, (∃ g : V4, A.map (MulAut.conj g).toMonoidHom = B) → A = B := by
    rintro A B ⟨g, h⟩
    rwa [abelianConj] at h
  have vconj : ∀ g : S4, ∀ x ∈ vSet, g * x * g⁻¹ ∈ vSet := by decide
  have vnormal : V.Normal := ⟨fun x hx g => vconj g x hx⟩
  have vmap : ∀ g : S4, V.map (MulAut.conj g).toMonoidHom = V := by
    intro g
    have : Finite V := inferInstance
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact vnormal.conj_mem x hx g
    · exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).ge
  have winj : Function.Injective W := by
    have d : ∀ i j : Fin 3, wSet i = wSet j → i = j := by decide
    intro i j h
    apply d
    exact Finset.coe_injective (congrArg (fun U : Subgroup S4 => (U : Set S4)) h)
  have vw : ∀ k : Fin 3, W k ≠ V := by
    have d : ∀ k : Fin 3, wSet k ≠ vSet := by decide
    intro k h
    exact d k (Finset.coe_injective (congrArg (fun U : Subgroup S4 => (U : Set S4)) h))
  refine ⟨⟨by rw [v4card]; norm_num, three, fun H => inferInstance, conjEq⟩, ?_,
    ⟨?_, (cardOfFinset ..).trans (by decide), (cardOfFinset ..).trans (by decide), ?_, ?_,
      klein _ _ _ _ (by decide) (by decide), klein _ _ _ _ (by decide) (by decide), vnormal, vmap,
      ?_, winj, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro G _ _ h4 A B e
    have small : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := by
      intro H
      have d := H.card_subgroup_dvd_card
      have pos : 0 < Nat.card G := Nat.card_pos
      have : Nat.card H = 1 ∨ Nat.card H = Nat.card G := by
        have hc : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
        rcases hc with c | c | c
        · rw [c] at d; exact Or.inl (Nat.dvd_one.mp d)
        · rw [c] at d ⊢; exact (Nat.dvd_prime Nat.prime_two).mp d
        · rw [c] at d ⊢; exact (Nat.dvd_prime Nat.prime_three).mp d
      rcases this with c | c
      · exact Or.inl (Subgroup.eq_bot_of_card_eq H c)
      · exact Or.inr (Subgroup.eq_top_of_card_eq H c)
    have bt : Nat.card (⊥ : Subgroup G) = Nat.card (⊤ : Subgroup G) → (⊥ : Subgroup G) = ⊤ := by
      intro h
      apply Subgroup.eq_top_of_card_eq
      rw [h, Subgroup.card_top]
    rcases small A with rfl | rfl <;> rcases small B with rfl | rfl
    · rfl
    · exact bt e
    · exact (bt e.symm).symm
    · rfl
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm]; simp [Nat.factorial]
  · simp [V, ofFinset, vSet]
  · simp [W, ofFinset, wSet]
  · apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨k, hk⟩ := wConj g
      exact ⟨k, (mapW g k hk).symm⟩
    · rintro _ ⟨k, rfl⟩
      obtain ⟨g, hg⟩ := wAll k
      exact ⟨g, mapW g k hg⟩
  · intro g h
    obtain ⟨k, hk⟩ := wConj g
    exact vw k ((mapW g k hk).symm.trans h)
  · intro G _ _ p n m hp hG P hP lt hm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp hP
    have jn : j < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hj ▸ lt)
    have e := P.index_mul_card
    rw [hG, hj] at e
    have : P.index = p ^ (n - j) * m := by
      apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j)
      rw [e, mul_right_comm, ← pow_add, Nat.sub_add_cancel jn.le]
    rw [this]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m
  · intro P H hP hH ne
    have nle : ¬ H ≤ P := fun h => ne (Subgroup.eq_of_le_of_card_ge h (by omega)).symm
    refine ⟨fun x => ?_, ?_, nle, ?_⟩
    · obtain ⟨h, hh, hn⟩ := not_le_iff_exists_mem_notMem.mp nle
      refine ⟨h, hh, fun e => hn ?_⟩
      induction x using QuotientGroup.induction_on with | _ g
      have m := QuotientGroup.eq.mp (show (QuotientGroup.mk (h * g) : V4 ⧸ P) = QuotientGroup.mk g from e)
      have : (h * g)⁻¹ * g = h⁻¹ := by
        rw [mul_inv_rev, mul_comm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [this] at m
      exact inv_mem_iff.mp m
    · rw [Subgroup.normalizer_eq_top]; exact le_top
    · intro h
      rw [h, Subgroup.card_top, v4card] at hH
      omega
  · intro G _ _ p _ P S hS
    obtain ⟨Q, hQ⟩ := hS.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    refine ⟨g, hQ.trans (le_of_eq ?_)⟩
    rw [← hg]
    rfl
  · intro h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Nontrivial {H : Subgroup V4 // Nat.card H = 2} :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨A, B, ne⟩ := exists_pair_ne {H : Subgroup V4 // Nat.card H = 2}
    have pg : ∀ H : {H : Subgroup V4 // Nat.card H = 2}, IsPGroup 2 H.1 := fun H =>
      IsPGroup.of_card (n := 1) (by rw [H.2, pow_one])
    exact ne (Subtype.ext (conjEq _ _ (h V4 2 Nat.prime_two A.1 B.1 (pg A) (pg B)
      (A.2.trans B.2.symm))))

/-! ## The Sylow subgroups of the dihedral group of order 12 -/

section D6
open DihedralGroup
abbrev D6 := DihedralGroup 6

def sSet (i : ZMod 6) : Finset D6 := {1, r 3, sr i, sr (i + 3)}

def S2 (i : ZMod 6) : Subgroup D6 where
  carrier := sSet i
  one_mem' := by revert i; decide
  mul_mem' := by
    have : ∀ i, ∀ a ∈ sSet i, ∀ b ∈ sSet i, a * b ∈ sSet i := by decide
    intro a b ha hb
    exact this i a ha b hb
  inv_mem' := by
    have : ∀ i, ∀ a ∈ sSet i, a⁻¹ ∈ sSet i := by decide
    intro a ha
    exact this i a ha

def R3 : Subgroup D6 where
  carrier := ({1, r 2, r 4} : Finset D6)
  one_mem' := by decide
  mul_mem' := by
    have : ∀ a ∈ ({1, r 2, r 4} : Finset D6), ∀ b ∈ ({1, r 2, r 4} : Finset D6),
        a * b ∈ ({1, r 2, r 4} : Finset D6) := by decide
    intro a b ha hb
    exact this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ ({1, r 2, r 4} : Finset D6), a⁻¹ ∈ ({1, r 2, r 4} : Finset D6) := by decide
    intro a ha
    exact this a ha

lemma cardSub (H : Subgroup D6) (s : Finset D6) (h : (H : Set D6) = s) : Nat.card H = s.card := by
  change Nat.card (H : Set D6) = _
  rw [h, Nat.card_coe_set_eq, ncard_coe_finset]

/-- `x.grp.sylow.conjugacy-and-counting.01.solution`. -/
theorem d6Sylow :
    (∀ i : ZMod 6, (S2 i : Set D6) = {1, r 3, sr i, sr (i + 3)}) ∧
    Function.Injective (fun j : Fin 3 => S2 (j.val : ZMod 6)) ∧
    Set.range (fun P : Sylow 2 D6 => (P : Subgroup D6)) =
      Set.range (fun j : Fin 3 => S2 (j.val : ZMod 6)) ∧
    Nat.card (Sylow 2 D6) = 3 ∧
    (∀ j : Fin 3, Subgroup.normalizer (S2 (j.val : ZMod 6) : Set D6) = S2 (j.val : ZMod 6)) ∧
    Nat.card (Sylow 3 D6) = 1 ∧ (∀ P : Sylow 3 D6, (P : Subgroup D6) = R3) ∧
    (R3 : Set D6) = {1, r 2, r 4} ∧ ¬ Nat.card (Sylow 2 D6) ≡ 1 [MOD 4] ∧
    (∀ x : D6, r 3 * x = x * r 3) ∧ (∀ i : ZMod 6, orderOf (sr i : D6) = 2) ∧
    (∀ x : D6, orderOf x = 3 ↔ x = r 2 ∨ x = r 4) ∧
    (∀ i j : Fin 3, i ≠ j →
      (S2 (i.val : ZMod 6) : Set D6) ∩ S2 (j.val : ZMod 6) = {1, r 3} ∧
      Nat.card (S2 (i.val : ZMod 6)) = 2 * ({1, r 3} : Set D6).ncard) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG : Nat.card D6 = 12 := by rw [DihedralGroup.nat_card]
  have coe : ∀ i : ZMod 6, (S2 i : Set D6) = {1, r 3, sr i, sr (i + 3)} := by
    intro i
    change (sSet i : Set D6) = _
    simp [sSet]
  have c4 : ∀ j : Fin 3, Nat.card (S2 (j.val : ZMod 6)) = 2 ^ 2 := by
    intro j
    rw [cardSub _ (sSet (j.val : ZMod 6)) rfl]
    revert j; decide
  have syl : ∀ j : Fin 3, ∃ P : Sylow 2 D6, (P : Subgroup D6) = S2 (j.val : ZMod 6) :=
    fun j => sylowOfCard _ (c4 j) (m := 3) (by rw [hG]; norm_num) (by norm_num)
  choose f hf using syl
  have inj : Function.Injective (fun j : Fin 3 => S2 (j.val : ZMod 6)) := by
    have d : ∀ i j : Fin 3, sSet (i.val : ZMod 6) = sSet (j.val : ZMod 6) → i = j := by decide
    intro i j h
    apply d
    exact Finset.coe_injective (congrArg (fun U : Subgroup D6 => (U : Set D6)) h)
  have finj : Function.Injective f := fun i j h => inj (by simp only [← hf, h])
  have idx : (S2 ((0 : Fin 3).val : ZMod 6)).index = 3 := by
    have e := (S2 ((0 : Fin 3).val : ZMod 6)).index_mul_card
    rw [c4, hG] at e
    omega
  have le : Nat.card (Sylow 2 D6) ≤ 3 := by
    have d := (f 0).card_dvd_index
    rw [hf, idx] at d
    exact Nat.le_of_dvd (by norm_num) d
  have ge : 3 ≤ Nat.card (Sylow 2 D6) := by
    simpa using Nat.card_le_card_of_injective f finj
  have n2 : Nat.card (Sylow 2 D6) = 3 := le_antisymm le ge
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨finj, by rw [n2, Nat.card_fin]⟩).2
  have range : Set.range (fun P : Sylow 2 D6 => (P : Subgroup D6)) =
      Set.range (fun j : Fin 3 => S2 (j.val : ZMod 6)) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨P, rfl⟩
      obtain ⟨j, rfl⟩ := surj P
      exact ⟨j, (hf j).symm⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨f j, hf j⟩
  have norm : ∀ j : Fin 3,
      Subgroup.normalizer (S2 (j.val : ZMod 6) : Set D6) = S2 (j.val : ZMod 6) := by
    intro j
    have i3 := (f j).card_eq_index_normalizer
    rw [n2] at i3
    have e := (Subgroup.normalizer ((f j : Subgroup D6) : Set D6)).index_mul_card
    have i3' : 3 = (Subgroup.normalizer ((f j : Subgroup D6) : Set D6)).index := i3
    rw [← i3', hG] at e
    rw [hf] at e
    exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [c4]; omega)).symm
  have only3 : ∀ H : Subgroup D6, Nat.card H = 3 → H = R3 := by
    intro H hH
    have d : ∀ x : D6, x ^ 3 = 1 → x ∈ ({1, r 2, r 4} : Finset D6) := by decide
    have hr : Nat.card R3 = 3 := by rw [cardSub R3 {1, r 2, r 4} rfl]; decide
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => d x ?_) (by omega)
    have : (⟨x, hx⟩ : H) ^ 3 = 1 := by rw [← hH]; exact pow_card_eq_one'
    exact congrArg Subtype.val this
  have s3 : ∀ P : Sylow 3 D6, (P : Subgroup D6) = R3 := by
    intro P
    obtain ⟨Q, hQ⟩ := sylowOfCard (G := D6) (p := 3) (k := 1) (m := 4) R3
      (by rw [cardSub R3 {1, r 2, r 4} rfl]; decide) (by rw [hG]; norm_num) (by norm_num)
    obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp P.isPGroup
    have dv := (P : Subgroup D6).card_subgroup_dvd_card
    have qc : Nat.card (Q : Subgroup D6) = 3 := by
      rw [hQ, cardSub R3 {1, r 2, r 4} rfl]; decide
    have pc : Nat.card (P : Subgroup D6) = 3 := by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq D6 Q P
      rw [← hg]
      exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (Q : Subgroup D6)).toEquiv).symm.trans qc
    exact only3 _ pc
  have n3 : Nat.card (Sylow 3 D6) = 1 := by
    have : Subsingleton (Sylow 3 D6) := ⟨fun P Q => Sylow.ext ((s3 P).trans (s3 Q).symm)⟩
    exact Nat.card_of_subsingleton default
  refine ⟨coe, inj, range, n2, norm, n3, s3, by change (({1, r 2, r 4} : Finset D6) : Set D6) = _; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [n2]
    decide
  · decide
  · intro i
    have d : ∀ i : ZMod 6, (sr i : D6) ^ 2 = 1 ∧ (sr i : D6) ≠ 1 := by decide
    exact orderOf_eq_prime (d i).1 (d i).2
  · intro x
    have d : ∀ x : D6, x ^ 3 = 1 ∧ x ≠ 1 ↔ x = r 2 ∨ x = r 4 := by decide
    rw [← d]
    constructor
    · intro h
      refine ⟨by rw [← h]; exact pow_orderOf_eq_one x, ?_⟩
      rintro rfl
      simp at h
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime a b
  · intro i j h
    have d : ∀ i j : Fin 3, i ≠ j → sSet (i.val : ZMod 6) ∩ sSet (j.val : ZMod 6) = {1, r 3} := by
      decide
    have two : ({1, r 3} : Set D6).ncard = 2 := ncard_pair (by decide)
    refine ⟨?_, by rw [c4, two]; norm_num⟩
    change (sSet (i.val : ZMod 6) : Set D6) ∩ (sSet (j.val : ZMod 6) : Set D6) = _
    rw [← Finset.coe_inter, d i j h]
    simp

end D6

/-! ## The possible numbers of Sylow subgroups for orders 40, 56, 105 -/

lemma sylowNumber (G : Type*) [Group G] [Finite G] (p n m : ℕ) [Fact p.Prime]
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (m0 : m ≠ 0) :
    Nat.card (Sylow p G) ∈ m.divisors.filter (fun d => d % p = 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have pc : Nat.card (P : Subgroup G) = p ^ n := by
    rw [P.card_eq_multiplicity, hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
      FunLike.coe_add, Pi.add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have idx : (P : Subgroup G).index = m := by
    have e := (P : Subgroup G).index_mul_card
    rw [pc, hG, mul_comm (p ^ n)] at e
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) e
  rw [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨idx ▸ P.card_dvd_index, m0⟩, ?_⟩
  have := card_sylow_modEq_one p G
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hp.one_lt] at this

/-- `x.grp.sylow.conjugacy-and-counting.03.solution`. -/
theorem sylowLists :
    ((Nat.divisors 5).filter (fun d => d % 2 = 1) = {1, 5} ∧
      (Nat.divisors 8).filter (fun d => d % 5 = 1) = {1} ∧
      (Nat.divisors 7).filter (fun d => d % 2 = 1) = {1, 7} ∧
      (Nat.divisors 8).filter (fun d => d % 7 = 1) = {1, 8} ∧
      (Nat.divisors 35).filter (fun d => d % 3 = 1) = {1, 7} ∧
      (Nat.divisors 21).filter (fun d => d % 5 = 1) = {1, 21} ∧
      (Nat.divisors 15).filter (fun d => d % 7 = 1) = {1, 15}) ∧
    (Nat.primeFactors 40 = {2, 5} ∧ Nat.primeFactors 56 = {2, 7} ∧
      Nat.primeFactors 105 = {3, 5, 7}) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 40 →
      Nat.card (Sylow 2 G) ∈ ({1, 5} : Finset ℕ) ∧ Nat.card (Sylow 5 G) = 1 ∧
      ∀ P : Sylow 5 G, (P : Subgroup G).Normal) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 56 →
      Nat.card (Sylow 2 G) ∈ ({1, 7} : Finset ℕ) ∧ Nat.card (Sylow 7 G) ∈ ({1, 8} : Finset ℕ)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 105 →
      Nat.card (Sylow 3 G) ∈ ({1, 7} : Finset ℕ) ∧ Nat.card (Sylow 5 G) ∈ ({1, 21} : Finset ℕ) ∧
      Nat.card (Sylow 7 G) ∈ ({1, 15} : Finset ℕ)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ P : Sylow p G,
      ((P : Subgroup G).Normal ↔ Nat.card (Sylow p G) = 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have l1 : (Nat.divisors 5).filter (fun d => d % 2 = 1) = {1, 5} := by decide
  have l2 : (Nat.divisors 8).filter (fun d => d % 5 = 1) = {1} := by decide
  have l3 : (Nat.divisors 7).filter (fun d => d % 2 = 1) = {1, 7} := by decide
  have l4 : (Nat.divisors 8).filter (fun d => d % 7 = 1) = {1, 8} := by decide
  have l5 : (Nat.divisors 35).filter (fun d => d % 3 = 1) = {1, 7} := by decide
  have l6 : (Nat.divisors 21).filter (fun d => d % 5 = 1) = {1, 21} := by decide
  have l7 : (Nat.divisors 15).filter (fun d => d % 7 = 1) = {1, 15} := by decide
  refine ⟨⟨l1, l2, l3, l4, l5, l6, l7⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have pf : ∀ n : ℕ, n ≠ 0 → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) →
        (∀ p ∈ Finset.range (n+1), p.Prime → p ∣ n → p ∈ s) → n.primeFactors = s := by
      intro n n0 s h1 h2
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, -⟩
        exact h2 p (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) hd))) hp hd
      · intro h
        exact ⟨(h1 p h).1, (h1 p h).2, n0⟩
    refine ⟨pf 40 (by norm_num) _ ?_ (by decide +kernel), pf 56 (by norm_num) _ ?_ (by decide +kernel),
      pf 105 (by norm_num) _ ?_ (by decide +kernel)⟩ <;>
      · intro p hp
        fin_cases hp <;> norm_num
  · intro G _ _ h
    have a := sylowNumber G 2 3 5 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    have b := sylowNumber G 5 1 8 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    rw [l1] at a
    rw [l2, Finset.mem_singleton] at b
    refine ⟨a, b, fun P => ?_⟩
    have : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp b).1
    exact P.normal_of_subsingleton
  · intro G _ _ h
    have a := sylowNumber G 2 3 7 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    have b := sylowNumber G 7 1 8 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    rw [l3] at a
    rw [l4] at b
    exact ⟨a, b⟩
  · intro G _ _ h
    have a := sylowNumber G 3 1 35 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    have b := sylowNumber G 5 1 21 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    have c := sylowNumber G 7 1 15 (by rw [h]; norm_num) (by norm_num) (by norm_num)
    rw [l5] at a
    rw [l6] at b
    rw [l7] at c
    exact ⟨a, b, c⟩
  · intro G _ _ p hp P
    have : Fact p.Prime := ⟨hp⟩
    constructor
    · intro h
      have := Sylow.unique_of_normal P h
      exact Nat.card_unique
    · intro h
      have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h).1
      exact P.normal_of_subsingleton

/-! ## The faulty step in an argument for conjugacy -/

lemma fixedIff {G : Type*} [Group G] (g : G) (R : Subgroup G) :
    ConjAct.toConjAct g • R = R ↔ g ∈ Subgroup.normalizer (R : Set G) := by
  have mem : ∀ x, x ∈ ConjAct.toConjAct g • R ↔ g⁻¹ * x * g ∈ R := by
    intro x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul,
      inv_inv]
  constructor
  · intro h
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have := mem (g * x * g⁻¹)
    rw [h] at this
    rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group] at this
    exact this.symm
  · intro h
    ext x
    rw [mem]
    have := (Subgroup.mem_normalizer_iff.mp h) (g⁻¹ * x * g)
    rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this

/-- The set of conjugates of `A`. -/
abbrev Om {G : Type*} [Group G] (A : Subgroup G) := orbit (ConjAct G) A

abbrev Ac {G : Type*} [Group G] (A : Subgroup G) : Subgroup (ConjAct G) :=
  A.map (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom

/-- Step (2) of the argument. -/
def StepTwo (G : Type*) [Group G] (p : ℕ) (A : Subgroup G) : Prop :=
  ∀ R ∈ Om A, ∀ T : Subgroup G, IsPGroup p T → T ≤ Subgroup.normalizer (R : Set G) → T ≤ R

lemma omCard {G : Type*} [Group G] {A : Subgroup G} {R : Subgroup G} (h : R ∈ Om A) :
    Nat.card R = Nat.card A := by
  obtain ⟨g, rfl⟩ := h
  exact (Nat.card_congr (Subgroup.equivSMul g A).toEquiv).symm

lemma fixes {G : Type*} [Group G] (B : Subgroup G) {A : Subgroup G} (R : Om A) :
    R ∈ fixedPoints (Ac B) (Om A) ↔ B ≤ Subgroup.normalizer (R.1 : Set G) := by
  constructor
  · intro h b hb
    have := h ⟨ConjAct.toConjAct b, ⟨b, hb, rfl⟩⟩
    exact (fixedIff b R.1).mp (congrArg Subtype.val this)
  · rintro h ⟨_, b, hb, rfl⟩
    exact Subtype.ext ((fixedIff b R.1).mpr (h hb))

lemma congruence {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (A B : Subgroup G)
    (hB : Nat.card B = p) :
    Nat.card (Om A) ≡ Nat.card (fixedPoints (Ac B) (Om A)) [MOD p] := by
  have : Finite (Subgroup G) := Finite.of_injective _ (SetLike.coe_injective (A := Subgroup G))
  have pg : IsPGroup p (Ac B) := by
    have : IsPGroup p B := IsPGroup.of_card (n := 1) (by rw [hB, pow_one])
    exact this.map _
  exact pg.card_modEq_card_fixedPoints (Om A)

lemma steps (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (A B : Subgroup G)
    (hA : Nat.card A = p) (hB : Nat.card B = p) :
      (StepTwo G p A → ∀ R : Om A, R ∈ fixedPoints (Ac A) (Om A) ↔ R.1 = A) ∧
      (StepTwo G p A → Nat.card (Om A) ≡ 1 [MOD p]) ∧
      (Nat.card (Om A) ≡ 1 [MOD p] → ∃ R : Om A, R ∈ fixedPoints (Ac B) (Om A)) ∧
      (StepTwo G p A → ∀ R : Om A, R ∈ fixedPoints (Ac B) (Om A) →
        B ≤ R.1 ∧ B = R.1 ∧ ∃ g : G, B = A.map (MulAut.conj g).toMonoidHom) := by
  have : Fact p.Prime := ⟨hp⟩
  have pA : IsPGroup p A := IsPGroup.of_card (n := 1) (by rw [hA, pow_one])
  have pB : IsPGroup p B := IsPGroup.of_card (n := 1) (by rw [hB, pow_one])
  have three : StepTwo G p A → ∀ R : Om A, R ∈ fixedPoints (Ac A) (Om A) ↔ R.1 = A := by
    intro two R
    rw [fixes]
    constructor
    · intro h
      have le := two R.1 R.2 A pA h
      exact (Subgroup.eq_of_le_of_card_ge le (by rw [omCard R.2])).symm
    · intro h
      rw [h]; exact Subgroup.le_normalizer
  have four : StepTwo G p A → Nat.card (Om A) ≡ 1 [MOD p] := by
    intro two
    have one : Nat.card (fixedPoints (Ac A) (Om A)) = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => ?_⟩,
        ⟨⟨⟨A, mem_orbit_self A⟩, (three two _).mpr rfl⟩⟩⟩
      exact Subtype.ext (Subtype.ext (((three two _).mp x.2).trans ((three two _).mp y.2).symm))
    exact one ▸ congruence A A hA
  refine ⟨three, four, ?_, ?_⟩
  · intro h
    have c := (congruence A B hB).symm.trans h
    have : Nat.card (fixedPoints (Ac B) (Om A)) ≠ 0 := by
      intro z
      rw [z] at c
      exact hp.one_lt.ne' (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp c.symm))
    obtain ⟨⟨R, hR⟩⟩ := (Nat.card_ne_zero.mp this).1
    exact ⟨R, hR⟩
  · intro two R hR
    have le := two R.1 R.2 B pB ((fixes B R).mp hR)
    have eq : B = R.1 := Subgroup.eq_of_le_of_card_ge le (by rw [omCard R.2, hA, hB])
    obtain ⟨g, hg⟩ := R.2
    refine ⟨le, eq, ConjAct.ofConjAct g, eq.trans (hg.symm.trans ?_)⟩
    rfl

/-- `x.grp.sylow.conjugacy-and-counting.07.solution`. -/
theorem faultyStep :
    (∃ R T : Subgroup V4, Nat.card R = 2 ∧ Nat.card T = 2 ∧ IsPGroup 2 T ∧
      T ≤ Subgroup.normalizer (R : Set V4) ∧ ¬ T ≤ R ∧ ¬ StepTwo V4 2 R) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ A B : Subgroup G,
      Nat.card A = p → Nat.card B = p →
      (∀ R : Om A, (R ∈ fixedPoints (Ac A) (Om A) ↔ A ≤ Subgroup.normalizer (R.1 : Set G)) ∧
        (R ∈ fixedPoints (Ac B) (Om A) ↔ B ≤ Subgroup.normalizer (R.1 : Set G))) ∧
      (StepTwo G p A → ∀ R : Om A, R ∈ fixedPoints (Ac A) (Om A) ↔ R.1 = A) ∧
      (StepTwo G p A → Nat.card (Om A) ≡ 1 [MOD p]) ∧
      (Nat.card (Om A) ≡ 1 [MOD p] → ∃ R : Om A, R ∈ fixedPoints (Ac B) (Om A)) ∧
      (StepTwo G p A → ∀ R : Om A, R ∈ fixedPoints (Ac B) (Om A) →
        B ≤ R.1 ∧ B = R.1 ∧ ∃ g : G, B = A.map (MulAut.conj g).toMonoidHom)) ∧
    (¬ ∀ A B : Subgroup V4, Nat.card A = 2 → Nat.card B = 2 →
      ∃ g : V4, A.map (MulAut.conj g).toMonoidHom = B) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime → p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
      (∀ H : Subgroup G, Nat.card H = p → ∃ P : Sylow p G, (P : Subgroup G) = H) ∧
      (∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) ∧
      ∀ A B : Subgroup G, Nat.card A = p → Nat.card B = p →
        StepTwo G p A ∧ ∃ g : G, B = A.map (MulAut.conj g).toMonoidHom) := by
  have vw := sameOrderWitness
  have three : Nat.card {H : Subgroup V4 // Nat.card H = 2} = 3 := vw.1.2.1
  have : Nontrivial {H : Subgroup V4 // Nat.card H = 2} :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, ne⟩ := exists_pair_ne {H : Subgroup V4 // Nat.card H = 2}
  have ne' : A ≠ B := fun h => ne (Subtype.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have pg : IsPGroup 2 B := IsPGroup.of_card (n := 1) (by rw [hB, pow_one])
    have nz : B ≤ Subgroup.normalizer (A : Set V4) := by
      rw [Subgroup.normalizer_eq_top]; exact le_top
    have nle : ¬ B ≤ A := fun h => ne' (Subgroup.eq_of_le_of_card_ge h (by omega)).symm
    exact ⟨A, B, hA, hB, pg, nz, nle, fun two => nle (two A (mem_orbit_self A) B pg nz)⟩
  · intro G _ _ p hp A B hA hB
    exact ⟨fun R => ⟨fixes A R, fixes B R⟩, steps G p hp A B hA hB⟩
  · intro h
    exact ne' (vw.1.2.2.2 A B (h A B hA hB))
  · intro G _ _ p hp hd hnd
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, hm⟩ := hd
    have pm : ¬ p ∣ m := fun ⟨t, ht⟩ => hnd ⟨t, by rw [hm, ht, pow_two, mul_assoc]⟩
    have syl : ∀ H : Subgroup G, Nat.card H = p → ∃ P : Sylow p G, (P : Subgroup G) = H :=
      fun H hH => sylowOfCard H (k := 1) (m := m) (by rw [hH, pow_one]) (by rw [hm, pow_one]) pm
    have all : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p := by
      intro P
      obtain ⟨H, hH⟩ := exists_prime_orderOf_dvd_card' p (G := G) ⟨m, hm⟩
      obtain ⟨Q, hQ⟩ := syl (Subgroup.zpowers H) (by rw [Nat.card_zpowers, hH])
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q P
      have qc : Nat.card (Q : Subgroup G) = p := by rw [hQ, Nat.card_zpowers, hH]
      rw [← hg]
      exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (Q : Subgroup G)).toEquiv).symm.trans qc
    refine ⟨syl, all, fun A B hA hB => ?_⟩
    have two : StepTwo G p A := by
      intro R hR T hT le
      obtain ⟨P, hP⟩ := syl R ((omCard hR).trans hA)
      have e : T ⊓ Subgroup.normalizer ((P : Subgroup G) : Set G) = T ⊓ (P : Subgroup G) :=
        hT.inf_normalizer_sylow P
      rw [hP, inf_eq_left.mpr le] at e
      exact e ▸ inf_le_right
    have s := steps G p hp A B hA hB
    obtain ⟨R, hR⟩ := s.2.2.1 (s.2.1 two)
    exact ⟨two, (s.2.2.2 two R hR).2.2⟩

/-! ## Transitive actions and Sylow subgroups -/

/-- `x.grp.sylow.conjugacy-and-counting.13.solution`. -/
theorem transitiveSylow (G X : Type*) [Group G] [Finite G] [MulAction G X] [IsPretransitive G X]
    [Nonempty X] (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    (∀ k : ℕ, Nat.card X = p ^ k → IsPretransitive P X) ∧
    (¬ p ∣ Nat.card X → (∃ y : X, ∀ g ∈ (P : Subgroup G), g • y = y) ∧
      ∀ x : X, ∃ Q : Sylow p G, (Q : Subgroup G) ≤ stabilizer G x) := by
  have hp : p.Prime := Fact.out
  have : Finite X := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact Finite.of_surjective (fun g : G => g • x) (exists_smul_eq G x)
  constructor
  · intro k hk
    refine ⟨fun x y => ?_⟩
    have horb : orbit (P : Subgroup G) x = univ := by
      obtain ⟨n, m, hm, hG⟩ : ∃ n m, ¬ p ∣ m ∧ Nat.card G = p ^ n * m :=
        ⟨_, _, Nat.not_dvd_ordCompl hp Nat.card_pos.ne', (Nat.ordProj_mul_ordCompl_eq_self _ p).symm⟩
      have pc : Nat.card (P : Subgroup G) = p ^ n := by
        rw [P.card_eq_multiplicity, hG,
          Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by rintro rfl; exact hm (dvd_zero p)),
          FunLike.coe_add, Pi.add_apply, Nat.factorization_pow_self hp,
          Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
      have sx : p ^ k * Nat.card (stabilizer G x) = p ^ n * m := by
        rw [← hk, ← hG]
        have e := (stabilizer G x).index_mul_card
        rwa [index_stabilizer_of_transitive] at e
      have kn : k ≤ n := by
        have d : p ^ k ∣ p ^ n * m := ⟨_, sx.symm⟩
        exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          (((hp.coprime_iff_not_dvd.mpr hm).pow_left k).dvd_of_dvd_mul_right d)
      have sc : Nat.card (stabilizer G x) = p ^ (n - k) * m := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
        rw [sx, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' kn]
      let I := stabilizer (P : Subgroup G) x
      obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_subgroup I)
      have dv : p ^ j ∣ p ^ (n - k) * m := by
        rw [← hj, ← sc]
        let f : I →* stabilizer G x :=
          { toFun := fun a => ⟨a.1.1, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl }
        exact Subgroup.card_dvd_of_injective f fun a b h =>
          Subtype.ext (Subtype.ext (congrArg (fun z : stabilizer G x => (z : G)) h))
      have le : p ^ j ≤ p ^ (n - k) := Nat.le_of_dvd (pow_pos hp.pos _)
        (((hp.coprime_iff_not_dvd.mpr hm).pow_left j).dvd_of_dvd_mul_right dv)
      have os : (orbit (P : Subgroup G) x).ncard * p ^ j = p ^ n := by
        have e := I.index_mul_card
        rw [index_stabilizer, hj, pc] at e
        exact e
      apply eq_of_subset_of_ncard_le (subset_univ _) _ (toFinite _)
      rw [ncard_univ, hk]
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.pos (n - k))
      rw [← pow_add, Nat.add_sub_cancel' kn, ← os]
      exact Nat.mul_le_mul_left _ le
    exact (horb ▸ mem_univ y : y ∈ orbit (P : Subgroup G) x)
  · intro h
    obtain ⟨y, hy⟩ := P.isPGroup.nonempty_fixed_point_of_prime_not_dvd_card X h
    have fy : ∀ g ∈ (P : Subgroup G), g • y = y := fun g hg => hy ⟨g, hg⟩
    refine ⟨⟨y, fy⟩, fun x => ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G y x
    refine ⟨g • P, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    change (g * a * g⁻¹) • g • y = g • y
    rw [smul_smul, inv_mul_cancel_right, mul_smul, fy a ha]

/-! ## The orbits of `A₄` on its subsets of size four -/

section A4
abbrev A4 := alternatingGroup (Fin 4)

def mkA (g : S4) (h : Equiv.Perm.sign g = 1) : A4 := ⟨g, Equiv.Perm.mem_alternatingGroup.mpr h⟩

def el : Fin 12 → A4 :=
  ![mkA (1) (by decide),
    mkA (swap 0 1 * swap 2 3) (by decide),
    mkA (swap 0 2 * swap 1 3) (by decide),
    mkA (swap 0 3 * swap 1 2) (by decide),
    mkA (swap 0 1 * swap 1 2) (by decide),
    mkA (swap 0 2 * swap 2 1) (by decide),
    mkA (swap 0 1 * swap 1 3) (by decide),
    mkA (swap 0 3 * swap 3 1) (by decide),
    mkA (swap 0 2 * swap 2 3) (by decide),
    mkA (swap 0 3 * swap 3 2) (by decide),
    mkA (swap 1 2 * swap 2 3) (by decide),
    mkA (swap 1 3 * swap 3 2) (by decide)]

lemma a4card : Nat.card A4 = 12 := by
  rw [nat_card_alternatingGroup]; simp [Nat.factorial]

lemma elBij : Function.Bijective el := by
  have inj : Function.Injective el := by
    have d : ∀ i j : Fin 12, el i = el j → i = j := by decide
    exact fun i j => d i j
  exact (Nat.bijective_iff_injective_and_card el).mpr ⟨inj, by rw [a4card, Nat.card_fin]⟩

noncomputable def E : Fin 12 ≃ A4 := Equiv.ofBijective el elBij

def tab : Fin 12 → Fin 12 → Fin 12 :=
  ![![0,1,2,3,4,5,6,7,8,9,10,11], ![1,0,3,2,11,9,10,8,7,5,6,4], ![2,3,0,1,7,10,9,4,11,6,5,8],
    ![3,2,1,0,8,6,5,11,4,10,9,7], ![4,8,11,7,5,0,2,9,10,3,1,6], ![5,10,6,9,0,4,11,3,1,7,8,2],
    ![6,9,5,10,3,8,7,0,2,11,4,1], ![7,11,8,4,10,2,0,6,5,1,3,9], ![8,4,7,11,6,3,1,10,9,0,2,5],
    ![9,6,10,5,1,11,4,2,0,8,7,3], ![10,5,9,6,2,7,8,1,3,4,11,0], ![11,7,4,8,9,1,3,5,6,2,0,10]]

lemma tabOk : ∀ g x : Fin 12, el (tab g x) = el g * el x := by decide +kernel

def act (g : Fin 12) (s : Finset (Fin 12)) : Finset (Fin 12) := s.image (tab g)

/-- The subsets of `A₄` with four elements. -/
abbrev X := Set.powersetCard A4 4

/-- Whether `g` maps a subset into itself, computed in the table. -/
def fx (g : Fin 12) (s : Finset (Fin 12)) : Bool := decide (∀ x ∈ s, tab g x ∈ s)

lemma actIff (g : Fin 12) (s : Finset (Fin 12)) : act g s = s ↔ fx g s = true := by
  rw [fx, decide_eq_true_iff]
  have inj : Function.Injective (tab g) := by
    intro a b h
    apply elBij.1
    have e := congrArg el h
    rw [tabOk, tabOk] at e
    exact mul_left_cancel e
  constructor
  · intro h x hx
    rw [← h]
    exact Finset.mem_image_of_mem _ hx
  · intro h
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h) ?_
    exact (Finset.card_image_of_injective s inj).ge

/-- The number of elements that fix a subset. -/
def stabN (s : Finset (Fin 12)) : ℕ := (Finset.univ.filter fun g => fx g s = true).card

def all4 : Finset (Finset (Fin 12)) := (Finset.univ : Finset (Fin 12)).powersetCard 4

lemma count4 : (all4.filter fun s => stabN s = 4).card = 3 := by decide +kernel
lemma count2 : (all4.filter fun s => stabN s = 2).card = 36 := by decide +kernel
lemma count1 : (all4.filter fun s => stabN s = 1).card = 456 := by decide +kernel
-- the three classes are disjoint and together have as many members as there are subsets
lemma stabVals : ∀ s ∈ all4, stabN s = 1 ∨ stabN s = 2 ∨ stabN s = 4 := by
  have d1 : Disjoint (all4.filter fun s => stabN s = 1) (all4.filter fun s => stabN s = 2) :=
    Finset.disjoint_filter.mpr fun _ _ a b => by omega
  have d2 : Disjoint ((all4.filter fun s => stabN s = 1) ∪ (all4.filter fun s => stabN s = 2))
      (all4.filter fun s => stabN s = 4) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ a b => by omega,
      Finset.disjoint_filter.mpr fun _ _ a b => by omega⟩
  have u : (all4.filter fun s => stabN s = 1) ∪ (all4.filter fun s => stabN s = 2) ∪
      (all4.filter fun s => stabN s = 4) = all4 := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)) ?_
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, count1, count2, count4,
      all4, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide +kernel
  intro s hs
  rw [← u, Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter,
    Finset.mem_filter] at hs
  rcases hs with (h | h) | h
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

lemma countFix : ∀ g ∈ ({1, 2, 3} : Finset (Fin 12)),
    (all4.filter fun s => fx g s = true).card = 15 := by decide +kernel
lemma countExact : ∀ g ∈ ({1, 2, 3} : Finset (Fin 12)),
    (all4.filter fun s => (Finset.univ.filter fun h => fx h s = true) = {0, g}).card = 12 := by
  decide +kernel

noncomputable def toX (s : {s : Finset (Fin 12) // s ∈ all4}) : X :=
  ⟨s.1.map E.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map]
    exact (Finset.mem_powersetCard.mp s.2).2⟩

lemma toXBij : Function.Bijective toX := by
  constructor
  · intro s t h
    exact Subtype.ext (Finset.map_injective E.toEmbedding (congrArg Subtype.val h))
  · intro S
    have c : (S.1.map E.symm.toEmbedding) ∈ all4 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_map]
      exact Set.powersetCard.mem_iff.mp S.2
    refine ⟨⟨_, c⟩, Subtype.ext ?_⟩
    change (S.1.map E.symm.toEmbedding).map E.toEmbedding = S.1
    ext a
    simp

lemma countX (Q : X → Prop) (R : Finset (Fin 12) → Prop) [DecidablePred R]
    (h : ∀ s, Q (toX s) ↔ R s.1) : Nat.card {S : X // Q S} = (all4.filter R).card := by
  rw [← Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective toX toXBij)
    (p := fun s => R s.1) (q := Q) (fun s => (h s).symm)),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ all4) R)]
  exact Nat.subtype_card _ (fun x => by simp)

lemma fixIff (g : Fin 12) (s : {s : Finset (Fin 12) // s ∈ all4}) :
    el g • toX s = toX s ↔ act g s.1 = s.1 := by
  have e : ((el g • toX s : X) : Finset A4) = (act g s.1).map E.toEmbedding := by
    rw [Set.powersetCard.coe_smul]
    change el g • (s.1.map E.toEmbedding) = _
    rw [act, Finset.map_eq_image, Finset.map_eq_image, Finset.smul_finset_def, Finset.image_image,
      Finset.image_image]
    apply Finset.image_congr
    intro x _
    exact (tabOk g x).symm
  rw [← Subtype.coe_inj, e]
  exact (Finset.map_injective E.toEmbedding).eq_iff

lemma stabCard (s : {s : Finset (Fin 12) // s ∈ all4}) :
    Nat.card (stabilizer A4 (toX s)) = stabN s.1 := by
  have e : {g : Fin 12 // fx g s.1 = true} ≃ stabilizer A4 (toX s) :=
    Equiv.subtypeEquiv E (fun g => (((fixIff g s).trans (actIff g s.1))).symm)
  rw [← Nat.card_congr e]
  exact Nat.subtype_card _ (fun x => by simp)

lemma orbitCount (G Y : Type*) [Group G] [MulAction G Y] [Finite Y] (d : ℕ) :
    Nat.card {y : Y // Nat.card (orbit G y) = d} =
      d * Nat.card {ω : orbitRel.Quotient G Y // Nat.card ω.orbit = d} := by
  classical
  have key : ∀ (ω : orbitRel.Quotient G Y) (y : Y), y ∈ ω.orbit → orbit G y = ω.orbit := by
    intro ω y hy
    rw [orbitRel.Quotient.mem_orbit] at hy
    rw [← hy]
    rfl
  let e : {y : Y // Nat.card (orbit G y) = d} ≃
      Σ ω : {ω : orbitRel.Quotient G Y // Nat.card ω.orbit = d}, ω.1.orbit :=
    { toFun := fun y => ⟨⟨Quotient.mk'' y.1, by
          rw [← key _ y.1 (orbitRel.Quotient.mem_orbit.mpr rfl)]; exact y.2⟩,
          ⟨y.1, orbitRel.Quotient.mem_orbit.mpr rfl⟩⟩
      invFun := fun z => ⟨z.2.1, by rw [key _ _ z.2.2]; exact z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨ω, hω⟩, ⟨y, hy⟩⟩
        have h : (Quotient.mk'' y : orbitRel.Quotient G Y) = ω := orbitRel.Quotient.mem_orbit.mp hy
        subst h
        rfl }
  have := Fintype.ofFinite {ω : orbitRel.Quotient G Y // Nat.card ω.orbit = d}
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun ω _ => ω.2, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

def VA : Subgroup A4 where
  carrier := ({el 0, el 1, el 2, el 3} : Finset A4)
  one_mem' := by decide
  mul_mem' := by
    have : ∀ a ∈ ({el 0, el 1, el 2, el 3} : Finset A4), ∀ b ∈ ({el 0, el 1, el 2, el 3} : Finset A4),
        a * b ∈ ({el 0, el 1, el 2, el 3} : Finset A4) := by decide +kernel
    intro a b ha hb
    exact this a ha b hb
  inv_mem' := by
    have : ∀ a ∈ ({el 0, el 1, el 2, el 3} : Finset A4),
        a⁻¹ ∈ ({el 0, el 1, el 2, el 3} : Finset A4) := by decide +kernel
    intro a ha
    exact this a ha

lemma vaCard : Nat.card VA = 4 := by
  change Nat.card ((({el 0, el 1, el 2, el 3} : Finset A4)) : Set A4) = 4
  rw [Nat.card_coe_set_eq, ncard_coe_finset]
  decide +kernel

/-- `x.grp.sylow.existence.06.solution`. -/
theorem a4Orbits :
    Nat.card X = 495 ∧ (Nat.card (orbitRel.Quotient A4 X) = 45) ∧
    Nat.card {ω : orbitRel.Quotient A4 X // Nat.card ω.orbit = 3} = 1 ∧
    Nat.card {ω : orbitRel.Quotient A4 X // Nat.card ω.orbit = 6} = 6 ∧
    Nat.card {ω : orbitRel.Quotient A4 X // Nat.card ω.orbit = 12} = 38 ∧
    (∀ ω : orbitRel.Quotient A4 X,
      Nat.card ω.orbit = 3 ∨ Nat.card ω.orbit = 6 ∨ Nat.card ω.orbit = 12) ∧
    (∀ g : A4, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
    (Nat.card VA = 4 ∧ (VA : Set A4) = {el 0, el 1, el 2, el 3} ∧ VA.Normal ∧
      ∀ H : Subgroup A4, Nat.card H = 4 → H = VA) ∧
    Nat.card {H : Subgroup A4 // Nat.card H = 2} = 3 ∧
    Nat.card {S : X // Nat.card (stabilizer A4 S) = 4} = 3 ∧
    Nat.card {S : X // Nat.card (stabilizer A4 S) = 2} = 36 ∧
    Nat.card {S : X // Nat.card (stabilizer A4 S) = 1} = 456 ∧
    (∀ S : X, Nat.card (stabilizer A4 S) = 4 →
      stabilizer A4 S = VA ∧ ∃ t : A4, ((S : Finset A4) : Set A4) = (· * t) '' (VA : Set A4)) ∧
    (∀ H : Subgroup A4, Nat.card H = 2 →
      Nat.card {S : X // H ≤ stabilizer A4 S} = 15 ∧
      Nat.card {S : X // stabilizer A4 S = H} = 12) := by
  have c4 : Nat.card {S : X // Nat.card (stabilizer A4 S) = 4} = 3 :=
    (countX _ (fun s => stabN s = 4) (fun s => by rw [stabCard])).trans count4
  have c2 : Nat.card {S : X // Nat.card (stabilizer A4 S) = 2} = 36 :=
    (countX _ (fun s => stabN s = 2) (fun s => by rw [stabCard])).trans count2
  have c1 : Nat.card {S : X // Nat.card (stabilizer A4 S) = 1} = 456 :=
    (countX _ (fun s => stabN s = 1) (fun s => by rw [stabCard])).trans count1
  have vals : ∀ S : X, Nat.card (stabilizer A4 S) = 1 ∨ Nat.card (stabilizer A4 S) = 2 ∨
      Nat.card (stabilizer A4 S) = 4 := by
    intro S
    obtain ⟨s, rfl⟩ := toXBij.2 S
    rw [stabCard]
    exact stabVals s.1 s.2
  have prod : ∀ S : X, Nat.card (orbit A4 S) * Nat.card (stabilizer A4 S) = 12 := fun S =>
    (Arche.Lessons.Sylow.WielandtCounting.product S).trans a4card
  have size : ∀ d e : ℕ, d * e = 12 → ∀ S : X,
      (Nat.card (orbit A4 S) = d ↔ Nat.card (stabilizer A4 S) = e) := by
    intro d e h S
    have p := prod S
    constructor
    · intro hd
      rw [hd, ← h] at p
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by rintro rfl; omega)) p
    · intro he
      rw [he, ← h] at p
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by rintro rfl; omega)) p
  have orb : ∀ d e n : ℕ, d * e = 12 → Nat.card {S : X // Nat.card (stabilizer A4 S) = e} = d * n →
      Nat.card {ω : orbitRel.Quotient A4 X // Nat.card ω.orbit = d} = n := by
    intro d e n h hc
    have a := orbitCount A4 X d
    rw [Nat.card_congr (Equiv.subtypeEquivRight (size d e h)), hc] at a
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by rintro rfl; omega)) a).symm
  have o3 := orb 3 4 1 rfl c4
  have o6 := orb 6 2 6 rfl c2
  have o12 := orb 12 1 38 rfl c1
  have sizes : ∀ ω : orbitRel.Quotient A4 X,
      Nat.card ω.orbit = 3 ∨ Nat.card ω.orbit = 6 ∨ Nat.card ω.orbit = 12 := by
    intro ω
    induction ω using Quotient.inductionOn with | _ S
    change Nat.card (orbit A4 S) = 3 ∨ Nat.card (orbit A4 S) = 6 ∨ Nat.card (orbit A4 S) = 12
    rcases vals S with h | h | h
    · exact Or.inr (Or.inr ((size 12 1 rfl S).mpr h))
    · exact Or.inr (Or.inl ((size 6 2 rfl S).mpr h))
    · exact Or.inl ((size 3 4 rfl S).mpr h)
  have total : Nat.card (orbitRel.Quotient A4 X) = 45 := by
    classical
    have := Fintype.ofFinite (orbitRel.Quotient A4 X)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at o3 o6 o12
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have u : (Finset.univ : Finset (orbitRel.Quotient A4 X)) =
        Finset.univ.filter (fun ω => Nat.card ω.orbit = 3) ∪
        (Finset.univ.filter (fun ω => Nat.card ω.orbit = 6) ∪
          Finset.univ.filter (fun ω => Nat.card ω.orbit = 12)) := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact sizes ω
    rw [u, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, o3, o6, o12]
    · exact Finset.disjoint_filter.mpr fun _ _ a b => by omega
    · rw [Finset.disjoint_union_right]
      exact ⟨Finset.disjoint_filter.mpr fun _ _ a b => by omega,
        Finset.disjoint_filter.mpr fun _ _ a b => by omega⟩
  have ords : ∀ g : A4, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3 :=
    fullOrderWitness.2.2.1.2.2.1
  have vn : VA.Normal := by
    have d : ∀ g : A4, ∀ x ∈ ({el 0, el 1, el 2, el 3} : Finset A4),
        g * x * g⁻¹ ∈ ({el 0, el 1, el 2, el 3} : Finset A4) := by decide +kernel
    exact ⟨fun x hx g => d g x hx⟩
  have vu : ∀ H : Subgroup A4, Nat.card H = 4 → H = VA := by
    intro H hH
    have d : ∀ x : A4, x ^ 2 = 1 → x ∈ ({el 0, el 1, el 2, el 3} : Finset A4) := by decide +kernel
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => d x ?_) (by rw [vaCard, hH])
    have o : orderOf x ∣ 4 := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : H)
      rwa [Subgroup.orderOf_mk, hH] at this
    apply orderOf_dvd_iff_pow_eq_one.mp
    rcases ords x with h | h | h
    · rw [h]; norm_num
    · rw [h]
    · rw [h] at o; omega
  have three : Nat.card {H : Subgroup A4 // Nat.card H = 2} = 3 := by
    change count A4 2 = 3
    rw [countTwo]
    have iff : ∀ g : A4, orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 := by
      intro g
      constructor
      · intro h
        refine ⟨by rw [← h]; exact pow_orderOf_eq_one g, ?_⟩
        rintro rfl
        simp at h
      · rintro ⟨a, b⟩
        exact orderOf_eq_prime a b
    have d : (Finset.univ.filter fun g : A4 => g ^ 2 = 1 ∧ g ≠ 1).card = 3 := by decide +kernel
    rw [Nat.card_congr (Equiv.subtypeEquivRight iff)]
    exact (Nat.subtype_card _ (fun x => by simp)).trans d
  refine ⟨?_, total, o3, o6, o12, sizes, ords, ⟨vaCard, by simp [VA], vn, vu⟩, three, c4, c2, c1,
    ?_, ?_⟩
  · rw [Set.powersetCard.card, a4card]
    decide +kernel
  · intro S hS
    have hv : stabilizer A4 S = VA := vu _ hS
    refine ⟨hv, ?_⟩
    have st : stabilizer A4 S = stabilizer A4 ((S : Finset A4) : Set A4) := by
      convert Arche.Lessons.Sylow.WielandtCounting.stab S
    have card4 : ((S : Finset A4) : Set A4).ncard = 4 := by
      rw [ncard_coe_finset]; exact Set.powersetCard.mem_iff.mp S.2
    have lem := Arche.Lessons.Sylow.WielandtCounting.subsetLemma ((S : Finset A4) : Set A4)
      (toFinite _) (nonempty_of_ncard_ne_zero (by omega))
    have hs : stabilizer A4 ((S : Finset A4) : Set A4) = VA := st.symm.trans hv
    obtain ⟨L, t, e⟩ := lem.2.2.2.2.1.mp (by rw [hs, vaCard, card4])
    have hL := lem.2.2.2.2.2.1 L t e
    exact ⟨t, by rw [e, hL, hs]; rfl⟩
  · intro H hH
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic H := isCyclic_of_prime_card hH
    obtain ⟨⟨t, ht⟩, gen⟩ := IsCyclic.exists_generator (α := H)
    have zH : Subgroup.zpowers t = H := by
      apply le_antisymm (Subgroup.zpowers_le.mpr ht)
      intro x hx
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (gen ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by simpa using congrArg Subtype.val hk⟩
    have ot : orderOf t = 2 := by rw [← Nat.card_zpowers, zH, hH]
    obtain ⟨g, rfl⟩ := E.surjective t
    have gm : g ∈ ({1, 2, 3} : Finset (Fin 12)) := by
      have d : ∀ g : Fin 12, el g ^ 2 = 1 → el g ≠ 1 → g ∈ ({1, 2, 3} : Finset (Fin 12)) := by
        decide +kernel
      refine d g (by change E g ^ 2 = 1; rw [← ot]; exact pow_orderOf_eq_one _) (fun h => ?_)
      change el g = 1 at h
      change orderOf (el g) = 2 at ot
      rw [h, orderOf_one] at ot
      omega
    have fix' : ∀ (h : Fin 12) s, el h • toX s = toX s ↔ fx h s.1 = true :=
      fun h s => (fixIff h s).trans (actIff h s.1)
    have le : ∀ s, H ≤ stabilizer A4 (toX s) ↔ fx g s.1 = true := by
      intro s
      rw [← zH, Subgroup.zpowers_le, mem_stabilizer_iff]
      exact fix' g s
    refine ⟨(countX _ (fun s => fx g s = true) le).trans (countFix g gm), ?_⟩
    refine (countX _ (fun s => (Finset.univ.filter fun h => fx h s = true) = {0, g}) ?_).trans
      (countExact g gm)
    intro s
    have z : E 0 = 1 := by
      change el 0 = 1
      exact Subtype.ext rfl
    have mem : ∀ h : Fin 12, E h ∈ H ↔ h ∈ ({0, g} : Finset (Fin 12)) := by
      intro h
      have two : (H : Set A4) = {1, E g} := by
        symm
        apply eq_of_subset_of_ncard_le _ _ (toFinite _)
        · rintro x (rfl | rfl)
          exacts [H.one_mem, ht]
        · have ne : (1 : A4) ≠ E g := by
            intro h
            rw [← h, orderOf_one] at ot
            omega
          rw [ncard_pair ne, ← Nat.card_coe_set_eq]
          exact hH.le
      rw [← SetLike.mem_coe, two, ← z]
      simp [E.injective.eq_iff]
    constructor
    · intro hs
      ext h
      rw [Finset.mem_filter, ← mem, ← hs, mem_stabilizer_iff]
      exact ⟨fun x => (fix' h s).mpr x.2, fun x => ⟨Finset.mem_univ _, (fix' h s).mp x⟩⟩
    · intro hs
      ext x
      obtain ⟨h, rfl⟩ := E.surjective x
      rw [mem, ← hs, mem_stabilizer_iff, Finset.mem_filter]
      exact ⟨fun x => ⟨Finset.mem_univ _, (fix' h s).mp x⟩, fun x => (fix' h s).mpr x.2⟩

end A4

/-! ## The number of subgroups of order `p ^ k` -/

/-- `x.grp.sylow.existence.19.solution`. -/
theorem subgroupsModP :
    (∀ (G : Type*) [Group G] [Finite G] (p k : ℕ), p.Prime → p ^ k ∣ Nat.card G →
      Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡ 1 [MOD p]) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p n m k : ℕ), p.Prime → Nat.card G = p ^ n * m →
      ¬ p ∣ m → k ≤ n →
      (Nat.card G).choose (p ^ k) ≡
        Nat.card {H : Subgroup G // Nat.card H = p ^ k} * (p ^ (n - k) * m) [MOD p ^ (n - k + 1)]) ∧
    (∀ p n m k : ℕ, p.Prime → 0 < m → k ≤ n →
      (p ^ n * m).choose (p ^ k) ≡ p ^ (n - k) * m [MOD p ^ (n - k + 1)]) ∧
    (∀ (G C : Type*) [Group G] [Finite G] [Group C] [Finite C] [IsCyclic C] (p k : ℕ), p.Prime →
      Nat.card C = Nat.card G →
      Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡
        Nat.card {H : Subgroup C // Nat.card H = p ^ k} [MOD p] ∧
      (p ^ k ∣ Nat.card G → Nat.card {H : Subgroup C // Nat.card H = p ^ k} = 1) ∧
      (¬ p ^ k ∣ Nat.card G → Nat.card {H : Subgroup G // Nat.card H = p ^ k} = 0 ∧
        Nat.card {H : Subgroup C // Nat.card H = p ^ k} = 0)) := by
  refine ⟨fun G _ _ p k hp hd => (sameCountAsCyclic G hp hd).1, ?_,
    fun p n m k hp hm hk => (Arche.Lessons.Sylow.WielandtCounting.binomial hp hm hk).1, ?_⟩
  · intro G _ _ p n m k hp hG _ hk
    have e : Nat.card G / p ^ k = p ^ (n - k) * m := by
      apply Nat.div_eq_of_eq_mul_left (pow_pos hp.pos k)
      rw [hG, mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]
    have d : p ^ k ∣ Nat.card G := hG ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hk) m
    have c := oneCongruence G hp d
    rw [e] at c
    rw [mul_comm (Nat.card {H : Subgroup G // Nat.card H = p ^ k})]
    exact c.of_dvd ⟨m, by rw [pow_succ]; ring⟩
  · intro G C _ _ _ _ _ p k hp hc
    have one : p ^ k ∣ Nat.card G → Nat.card {H : Subgroup C // Nat.card H = p ^ k} = 1 :=
      fun h => inCyclic C (hc.symm ▸ h)
    have zero : ¬ p ^ k ∣ Nat.card G → Nat.card {H : Subgroup G // Nat.card H = p ^ k} = 0 ∧
        Nat.card {H : Subgroup C // Nat.card H = p ^ k} = 0 := by
      intro h
      have a : Nat.card {H : Subgroup G // Nat.card H = p ^ k} = 0 := by
        have : IsEmpty {H : Subgroup G // Nat.card H = p ^ k} :=
          ⟨fun H => h (H.2 ▸ H.1.card_subgroup_dvd_card)⟩
        exact Nat.card_of_isEmpty
      have b : Nat.card {H : Subgroup C // Nat.card H = p ^ k} = 0 := by
        have : IsEmpty {H : Subgroup C // Nat.card H = p ^ k} :=
          ⟨fun H => h (hc ▸ H.2 ▸ H.1.card_subgroup_dvd_card)⟩
        exact Nat.card_of_isEmpty
      exact ⟨a, b⟩
    refine ⟨?_, one, zero⟩
    by_cases h : p ^ k ∣ Nat.card G
    · rw [one h]; exact (sameCountAsCyclic G hp h).1
    · rw [(zero h).1, (zero h).2]

end Arche.Lessons.Sol.L5.S8
