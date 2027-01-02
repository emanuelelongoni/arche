import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic

/-! Orders at which a Sylow subgroup must be normal: forced orders, an index below the prime,
too few elements left for a second Sylow subgroup, and orders made from a Mersenne prime. -/

namespace Arche.Lessons.Catalogue.Sylow.ForcedOrders

open Subgroup MulAction

variable {G : Type*} [Group G] {p a m : ℕ}

/-- The positive integer `n` is forced at its prime divisor `p`: writing `n = p ^ a * m` with `m`
prime to `p`, the only divisor of `m` that is `1` modulo `p` is `1`. -/
def ForcedAt (p n : ℕ) : Prop :=
  0 < n ∧ p ∣ n ∧ ∀ a m : ℕ, n = p ^ a * m → ¬ p ∣ m → ∀ d, d ∣ m → d ≡ 1 [MOD p] → d = 1

/-- The part of a number prime to `p` is determined by the number. -/
lemma cofactor_unique (hp : p.Prime) {a b m k : ℕ} (h : p ^ a * m = p ^ b * k)
    (hm : ¬ p ∣ m) (hk : ¬ p ∣ k) : m = k := by
  have one : p ^ a ∣ p ^ b :=
    (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hk)).dvd_of_dvd_mul_right
      (Dvd.intro _ h)
  have two : p ^ b ∣ p ^ a :=
    (Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm)).dvd_of_dvd_mul_right
      (Dvd.intro _ h.symm)
  rw [Nat.dvd_antisymm one two] at h
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos b) h

/-- A group whose order is forced at `p` has one Sylow `p`-subgroup; it is normal, it is the only
subgroup of order `p ^ a`, and it holds every element whose order is a power of `p`.
Atom: `grp.sylow.forced-means-normal.proof-narrow-the-count`. -/
theorem forced_means_normal [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m) (forced : ForcedAt p (Nat.card G)) :
    Nat.card (Sylow p G) = 1 ∧
    ∀ S : Sylow p G, (S : Subgroup G).Normal ∧
      (∀ H : Subgroup G, Nat.card H = p ^ a ↔ H = S) ∧
      ∀ x : G, (∃ j, orderOf x = p ^ j) → x ∈ S := by
  have := Fact.mk hp
  have one : Nat.card (Sylow p G) = 1 := by
    obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
    obtain ⟨-, -, congr, -, -, d⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.counting hG hm S
    exact forced.2.2 a m hG hm _ d congr
  have sub := (Nat.card_eq_one_iff_unique.mp one).1
  refine ⟨one, fun S => ⟨S.normal_of_subsingleton, fun H => ⟨fun hH => ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨R, hR⟩ := ((Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).2 H).mpr hH
    rw [← hR, Subsingleton.elim R S]
  · rintro rfl
    exact (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).1 S
  · rintro x ⟨j, hj⟩
    have hz : IsPGroup p (zpowers x) := IsPGroup.of_card ((Nat.card_zpowers x).trans hj)
    obtain ⟨R, hR⟩ := hz.exists_le_sylow
    rw [Subsingleton.elim S R]
    exact hR (mem_zpowers x)

/-- If `|G| = p ^ a * m` with `a ≥ 1` and `1 ≤ m < p`, the Sylow `p`-subgroup is unique and normal:
the order is forced at `p`.
Atom: `grp.sylow.index-below-p.proof-narrow-the-count`. -/
theorem index_below_p_by_counting [Finite G] (hp : p.Prime) (ha : 1 ≤ a) (h1 : 1 ≤ m)
    (hlt : m < p) (hG : Nat.card G = p ^ a * m) :
    ¬ p ∣ m ∧ Nat.card (Sylow p G) = 1 ∧ ∀ S : Sylow p G, (S : Subgroup G).Normal := by
  have hm : ¬ p ∣ m := fun d => (Nat.le_of_dvd h1 d).not_gt hlt
  have forced : ForcedAt p (Nat.card G) := by
    refine ⟨Nat.card_pos, hG ▸ (dvd_pow_self p (by omega)).mul_right m, ?_⟩
    intro b k hk hpk d hd hc
    obtain rfl := cofactor_unique hp (hG.symm.trans hk) hm hpk
    by_contra hne
    have pos : 0 < d := Nat.pos_of_dvd_of_pos hd h1
    -- `d - 1` is a positive multiple of `p`
    have dv : p ∣ d - 1 := (Nat.modEq_iff_dvd' pos).mp hc.symm
    have := Nat.le_of_dvd (by omega) dv
    have := Nat.le_of_dvd h1 hd
    omega
  obtain ⟨one, all⟩ := forced_means_normal hp hG hm forced
  exact ⟨hm, one, fun S => (all S).1⟩

/-- If `|G| = p ^ a * m` with `a ≥ 1` and `1 ≤ m < p`, the Sylow `p`-subgroup is unique and normal:
it is the kernel of the action on its `m` cosets.
Atom: `grp.sylow.index-below-p.proof-core-of-the-sylow`. -/
theorem index_below_p_by_the_core [Finite G] (hp : p.Prime) (_ha : 1 ≤ a) (h1 : 1 ≤ m)
    (hlt : m < p) (hG : Nat.card G = p ^ a * m) :
    ¬ p ∣ m ∧ Nat.card (Sylow p G) = 1 ∧ ∀ S : Sylow p G, (S : Subgroup G).Normal := by
  have := Fact.mk hp
  have hm : ¬ p ∣ m := fun d => (Nat.le_of_dvd h1 d).not_gt hlt
  have normal (S : Sylow p G) : (S : Subgroup G).Normal := by
    have hS := (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).1 S
    have ix : (S : Subgroup G).index = m :=
      Arche.Lessons.Sylow.ConjugateAndCounted.fullIndex _ hG hS
    let K := (S : Subgroup G).normalCore
    have le : K ≤ S := normalCore_le _
    -- the image of `G` in the permutations of the cosets has order dividing `m!`
    have dK : K.index ∣ m.factorial := by
      have e : K = (toPermHom G (G ⧸ (S : Subgroup G))).ker := normalCore_eq_ker _
      rw [e, index_ker]
      have := (toPermHom G (G ⧸ (S : Subgroup G))).range.card_subgroup_dvd_card
      rwa [Nat.card_perm, ← index_eq_card, ix] at this
    -- `m!` has no factor `p`
    have nd : ¬ p ∣ m.factorial := fun d => ((hp.dvd_factorial).mp d).not_gt hlt
    -- so the index of the core in `S`, a power of `p`, is one
    have d1 : K.relIndex S ∣ m.factorial := (relIndex_dvd_index_of_le le).trans dK
    have d2 : K.relIndex S ∣ p ^ a := hS ▸ index_dvd_card _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp d2
    have j0 : j = 0 := by
      by_contra h
      exact nd ((dvd_pow_self p h).trans (hj ▸ d1))
    rw [j0, pow_zero] at hj
    have eq : K = S := le_antisymm le (relIndex_eq_one.mp hj)
    rw [← eq]
    exact normalCore_normal _
  obtain ⟨S⟩ := Sylow.nonempty (p := p) (G := G)
  have := S.unique_of_normal (normal S)
  exact ⟨hm, Nat.card_unique, normal⟩

/-- If at least `|G| - p ^ a` elements have an order that is not a power of `p`, there is one Sylow
`p`-subgroup, the set of the elements whose order is a power of `p`.
Atom: `grp.sylow.no-room-for-a-second-sylow.proof-every-sylow-in-the-leftover`. -/
theorem no_room [Finite G] (hp : p.Prime) (_ha : 1 ≤ a) (hG : Nat.card G = p ^ a * m)
    (hm : ¬ p ∣ m)
    (many : Nat.card G - p ^ a ≤ {x : G | ¬ ∃ j, orderOf x = p ^ j}.ncard) :
    Nat.card (Sylow p G) = 1 ∧
    ∀ S : Sylow p G, (S : Set G) = {x : G | ∃ j, orderOf x = p ^ j} := by
  have := Fact.mk hp
  set X := {x : G | ∃ j, orderOf x = p ^ j} with hX
  have small : X.ncard ≤ p ^ a := by
    have sum := Set.ncard_add_ncard_compl X
    have e : Xᶜ = {x : G | ¬ ∃ j, orderOf x = p ^ j} := rfl
    have hpos : p ^ a ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (hG ▸ Dvd.intro m rfl)
    rw [e] at sum
    omega
  have all (S : Sylow p G) : (S : Set G) = X := by
    have hS := (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG hm).1 S
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro x hx
      have d := (S : Subgroup G).orderOf_dvd_natCard hx
      change orderOf x ∣ Nat.card S at d
      rw [hS] at d
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp d
      exact ⟨j, hj⟩
    · have : (S : Set G).ncard = p ^ a := by
        rw [← Nat.card_coe_set_eq]; exact hS
      rwa [this]
  refine ⟨?_, all⟩
  have : Subsingleton (Sylow p G) := ⟨fun S T => SetLike.coe_injective ((all S).trans (all T).symm)⟩
  exact Nat.card_unique

/-- Order `2 ^ k * (2 ^ k - 1)` with `q = 2 ^ k - 1` prime: `k` is prime, there are `1` or `2 ^ k`
Sylow `q`-subgroups, in the second case one Sylow `2`-subgroup, and one of the two is normal.
Atom: `grp.sylow.mersenne-order.proof-count-elements`. -/
theorem mersenne_order [Finite G] {k q : ℕ} (hk : 2 ≤ k) (hq : q = 2 ^ k - 1) (prime : q.Prime)
    (hG : Nat.card G = 2 ^ k * q) :
    (Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = 2 ^ k) ∧
    (Nat.card (Sylow q G) = 2 ^ k → Nat.card (Sylow 2 G) = 1) ∧
    ((∃ S : Sylow 2 G, (S : Subgroup G).Normal) ∨ ∃ S : Sylow q G, (S : Subgroup G).Normal) ∧
    k.Prime := by
  have := Fact.mk prime
  have big : 4 ≤ 2 ^ k := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk
  have odd : ¬ 2 ∣ q := by
    have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
    omega
  have q2 : ¬ q ∣ 2 ^ k := by
    intro d
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
      (prime.dvd_of_dvd_pow d) ▸ dvd_rfl)
  have hG' : Nat.card G = q ^ 1 * 2 ^ k := by rw [hG, pow_one, mul_comm]
  have first : Nat.card (Sylow q G) = 1 ∨ Nat.card (Sylow q G) = 2 ^ k := by
    obtain ⟨S⟩ := Sylow.nonempty (p := q) (G := G)
    obtain ⟨-, -, congr, -, -, d⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.counting hG' q2 S
    obtain ⟨j, hj, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    rw [e] at congr ⊢
    rcases Nat.eq_zero_or_pos j with rfl | j1
    · exact Or.inl (pow_zero 2)
    rcases hj.eq_or_lt with rfl | jk
    · exact Or.inr rfl
    -- `2 ≤ 2 ^ j < q`, so the remainder of `2 ^ j` is not one
    exfalso
    have lo : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) j1
    have hi : 2 ^ j ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have half : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have := Nat.ModEq.eq_of_lt_of_lt congr (by omega) (by omega)
    omega
  have second : Nat.card (Sylow q G) = 2 ^ k → Nat.card (Sylow 2 G) = 1 := by
    intro h
    have cards (P : Sylow q G) : Nat.card P = q := by
      rw [(Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder hG' q2).1 P, pow_one]
    have count := Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared.elementsOfOrder
      cards
    rw [h] at count
    refine (no_room Nat.prime_two (by omega) hG odd ?_).1
    have e : Nat.card G - 2 ^ k = {x : G | orderOf x = q}.ncard := by
      rw [count, hG, Nat.mul_sub_one]
    rw [e]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro x hx ⟨j, hj⟩
    have hx' : orderOf x = q := hx
    rw [hx'] at hj
    rcases Nat.eq_zero_or_pos j with rfl | j1
    · exact prime.one_lt.ne' (by simpa using hj)
    · exact odd (hj ▸ dvd_pow_self 2 (by omega))
  refine ⟨first, second, ?_, ?_⟩
  · have unique {r : ℕ} (h : Nat.card (Sylow r G) = 1) :
        ∃ S : Sylow r G, (S : Subgroup G).Normal := by
      obtain ⟨sub, ⟨S⟩⟩ := Nat.card_eq_one_iff_unique.mp h
      exact ⟨S, S.normal_of_subsingleton⟩
    exact first.elim (fun h => Or.inr (unique h)) (fun h => Or.inl (unique (second h)))
  · exact (Nat.prime_of_pow_sub_one_prime (by omega) (hq ▸ prime)).2

end Arche.Lessons.Catalogue.Sylow.ForcedOrders
