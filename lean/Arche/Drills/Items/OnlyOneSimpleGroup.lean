import Arche.Drills.Items.WhatANumberForbids
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! Certificates for the fixed drills of `dev.grp.sylow.order-sixty.only-one-simple-group`. `ofOrder G n` is
the set of the subgroups of `G` with `n` elements. `IsSimpleGroup G` says that `G` has more than one element and
no normal subgroups except itself and `{e}`. `DihedralGroup 5` is the group of the symmetries of a regular
pentagon, and `Multiplicative (ZMod 6)` is a cyclic group of order `6`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.OnlyOneSimpleGroup

open Subgroup Equiv MulAction
open scoped Pointwise
open Arche.Drills.Items.BackInside (ofOrder count_prime inside_count order_of_powers mem_norm)
open Arche.Drills.Items.ConjugateAndCounted (elements_of_order prime_left left left_list)
open Arche.Drills.Items.WhatANumberForbids (exact_power even_part)
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared (dvdFactorial)

/-! ### Which subgroups are possible? -/

/-- The orders of the drill `possible-subgroups`. -/
def order : Fin 5 → ℕ := ![10, 12, 15, 20, 30]

/-- The even permutations of five things form a simple group with `60` elements that has subgroups with `10` and
with `12` elements. -/
theorem even_of_five : IsSimpleGroup (alternatingGroup (Fin 5)) ∧ Nat.card (alternatingGroup (Fin 5)) = 60 ∧
    (∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 10) ∧
    ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 12 := by
  have c := BackInside.orders.2.2
  refine ⟨alternatingGroup.isSimpleGroup (by simp), c, ⟨_, BackInside.four_normalisers.2.2.1⟩, ?_⟩
  have := alternatingGroup.isPretransitive_of_three_le_card (Fin 5) (by simp)
  have i : (stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)).index = 5 := by
    rw [index_stabilizer_of_transitive, Nat.card_fin]
  have m := (stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)).card_mul_index
  rw [i, c] at m
  exact ⟨stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5), by omega⟩

/-- If a simple group with `60` elements has a subgroup of index `k > 1`, then `60` divides `k!` and `k ≥ 5`. -/
theorem indices (G : Type*) [Group G] [IsSimpleGroup G] (c : Nat.card G = 60) (H : Subgroup G) :
    (1 < H.index → 60 ∣ H.index.factorial ∧ 5 ≤ H.index) ∧
      (Nat.card H = 15 → H.index = 4) ∧ (Nat.card H = 20 → H.index = 3) ∧ (Nat.card H = 30 → H.index = 2) ∧
      Nat.card H ≠ 15 ∧ Nat.card H ≠ 20 ∧ Nat.card H ≠ 30 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have m := H.card_mul_index
  rw [c] at m
  have a : 1 < H.index → 60 ∣ H.index.factorial ∧ 5 ≤ H.index := fun h => by
    have d := dvdFactorial H h
    rw [c] at d
    refine ⟨d, ?_⟩
    by_contra! lt
    generalize H.index = k at *
    interval_cases k <;> exact absurd d (by decide)
  have b : ∀ n k, n * k = 60 → 0 < n → Nat.card H = n → H.index = k := fun n k e p h => by
    rw [h, ← e] at m
    exact Nat.eq_of_mul_eq_mul_left p m
  have b1 := b 15 4 rfl (by norm_num)
  have b2 := b 20 3 rfl (by norm_num)
  have b3 := b 30 2 rfl (by norm_num)
  refine ⟨a, b1, b2, b3, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := b1 h; have := (a (by omega)).2; omega
  · have := b2 h; have := (a (by omega)).2; omega
  · have := b3 h; have := (a (by omega)).2; omega

/-- Drill `dev.grp.sylow.order-sixty.only-one-simple-group/possible-subgroups`. Of the numbers `10`, `12`, `15`,
`20`, `30` exactly `10` and `12` are orders of a subgroup of some simple group with `60` elements. The
explanation: if a simple group with `60` elements has a subgroup of index `k > 1`, then `60` divides `k!` and `k`
is at least `5`; the orders `15`, `20`, `30` belong to the indices `4`, `3`, `2`. -/
theorem possible_subgroups :
    (∀ i : Fin 5, (∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ Nat.card G = 60 ∧
      ∃ H : Subgroup G, Nat.card H = order i) ↔ i = 0 ∨ i = 1) ∧
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 60 → ∀ H : Subgroup G,
      (1 < H.index → 60 ∣ H.index.factorial ∧ 5 ≤ H.index) ∧
        (Nat.card H = 15 → H.index = 4) ∧ (Nat.card H = 20 → H.index = 3) ∧ (Nat.card H = 30 → H.index = 2) ∧
        Nat.card H ≠ 15 ∧ Nat.card H ≠ 20 ∧ Nat.card H ≠ 30) ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧ Nat.card (alternatingGroup (Fin 5)) = 60 ∧
      (∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 10) ∧
      ∃ H : Subgroup (alternatingGroup (Fin 5)), Nat.card H = 12 := by
  obtain ⟨s, c, ten, twelve⟩ := even_of_five
  refine ⟨fun i => ?_, fun G _ _ c H => indices G c H, s, c, ten, twelve⟩
  fin_cases i
  · exact iff_of_true ⟨_, _, s, c, ten⟩ (by decide)
  · exact iff_of_true ⟨_, _, s, c, twelve⟩ (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.1 h) (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.2.1 h) (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.2.2 h) (by decide)

/-! ### How to recognise a simple group -/

/-- If there is only one subgroup with `n` elements, it is normal. -/
theorem alone {G : Type*} [Group G] {n : ℕ} (h : (ofOrder G n).ncard = 1) (T : Subgroup G)
    (c : Nat.card T = n) : T.Normal := by
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.1 h
  have only : ∀ R : Subgroup G, Nat.card R = n → R = S := fun R hR => by
    have : R ∈ ofOrder G n := hR
    rwa [hS] at this
  refine ⟨fun x hx g => ?_⟩
  have k := only (T.map (MulAut.conj g).toMonoidHom)
    ((card_map_of_injective (MulAut.conj g).injective).trans c)
  rw [only T c, ← k]
  exact ⟨x, hx, rfl⟩

/-- For the orders `10`, `15`, `20` the theorem on the number of Sylow subgroups leaves only `1` for the prime
`5`; for the order `30` it leaves `1` and `6`, and there is only one subgroup of order `5` too. -/
theorem one_of_five (G : Type*) [Group G]
    (h : Nat.card G = 10 ∨ Nat.card G = 15 ∨ Nat.card G = 20 ∨ Nat.card G = 30) : (ofOrder G 5).ncard = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have key : ∀ m, ¬ 5 ∣ m → m.divisors.filter (· % 5 = 1 % 5) = {1} → Nat.card G = 5 ^ 1 * m →
      (ofOrder G 5).ncard = 1 := fun m d e c => by
    have m0 : m ≠ 0 := by rintro rfl; exact d (dvd_zero 5)
    have f : (Nat.card G).factorization 5 = 1 := by
      rw [c]
      refine exact_power _ _ 1 Nat.prime_five (by positivity) (dvd_mul_right _ _) fun k => d ?_
      rw [pow_succ] at k
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) k
    have := (prime_left f).2
    rw [c, left_list 5 1 m Nat.prime_five d, e] at this
    simpa using this
  rcases h with h | h | h | h
  · exact key 2 (by norm_num) (by decide +kernel) h
  · exact key 3 (by norm_num) (by decide +kernel) h
  · exact key 4 (by norm_num) (by decide +kernel) h
  · exact ConjugateAndCounted.thirty h

section Sixty
variable {G : Type*} [Group G]

/-- In a group with `60` elements there are one or six subgroups of order `5`. -/
theorem one_or_six (c : Nat.card G = 60) : (ofOrder G 5).ncard = 1 ∨ (ofOrder G 5).ncard = 6 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := (prime_left (G := G) (p := 5) (by rw [c]; exact BackInside.powers.2.2.2.2.1)).2
  rw [c, show 60 = 5 ^ 1 * 12 by norm_num, left_list 5 1 12 (by norm_num) (by norm_num),
    show (Nat.divisors 12).filter (· % 5 = 1 % 5) = {1, 6} by decide +kernel] at this
  simpa using this

/-- If there are six subgroups of order `5`, no subgroup with `20` elements exists. -/
theorem no_twenty (c : Nat.card G = 60) (six : (ofOrder G 5).ncard = 6) (M : Subgroup G) :
    Nat.card M ≠ 20 := by
  intro h
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 (by rw [h]; norm_num)
  have one := (inside_count M 5).trans (one_of_five M (.inr (.inr (.inl h))))
  obtain ⟨S, hS⟩ := Set.ncard_eq_one.1 one
  have only : ∀ T : Subgroup G, T ≤ M → Nat.card T = 5 → T = S := fun T a b => by
    have : T ∈ {T : Subgroup G | T ≤ M ∧ Nat.card T = 5} := ⟨a, b⟩
    rwa [hS] at this
  have cS : S ≤ M ∧ Nat.card S = 5 := by
    have : S ∈ {T : Subgroup G | T ≤ M ∧ Nat.card T = 5} := by rw [hS]; rfl
    exact this
  have le : M ≤ normalizer (S : Set G) := fun m hm => mem_norm.2 <| only _
    (by rintro _ ⟨s, hs, rfl⟩; exact mul_mem (mul_mem hm (cS.1 hs)) (inv_mem hm))
    ((card_map_of_injective (MulAut.conj m).injective).trans cS.2)
  have i := count_prime (p := 5) (by rw [c]; exact BackInside.powers.2.2.2.2.1) S cS.2
  have k := (normalizer (S : Set G)).card_mul_index
  rw [← i, six, c] at k
  have := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le)
  omega

/-- If there are six subgroups of order `5`, a normal subgroup whose order is a multiple of `5` is the whole
group. -/
theorem normal_with_five (c : Nat.card G = 60) (six : (ofOrder G 5).ncard = 6) (N : Subgroup G) (n : N.Normal)
    (d : 5 ∣ Nat.card N) : N = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f : (Nat.card G).factorization 5 = 1 := by rw [c]; exact BackInside.powers.2.2.2.2.1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 d
  have hx : orderOf (x : G) = 5 := by rw [orderOf_coe]; exact hx
  obtain ⟨P, hP⟩ := (BackInside.of_order_prime f (zpowers (x : G))).1 ((Nat.card_zpowers _).trans hx)
  have e : {T : Subgroup G | T ≤ N ∧ Nat.card T = 5} = ofOrder G 5 := by
    refine Set.Subset.antisymm (fun T h => h.2) fun T h => ⟨?_, h⟩
    obtain ⟨Q, rfl⟩ := (BackInside.of_order_prime f T).1 h
    obtain ⟨g, rfl⟩ := exists_smul_eq G P Q
    rintro _ ⟨y, hy, rfl⟩
    have hy : y ∈ P.toSubgroup := hy
    rw [hP] at hy
    exact n.conj_mem y (zpowers_le.2 x.2 hy) g
  have k := (inside_count N 5).symm.trans (congrArg Set.ncard e)
  rw [six] at k
  have el := elements_of_order (G := N) 5
  rw [k] at el
  have le := Set.ncard_le_card {x : N | orderOf x = 5}
  have dv : Nat.card N ∣ 60 := c ▸ card_subgroup_dvd_card N
  obtain ⟨q, hq⟩ := dv
  have q0 : q ≠ 0 := by rintro rfl; omega
  have q3 : q < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (Nat.card N) h
    omega
  interval_cases q
  · omega
  · exact eq_top_of_card_eq _ (by omega)
  · have := one_of_five N (.inr (.inr (.inr (by omega))))
    omega

/-- A group with `60` elements and six subgroups of order `5` is simple. -/
theorem simple_of_six (c : Nat.card G = 60) (six : (ofOrder G 5).ncard = 6) : IsSimpleGroup G := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  -- small normal subgroups: the only subgroup of order `5` of the quotient gives a larger one
  have small : ∀ N : Subgroup G, N.Normal →
      ¬ (Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4 ∨ Nat.card N = 6) := by
    intro N n h
    have m := N.card_mul_index
    rw [c, index_eq_card] at m
    have q : Nat.card (G ⧸ N) = 10 ∨ Nat.card (G ⧸ N) = 15 ∨ Nat.card (G ⧸ N) = 20 ∨ Nat.card (G ⧸ N) = 30 := by
      rcases h with h | h | h | h <;> rw [h] at m <;> omega
    have one := one_of_five (G ⧸ N) q
    obtain ⟨T, hT⟩ := Set.ncard_eq_one.1 one
    have cT : Nat.card T = 5 := by
      have : T ∈ ofOrder (G ⧸ N) 5 := by rw [hT]; rfl
      exact this
    have nT := alone one T cT
    have i : (T.comap (QuotientGroup.mk' N)).index = T.index :=
      index_comap_of_surjective T (QuotientGroup.mk'_surjective N)
    have a := (T.comap (QuotientGroup.mk' N)).card_mul_index
    have b := T.card_mul_index
    rw [i, c] at a
    rw [cT] at b
    have ti : T.index ∣ 12 := by
      refine ⟨Nat.card N, ?_⟩
      rw [← b] at m
      have : 5 * (T.index * Nat.card N) = 5 * 12 := by rw [← mul_assoc, mul_comm, m]
      omega
    have five : 5 ∣ Nat.card (T.comap (QuotientGroup.mk' N)) := by
      refine (Nat.Coprime.dvd_mul_right ?_).1 (a ▸ (by norm_num : 5 ∣ 60))
      exact Nat.Coprime.coprime_dvd_right ti (by norm_num)
    have top := normal_with_five c six _ (nT.comap _) five
    rw [top, card_top, c] at a
    have : T.index = 1 := by omega
    rcases h with h | h | h | h <;> rw [h] at m <;> omega
  refine ⟨fun N n => ?_⟩
  by_cases d : 5 ∣ Nat.card N
  · exact .inr (normal_with_five c six N n d)
  have dv : Nat.card N ∣ 12 := by
    have : Nat.card N ∣ 5 * 12 := by
      rw [show 5 * 12 = Nat.card G by rw [c]]
      exact card_subgroup_dvd_card N
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 d).symm.dvd_of_dvd_mul_left this
  have list : ∀ k ∈ Nat.divisors 12, k = 1 ∨ (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6) ∨ k = 12 := by decide +kernel
  rcases list _ (Nat.mem_divisors.2 ⟨dv, by norm_num⟩) with h | h | h
  · exact .inl (card_eq_one.1 h)
  · exact (small N n h).elim
  -- a normal subgroup with `12` elements: look at the normaliser of a subgroup of order `4` in it
  exfalso
  have f2 : (Nat.card N).factorization 2 = 2 := by rw [h]; exact BackInside.powers.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨R⟩ := Sylow.nonempty (p := 2) (G := N)
  have cR : Nat.card (R.toSubgroup.map N.subtype) = 4 := by
    rw [card_map_of_injective N.subtype_injective]
    exact R.card_eq_multiplicity.trans (by rw [f2]; rfl)
  set P := R.toSubgroup.map N.subtype with hP
  have onto := (BackInside.onto_the_quotient G N 2 P ⟨R, rfl⟩).1
  let M := normalizer (P : Set G)
  have five : 5 ∣ Nat.card M := by
    let φ : M →* G ⧸ N := (QuotientGroup.mk' N).comp M.subtype
    have s : Function.Surjective φ := fun q => by
      obtain ⟨y, hy, e⟩ := onto q
      exact ⟨⟨y, mem_norm.2 hy⟩, e⟩
    have m := N.card_mul_index
    rw [c, h, index_eq_card] at m
    have k := Subgroup.card_dvd_of_surjective s
    rwa [show Nat.card (G ⧸ N) = 5 by omega] at k
  have four : 4 ∣ Nat.card M := cR ▸ card_dvd_of_le le_normalizer
  obtain ⟨r, hr⟩ : 20 ∣ Nat.card M := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 4 5) four five
  have dM : Nat.card M ∣ 60 := c ▸ card_subgroup_dvd_card M
  have r3 : r ∣ 3 := by
    rw [hr] at dM
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 20) dM
  rcases (Nat.dvd_prime Nat.prime_three).1 r3 with rfl | rfl
  · exact no_twenty c six M hr
  · have t : M = ⊤ := eq_top_of_card_eq _ (by omega)
    exact small P (normalizer_eq_top_iff.1 t) (.inr (.inr (.inl cR)))

/-- Modulo `5` only `1` has the third power `1`. -/
theorem cube : ∀ z : ZMod 5, z * (z * (z * 1)) = 1 → z = 1 := by decide

/-- If there is only one subgroup `P` of order `5`, each element `x` of order `3` lies together with `P` in a
cyclic subgroup of order `15`; and the number of subgroups of order `3` divides `4`. -/
theorem if_only_one (c : Nat.card G = 60) (one : (ofOrder G 5).ncard = 1) :
    (∀ P : Subgroup G, Nat.card P = 5 → P.Normal ∧ ∀ x : G, orderOf x = 3 →
      ∃ K : Subgroup G, P ≤ K ∧ x ∈ K ∧ Nat.card K = 15 ∧ IsCyclic K) ∧
    (∃ y : G, orderOf y = 15) ∧ (ofOrder G 3).ncard ∣ 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- an element of order `3` commutes with an element that generates the normal subgroup
  have key : ∀ g x : G, (zpowers g).Normal → orderOf g = 5 → orderOf x = 3 → Commute g x := by
    intro g x n hg hx
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (n.conj_mem g (mem_zpowers g) x)
    have hk : g ^ k = x * g * x⁻¹ := hk
    have x3 : x ^ 3 = 1 := by rw [← hx, pow_orderOf_eq_one]
    have step : ∀ j : ℕ, x * g ^ j * x⁻¹ = g ^ (k * j) := fun j => by rw [← conj_pow, ← hk, pow_mul]
    have three : g ^ (k * (k * (k * 1))) = g ^ 1 := by
      rw [← step, ← step, ← step]
      calc x * (x * (x * g ^ 1 * x⁻¹) * x⁻¹) * x⁻¹ = x ^ 3 * g ^ 1 * (x ^ 3)⁻¹ := by
            rw [pow_succ x, pow_two]; group
        _ = g ^ 1 := by rw [x3]; group
    have m : k * (k * (k * 1)) ≡ 1 [MOD 5] := by rw [← hg]; exact pow_eq_pow_iff_modEq.1 three
    have z : (k : ZMod 5) = 1 := cube k (by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 m)
    have m1 : k ≡ 1 [MOD 5] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using z)
    have : g ^ k = g ^ 1 := pow_eq_pow_iff_modEq.2 (by rw [hg]; exact m1)
    rw [hk, pow_one, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  have cyc : ∀ g x : G, Commute g x → orderOf g = 5 → orderOf x = 3 →
      orderOf (g * x) = 15 ∧ g ∈ zpowers (g * x) ∧ x ∈ zpowers (g * x) := by
    intro g x h hg hx
    refine ⟨?_, ⟨6, ?_⟩, ⟨10, ?_⟩⟩
    · rw [h.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hg, hx]; norm_num), hg, hx]
    · change (g * x) ^ (6 : ℤ) = g
      have a : g ^ 6 = g := by rw [pow_succ, ← hg, pow_orderOf_eq_one, one_mul]
      have b : x ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, ← hx, pow_orderOf_eq_one, one_pow]
      rw [show (6 : ℤ) = (6 : ℕ) by rfl, zpow_natCast, h.mul_pow, a, b, mul_one]
    · change (g * x) ^ (10 : ℤ) = x
      have a : g ^ 10 = 1 := by rw [show 10 = 5 * 2 by rfl, pow_mul, ← hg, pow_orderOf_eq_one, one_pow]
      have b : x ^ 10 = x := by
        rw [show 10 = 3 * 3 + 1 by rfl, pow_succ, pow_mul, ← hx, pow_orderOf_eq_one, one_pow, one_mul]
      rw [show (10 : ℤ) = (10 : ℕ) by rfl, zpow_natCast, h.mul_pow, a, b, one_mul]
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [c]; norm_num)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [c]; norm_num)
  have ng := alone one (zpowers g) ((Nat.card_zpowers g).trans hg)
  have cgx := key g x ng hg hx
  obtain ⟨o, -, -⟩ := cyc g x cgx hg hx
  refine ⟨fun P hP => ⟨alone one P hP, fun x hx => ?_⟩, ⟨_, o⟩, ?_⟩
  · have := isCyclic_of_prime_card hP
    obtain ⟨a, ha⟩ := P.isCyclic_iff_exists_zpowers_eq.1 this
    subst ha
    have oa : orderOf a = 5 := (Nat.card_zpowers a).symm.trans hP
    obtain ⟨o, m1, m2⟩ := cyc a x (key a x (alone one _ hP) oa hx) oa hx
    exact ⟨zpowers (a * x), zpowers_le.2 m1, m2, (Nat.card_zpowers _).trans o, inferInstance⟩
  · have hT : zpowers x ∈ ofOrder G 3 := (Nat.card_zpowers x).trans hx
    rw [count_prime (p := 3) (by rw [c]; exact BackInside.powers.2.2.2.1) _ hT]
    have le : zpowers (g * x) ≤ normalizer (zpowers x : Set G) := by
      rw [zpowers_le]
      refine centralizer_le_normalizer _ (mem_centralizer_iff.2 ?_)
      rintro _ ⟨j, rfl⟩
      exact ((cgx.symm.mul_right (Commute.refl x)).zpow_left j).eq
    have d : 15 ∣ Nat.card (normalizer (zpowers x : Set G)) := by
      rw [← o, ← Nat.card_zpowers]
      exact card_dvd_of_le le
    obtain ⟨r, hr⟩ := d
    have m := (normalizer (zpowers x : Set G)).card_mul_index
    rw [hr, c] at m
    refine ⟨r, ?_⟩
    have : 15 * ((normalizer (zpowers x : Set G)).index * r) = 15 * 4 := by
      rw [mul_comm _ r, ← mul_assoc, m]
    omega

end Sixty

/-- The pairs of a permutation of three things and a symmetry of a regular pentagon. -/
abbrev First := Perm (Fin 3) × DihedralGroup 5

/-- The pairs of a symmetry of a regular pentagon and an element of a cyclic group of order `6`. -/
abbrev Second := DihedralGroup 5 × Multiplicative (ZMod 6)

/-- A product of two groups with more than one element is not simple. -/
theorem product_not_simple (A B : Type*) [Group A] [Group B] [Nontrivial A] [Nontrivial B] :
    ¬ IsSimpleGroup (A × B) := by
  intro s
  rcases (inferInstance : (MonoidHom.fst A B).ker.Normal).eq_bot_or_eq_top with h | h
  · obtain ⟨b, hb⟩ := exists_ne (1 : B)
    have : ((1, b) : A × B) ∈ (MonoidHom.fst A B).ker := rfl
    rw [h, mem_bot] at this
    exact hb (congrArg Prod.snd this)
  · obtain ⟨a, ha⟩ := exists_ne (1 : A)
    have : ((a, 1) : A × B) ∈ (MonoidHom.fst A B).ker := by rw [h]; trivial
    exact ha this

/-- The first group has `60` elements, only `e` commutes with every element, and it is not simple. -/
theorem first : Nat.card First = 60 ∧ (∀ z : First, (∀ g, g * z = z * g) → z = 1) ∧ ¬ IsSimpleGroup First := by
  refine ⟨?_, ?_, product_not_simple _ _⟩
  · rw [Nat.card_prod, Nat.card_perm, Nat.card_fin, DihedralGroup.nat_card]; rfl
  · have a : ∀ z : Perm (Fin 3), (∀ g, g * z = z * g) → z = 1 := by decide +kernel
    have b : ∀ z : DihedralGroup 5, (∀ g, g * z = z * g) → z = 1 := by decide +kernel
    rintro ⟨x, y⟩ h
    exact Prod.ext (a x fun g => congrArg Prod.fst (h (g, 1))) (b y fun g => congrArg Prod.snd (h (1, g)))

instance : Nontrivial (Multiplicative (ZMod 6)) :=
  ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩

/-- The second group has `60` elements and five subgroups of order `4`, and it is not simple. -/
theorem second : Nat.card Second = 60 ∧ (ofOrder Second 4).ncard = 5 ∧ ¬ IsSimpleGroup Second := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c5 : Nat.card (DihedralGroup 5) = 10 := by rw [DihedralGroup.nat_card]
  have c : Nat.card Second = 60 := by
    rw [Nat.card_prod, c5, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨c, ?_, product_not_simple _ _⟩
  have syl : ∀ T : Subgroup Second, T ∈ ofOrder Second 4 ↔ ∃ S : Sylow 2 Second, S.toSubgroup = T := fun T => by
    rw [CutAndDivide.sylow_iff, c, BackInside.powers.2.2.2.2.2.1]; rfl
  have e : ofOrder Second 4 = Set.range (fun S : Sylow 2 Second => S.toSubgroup) := Set.ext syl
  have two : Nat.card (Sylow 2 (DihedralGroup 5)) = 5 := by
    have f : (Nat.card (DihedralGroup 5)).factorization 2 = 1 := by
      rw [c5]; exact exact_power _ _ 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [← (prime_left f).1]
    have el := elements_of_order (G := DihedralGroup 5) 2
    have s : {x : DihedralGroup 5 | orderOf x = 2} = {x | x ^ 2 = 1 ∧ x ≠ 1} :=
      Set.ext fun x => orderOf_eq_prime_iff
    have n : {x : DihedralGroup 5 | x ^ 2 = 1 ∧ x ≠ 1}.ncard = 5 := by
      rw [Set.ncard_eq_toFinset_card']; decide +kernel
    rw [s, n] at el
    omega
  have one : Nat.card (Sylow 2 (Multiplicative (ZMod 6))) = 1 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Multiplicative (ZMod 6))
    exact CutAndDivide.one_of_normal P inferInstance
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ fun A B => Sylow.ext, Set.ncard_univ,
    CutAndDivide.numbers_multiply, two, one]

/-- Drill `dev.grp.sylow.order-sixty.only-one-simple-group/enough-to-be-simple`. For every group with `60`
elements each of these facts shows that it is simple: there are six subgroups of order `5`; no element has order
`15`; there are ten subgroups of order `3`. That only `e` commutes with every element does not show it, and that
there are five subgroups of order `4` does not show it either: see `First` and `Second`. The explanation: the
number of subgroups of order `5` is `1` or `6`; if it is `1`, the subgroup `P` is normal, lies together with each
element of order `3` in a cyclic subgroup with `15` elements, and the number of subgroups of order `3` divides
`4`. -/
theorem enough_to_be_simple :
    (∀ (G : Type*) [Group G], Nat.card G = 60 →
      ((ofOrder G 5).ncard = 6 → IsSimpleGroup G) ∧ ((∀ x : G, orderOf x ≠ 15) → IsSimpleGroup G) ∧
        ((ofOrder G 3).ncard = 10 → IsSimpleGroup G)) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 60 → (∀ z : G, (∀ g, g * z = z * g) → z = 1) → IsSimpleGroup G) ∧
    (¬ ∀ (G : Type) [Group G], Nat.card G = 60 → (ofOrder G 4).ncard = 5 → IsSimpleGroup G) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 60 →
      ((ofOrder G 5).ncard = 1 ∨ (ofOrder G 5).ncard = 6) ∧
      ((ofOrder G 5).ncard = 1 →
        (∀ P : Subgroup G, Nat.card P = 5 → P.Normal ∧ ∀ x : G, orderOf x = 3 →
          ∃ K : Subgroup G, P ≤ K ∧ x ∈ K ∧ Nat.card K = 15 ∧ IsCyclic K) ∧
        (∃ y : G, orderOf y = 15) ∧ (ofOrder G 3).ncard ∣ 4)) ∧
    (Nat.card First = 60 ∧ (∀ z : First, (∀ g, g * z = z * g) → z = 1) ∧ ¬ IsSimpleGroup First) ∧
    Nat.card Second = 60 ∧ (ofOrder Second 4).ncard = 5 ∧ ¬ IsSimpleGroup Second := by
  refine ⟨fun G _ c => ⟨simple_of_six c, fun h => ?_, fun h => ?_⟩, fun h => first.2.2 (h _ first.1 first.2.1),
    fun h => second.2.2 (h _ second.1 second.2.1), fun G _ c => ⟨one_or_six c, if_only_one c⟩, first, second⟩
  · refine simple_of_six c ((one_or_six c).resolve_left fun one => ?_)
    obtain ⟨y, hy⟩ := (if_only_one c one).2.1
    exact h y hy
  · refine simple_of_six c ((one_or_six c).resolve_left fun one => ?_)
    have d := (if_only_one c one).2.2
    rw [h] at d
    revert d; decide

/-! ### Six things -/

/-- Drill `dev.grp.sylow.order-sixty.only-one-simple-group/six-things`. The answer is yes: if a finite simple
group acts on six things and does not leave them all in place, its order divides `360`. The explanation: only `e`
leaves all six in place, and the group is isomorphic to a subgroup of the permutations of six things. The
elements that act by even permutations form a normal subgroup of index `1` or `2`. If the index is `2`, the
subgroup is `{e}` and the group has two elements. If it is `1`, the group is isomorphic to a subgroup of the
even permutations, and there are `360` of these. -/
theorem six_things (G X : Type*) [Group G] [Finite G] [IsSimpleGroup G] [Fintype X] [DecidableEq X]
    [MulAction G X] (c : Nat.card X = 6) (moves : ∃ (g : G) (x : X), g • x ≠ x) :
    Nat.card G ∣ 360 ∧ (∀ g : G, (∀ x : X, g • x = x) → g = 1) ∧
    (∃ K : Subgroup (Perm X), Nonempty (G ≃* K)) ∧
    (∃ E : Subgroup G, (∀ g, g ∈ E ↔ Perm.sign (MulAction.toPerm (β := X) g) = 1) ∧ E.Normal ∧
      (E.index = 1 ∨ E.index = 2) ∧ (E.index = 2 → E = ⊥ ∧ Nat.card G = 2) ∧
      (E.index = 1 → ∃ K : Subgroup (alternatingGroup X), Nonempty (G ≃* K))) ∧
    Nat.card (alternatingGroup X) = 360 := by
  have inj : Function.Injective (toPermHom G X) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine (inferInstance : (toPermHom G X).ker.Normal).eq_bot_or_eq_top.resolve_right fun h => ?_
    obtain ⟨g, x, hx⟩ := moves
    have : g ∈ (toPermHom G X).ker := by rw [h]; trivial
    exact hx (Perm.congr_fun this x)
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  have cA : Nat.card (alternatingGroup X) = 360 := by rw [nat_card_alternatingGroup, c]; rfl
  obtain ⟨E, hE, n, i⟩ := even_part (toPermHom G X)
  have two : E.index = 2 → E = ⊥ ∧ Nat.card G = 2 := fun h => by
    rcases n.eq_bot_or_eq_top with e | e
    · exact ⟨e, by rw [← h, e, index_bot]⟩
    · rw [e, index_top] at h; omega
  have embed : E.index = 1 → ∃ f : G →* alternatingGroup X, Function.Injective f := fun h =>
    ⟨(toPermHom G X).codRestrict _ fun g => Perm.mem_alternatingGroup.2
      ((hE g).1 (by rw [index_eq_one.1 h]; trivial)), fun a b e => inj (congrArg Subtype.val e)⟩
  refine ⟨?_, fun g hg => inj ?_, ⟨_, ⟨MonoidHom.ofInjective inj⟩⟩, ⟨E, hE, n, i, two, fun h => ?_⟩, cA⟩
  · rcases i with h | h
    · obtain ⟨f, hf⟩ := embed h
      exact cA ▸ card_dvd_of_injective f hf
    · rw [(two h).2]; norm_num
  · rw [map_one]
    exact Equiv.ext hg
  · obtain ⟨f, hf⟩ := embed h
    exact ⟨_, ⟨MonoidHom.ofInjective hf⟩⟩

end Arche.Drills.Items.OnlyOneSimpleGroup
