import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.List.TFAE
import Mathlib.Tactic

/-!
# Elements of order `d` and cyclic subgroups of order `d`

Certificates for the two proofs of the count of the elements of order `d` in a finite cyclic group, for
the count of the elements of order `d` in an arbitrary group by the subgroups they generate, and for the
criterion that a finite group with at most one subgroup of each order is cyclic.
-/

namespace Arche.Lessons.GroupProofs.Foundations.CyclicSubgroupCounts

open Subgroup

variable {G : Type*} [Group G]

section Generators

/-- Distinct powers: below the order, different exponents give different powers. -/
theorem pow_inj_below (g : G) {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g)
    (h : g ^ i = g ^ j) : i = j :=
  pow_injOn_Iio_orderOf hi hj h

/-- Every element of a finite `⟨g⟩` is `g ^ k` for some `k` below the order. -/
theorem exists_pow_below {g x : G} (hg : 0 < orderOf g) (hx : x ∈ zpowers g) :
    ∃ k < orderOf g, x = g ^ k := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hx
  have h0 : 0 ≤ i % (orderOf g : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : i % (orderOf g : ℤ) < orderOf g := Int.emod_lt_of_pos _ (by omega)
  exact ⟨(i % (orderOf g : ℤ)).toNat, by omega, by
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_mod_orderOf]⟩

/-- The theorem on generators of a cyclic group, cited by the proofs: the generators of `⟨h⟩`, with `h`
of finite order `d`, are the `h ^ r` with `0 ≤ r < d` and `gcd (r, d) = 1`. -/
theorem generator_iff {h x : G} (hh : 0 < orderOf h) :
    zpowers x = zpowers h ↔ ∃ r < orderOf h, r.gcd (orderOf h) = 1 ∧ x = h ^ r := by
  have orderEq (r : ℕ) : orderOf (h ^ r) = orderOf h / (orderOf h).gcd r :=
    IsOfFinOrder.orderOf_pow h r (orderOf_pos_iff.mp hh)
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := exists_pow_below hh (hx ▸ mem_zpowers x : x ∈ zpowers h)
    refine ⟨r, hr, ?_, rfl⟩
    have same : orderOf (h ^ r) = orderOf h := by
      rw [← Nat.card_zpowers, hx, Nat.card_zpowers]
    rw [orderEq] at same
    have cancel := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf h) r)
    rw [same] at cancel
    rw [Nat.gcd_comm]
    exact Nat.eq_of_mul_eq_mul_left hh (cancel.trans (mul_one _).symm)
  · rintro ⟨r, _, cop, rfl⟩
    have same : orderOf (h ^ r) = orderOf h := by
      rw [orderEq, Nat.gcd_comm, cop, Nat.div_one]
    have : Finite (zpowers h) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; omega)
    exact Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers h) r))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, same])

/-- The number of the integers `0 ≤ r < d` prime to `d` is `φ(d)`. -/
theorem card_coprime_below (d : ℕ) : Nat.card {r : ℕ // r < d ∧ r.gcd d = 1} = d.totient := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_congr_right fun _ => Nat.coprime_comm)

/-- A finite cyclic group `⟨h⟩` of order `d` has exactly `φ(d)` generators. -/
theorem card_generators {h : G} (hh : 0 < orderOf h) :
    Nat.card {x : G // zpowers x = zpowers h} = (orderOf h).totient := by
  rw [← card_coprime_below]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun r => ⟨h ^ r.1, (generator_iff hh).mpr ⟨r.1, r.2.1, r.2.2, rfl⟩⟩) ⟨?_, ?_⟩)
  · intro r s e
    exact Subtype.ext (pow_inj_below h r.2.1 s.2.1 (congrArg Subtype.val e))
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr, cop, rfl⟩ := (generator_iff hh).mp hx
    exact ⟨⟨r, hr, cop⟩, rfl⟩

end Generators

section Cyclic

variable {g : G} {n : ℕ}

/-- The generator of a cyclic group of order `n` has order `n`. -/
theorem order_generator (hg : zpowers g = ⊤) (card : Nat.card G = n) : orderOf g = n := by
  rw [← Nat.card_zpowers, hg, Subgroup.card_top, card]

/-- Part 1: `n = gcd (n, k) * |g ^ k|`, and every element is a power of `g`. -/
theorem order_dvd (hn : 0 < n) (hg : zpowers g = ⊤) (card : Nat.card G = n) (x : G) :
    orderOf x ∣ n := by
  have og := order_generator hg card
  obtain ⟨k, _, rfl⟩ := exists_pow_below (og ▸ hn) (hg ▸ mem_top x : x ∈ zpowers g)
  rw [(orderOf_pos_iff.mp (og ▸ hn)).orderOf_pow, og]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)

/-- `grp.foundations.elements-of-order-d-in-cyclic.proof-generators-of-the-unique-subgroup`.
The elements of order `d` are the generators of the one subgroup `H = ⟨g ^ (n / d)⟩` of order `d`; the
theorem on generators counts them and lists them as `h ^ r`, and distinct powers identify the exponent. -/
theorem elements_by_unique_subgroup (hn : 0 < n) (hg : zpowers g = ⊤) (card : Nat.card G = n) :
    (∀ x : G, orderOf x ∣ n) ∧
    (∀ d k : ℕ, d ∣ n → k < n →
      (orderOf (g ^ k) = d ↔ ∃ r : ℕ, r < d ∧ r.gcd d = 1 ∧ k = r * (n / d))) ∧
    (∀ d : ℕ, d ∣ n →
      Nat.card {x : G // orderOf x = d} = d.totient ∧
      (∀ x : G, orderOf x = d ↔ zpowers x = zpowers (g ^ (n / d))) ∧
      (∀ x : G, orderOf x = d → x ∈ zpowers (g ^ (n / d))) ∧
      Nat.card (zpowers (g ^ (n / d))) = d ∧
      ∀ H : Subgroup G, Nat.card H = d → H = zpowers (g ^ (n / d))) := by
  have og := order_generator hg card
  have cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hg⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- the element `h = g ^ (n / d)` has order `d`
  have oh {d : ℕ} (hd : d ∣ n) : orderOf (g ^ (n / d)) = d := by
    rw [(orderOf_pos_iff.mp (og ▸ hn)).orderOf_pow, og, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
      Nat.div_div_self hd hn.ne']
  have unique {d : ℕ} (hd : d ∣ n) (H : Subgroup G) (hH : Nat.card H = d) :
      H = zpowers (g ^ (n / d)) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [hH, Nat.card_zpowers, oh hd])
  have gens {d : ℕ} (hd : d ∣ n) (x : G) : orderOf x = d ↔ zpowers x = zpowers (g ^ (n / d)) := by
    constructor
    · exact fun hx => unique hd _ (by rw [Nat.card_zpowers, hx])
    · intro hx
      rw [← Nat.card_zpowers, hx, Nat.card_zpowers, oh hd]
  refine ⟨order_dvd hn hg card, fun d k hd hk => ?_, fun d hd => ⟨?_, gens hd, fun x hx => ?_, ?_,
    unique hd⟩⟩
  · have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    have mpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) dpos
    rw [gens hd, generator_iff (by rw [oh hd]; exact dpos), oh hd]
    refine exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ => ?_
    have below : r * (n / d) < n := by
      calc r * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hr mpos
        _ = n := Nat.mul_div_cancel' hd
    rw [← pow_mul, mul_comm (n / d) r]
    exact ⟨pow_inj_below g (og.symm ▸ hk) (og.symm ▸ below), fun h => h ▸ rfl⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (gens hd)),
      card_generators (by rw [oh hd]; exact Nat.pos_of_dvd_of_pos hd hn), oh hd]
  · rw [← (gens hd x).mp hx]
    exact mem_zpowers x
  · rw [Nat.card_zpowers, oh hd]

/-- The equation `n / gcd (n, k) = d`, solved for `k`. -/
theorem order_eq_iff_exponent (hn : 0 < n) (og : orderOf g = n) {d k : ℕ} (hd : d ∣ n)
    (hk : k < n) : orderOf (g ^ k) = d ↔ ∃ r : ℕ, r < d ∧ r.gcd d = 1 ∧ k = r * (n / d) := by
  obtain ⟨m, rfl⟩ := hd
  have dpos : 0 < d := Nat.pos_of_mul_pos_right hn
  have mpos : 0 < m := Nat.pos_of_mul_pos_left hn
  rw [Nat.mul_div_cancel_left m dpos]
  have toGcd : orderOf (g ^ k) = d ↔ (d * m).gcd k = m := by
    rw [(orderOf_pos_iff.mp (og ▸ hn)).orderOf_pow, og]
    have split := Nat.div_mul_cancel (Nat.gcd_dvd_left (d * m) k)
    constructor
    · intro h
      rw [h] at split
      exact Nat.eq_of_mul_eq_mul_left dpos split
    · intro h
      rw [h, Nat.mul_div_cancel d mpos]
  have gcdMul (r : ℕ) : (d * m).gcd (r * m) = m ↔ r.gcd d = 1 := by
    rw [Nat.gcd_mul_right, Nat.gcd_comm d r]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right mpos (h.trans (one_mul m).symm),
      fun h => by rw [h, one_mul]⟩
  rw [toGcd]
  constructor
  · intro h
    obtain ⟨r, hr⟩ : m ∣ k := h ▸ Nat.gcd_dvd_right (d * m) k
    rw [mul_comm] at hr
    subst hr
    exact ⟨r, Nat.lt_of_mul_lt_mul_right hk, (gcdMul r).mp h, rfl⟩
  · rintro ⟨r, _, cop, rfl⟩
    exact (gcdMul r).mpr cop

/-- `grp.foundations.elements-of-order-d-in-cyclic.proof-solve-for-the-exponent`.
The order formula turns `|g ^ k| = d` into `gcd (n, k) = n / d`, and `k = r (n / d)` turns that into
`gcd (r, d) = 1`; the exponents below `n` name the elements once each, which gives the count. -/
theorem elements_by_solving_exponent (hn : 0 < n) (hg : zpowers g = ⊤) (card : Nat.card G = n) :
    (∀ x : G, orderOf x ∣ n) ∧
    ∀ d : ℕ, 0 < d → d ∣ n →
      (∀ x : G, orderOf x = d ↔ ∃ r : ℕ, r < d ∧ r.gcd d = 1 ∧ x = g ^ (r * (n / d))) ∧
      (∀ r s : ℕ, r < d → s < d → g ^ (r * (n / d)) = g ^ (s * (n / d)) → r = s) ∧
      Nat.card {x : G // orderOf x = d} = d.totient := by
  have og := order_generator hg card
  refine ⟨order_dvd hn hg card, fun d dpos hd => ?_⟩
  have mpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) dpos
  have below {r : ℕ} (hr : r < d) : r * (n / d) < n := by
    calc r * (n / d) < d * (n / d) := Nat.mul_lt_mul_of_pos_right hr mpos
      _ = n := Nat.mul_div_cancel' hd
  have list (x : G) : orderOf x = d ↔ ∃ r : ℕ, r < d ∧ r.gcd d = 1 ∧ x = g ^ (r * (n / d)) := by
    constructor
    · intro hx
      obtain ⟨k, hk, rfl⟩ := exists_pow_below (og ▸ hn) (hg ▸ mem_top x : x ∈ zpowers g)
      obtain ⟨r, hr, cop, rfl⟩ := (order_eq_iff_exponent hn og hd (og ▸ hk)).mp hx
      exact ⟨r, hr, cop, rfl⟩
    · rintro ⟨r, hr, cop, rfl⟩
      exact (order_eq_iff_exponent hn og hd (below hr)).mpr ⟨r, hr, cop, rfl⟩
  have inj (r s : ℕ) (hr : r < d) (hs : s < d)
      (h : g ^ (r * (n / d)) = g ^ (s * (n / d))) : r = s :=
    Nat.eq_of_mul_eq_mul_right mpos
      (pow_inj_below g (og.symm ▸ below hr) (og.symm ▸ below hs) h)
  refine ⟨list, inj, ?_⟩
  rw [← card_coprime_below]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun r => ⟨g ^ (r.1 * (n / d)), (list _).mpr ⟨r.1, r.2.1, r.2.2, rfl⟩⟩) ⟨?_, ?_⟩)
  · intro r s e
    exact Subtype.ext (inj _ _ r.2.1 s.2.1 (congrArg Subtype.val e))
  · rintro ⟨x, hx⟩
    obtain ⟨r, hr, cop, rfl⟩ := (list x).mp hx
    exact ⟨⟨r, hr, cop⟩, rfl⟩

end Cyclic

section Fibres

/-- The fibre of `x ↦ ⟨x⟩` over a cyclic subgroup of order `d ≥ 1` has `φ(d)` elements, in any group. -/
theorem card_fibre {d : ℕ} (hd : 0 < d) (H : Subgroup G) (cyc : ∃ x : G, zpowers x = H)
    (card : Nat.card H = d) : Nat.card {x : G // orderOf x = d ∧ zpowers x = H} = d.totient := by
  obtain ⟨h, rfl⟩ := cyc
  rw [Nat.card_zpowers] at card
  have fibre (x : G) : (orderOf x = d ∧ zpowers x = zpowers h) ↔ zpowers x = zpowers h := by
    refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
    rw [← Nat.card_zpowers, hx, Nat.card_zpowers, card]
  rw [Nat.card_congr (Equiv.subtypeEquivRight fibre), card_generators (card ▸ hd), card]

/-- `grp.foundations.elements-of-order-d-multiple-of-phi.proof-partition-by-cyclic-subgroup`.
The map `x ↦ ⟨x⟩` goes from the elements of order `d` to the cyclic subgroups of order `d`; the elements
are counted fibre by fibre, and each fibre consists of the `φ(d)` generators of one subgroup. -/
theorem elements_by_cyclic_subgroup (G : Type*) [Group G] {d : ℕ} (hd : 1 ≤ d) :
    (∀ x : G, orderOf x = d → Nat.card (zpowers x) = d) ∧
    (∀ H : Subgroup G, (∃ x : G, zpowers x = H) → Nat.card H = d →
      Nat.card {x : G // orderOf x = d ∧ zpowers x = H} = d.totient) ∧
    (Finite G →
      Nat.card {x : G // orderOf x = d} =
        d.totient * Nat.card {H : Subgroup G // (∃ x : G, zpowers x = H) ∧ Nat.card H = d} ∧
      d.totient ∣ Nat.card {x : G // orderOf x = d} ∧
      (3 ≤ d → Even (Nat.card {x : G // orderOf x = d}))) := by
  refine ⟨fun x hx => by rw [Nat.card_zpowers, hx], fun H => card_fibre hd H, fun _ => ?_⟩
  let E := {x : G // orderOf x = d}
  let C := {H : Subgroup G // (∃ x : G, zpowers x = H) ∧ Nat.card H = d}
  let f : E → C := fun x => ⟨zpowers x.1, ⟨x.1, rfl⟩, by rw [Nat.card_zpowers, x.2]⟩
  have fibre (H : C) : Nat.card {x : E // f x = H} = d.totient := by
    rw [← card_fibre hd H.1 H.2.1 H.2.2]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have count : Nat.card E = d.totient * Nat.card C := by
    have : Fintype C := Fintype.ofFinite C
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
      Finset.sum_congr rfl fun H _ => fibre H, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm, Nat.card_eq_fintype_card (α := C)]
  exact ⟨count, ⟨_, count⟩, fun h3 => by
    change Even (Nat.card E)
    rw [count]
    exact (Nat.totient_even h3).mul_right _⟩

/-- The cyclicity criterion cited by the proof: if there are at most `φ(d)` elements of order `d` for
each divisor `d` of `|G|`, the sum of the `φ(d)` forces equality, so there is an element of order `|G|`. -/
theorem cyclic_of_order_counts [Finite G]
    (bound : ∀ d, d ∣ Nat.card G → Nat.card {x : G // orderOf x = d} ≤ d.totient) : IsCyclic G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have convert (d : ℕ) : Nat.card {x : G // orderOf x = d} =
      (Finset.univ.filter fun x : G => orderOf x = d).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have partition : Nat.card G =
      ∑ d ∈ (Nat.card G).divisors, Nat.card {x : G // orderOf x = d} := by
    simp only [convert]
    rw [← Finset.card_eq_sum_card_fiberwise (f := orderOf) (s := (Finset.univ : Finset G))
      fun x _ => Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard x, hn⟩),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have equal := (Finset.sum_eq_sum_iff_of_le
    fun d hd => bound d (Nat.dvd_of_mem_divisors hd)).mp
      (partition.symm.trans (Nat.sum_totient _).symm)
  have top := equal _ (Nat.mem_divisors_self _ hn)
  have pos : 0 < Nat.card {x : G // orderOf x = Nat.card G} := by
    rw [top]
    exact Nat.totient_pos.mpr Nat.card_pos
  obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.mp pos).1
  exact isCyclic_of_orderOf_eq_card x hx

/-- `grp.foundations.cyclic-iff-unique-subgroups.proof-count-elements-by-cyclic-subgroup`.
The cycle 1 → 2 → 3 → 1: the subgroups of a cyclic group, then a restriction to cyclic subgroups, then
the count `N_d = φ(d) c_d ≤ φ(d)` with the criterion by order counts. -/
theorem cyclic_iff_unique_subgroups (G : Type*) [Group G] [Finite G] :
    List.TFAE [
      IsCyclic G,
      ∀ d : ℕ, 1 ≤ d → ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H = K,
      ∀ d : ℕ, 0 < d → d ∣ Nat.card G → ∀ H K : Subgroup G,
        IsCyclic H → IsCyclic K → Nat.card H = d → Nat.card K = d → H = K] ∧
    (IsCyclic G →
      (∀ d : ℕ, d ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ d : ℕ, ¬ d ∣ Nat.card G → ¬ ∃ H : Subgroup G, Nat.card H = d) := by
  have subgroups : IsCyclic G →
      (∀ d : ℕ, d ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ d : ℕ, ¬ d ∣ Nat.card G → ¬ ∃ H : Subgroup G, Nat.card H = d := by
    intro cyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
    refine ⟨fun d hd => ?_, ?_⟩
    · obtain ⟨-, -, -, card, unique⟩ :=
        (elements_by_unique_subgroup Nat.card_pos hg rfl).2.2 d hd
      exact ⟨_, card, unique⟩
    · rintro d hd ⟨H, rfl⟩
      exact hd H.card_subgroup_dvd_card
  refine ⟨?_, subgroups⟩
  tfae_have 1 → 2 := by
    intro cyc d _ H K hH hK
    exact ((subgroups cyc).1 d (hH ▸ H.card_subgroup_dvd_card)).unique hH hK
  tfae_have 2 → 3 := fun h d hd _ H K _ _ hH hK => h d hd H K hH hK
  tfae_have 3 → 1 := by
    intro h
    refine cyclic_of_order_counts fun d hd => ?_
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd Nat.card_pos
    have few : Nat.card {H : Subgroup G // (∃ x : G, zpowers x = H) ∧ Nat.card H = d} ≤ 1 := by
      have : Subsingleton {H : Subgroup G // (∃ x : G, zpowers x = H) ∧ Nat.card H = d} := by
        refine ⟨?_⟩
        rintro ⟨_, ⟨x, rfl⟩, hH⟩ ⟨_, ⟨y, rfl⟩, hK⟩
        exact Subtype.ext (h d dpos hd _ _ inferInstance inferInstance hH hK)
      exact Finite.card_le_one_iff_subsingleton.mpr this
    rw [((elements_by_cyclic_subgroup G dpos).2.2 inferInstance).1]
    exact (Nat.mul_le_mul_left _ few).trans_eq (mul_one _)
  tfae_finish

end Fibres

end Arche.Lessons.GroupProofs.Foundations.CyclicSubgroupCounts
