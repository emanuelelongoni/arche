import Arche.Lessons.PGroups.PCentre
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic

/-! A centraliser between the centre and the group, the index of the centre, and the number of
conjugacy classes of a `p`-group. -/

namespace Arche.Lessons.PGroups.CentralisersAndClassNumber
open Subgroup
universe u
variable {G : Type u} [Group G]

/-- One element in, one element out: `Z(G) < C_G(x) < G` if `x` is not central. -/
lemma strict {x : G} (hx : x ∉ center G) :
    center G < centralizer ({x} : Set G) ∧ centralizer ({x} : Set G) < ⊤ := by
  constructor
  · exact lt_of_le_not_ge (center_le_centralizer _) fun l =>
      hx (l (mem_centralizer_singleton_iff.mpr rfl))
  · obtain ⟨g, hg⟩ : ∃ g, g * x ≠ x * g := by
      by_contra! c
      exact hx (mem_center_iff.mpr c)
    exact lt_of_le_not_ge le_top fun l => hg (mem_centralizer_singleton_iff.mp (l (mem_top g)))

lemma exists_outside (hG : ¬ ∀ a b : G, a * b = b * a) : ∃ x, x ∉ center G := by
  by_contra! c
  exact hG fun a b => mem_center_iff.mp (c b) a

/-- A strict inclusion of finite subgroups: the smaller order is a proper divisor. -/
lemma proper_divisor [Finite G] {H K : Subgroup G} (h : H < K) :
    Nat.card H ∣ Nat.card K ∧ Nat.card H ≠ Nat.card K :=
  ⟨card_dvd_of_le h.le, (card_lt_of_lt h).ne⟩

/-- In a `p`-group a strict inclusion multiplies the order by at least `p`. -/
lemma prime_gap [Finite G] {p n : ℕ} (hp : p.Prime) (hn : Nat.card G = p ^ n) {H K : Subgroup G}
    (h : H < K) : p * Nat.card H ≤ Nat.card K := by
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ K.card_subgroup_dvd_card : Nat.card K ∣ p ^ n)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ H.card_subgroup_dvd_card : Nat.card H ∣ p ^ n)
  have := card_lt_of_lt h
  rw [ha, hb] at this ⊢
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).mp this)

/-- The class of `x` has `[G : C_G(x)]` elements. -/
lemma class_card (x : G) :
    Nat.card (ConjClasses.mk x).carrier = (centralizer ({x} : Set G)).index := by
  have e := MulAction.index_stabilizer (ConjAct G) x
  rw [ConjAct.orbit_eq_carrier_conjClasses, Set.ncard] at e
  rw [centralizer_eq_comap_stabilizer]
  exact e.symm.trans ((MulAction.stabilizer (ConjAct G) x).index_comap_of_surjective
    (f := ConjAct.toConjAct.toMonoidHom) ConjAct.toConjAct.surjective).symm

/-- grp.pgroups.centraliser-sandwich.proof-one-element-in-one-out: the strict inclusions in every
group, the proper divisors in a finite group, and the orders in a non-abelian group of order `p³`. -/
theorem oneElementInOneOut (G : Type u) [Group G] :
    (∀ x : G, x ∉ center G →
      center G < centralizer ({x} : Set G) ∧ centralizer ({x} : Set G) < ⊤) ∧
    (Finite G → ∀ x : G, x ∉ center G →
      (Nat.card (center G) ∣ Nat.card (centralizer ({x} : Set G)) ∧
        Nat.card (center G) ≠ Nat.card (centralizer ({x} : Set G))) ∧
      (Nat.card (centralizer ({x} : Set G)) ∣ Nat.card G ∧
        Nat.card (centralizer ({x} : Set G)) ≠ Nat.card G) ∧
      2 * Nat.card (center G) ≤ Nat.card (centralizer ({x} : Set G))) ∧
    (∀ p : ℕ, p.Prime → Nat.card G = p ^ 3 → (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (center G) = p ∧ ∀ x : G, x ∉ center G →
        Nat.card (centralizer ({x} : Set G)) = p ^ 2 ∧
        Nat.card (ConjClasses.mk x).carrier = p) := by
  refine ⟨fun x hx => strict hx, fun fin x hx => ?_, fun p hp hc hG => ?_⟩
  · obtain ⟨a, b⟩ := strict hx
    have b' := proper_divisor b
    rw [card_top] at b'
    have a' := proper_divisor a
    refine ⟨a', b', ?_⟩
    obtain ⟨k, hk⟩ := a'.1
    have pos : 0 < Nat.card (centralizer ({x} : Set G)) := Nat.card_pos
    have : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · exact absurd (by simpa using hk.symm) a'.2
      · omega
    rw [hk, mul_comm]
    exact Nat.mul_le_mul_left _ this
  · have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
    have : Fact p.Prime := ⟨hp⟩
    have low : p ≤ Nat.card (center G) := (PCentre.centreClasses hc (by norm_num)).2.1
    have key (x : G) (hx : x ∉ center G) :
        Nat.card (center G) = p ∧ Nat.card (centralizer ({x} : Set G)) = p ^ 2 := by
      obtain ⟨a, b⟩ := strict hx
      have a' := prime_gap hp hc a
      have b' := prime_gap hp hc b
      rw [card_top, hc, show p ^ 3 = p * p ^ 2 by ring] at b'
      have b'' := Nat.le_of_mul_le_mul_left b' hp.pos
      constructor
      · refine low.antisymm' (Nat.le_of_mul_le_mul_left (a'.trans (b''.trans_eq (pow_two p))) hp.pos)
      · exact b''.antisymm ((pow_two p ▸ Nat.mul_le_mul_left p low).trans a')
    obtain ⟨x, hx⟩ := exists_outside hG
    refine ⟨(key x hx).1, fun y hy => ⟨(key y hy).2, ?_⟩⟩
    have := (centralizer ({y} : Set G)).index_mul_card
    rw [(key y hy).2, hc, pow_succ' p 2] at this
    rw [class_card]
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) this

/-! ### The index of the centre -/

lemma isMulCommutative_of_center {x y : G} (h : center G = ⊤) : x * y = y * x :=
  mem_center_iff.mp (h ▸ mem_top y) x

/-- The consequence about the order of the centre. -/
lemma consequence (first : ∀ p : ℕ, p.Prime → Finite G → IsPGroup p G →
      (¬ ∀ a b : G, a * b = b * a) → p ^ 2 ≤ (center G).index)
    (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) (hc : Nat.card G = p ^ n) :
    Nat.card (center G) ≠ p ^ (n - 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro e
  rw [Nat.add_sub_cancel] at e
  have pos := pow_pos hp.pos m
  by_cases ab : ∀ a b : G, a * b = b * a
  · have top : center G = ⊤ := (eq_top_iff' _).mpr fun x => mem_center_iff.mpr fun g => ab g x
    rw [top, card_top, hc, pow_succ] at e
    have := hp.one_lt
    nlinarith
  · have a := first p hp this (.of_card hc) ab
    have b := (center G).index_mul_card
    rw [e, hc, pow_succ', Nat.mul_left_inj pos.ne'] at b
    have := hp.one_lt
    rw [b] at a
    nlinarith

/-- grp.pgroups.centre-index-at-least-p-squared.proof-cyclic-quotient-by-centre: a quotient of prime
order by the centre would be cyclic, so the group would be abelian. -/
theorem cyclicQuotientByCentre (G : Type u) [Group G] :
    (∀ p : ℕ, p.Prime → Finite G → IsPGroup p G → (¬ ∀ a b : G, a * b = b * a) →
      p ^ 2 ≤ (center G).index) ∧
    (∀ p n : ℕ, p.Prime → 1 ≤ n → Nat.card G = p ^ n → Nat.card (center G) ≠ p ^ (n - 1)) ∧
    ¬ (center G).index.Prime := by
  have never : ¬ (center G).index.Prime := by
    intro hq
    have : Fact (center G).index.Prime := ⟨hq⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := (center G).index) rfl
    have : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
    rw [center_eq_top_iff.mpr this, index_top] at hq
    exact Nat.not_prime_one hq
  have first : ∀ p : ℕ, p.Prime → Finite G → IsPGroup p G → (¬ ∀ a b : G, a * b = b * a) →
      p ^ 2 ≤ (center G).index := by
    intro p hp _ hG ab
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ (center G).index_dvd_card)
    rw [hk] at never ⊢
    refine Nat.pow_le_pow_right hp.pos ?_
    rcases k with _ | _ | k
    · exact absurd (fun a b => isMulCommutative_of_center (index_eq_one.mp (by simpa using hk))) ab
    · exact absurd (by simpa using hp) never
    · omega
  exact ⟨first, consequence first, never⟩

/-- grp.pgroups.centre-index-at-least-p-squared.proof-centraliser-of-outside-element: the index of the
centre is the product of the two indices given by the centraliser of an element outside. -/
theorem centraliserOfOutsideElement (G : Type u) [Group G] :
    (∀ p : ℕ, p.Prime → Finite G → IsPGroup p G → (¬ ∀ a b : G, a * b = b * a) →
      p ^ 2 ≤ (center G).index) ∧
    (∀ p n : ℕ, p.Prime → 1 ≤ n → Nat.card G = p ^ n → Nat.card (center G) ≠ p ^ (n - 1)) ∧
    ¬ (center G).index.Prime := by
  have split (x : G) (hx : x ∉ center G) :
      (centralizer ({x} : Set G)).index * (center G).relIndex (centralizer ({x} : Set G)) =
        (center G).index ∧
      (centralizer ({x} : Set G)).index ≠ 1 ∧
      (center G).relIndex (centralizer ({x} : Set G)) ≠ 1 := by
    obtain ⟨a, b⟩ := strict hx
    exact ⟨by rw [mul_comm]; exact relIndex_mul_index a.le, fun e => b.ne (index_eq_one.mp e),
      fun e => a.not_ge (relIndex_eq_one.mp e)⟩
  have first : ∀ p : ℕ, p.Prime → Finite G → IsPGroup p G → (¬ ∀ a b : G, a * b = b * a) →
      p ^ 2 ≤ (center G).index := by
    intro p hp _ hG ab
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
    obtain ⟨x, hx⟩ := exists_outside ab
    obtain ⟨e, i, j⟩ := split x hx
    have big (m : ℕ) (d : m ∣ (center G).index) (h1 : m ≠ 1) : p ≤ m := by
      obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp (d.trans (hn ▸ (center G).index_dvd_card))
      exact Nat.le_self_pow (fun h => h1 (by rw [h, pow_zero])) p
    rw [← e, pow_two]
    exact Nat.mul_le_mul (big _ ⟨_, e.symm⟩ i) (big _ ⟨_, by rw [mul_comm]; exact e.symm⟩ j)
  refine ⟨first, consequence first, fun hq => ?_⟩
  by_cases ab : ∀ a b : G, a * b = b * a
  · rw [(eq_top_iff' _).mpr fun x => mem_center_iff.mpr fun g => ab g x, index_top] at hq
    exact Nat.not_prime_one hq
  · obtain ⟨x, hx⟩ := exists_outside ab
    obtain ⟨e, i, j⟩ := split x hx
    rw [← e] at hq
    exact Nat.not_prime_mul i j hq

/-! ### The number of classes -/

/-- grp.pgroups.class-number-congruence.proof-reduce-class-sizes-mod-p-minus-1: the number of classes
modulo `p - 1`, its upper bound for a non-abelian group, and the case of equality. -/
theorem classNumber {p n : ℕ} (hp : p.Prime) (hc : Nat.card G = p ^ n) :
    Nat.card (ConjClasses G) ≡ 1 [MOD p - 1] ∧
    ((¬ ∀ a b : G, a * b = b * a) → 3 ≤ n ∧
      Nat.card (ConjClasses G) ≤ p ^ (n - 1) + p ^ (n - 2) - p ^ (n - 3) ∧
      (Nat.card (ConjClasses G) = p ^ (n - 1) + p ^ (n - 2) - p ^ (n - 3) ↔
        (center G).index = p ^ 2)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let _ := Fintype.ofFinite (ConjClasses G)
  have sizes := PCentre.classSizes hc
  -- powers of `p` are `1` modulo `p - 1`
  have one (k : ℕ) : p ^ k ≡ 1 [MOD p - 1] := by
    have : p ≡ 1 [MOD p - 1] := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr dvd_rfl).symm
    simpa using this.pow k
  have total : ∑ c : ConjClasses G, Nat.card c.carrier = p ^ n := by
    rw [← hc, ← Group.sum_card_conj_classes_eq_card G, finsum_eq_sum_of_fintype]
    rfl
  constructor
  · -- Statement 1
    have a : ∑ c : ConjClasses G, Nat.card c.carrier ≡ ∑ _c : ConjClasses G, 1 [MOD p - 1] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ZMod.natCast_eq_natCast_iff]
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      obtain ⟨k, _, hk⟩ := (sizes.1 x).1
      rw [hk]; exact one k
    rw [total] at a
    have b := a.symm.trans (one n)
    simpa [Nat.card_eq_fintype_card] using b
  · -- Statement 2
    intro ab
    obtain ⟨x₀, hx₀⟩ := exists_outside ab
    have three : 3 ≤ n := by
      obtain ⟨k, h1, h2, _⟩ := sizes.2.2 x₀ hx₀
      omega
    obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, by omega⟩
    refine ⟨three, ?_⟩
    rw [show t + 3 - 1 = t + 2 by omega, show t + 3 - 2 = t + 1 by omega, Nat.add_sub_cancel]
    -- the classes with one element correspond to the central elements
    let N := Finset.univ.filter fun c : ConjClasses G => c ∈ ConjClasses.noncenter G
    let C := Finset.univ.filter fun c : ConjClasses G => ¬ c ∈ ConjClasses.noncenter G
    have cardC : C.card = Nat.card (center G) := by
      have := Nat.card_congr ((ConjClasses.mk_bijOn G).equiv _)
      refine Eq.trans ?_ this.symm
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    have number : Nat.card (ConjClasses G) = Nat.card (center G) + N.card := by
      rw [Nat.card_eq_fintype_card, ← cardC, add_comm]
      exact (Finset.card_filter_add_card_filter_not _).symm
    have rep (c : ConjClasses G) (h : c ∈ N) : ∃ x, x ∉ center G ∧ ConjClasses.mk x = c := by
      obtain ⟨x, rfl⟩ := ConjClasses.exists_rep c
      exact ⟨x, fun z => (ConjClasses.mk_bijOn G).mapsTo z (Finset.mem_filter.mp h).2, rfl⟩
    have equation : Nat.card (center G) + ∑ c ∈ N, Nat.card c.carrier = p ^ (t + 3) := by
      have := Group.nat_card_center_add_sum_card_noncenter_eq_card G
      rw [hc] at this
      rw [← this]
      congr 1
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
      exact Finset.sum_congr (by ext; simp [N]) fun _ _ => rfl
    have least : N.card * p ≤ ∑ c ∈ N, Nat.card c.carrier := by
      rw [← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun c h => ?_
      obtain ⟨x, hx, rfl⟩ := rep c h
      obtain ⟨k, h1, _, hk⟩ := sizes.2.2 x hx
      rw [hk]
      exact Nat.le_self_pow (by omega) p
    have index := (center G).index_mul_card
    rw [hc] at index
    have two := (centraliserOfOutsideElement G).1 p hp ‹_› (.of_card hc) ab
    have q0 : 0 < p ^ t := pow_pos hp.pos t
    have p2 := hp.two_le
    rw [number]
    generalize Nat.card (center G) = z at *
    generalize hS : ∑ c ∈ N, Nat.card c.carrier = S at *
    have e1 : p ^ (t + 1) = p * p ^ t := pow_succ' p t
    have e2 : p ^ (t + 2) = p * (p * p ^ t) := by ring
    have e3 : p ^ (t + 3) = p * (p * (p * p ^ t)) := by ring
    rw [e3] at equation index
    rw [e1, e2]
    have p2pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have zle : z ≤ p * p ^ t := by
      refine le_of_mul_le_mul_left ?_ p2pos
      calc p ^ 2 * z ≤ (center G).index * z := Nat.mul_le_mul_right _ two
        _ = p ^ 2 * (p * p ^ t) := by rw [index]; ring
    have zeq : (center G).index = p ^ 2 ↔ z = p * p ^ t := by
      constructor
      · intro h
        rw [h] at index
        exact Nat.eq_of_mul_eq_mul_left p2pos (index.trans (by ring))
      · intro h
        rw [h] at index
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hp.pos q0) (index.trans (by ring))
    have small : p ^ t ≤ p * p ^ t := Nat.le_mul_of_pos_left _ hp.pos
    obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    have rpos : 0 < r := by omega
    -- `p k(G) ≤ p z + (p ^ n - z)`
    have bound : p * (z + N.card) ≤ r * z + p * (p * (p * p ^ t)) := by
      have : p * z = r * z + z := by rw [hr]; ring
      nlinarith
    have value : p * (p * (p * p ^ t) + p * p ^ t - p ^ t) =
        r * (p * p ^ t) + p * (p * (p * p ^ t)) := by
      rw [Nat.add_sub_assoc small]
      have : p * p ^ t - p ^ t = r * p ^ t := by
        rw [Nat.sub_eq_iff_eq_add small]; conv_lhs => rw [hr]
        rw [hr]; ring
      rw [this]; ring
    refine ⟨?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ hp.pos
      rw [value]
      exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left r zle) _)
    · rw [zeq]
      constructor
      · intro e
        rw [e, value] at bound
        exact zle.antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right bound) rpos)
      · intro e
        -- every noncentral class has exactly `p` elements
        have exact_size (x : G) (hx : x ∉ center G) : Nat.card (ConjClasses.mk x).carrier = p := by
          obtain ⟨a, b⟩ := strict hx
          have ix := zeq.mpr e
          have m := relIndex_mul_index a.le
          rw [ix] at m
          rw [class_card]
          obtain ⟨k, k2, hk⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, (mul_comm _ _).trans m |>.symm⟩
          rw [hk]
          interval_cases k
          · exact absurd (index_eq_one.mp (by simpa using hk)) b.ne
          · exact pow_one p
          · rw [hk] at m
            exact absurd (relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right p2pos (by rw [m, one_mul])))
              a.not_ge
        have sum : S = N.card * p := by
          rw [← hS, ← smul_eq_mul]
          refine Finset.sum_eq_card_nsmul fun c h => ?_
          obtain ⟨x, hx, rfl⟩ := rep c h
          exact exact_size x hx
        refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
        rw [value, ← equation, ← e, sum]
        have : p * z = r * z + z := by rw [hr]; ring
        rw [mul_add, this]; ring

end Arche.Lessons.PGroups.CentralisersAndClassNumber
