import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.CyclicCounts

/-!
Certificates for the drills of
`library/drills/dev.grp.foundations.cyclic-by-counting.counts.yaml`.

`count G d` is the number of elements of order `d` in `G`, and `Generates g` says that every element
is a power of `g`. The residues modulo `n` under addition, written as a multiplicative group, are
`Multiplicative (ZMod n)`. `Nat.totient d` is Euler's `φ(d)`.
-/

/-- The number of elements of order `d` in the group `G`. -/
noncomputable def count (G : Type*) [Group G] (d : ℕ) : ℕ := Nat.card {g : G // orderOf g = d}

/-- Every element of the group is a power of `g`. -/
def Generates {G : Type*} [Group G] (g : G) : Prop := ∀ x : G, ∃ k : ℤ, g ^ k = x

section General

variable {G : Type*} [Group G]

theorem generates_iff_zpowers (g : G) : Generates g ↔ Subgroup.zpowers g = ⊤ := by
  rw [Subgroup.eq_top_iff']
  rfl

/-- In a finite group `g` is a generator exactly when its order is the size of the group. -/
theorem generates_iff [Finite G] (g : G) : Generates g ↔ orderOf g = Nat.card G := by
  rw [generates_iff_zpowers, ← Nat.card_zpowers, Subgroup.card_eq_iff_eq_top]

/-- A group is cyclic exactly when it has a generator. -/
theorem isCyclic_iff_generates : IsCyclic G ↔ ∃ g : G, Generates g :=
  ⟨fun h => h.exists_generator, fun h => ⟨h⟩⟩

/-- Every element has one order, and it divides the size of the group. So the numbers of elements of
the different orders add up to the size of the group. -/
theorem sum_count [Finite G] : ∑ d ∈ (Nat.card G).divisors, count G d = Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G)) (f := orderOf)
    (t := (Nat.card G).divisors)
    (fun x _ => Nat.mem_divisors.2 ⟨orderOf_dvd_natCard x, Nat.card_pos.ne'⟩)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h
  refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) h.symm
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Only the identity has order `1`. -/
theorem count_one : count G 1 = 1 := by
  simp [count, orderOf_eq_one_iff]

/-- In a cyclic group with `n` elements there are `φ(d)` elements of order `d`, for each divisor `d`
of `n`. -/
theorem count_cyclic [Finite G] [IsCyclic G] {d : ℕ} (hd : d ∣ Nat.card G) :
    count G d = d.totient := by
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hd
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient hd]

/-- The elements of order `d` form blocks: their number is `φ(d)` times the number of cyclic
subgroups with `d` elements. -/
theorem count_eq_blocks [Finite G] (d : ℕ) :
    count G d = Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} * d.totient := by
  classical
  let f : {g : G // orderOf g = d} → {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    fun g => ⟨Subgroup.zpowers g.1, inferInstance, by rw [Nat.card_zpowers, g.2]⟩
  have fibre : ∀ H, Nat.card {g // f g = H} = d.totient := by
    rintro ⟨H, hc, hH⟩
    have := count_cyclic (G := H) (d := d) (by rw [hH])
    rw [← this, count]
    refine Nat.card_congr
      { toFun := fun g => ⟨⟨g.1.1, ?_⟩, ?_⟩
        invFun := fun h => ⟨⟨h.1.1, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have h := congrArg Subtype.val g.2
      change Subgroup.zpowers g.1.1 = H at h
      exact h.le (Subgroup.mem_zpowers _)
    · rw [← Subgroup.orderOf_coe]
      exact g.1.2
    · rw [Subgroup.orderOf_coe]
      exact h.2
    · refine Subtype.ext ?_
      change Subgroup.zpowers h.1.1 = H
      refine Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 h.1.2) ?_
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, h.2, hH]
  have := Fintype.ofFinite {H : Subgroup G // IsCyclic H ∧ Nat.card H = d}
  rw [count, Nat.card_congr (Equiv.sigmaFiberEquiv f).symm, Nat.card_sigma]
  simp [fibre]

/-- At most `φ(d)` elements of order `d`, for each divisor `d`, force a generator. -/
theorem isCyclic_of_count_le [Finite G] (h : ∀ d, d ∣ Nat.card G → count G d ≤ d.totient) :
    IsCyclic G := by
  have eq := (Finset.sum_eq_sum_iff_of_le (s := (Nat.card G).divisors)
    (fun d hd => h d (Nat.dvd_of_mem_divisors hd))).1
    (sum_count.trans (Nat.sum_totient (Nat.card G)).symm)
  have pos : 0 < count G (Nat.card G) := by
    rw [eq _ (Nat.mem_divisors_self _ Nat.card_pos.ne')]
    exact Nat.totient_pos.2 Nat.card_pos
  obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 pos).1
  exact isCyclic_of_orderOf_eq_card g hg

/-- At most one cyclic subgroup with `d` elements, for each divisor `d`, forces a generator. -/
theorem isCyclic_of_blocks [Finite G]
    (h : ∀ d, d ∣ Nat.card G → ∀ H K : Subgroup G, IsCyclic H → IsCyclic K →
      Nat.card H = d → Nat.card K = d → H = K) : IsCyclic G := by
  refine isCyclic_of_count_le fun d hd => ?_
  rw [count_eq_blocks]
  have : Subsingleton {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun H K => Subtype.ext (h d hd _ _ H.2.1 K.2.1 H.2.2 K.2.2)⟩
  exact (Nat.mul_le_mul_right _ (Finite.card_le_one_iff_subsingleton.2 this)).trans (one_mul _).le

/-- In a finite cyclic group `x ^ d = 1` has `gcd(d, n)` solutions. -/
theorem card_solutions [Finite G] [IsCyclic G] (d : ℕ) :
    Nat.card {x : G // x ^ d = 1} = d.gcd (Nat.card G) := by
  let := IsCyclic.commGroup (α := G)
  rw [Nat.gcd_comm, ← IsCyclic.card_powMonoidHom_ker (G := G) d]
  rfl

end General

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/elements-of-an-order`. Among the residues
modulo `18` under addition `2` have order `6`, `6` have order `9`, `6` have order `18` and none has
order `4`. For every divisor `d` of `18` the number is `φ(d)`. The integers from `1` to `d` without a
common divisor with `d` are those listed, and `4` does not divide `18`. -/
theorem elements_of_an_order :
    (Nat.card {x : ZMod 18 // addOrderOf x = 6} = 2 ∧
      Nat.card {x : ZMod 18 // addOrderOf x = 9} = 6 ∧
      Nat.card {x : ZMod 18 // addOrderOf x = 18} = 6 ∧
      Nat.card {x : ZMod 18 // addOrderOf x = 4} = 0) ∧
    (∀ d, d ∣ 18 → Nat.card {x : ZMod 18 // addOrderOf x = d} =
      ((Finset.Icc 1 d).filter fun a => a.gcd d = 1).card) ∧
    (Finset.Icc 1 6).filter (fun a => a.gcd 6 = 1) = {1, 5} ∧
    (Finset.Icc 1 9).filter (fun a => a.gcd 9 = 1) = {1, 2, 4, 5, 7, 8} ∧
    (Finset.Icc 1 18).filter (fun a => a.gcd 18 = 1) = {1, 5, 7, 11, 13, 17} ∧
    ¬ 4 ∣ 18 := by
  have key : ∀ d, d ∣ 18 → Nat.card {x : ZMod 18 // addOrderOf x = d} = d.totient := by
    intro d hd
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsAddCyclic.card_addOrderOf_eq_totient (by rwa [ZMod.card])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, by decide, by decide, by decide, by decide⟩
  · rw [key 6 (by decide)]; decide
  · rw [key 9 (by decide)]; decide
  · rw [key 18 (by decide)]; decide
  · have : IsEmpty {x : ZMod 18 // addOrderOf x = 4} := ⟨fun x => by
      have h := addOrderOf_dvd_natCard x.1
      rw [x.2, Nat.card_zmod] at h
      revert h; decide⟩
    exact Nat.card_of_isEmpty
  · intro d hd
    rw [key d hd]
    have : d ≤ 18 := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> decide

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/how-many-of-order-five`. In every finite
group the number of elements of order `5` is `4` times the number of (cyclic) subgroups with `5`
elements, so it is neither `5` nor `10`. The trivial group has none, the residues modulo `5` have `4`,
and the pairs of residues modulo `5` have `24`, namely all pairs except `(0, 0)`. -/
theorem how_many_of_order_five :
    (∀ (G : Type*) [Group G] [Finite G],
      count G 5 = Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = 5} * 4 ∧
      4 ∣ count G 5 ∧ count G 5 ≠ 5 ∧ count G 5 ≠ 10) ∧
    count Unit 5 = 0 ∧
    count (Multiplicative (ZMod 5)) 5 = 4 ∧
    count (Multiplicative (ZMod 5 × ZMod 5)) 5 = 24 ∧
    ∀ x : Multiplicative (ZMod 5 × ZMod 5), orderOf x = 5 ↔ x.toAdd ≠ (0, 0) := by
  have pairs : ∀ x : Multiplicative (ZMod 5 × ZMod 5), orderOf x = 5 ↔ x.toAdd ≠ (0, 0) := by
    have h : ∀ x : Multiplicative (ZMod 5 × ZMod 5), x ^ 5 = 1 ∧ x ≠ 1 ↔ x.toAdd ≠ (0, 0) := by
      decide
    have hp : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact fun x => orderOf_eq_prime_iff.trans (h x)
  refine ⟨fun G _ _ => ?_, ?_, ?_, ?_, pairs⟩
  · have h : count G 5 = _ * 4 := count_eq_blocks (G := G) 5
    refine ⟨h, ⟨_, h.trans (mul_comm _ _)⟩, ?_, ?_⟩ <;> omega
  · have : IsEmpty {g : Unit // orderOf g = 5} := ⟨fun x => by
      have h := x.2
      rw [Subsingleton.elim x.1 1, orderOf_one] at h
      omega⟩
    exact Nat.card_of_isEmpty
  · rw [count_cyclic (by simp)]; decide
  · rw [count, Nat.card_congr (Equiv.subtypeEquivRight pairs), Nat.card_eq_fintype_card]
    decide

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/what-is-left`. In every group with `15`
elements, `2` of order `3` and `4` of order `5`, exactly `8` elements generate the group. With `10`
elements, `5` of order `2` and `4` of order `5`, none does. With `8` elements, `1` of order `2` and
`2` of order `4`, exactly `4` do. So the first and the third group are cyclic and the second is not.
Such groups exist: the residues modulo `15` and `8`, and the symmetries of a regular pentagon. -/
theorem what_is_left :
    (∀ (G : Type*) [Group G],
      (Nat.card G = 15 → count G 3 = 2 → count G 5 = 4 →
        Nat.card {g : G // Generates g} = 8 ∧ IsCyclic G) ∧
      (Nat.card G = 10 → count G 2 = 5 → count G 5 = 4 →
        Nat.card {g : G // Generates g} = 0 ∧ ¬ IsCyclic G) ∧
      (Nat.card G = 8 → count G 2 = 1 → count G 4 = 2 →
        Nat.card {g : G // Generates g} = 4 ∧ IsCyclic G)) ∧
    (Nat.card (Multiplicative (ZMod 15)) = 15 ∧ count (Multiplicative (ZMod 15)) 3 = 2 ∧
      count (Multiplicative (ZMod 15)) 5 = 4) ∧
    (Nat.card (DihedralGroup 5) = 10 ∧ count (DihedralGroup 5) 2 = 5 ∧
      count (DihedralGroup 5) 5 = 4) ∧
    (Nat.card (Multiplicative (ZMod 8)) = 8 ∧ count (Multiplicative (ZMod 8)) 2 = 1 ∧
      count (Multiplicative (ZMod 8)) 4 = 2) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨fun G _ => ⟨?_, ?_, ?_⟩, ⟨by simp, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨by simp, ?_, ?_⟩⟩
  · intro hG a b
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have s := sum_count (G := G)
    rw [hG, show Nat.divisors 15 = {1, 3, 5, 15} by decide] at s
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, count_one, a, b] at s
    have c : Nat.card {g : G // Generates g} = 8 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight generates_iff), hG]
      change count G 15 = 8
      omega
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card {g : G // Generates g})).1
    exact ⟨c, isCyclic_iff_generates.2 ⟨g, hg⟩⟩
  · intro hG a b
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have s := sum_count (G := G)
    rw [hG, show Nat.divisors 10 = {1, 2, 5, 10} by decide] at s
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, count_one, a, b] at s
    have c : Nat.card {g : G // Generates g} = 0 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight generates_iff), hG]
      change count G 10 = 0
      omega
    refine ⟨c, fun h => ?_⟩
    obtain ⟨g, hg⟩ := isCyclic_iff_generates.1 h
    have : Nonempty {g : G // Generates g} := ⟨⟨g, hg⟩⟩
    exact Nat.card_pos.ne' c
  · intro hG a b
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have s := sum_count (G := G)
    rw [hG, show Nat.divisors 8 = {1, 2, 4, 8} by decide] at s
    simp only [Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, count_one, a, b] at s
    have c : Nat.card {g : G // Generates g} = 4 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight generates_iff), hG]
      change count G 8 = 4
      omega
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 (by omega : 0 < Nat.card {g : G // Generates g})).1
    exact ⟨c, isCyclic_iff_generates.2 ⟨g, hg⟩⟩
  · rw [count_cyclic (by simp)]; decide
  · rw [count_cyclic (by simp)]; decide
  · rw [DihedralGroup.nat_card]
  · rw [count, Nat.card_congr (Equiv.subtypeEquivRight fun _ => orderOf_eq_prime_iff),
      Nat.card_eq_fintype_card]
    decide
  · rw [count, Nat.card_congr (Equiv.subtypeEquivRight fun _ => orderOf_eq_prime_iff),
      Nat.card_eq_fintype_card]
    decide
  · rw [count_cyclic (by simp)]; decide
  · rw [count_cyclic (by simp)]; decide

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/which-counts-force-cyclic`. For every finite
group each of these conditions forces the group to be cyclic: at most `φ(d)` elements of order `d` for
each divisor `d` of the size; at most one subgroup with `d` elements for each `d`; elements of the
same order generate the same subgroup. The last one says the same as "at most one *cyclic* subgroup
with `d` elements for each `d`". The other two conditions do not force it. In the quaternion group
with eight elements `x ^ 2 = 1` has two solutions and `x ^ p = 1` has one for each odd prime `p`. The
six permutations of three things have an element of order `d` for each proper divisor `d` of `6`, but
none of order `6`. The numbers `φ(d)` add up to `n`. -/
theorem which_counts_force_cyclic :
    (∀ (G : Type*) [Group G] [Finite G],
      ((∀ d, d ∣ Nat.card G → count G d ≤ d.totient) → IsCyclic G) ∧
      ((∀ d, d ∣ Nat.card G → ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H = K) →
        IsCyclic G) ∧
      ((∀ x y : G, orderOf x = orderOf y → Subgroup.zpowers x = Subgroup.zpowers y) →
        IsCyclic G) ∧
      ((∀ x y : G, orderOf x = orderOf y → Subgroup.zpowers x = Subgroup.zpowers y) ↔
        ∀ d, d ∣ Nat.card G → ∀ H K : Subgroup G, IsCyclic H → IsCyclic K →
          Nat.card H = d → Nat.card K = d → H = K)) ∧
    (Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 ∧
      (∀ p, p.Prime → p ≠ 2 → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} = 1) ∧
      (∀ p, p.Prime → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} ≤ p) ∧
      ¬ IsCyclic (QuaternionGroup 2)) ∧
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∀ d, d ∣ 6 → d < 6 → ∃ g : Equiv.Perm (Fin 3), orderOf g = d) ∧
      (∀ g : Equiv.Perm (Fin 3), orderOf g ≠ 6) ∧ ¬ IsCyclic (Equiv.Perm (Fin 3))) ∧
    ∀ n : ℕ, ∑ d ∈ n.divisors, d.totient = n := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨fun G _ _ => ?_, ?_, ?_, Nat.sum_totient⟩
  · have five : (∀ x y : G, orderOf x = orderOf y → Subgroup.zpowers x = Subgroup.zpowers y) ↔
        ∀ d, d ∣ Nat.card G → ∀ H K : Subgroup G, IsCyclic H → IsCyclic K →
          Nat.card H = d → Nat.card K = d → H = K := by
      constructor
      · intro h d _ H K hH hK a b
        obtain ⟨x, rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.1 hH
        obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.1 hK
        rw [Nat.card_zpowers] at a b
        exact h x y (a.trans b.symm)
      · intro h x y e
        exact h (orderOf x) (orderOf_dvd_natCard x) _ _ inferInstance inferInstance
          (Nat.card_zpowers x) ((Nat.card_zpowers y).trans e.symm)
    exact ⟨isCyclic_of_count_le, fun h => isCyclic_of_blocks fun d hd H K _ _ => h d hd H K,
      fun h => isCyclic_of_blocks (five.1 h), five⟩
  · have two : Nat.card {x : QuaternionGroup 2 // x ^ 2 = 1} = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    have four : ∀ x : QuaternionGroup 2, x ^ 4 = 1 := by decide
    have odd : ∀ p, p.Prime → p ≠ 2 → Nat.card {x : QuaternionGroup 2 // x ^ p = 1} = 1 := by
      intro p hp hne
      have only : ∀ x : QuaternionGroup 2, x ^ p = 1 ↔ x = 1 := by
        refine fun x => ⟨fun h => ?_, fun h => by rw [h, one_pow]⟩
        have c : Nat.Coprime p 4 :=
          Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).2 hne)
        have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one (four x))
        rw [c.gcd_eq_one] at hd
        exact orderOf_eq_one_iff.1 (Nat.dvd_one.1 hd)
      rw [Nat.card_congr (Equiv.subtypeEquivRight only)]
      simp
    refine ⟨two, odd, fun p hp => ?_, fun h => ?_⟩
    · by_cases e : p = 2
      · subst e; exact two.le
      · rw [odd p hp e]; exact hp.one_le
    · have c := card_solutions (G := QuaternionGroup 2) 4
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv four), Nat.card_eq_fintype_card,
        QuaternionGroup.card] at c
      revert c; decide
  · have card : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have none : ∀ g : Equiv.Perm (Fin 3), orderOf g ≠ 6 := by
      intro g h
      have a : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide
      rcases a g with a | a <;>
      · have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one a)
        omega
    refine ⟨card, fun d hd hlt => ?_, none, fun h => ?_⟩
    · have : d = 1 ∨ d = 2 ∨ d = 3 := by
        interval_cases d <;> revert hd <;> decide
      rcases this with rfl | rfl | rfl
      · exact ⟨1, orderOf_one⟩
      · exact ⟨Equiv.swap 0 1, orderOf_eq_prime (by decide) (by decide)⟩
      · exact ⟨finRotate 3, orderOf_eq_prime (by decide) (by decide)⟩
    · obtain ⟨g, hg⟩ := isCyclic_iff_generates.1 h
      exact none g (((generates_iff g).1 hg).trans card)

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/when-d-does-not-divide`. In every cyclic
group with `n` elements and for every `d ≥ 1`, whether it divides `n` or not, `x ^ d = 1` has at most
`d` solutions. They are the solutions of `x ^ gcd(d, n) = 1`, and there are exactly `gcd(d, n)` of
them. -/
theorem when_d_does_not_divide (G : Type*) [Group G] [Finite G] [IsCyclic G] (d : ℕ) (hd : 1 ≤ d) :
    Nat.card {x : G // x ^ d = 1} ≤ d ∧
    (∀ x : G, x ^ d = 1 ↔ x ^ d.gcd (Nat.card G) = 1) ∧
    Nat.card {x : G // x ^ d = 1} = d.gcd (Nat.card G) ∧
    ∀ x : G, x ^ d = 1 → orderOf x ∣ d ∧ orderOf x ∣ Nat.card G := by
  refine ⟨?_, fun x => ?_, card_solutions d,
    fun x h => ⟨orderOf_dvd_of_pow_eq_one h, orderOf_dvd_natCard x⟩⟩
  · rw [card_solutions]
    exact Nat.gcd_le_left _ hd
  · rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h, orderOf_dvd_natCard x⟩, fun h => h.1⟩

/-- The exponents in `T` decide who generates `G`, if two elements for which the same of these powers
are the identity are both generators or both not. -/
def Decides (G : Type*) [Group G] (T : Finset ℕ) : Prop :=
  ∀ g h : G, (∀ k ∈ T, g ^ k = 1 ↔ h ^ k = 1) → (Generates g ↔ Generates h)

/-- In a group with `90` elements three powers decide whether `g` is a generator. -/
theorem generates_ninety {G : Type*} [Group G] (hG : Nat.card G = 90) (g : G) :
    Generates g ↔ g ^ 45 ≠ 1 ∧ g ^ 30 ≠ 1 ∧ g ^ 18 ≠ 1 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hd := orderOf_dvd_natCard g
  rw [generates_iff, hG]
  rw [hG] at hd
  simp only [ne_eq, ← orderOf_dvd_iff_pow_eq_one]
  generalize orderOf g = m at hd
  have : m ∈ Nat.divisors 90 := Nat.mem_divisors.2 ⟨hd, by decide⟩
  revert this
  clear hd
  revert m
  decide

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/which-powers`. In every group with `90`
elements `g` is a generator exactly when none of `g ^ 45`, `g ^ 30`, `g ^ 18` is the identity. If
`g ^ 10` or `g ^ 9` is the identity, so is `g ^ 30` or `g ^ 18`. In a cyclic group with `90` elements
an element of order `45` fails only the first test, one of order `30` only the second and one of order
`18` only the third, and there are such elements. So a set of exponents, chosen among the five of the
question, decides who generates this group only if it contains `45`, `30` and `18`; and no set of
fewer than three exponents whatever decides it. -/
theorem which_powers :
    (∀ (G : Type*) [Group G], Nat.card G = 90 → ∀ g : G,
      (Generates g ↔ g ^ 45 ≠ 1 ∧ g ^ 30 ≠ 1 ∧ g ^ 18 ≠ 1) ∧
      (g ^ 10 = 1 → g ^ 30 = 1) ∧ (g ^ 9 = 1 → g ^ 18 = 1) ∧
      (orderOf g = 45 → g ^ 45 = 1 ∧ g ^ 30 ≠ 1 ∧ g ^ 18 ≠ 1) ∧
      (orderOf g = 30 → g ^ 45 ≠ 1 ∧ g ^ 30 = 1 ∧ g ^ 18 ≠ 1) ∧
      (orderOf g = 18 → g ^ 45 ≠ 1 ∧ g ^ 30 ≠ 1 ∧ g ^ 18 = 1)) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 90 →
      (∃ g : G, orderOf g = 45) ∧ (∃ g : G, orderOf g = 30) ∧ (∃ g : G, orderOf g = 18) ∧
      (∀ T : Finset ℕ, T ⊆ {45, 30, 10, 18, 9} → (Decides G T ↔ 45 ∈ T ∧ 30 ∈ T ∧ 18 ∈ T)) ∧
      ∀ T : Finset ℕ, Decides G T → 3 ≤ T.card) := by
  refine ⟨fun G _ hG g => ⟨generates_ninety hG g, ?_, ?_, ?_, ?_, ?_⟩, fun G _ _ hG => ?_⟩
  · intro h; rw [show 30 = 10 * 3 by rfl, pow_mul, h, one_pow]
  · intro h; rw [show 18 = 9 * 2 by rfl, pow_mul, h, one_pow]
  iterate 3
    · intro h
      simp only [ne_eq, ← orderOf_dvd_iff_pow_eq_one, h]
      decide
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have ex : ∀ d, d ∣ 90 → ∃ g : G, orderOf g = d := by
    intro d hd
    have pos : 0 < count G d := by
      rw [count_cyclic (by rwa [hG])]
      exact Nat.totient_pos.2 (Nat.pos_of_dvd_of_pos hd (by decide))
    obtain ⟨⟨g, hg⟩⟩ := (Nat.card_pos_iff.1 pos).1
    exact ⟨g, hg⟩
  -- A deciding set tells a generator from an element of the smaller order `d`.
  have need : ∀ T : Finset ℕ, Decides G T → ∀ d, d ∣ 90 → d ≠ 90 → ∃ k ∈ T, d ∣ k ∧ ¬ 90 ∣ k := by
    intro T hT d hd hne
    obtain ⟨g, hg⟩ := ex 90 dvd_rfl
    obtain ⟨h, hh⟩ := ex d hd
    by_contra hcon
    push Not at hcon
    have e := hT g h fun k hk => by
      rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, hg, hh]
      exact ⟨fun a => hd.trans a, hcon k hk⟩
    rw [generates_iff, generates_iff, hG, hg, hh] at e
    exact hne (e.1 rfl)
  refine ⟨ex 45 (by decide), ex 30 (by decide), ex 18 (by decide), fun T hT => ⟨fun h => ?_, ?_⟩,
    fun T h => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨k, hk, a, b⟩ := need T h 45 (by decide) (by decide)
      have := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> first | exact hk | omega
    · obtain ⟨k, hk, a, b⟩ := need T h 30 (by decide) (by decide)
      have := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> first | exact hk | omega
    · obtain ⟨k, hk, a, b⟩ := need T h 18 (by decide) (by decide)
      have := hT hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl | rfl <;> first | exact hk | omega
  · rintro ⟨a, b, c⟩ g h e
    rw [generates_ninety hG g, generates_ninety hG h, ne_eq, ne_eq, ne_eq, e 45 a, e 30 b, e 18 c]
  · obtain ⟨a, ha, a1, a2⟩ := need T h 45 (by decide) (by decide)
    obtain ⟨b, hb, b1, b2⟩ := need T h 30 (by decide) (by decide)
    obtain ⟨c, hc, c1, c2⟩ := need T h 18 (by decide) (by decide)
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    rw [← Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩]
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

/-- Drill `dev.grp.foundations.cyclic-by-counting.counts/order-from-two-tests`. In every group an
element with `g ^ 20 = 1` and `g ^ 10 ≠ 1` has order `4` or `20`, so not `2`, `5` or `40`. Among the
residues modulo `20` under addition `5` has order `4` and `1` has order `20`, and both meet the two
conditions. The divisors of `20` that do not divide `10` are `4` and `20`. If also `g ^ 4 ≠ 1`, the
order is `20`. -/
theorem order_from_two_tests :
    (∀ (G : Type*) [Group G] (g : G), g ^ 20 = 1 → g ^ 10 ≠ 1 →
      (orderOf g = 4 ∨ orderOf g = 20) ∧
      orderOf g ≠ 2 ∧ orderOf g ≠ 5 ∧ orderOf g ≠ 40 ∧ (g ^ 4 ≠ 1 ↔ orderOf g = 20)) ∧
    (addOrderOf (5 : ZMod 20) = 4 ∧ 20 • (5 : ZMod 20) = 0 ∧ 10 • (5 : ZMod 20) ≠ 0) ∧
    (addOrderOf (1 : ZMod 20) = 20 ∧ 20 • (1 : ZMod 20) = 0 ∧ 10 • (1 : ZMod 20) ≠ 0) ∧
    Nat.divisors 20 = {1, 2, 4, 5, 10, 20} ∧
    (Nat.divisors 20).filter (fun d => ¬ d ∣ 10) = {4, 20} := by
  refine ⟨fun G _ g a b => ?_, ⟨?_, by decide, by decide⟩, ⟨ZMod.addOrderOf_one 20, by decide,
    by decide⟩, by decide, by decide⟩
  · rw [← orderOf_dvd_iff_pow_eq_one] at a
    rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one] at b
    rw [ne_eq (g ^ 4), ← orderOf_dvd_iff_pow_eq_one]
    generalize orderOf g = m at a b
    have all : ∀ m ∈ Nat.divisors 20, ¬ m ∣ 10 →
        (m = 4 ∨ m = 20) ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 40 ∧ (¬ m ∣ 4 ↔ m = 20) := by decide
    exact all m (Nat.mem_divisors.2 ⟨a, by decide⟩) b
  · rw [addOrderOf_eq_iff (by decide)]
    decide

end Arche.Drills.Items.CyclicCounts
