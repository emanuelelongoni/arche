import Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup
import Mathlib.Tactic

/-!
# The subgroups of a cyclic group, ordered like divisors

Two proofs that `d ↦ ⟨g ^ (n / d)⟩` is an order isomorphism from the divisors of `n` to the
subgroups of a cyclic group of order `n`: by generators and Lagrange's theorem, and by pulling back
to the integers. The first theorem also treats the subgroups of the integers.
-/

namespace Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors

open Subgroup Arche.Lessons.GroupProofs.Foundations.IntegerLattice
  Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups
  Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup

/-- The statement on `G = ⟨g⟩` of order `n`: the map `d ↦ ⟨g ^ (n / d)⟩` is an order isomorphism
from the divisors of `n` to the subgroups of `G`, and the image of `d` is the unique subgroup of
order `d`. -/
def FiniteClaim {G : Type*} [Group G] (g : G) (n : ℕ) : Prop :=
  ∃ φ : DivisorsOf n ≃o Subgroup G, ∀ d : DivisorsOf n,
    φ d = zpowers (g ^ (n / d.val)) ∧ Nat.card (φ d) = d.val ∧
      ∀ H : Subgroup G, Nat.card H = d.val → H = φ d

/-- A generator of a cyclic group with `n` elements has order `n`. -/
theorem orderOf_generator {G : Type*} [Group G] {g : G} (hg : ∀ x, x ∈ zpowers g) {n : ℕ}
    (hG : Nat.card G = n) : orderOf g = n :=
  (orderOf_eq_card_of_forall_mem_zpowers hg).trans hG

/-- Statement 1 by the first proof. The subgroups `H_d = ⟨g ^ (n / d)⟩` are all the subgroups, one
of each order `d`. If `d' = d k` then `g ^ (n / d) = (g ^ (n / d')) ^ k`; the converse is
Lagrange's theorem. -/
theorem finite_by_orders {G : Type*} [Group G] (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ)
    (hn : 0 < n) (hG : Nat.card G = n) : FiniteClaim g n := by
  have ho := orderOf_generator hg hG
  obtain ⟨-, ⟨hdiv, hone⟩, -, -⟩ := (subgroups_by_least_exponent g hg).2 n hn ho
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let φ : DivisorsOf n ≃o Subgroup G :=
    { toFun := fun d => zpowers (g ^ (n / d.val))
      invFun := fun H => ⟨Nat.card H, hdiv H⟩
      left_inv := fun d => DivisorsOf.ext (hone _ d.dvd).1
      right_inv := fun H => ((hone _ (hdiv H)).2.2 H rfl).symm
      map_rel_iff' := by
        intro d d'
        change zpowers (g ^ (n / d.val)) ≤ zpowers (g ^ (n / d'.val)) ↔ d.val ∣ d'.val
        constructor
        · intro h
          have hl := Subgroup.card_dvd_of_le h
          rwa [(hone _ d.dvd).1, (hone _ d'.dvd).1] at hl
        · rintro ⟨k, hk⟩
          obtain ⟨q, hq⟩ := d'.dvd
          have hd' : 0 < d'.val := Nat.pos_of_dvd_of_pos d'.dvd hn
          have hd : 0 < d.val := Nat.pos_of_dvd_of_pos d.dvd hn
          have e' : n / d'.val = q := Nat.div_eq_of_eq_mul_right hd' hq
          have e : n / d.val = n / d'.val * k := by
            rw [e']
            exact Nat.div_eq_of_eq_mul_right hd (hq.trans (by rw [hk]; ring))
          rw [e, pow_mul]
          exact zpowers_le_of_mem (pow_mem (mem_zpowers _) k) }
  exact ⟨φ, fun d => ⟨rfl, (hone _ d.dvd).1, (hone _ d.dvd).2.2⟩⟩

/-- Statement 2: `m ↦ mℤ` is a bijection onto the subgroups of the integers, containment is
divisibility turned over, and so the map is an anti-isomorphism that sends the least element `1` of
`(ℕ, ∣)` to `ℤ` and the greatest, `0`, to `{0}`. -/
def IntegerClaim : Prop :=
  Function.Bijective (fun m : ℕ => multiples m) ∧
  (∀ m m' : ℕ, m ∣ m' ↔ multiples m' ≤ multiples m) ∧
  (∃ ψ : DivNat ≃o (AddSubgroup ℤ)ᵒᵈ, ∀ m, ψ m = OrderDual.toDual (multiples m.val)) ∧
  IsLeast (Set.univ : Set DivNat) ⟨1⟩ ∧ multiples 1 = ⊤ ∧
  IsGreatest (Set.univ : Set DivNat) ⟨0⟩ ∧ multiples 0 = ⊥

theorem integers : IntegerClaim := by
  have hle : ∀ m m' : ℕ, m ∣ m' ↔ multiples m' ≤ multiples m := by
    intro m m'
    constructor
    · intro h x hx
      exact mem_multiples.mpr ((Int.natCast_dvd_natCast.mpr h).trans (mem_multiples.mp hx))
    · intro h
      exact Int.natCast_dvd_natCast.mp (mem_multiples.mp (h (mem_multiples.mpr dvd_rfl)))
  have hbij : Function.Bijective (fun m : ℕ => multiples m) := by
    constructor
    · intro m m' h
      exact Nat.dvd_antisymm ((hle _ _).mpr (Eq.ge h)) ((hle _ _).mpr (Eq.le h))
    · intro A
      obtain ⟨m, hm, -⟩ := existsUnique_multiples A
      exact ⟨m, hm.symm⟩
  refine ⟨hbij, hle, ?_, ⟨trivial, fun a _ => one_dvd a.val⟩, ?_,
    ⟨trivial, fun a _ => dvd_zero a.val⟩, ?_⟩
  · refine ⟨{ toEquiv := Equiv.ofBijective
                (fun m : DivNat => OrderDual.toDual (multiples m.val)) ⟨?_, ?_⟩
              map_rel_iff' := fun {a b} => (hle a.val b.val).symm }, fun _ => rfl⟩
    · intro a b h
      cases a; cases b
      exact congrArg DivNat.mk (hbij.1 h)
    · intro A
      obtain ⟨m, hm⟩ := hbij.2 (OrderDual.ofDual A)
      exact ⟨⟨m⟩, congrArg OrderDual.toDual hm⟩
  · rw [AddSubgroup.eq_top_iff']
    exact fun x => mem_multiples.mpr (by simp)
  · rw [AddSubgroup.eq_bot_iff_forall]
    exact fun x hx => by simpa using mem_multiples.mp hx

/-- Atom `grp.order.subgroups-of-cyclic-as-divisors.proof-one-subgroup-of-each-order`.
The first conjunct is statement 1 for an arbitrary cyclic group of order `n ≥ 1`, with one
isomorphism that serves every generator; the second is statement 2; the third is the consequence
for `Sub(C_m)` and `Sub(C_n)`. The proof is that of `finite_by_orders` and `integers`. -/
theorem subgroups_as_divisors :
    (∀ (G : Type*) [Group G] [IsCyclic G] (n : ℕ), 1 ≤ n → Nat.card G = n →
      ∃ φ : DivisorsOf n ≃o Subgroup G,
        (∀ d, Nat.card (φ d) = d.val ∧ ∀ H : Subgroup G, Nat.card H = d.val → H = φ d) ∧
        ∀ g : G, (∀ x, x ∈ zpowers g) → ∀ d, φ d = zpowers (g ^ (n / d.val))) ∧
    IntegerClaim ∧
    (∀ (G : Type*) (K : Type*) [Group G] [Group K] [IsCyclic G] [IsCyclic K] (m n : ℕ),
      1 ≤ m → 1 ≤ n → Nat.card G = m → Nat.card K = n →
      Nonempty (DivisorsOf m ≃o DivisorsOf n) → Nonempty (Subgroup G ≃o Subgroup K)) := by
  refine ⟨?_, integers, ?_⟩
  · intro G _ _ n hn hG
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨φ, hφ⟩ := finite_by_orders g hg n hn hG
    refine ⟨φ, fun d => (hφ d).2, fun g' hg' d => ?_⟩
    obtain ⟨φ', hφ'⟩ := finite_by_orders g' hg' n hn hG
    rw [← (hφ' d).1]
    exact ((hφ d).2.2 _ (hφ' d).2.1).symm
  · rintro G K _ _ _ _ m n hm hn hG hK ⟨θ⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨k, hk⟩ := IsCyclic.exists_generator (α := K)
    obtain ⟨φ, -⟩ := finite_by_orders g hg m hm hG
    obtain ⟨χ, -⟩ := finite_by_orders k hk n hn hK
    exact ⟨(φ.symm.trans θ).trans χ⟩

/-- The powers of `g ^ m`, for a divisor `m` of `n`, number `n / m`, the least `j ≥ 1` with
`n ∣ j m`. -/
theorem card_image {G : Type*} [Group G] {g : G} {n m : ℕ} (hn : 0 < n) (ho : orderOf g = n)
    (hm : m ∣ n) : Nat.card (zpowers (g ^ m)) = n / m := by
  obtain ⟨q, hq⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have key : ∀ j : ℕ, (g ^ m) ^ j = 1 ↔ q ∣ j := by
    intro j
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho, hq, Nat.mul_dvd_mul_iff_left hm0]
  rw [Nat.card_zpowers, Nat.div_eq_of_eq_mul_right hm0 hq, orderOf_eq_iff hq0]
  exact ⟨(key q).mpr dvd_rfl, fun j hj hj0 h => absurd (Nat.le_of_dvd hj0 ((key j).mp h)) (by omega)⟩

/-- Atom `grp.order.subgroups-of-cyclic-as-divisors.proof-pull-back-from-the-integers`.
Along `k ↦ g ^ k` the subgroups of `G` match the subgroups of the integers that contain `nℤ`, these
are the `mℤ` with `m ∣ n` in reverse order, and `d ↦ n / d` reverses the order a second time. The
order of the subgroup and its uniqueness are read off afterwards. -/
theorem finite_by_pulling_back {G : Type*} [Group G] (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ)
    (hn : 1 ≤ n) (hG : Nat.card G = n) : FiniteClaim g n := by
  have ho := orderOf_generator hg hG
  -- correspondence: `Sub(G)` is the poset of subgroups of the integers above `nℤ`
  let μ := matching g hg n ho
  -- `m ↦ mℤ ↦ ⟨g ^ m⟩` reverses the order
  let ψ : DivisorsOf n ≃o (Subgroup G)ᵒᵈ := (divisorsIso n).trans μ.symm.dual
  have hψ : ∀ c, OrderDual.ofDual (ψ c) = zpowers (g ^ c.val) :=
    fun c => pushforward_multiples g c.val
  -- turning over a second time
  let φ : DivisorsOf n ≃o Subgroup G :=
    ((codivisorIso hn).trans ψ.dual).trans (OrderIso.dualDual (Subgroup G)).symm
  have hφ : ∀ d, φ d = zpowers (g ^ (n / d.val)) := fun d => hψ (codivisor d)
  have hcard : ∀ d, Nat.card (φ d) = d.val := by
    intro d
    rw [hφ, card_image hn ho (Nat.div_dvd_of_dvd d.dvd), Nat.div_div_self d.dvd (by omega)]
  refine ⟨φ, fun d => ⟨hφ d, hcard d, fun H hH => ?_⟩⟩
  -- every subgroup is some `φ c`, and its order `c` determines it
  obtain ⟨c, rfl⟩ := φ.surjective H
  rw [hcard] at hH
  rw [DivisorsOf.ext hH]

end Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors
