import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Index

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsCrt1.GeneralGcd

/-- The homomorphism `π k = (k mod m, k mod n)`. -/
def pairReduction (m n : ℕ) : ℤ →+ ZMod m × ZMod n :=
  (Int.castAddHom (ZMod m)).prod (Int.castAddHom (ZMod n))

/-- The set `D` of pairs `(a, b)` with `a ≡ b` modulo `gcd m n`. The two reductions exist because the
gcd divides `m` and `n`. -/
def compatible (m n : ℕ) : Set (ZMod m × ZMod n) :=
  {x | ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n)) x.1 =
    ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n)) x.2}

/-- On representatives, membership in `D` is the congruence modulo the gcd. -/
theorem mem_compatible (m n : ℕ) (a b : ℤ) :
    ((a : ZMod m), (b : ZMod n)) ∈ compatible m n ↔ a ≡ b [ZMOD (m.gcd n : ℤ)] := by
  change ZMod.castHom _ _ (a : ZMod m) = ZMod.castHom _ _ (b : ZMod n) ↔ _
  rw [map_intCast, map_intCast, ZMod.intCast_eq_intCast_iff]

/-- Each class modulo a divisor `g` of `n` contains `n / g` residues modulo `n`. -/
theorem card_class (n g : ℕ) (hn : 1 ≤ n) (h : g ∣ n) (c : ZMod g) :
    Nat.card {b : ZMod n // c = ZMod.castHom h (ZMod g) b} = n / g := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have g0 : 0 < g := Nat.pos_of_dvd_of_pos h hn
  let f : ZMod n →+ ZMod g := (ZMod.castHom h (ZMod g)).toAddMonoidHom
  have onto : Function.Surjective f := ZMod.castHom_surjective h
  obtain ⟨b₀, hb₀⟩ := onto c
  have e : {b : ZMod n // c = ZMod.castHom h (ZMod g) b} ≃ f.ker :=
    (Equiv.subRight b₀).subtypeEquiv fun b => by
      change c = f b ↔ f (b - b₀) = 0
      rw [map_sub, hb₀, sub_eq_zero, eq_comm]
  have idx := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto, AddSubgroup.card_top,
    Nat.card_zmod, Nat.card_zmod] at idx
  rw [Nat.card_congr e]
  exact (Nat.div_eq_of_eq_mul_left g0 idx.symm).symm

/-- `D` has `m * (n / g)` elements: `n / g` for each of the `m` residues `a`. -/
theorem card_compatible (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nat.card (compatible m n) = m.lcm n := by
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let e : compatible m n ≃ (a : ZMod m) ×
      {b : ZMod n // ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (m.gcd n)) a =
        ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (m.gcd n)) b} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [card_class n (m.gcd n) hn (Nat.gcd_dvd_right m n)]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, Nat.lcm,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right m n)]

theorem range_eq_multiples (m n : ℕ) :
    (pairReduction m n).range = AddSubgroup.zmultiples ((1 : ZMod m), (1 : ZMod n)) := by
  ext x
  rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun k => ?_
  have h : pairReduction m n k = k • ((1 : ZMod m), (1 : ZMod n)) :=
    Prod.ext (by simp [pairReduction]) (by simp [pairReduction])
  rw [h]

/-- The image has `lcm m n` elements, the order of `(1, 1)`. -/
theorem card_range (m n : ℕ) : Nat.card (pairReduction m n).range = m.lcm n := by
  rw [range_eq_multiples, Nat.card_zmultiples, Prod.addOrderOf_mk, ZMod.addOrderOf_one,
    ZMod.addOrderOf_one]

/-- The image lies in `D` and has as many elements, so it is `D`. -/
theorem range_eq_compatible (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((pairReduction m n).range : Set (ZMod m × ZMod n)) = compatible m n := by
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.mp hm⟩
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  apply Set.eq_of_subset_of_ncard_le _ _ (Set.toFinite _)
  · rintro _ ⟨k, rfl⟩
    exact (mem_compatible m n k k).mpr (Int.ModEq.refl k)
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, card_compatible m n hm hn]
    exact (card_range m n).ge

/-- The product of the prime powers `p ^ e p` over the primes in `s`. -/
def part (s : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ s, p ^ e p

theorem part_coprime {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (dis : Disjoint s t) (e f : ℕ → ℕ) : (part s e).Coprime (part t f) :=
  Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hs p hp) (ht q hq)).mpr
      fun h => Finset.disjoint_left.mp dis hp (h ▸ hq))

/-- A positive number is the product of its prime powers over any set of primes that contains its
prime divisors. -/
theorem part_factorization (k : ℕ) (hk : k ≠ 0) (s : Finset ℕ) (h : k.primeFactors ⊆ s) :
    part s k.factorization = k := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hk]
  exact (Finsupp.prod_of_support_subset _ h _ fun p _ => pow_zero p).symm

/-- Splitting `m = m' * m''` and `n = n' * n''` prime by prime: `m'` and `n''` use the primes at which
`m` has at least the power that `n` has, `m''` and `n'` the others. -/
theorem split_primes (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ m' m'' n' n'' : ℕ, m = m' * m'' ∧ n = n' * n'' ∧
      m'.Coprime m'' ∧ n'.Coprime n'' ∧ m'.Coprime n' ∧ m''.Coprime n'' ∧
      m' * n' = m.lcm n ∧ m'' * n'' = m.gcd n := by
  have m0 := Nat.one_le_iff_ne_zero.mp hm
  have n0 := Nat.one_le_iff_ne_zero.mp hn
  let P := m.primeFactors ∪ n.primeFactors
  let α := m.factorization
  let β := n.factorization
  let S := P.filter fun p => β p ≤ α p
  let T := P.filter fun p => ¬ β p ≤ α p
  have hP : ∀ p ∈ P, p.Prime := fun p hp =>
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have hT : ∀ p ∈ T, p.Prime := fun p hp => hP p (Finset.mem_filter.mp hp).1
  have dis : Disjoint S T := Finset.disjoint_filter_filter_not P P _
  have glue (e : ℕ → ℕ) : part S e * part T e = part P e :=
    Finset.prod_filter_mul_prod_filter_not P _ _
  have l0 : m.lcm n ≠ 0 := Nat.lcm_ne_zero m0 n0
  have g0 : m.gcd n ≠ 0 := Nat.gcd_ne_zero_left m0
  have lS : part S α = part S (m.lcm n).factorization :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_lcm m0 n0, Finsupp.sup_apply, sup_eq_left.mpr (Finset.mem_filter.mp hp).2]
  have lT : part T β = part T (m.lcm n).factorization :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_lcm m0 n0, Finsupp.sup_apply,
        sup_eq_right.mpr (le_of_not_ge (Finset.mem_filter.mp hp).2)]
  have gS : part S β = part S (m.gcd n).factorization :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_gcd m0 n0, Finsupp.inf_apply, inf_eq_right.mpr (Finset.mem_filter.mp hp).2]
  have gT : part T α = part T (m.gcd n).factorization :=
    Finset.prod_congr rfl fun p hp => by
      rw [Nat.factorization_gcd m0 n0, Finsupp.inf_apply,
        inf_eq_left.mpr (le_of_not_ge (Finset.mem_filter.mp hp).2)]
  refine ⟨part S α, part T α, part T β, part S β, ?_, ?_, part_coprime hS hT dis _ _,
    part_coprime hT hS dis.symm _ _, part_coprime hS hT dis _ _, part_coprime hT hS dis.symm _ _,
    ?_, ?_⟩
  · rw [glue, part_factorization m m0 P Finset.subset_union_left]
  · rw [mul_comm, glue, part_factorization n n0 P Finset.subset_union_right]
  · rw [lS, lT, glue, part_factorization _ l0]
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have h := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.lcm_dvd_mul m n)
    exact Finset.mem_union.mpr (((pp.dvd_mul).mp h).imp
      (fun h => Nat.mem_primeFactors.mpr ⟨pp, h, m0⟩) fun h => Nat.mem_primeFactors.mpr ⟨pp, h, n0⟩)
  · rw [gS, gT, mul_comm, glue, part_factorization _ g0]
    exact (Nat.primeFactors_mono (Nat.gcd_dvd_left m n) m0).trans Finset.subset_union_left

/-- Certifies `grp.products.crt-general-gcd.proof-count-then-regroup`. Part 1: the image of `π` is the
set of pairs that agree modulo `gcd m n`, and it is generated by `(1, 1)` and has order `lcm m n`.
Part 2: `ℤ/m × ℤ/n` is isomorphic to `ℤ/gcd × ℤ/lcm`. -/
theorem any_two_moduli (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (((pairReduction m n).range : Set (ZMod m × ZMod n)) = compatible m n ∧
      (pairReduction m n).range = AddSubgroup.zmultiples ((1 : ZMod m), (1 : ZMod n)) ∧
      Nat.card (pairReduction m n).range = m.lcm n) ∧
    Nonempty (ZMod m × ZMod n ≃+ ZMod (m.gcd n) × ZMod (m.lcm n)) := by
  refine ⟨⟨range_eq_compatible m n hm hn, range_eq_multiples m n, card_range m n⟩, ?_⟩
  obtain ⟨m', m'', n', n'', h1, h2, c1, c2, c3, c4, hl, hg⟩ := split_primes m n hm hn
  rw [← hl, ← hg]
  have e1 : ZMod m ≃+ ZMod m' × ZMod m'' := h1 ▸ (ZMod.chineseRemainder c1).toAddEquiv
  have e2 : ZMod n ≃+ ZMod n' × ZMod n'' := h2 ▸ (ZMod.chineseRemainder c2).toAddEquiv
  have e3 := (ZMod.chineseRemainder c3).toAddEquiv
  have e4 := (ZMod.chineseRemainder c4).toAddEquiv
  exact ⟨(((e1.prodCongr e2).trans (AddEquiv.prodProdProdComm _ _ _ _)).trans
    (e3.symm.prodCongr e4.symm)).trans AddEquiv.prodComm⟩

end Arche.Lessons.GroupProofs.ProductsCrt1.GeneralGcd
