import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! Certificates for the drills of
`library/drills/dev.grp.classification.order-p-squared-q.two-runs.yaml`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.TwoRunsPSquaredQ

/-! ### Counting subgroups and elements -/

/-- The number of subgroups with `d` elements. It is meant for finite groups: `Nat.card` gives `0` for an infinite set. -/
noncomputable def subgroupsOfOrder (G : Type*) [Group G] (d : ℕ) : ℕ :=
  Nat.card {K : Subgroup G // Nat.card K = d}

section Counting

variable {G : Type*} [Group G]

theorem subgroupsOfOrder_congr {H : Type*} [Group H] (e : G ≃* H) (d : ℕ) :
    subgroupsOfOrder G d = subgroupsOfOrder H d := by
  refine Nat.card_congr (e.mapSubgroup.toEquiv.subtypeEquiv fun K => ?_)
  have h : Nat.card K = Nat.card (K.map e.toMonoidHom) := Nat.card_congr (e.subgroupMap K).toEquiv
  exact h ▸ Iff.rfl

/-- Sylow's two conditions, for a group with `p ^ k * m` elements, `m` prime to `p`: the number of
subgroups with `p ^ k` elements divides `m`, and it is `1` modulo `p`. -/
theorem sylow_conditions [Finite G] {p k m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ k * m)
    (hm : ¬ p ∣ m) :
    subgroupsOfOrder G (p ^ k) ∣ m ∧ subgroupsOfOrder G (p ^ k) % p = 1 := by
  have := Fact.mk hp
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have fac : (Nat.card G).factorization p = k := by
    rw [hG, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0, hp.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd hm]
  have e : subgroupsOfOrder G (p ^ k) = Nat.card (Sylow p G) := by
    refine Nat.card_congr ⟨fun K => Sylow.ofCard K.1 (by rw [fac, K.2]),
      fun P => ⟨P, by rw [P.card_eq_multiplicity, fac]⟩, fun K => ?_, fun P => ?_⟩
    · rfl
    · ext; rfl
  rw [e]
  refine ⟨?_, ?_⟩
  · obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have h := P.card_dvd_index
    have c := (P : Subgroup G).card_mul_index
    rw [P.card_eq_multiplicity, fac, hG] at c
    rwa [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) c] at h
  · have h := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h

/-- If there is only one subgroup with `d` elements, it is normal. -/
theorem normal_of_one {d : ℕ} (h : subgroupsOfOrder G d = 1) {K : Subgroup G}
    (hK : Nat.card K = d) : K.Normal := by
  have s : Subsingleton {K : Subgroup G // Nat.card K = d} :=
    (Nat.card_eq_one_iff_unique.1 h).1
  refine ⟨fun n hn g => ?_⟩
  have c : Nat.card (K.map (MulAut.conj g).toMonoidHom) = d := by
    rw [← hK]; exact (Nat.card_congr ((MulAut.conj g).subgroupMap K).toEquiv).symm
  have e : K.map (MulAut.conj g).toMonoidHom = K :=
    congrArg Subtype.val (s.elim ⟨_, c⟩ ⟨K, hK⟩)
  rw [← e]
  exact ⟨n, hn, rfl⟩

/-- For a prime `p`, each element of order `p` lies in one subgroup with `p` elements, and each such subgroup
contains `p - 1` of them. -/
theorem card_elements [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card {g : G // orderOf g = p} = subgroupsOfOrder G p * (p - 1) := by
  let _ := Fintype.ofFinite {K : Subgroup G // Nat.card K = p}
  have key : ∀ K : {K : Subgroup G // Nat.card K = p}, ∀ k : K.1, k ≠ 1 →
      orderOf (k : G) = p := by
    intro K k hk
    have d : orderOf (k : G) ∣ p := by
      rw [Subgroup.orderOf_coe]; exact (orderOf_dvd_natCard k).trans K.2.dvd
    refine ((Nat.dvd_prime hp).1 d).resolve_left fun h => hk ?_
    exact Subtype.ext (orderOf_eq_one_iff.1 h)
  have gen : ∀ K : {K : Subgroup G // Nat.card K = p}, ∀ k : K.1, k ≠ 1 →
      Subgroup.zpowers (k : G) = K.1 := by
    intro K k hk
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 k.2) ?_
    rw [K.2, Nat.card_zpowers, key K k hk]
  have e : {g : G // orderOf g = p} ≃
      Σ K : {K : Subgroup G // Nat.card K = p}, {k : K.1 // k ≠ 1} :=
    { toFun := fun g => ⟨⟨Subgroup.zpowers g.1, by rw [Nat.card_zpowers, g.2]⟩,
        ⟨⟨g.1, Subgroup.mem_zpowers _⟩, fun h => hp.one_lt.ne' (by
          rw [← g.2, orderOf_eq_one_iff]; exact congrArg Subtype.val h)⟩⟩
      invFun := fun s => ⟨s.2.1, key s.1 s.2.1 s.2.2⟩
      left_inv := fun g => rfl
      right_inv := by
        rintro ⟨⟨K, hK⟩, ⟨⟨k, hk⟩, h⟩⟩
        have := gen ⟨K, hK⟩ ⟨k, hk⟩ h
        simp only at this
        subst this
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (m := p - 1), Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  · rfl
  · intro K _
    let _ := Fintype.ofFinite K.1
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, K.2]

/-- `No room for both`. Let a group have `p ^ 2 * q` elements, for different primes. If `p > q`, there
is one subgroup of order `p ^ 2`. If `p < q`, there is one of order `q`, or there are `p ^ 2` of order
`q` and one of order `p ^ 2`. -/
theorem counts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    (q < p → subgroupsOfOrder G (p ^ 2) = 1) ∧
    (p < q → subgroupsOfOrder G q = 1 ∨
      subgroupsOfOrder G q = p ^ 2 ∧ subgroupsOfOrder G (p ^ 2) = 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  obtain ⟨d1, m1⟩ := sylow_conditions (k := 2) hp hG fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  obtain ⟨d2, m2⟩ := sylow_conditions (k := 1) (m := p ^ 2) hq (by rw [hG]; ring)
    fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  rw [pow_one] at d2 m2
  constructor
  · intro lt
    refine ((Nat.dvd_prime hq).1 d1).resolve_right fun h => ?_
    rw [h, Nat.mod_eq_of_lt lt] at m1
    exact hq.one_lt.ne' m1
  · intro lt
    obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow hp).1 d2
    interval_cases i
    · left; simpa using h
    · rw [h, pow_one, Nat.mod_eq_of_lt lt] at m2
      exact absurd m2 hp.one_lt.ne'
    · right
      refine ⟨h, ?_⟩
      have c := card_elements (G := G) hq
      rw [h] at c
      have left_over : {g : G | orderOf g ≠ q}.ncard = p ^ 2 := by
        have := Set.ncard_add_ncard_compl {g : G | orderOf g = q}
        rw [hG, ← Nat.card_coe_set_eq] at this
        rw [show Nat.card ↑{g : G | orderOf g = q} = p ^ 2 * (q - 1) from c] at this
        have e : p ^ 2 * q = p ^ 2 * (q - 1) + p ^ 2 := by
          rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq.one_lt.le]
        have : ({g : G | orderOf g = q}ᶜ).ncard = p ^ 2 := by omega
        exact this
      have fill : ∀ K : Subgroup G, Nat.card K = p ^ 2 → (K : Set G) = {g : G | orderOf g ≠ q} := by
        intro K hK
        refine Set.eq_of_subset_of_ncard_le (fun g hg h => ?_) ?_ (Set.toFinite _)
        · have d : orderOf (⟨g, hg⟩ : K) ∣ p ^ 2 := hK ▸ orderOf_dvd_natCard _
          rw [Subgroup.orderOf_mk, h] at d
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow d)).symm
        · rw [left_over, ← Nat.card_coe_set_eq]; exact hK.ge
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun K L => Subtype.ext (SetLike.coe_injective
        ((fill _ K.2).trans (fill _ L.2).symm))⟩, ?_⟩
      by_contra hn
      rw [not_nonempty_iff] at hn
      rw [show subgroupsOfOrder G (p ^ 2) = 0 from Nat.card_of_isEmpty] at m1
      simp at m1

/-- Two normal subgroups that are commutative, of coprime orders, and fill the group make it
commutative. -/
theorem comm_of_two {N M : Subgroup G} (hN : N.Normal) (hM : M.Normal) {a b : ℕ}
    (cN : Nat.card N = a) (cM : Nat.card M = b) (hab : a.Coprime b) (h0 : a * b ≠ 0)
    (hG : Nat.card G = a * b)
    (aN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) (aM : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x) (x y : G) :
    x * y = y * x := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ h0)
  have c : N.IsComplement' M := Subgroup.isComplement'_of_coprime (by rw [cN, cM, hG])
    (by rwa [cN, cM])
  have com : ∀ n ∈ N, ∀ m ∈ M, n * m = m * n := fun n hn m hm =>
    Subgroup.commute_of_normal_of_disjoint N M hN hM c.disjoint n m hn hm
  obtain ⟨⟨⟨n, hn⟩, ⟨m, hm⟩⟩, rfl⟩ := c.2 x
  obtain ⟨⟨⟨n', hn'⟩, ⟨m', hm'⟩⟩, rfl⟩ := c.2 y
  simp only
  calc n * m * (n' * m') = n * (m * n') * m' := by group
    _ = (n * n') * (m * m') := by rw [← com n' hn' m hm]; group
    _ = (n' * n) * (m' * m) := by rw [aN n hn n' hn', aM m hm m' hm']
    _ = n' * (n * m') * m := by group
    _ = n' * m' * (n * m) := by rw [com n hn m' hm']; group

theorem comm_of_prime {p : ℕ} (hp : p.Prime) {K : Subgroup G} (h : Nat.card K = p) :
    ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
  have := Fact.mk hp
  have := isCyclic_of_prime_card h
  intro x hx y hy
  exact congrArg Subtype.val ((IsCyclic.commGroup (α := K)).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

theorem comm_of_prime_sq {p : ℕ} (hp : p.Prime) {K : Subgroup G} (h : Nat.card K = p ^ 2) :
    ∀ x ∈ K, ∀ y ∈ K, x * y = y * x := by
  have := Fact.mk hp
  intro x hx y hy
  exact congrArg Subtype.val ((IsPGroup.commGroupOfCardEqPrimeSq h).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)

/-- For different primes `p` and `q`, a group with `p ^ 2 * q` elements has a normal subgroup of order `p ^ 2` or of
order `q`. -/
theorem one_is_normal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2) ∨
    (∃ M : Subgroup G, M.Normal ∧ Nat.card M = q) := by
  have ex : ∀ d, subgroupsOfOrder G d = 1 → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d := by
    intro d hd
    obtain ⟨K⟩ := (Nat.card_eq_one_iff_unique.1 hd).2
    exact ⟨K.1, normal_of_one hd K.2, K.2⟩
  obtain ⟨h1, h2⟩ := counts hp hq hpq hG
  rcases hpq.lt_or_gt with h | h
  · rcases h2 h with h | h
    · exact .inr (ex _ h)
    · exact .inl (ex _ h.2)
  · exact .inl (ex _ (h1 h))

/-- It has both exactly when it is commutative. -/
theorem both_iff_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hG : Nat.card G = p ^ 2 * q) :
    ((∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2) ∧
      (∃ M : Subgroup G, M.Normal ∧ Nat.card M = q)) ↔ ∀ x y : G, x * y = y * x := by
  have h0 : p ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ h0)
  constructor
  · rintro ⟨⟨N, nN, cN⟩, ⟨M, nM, cM⟩⟩
    exact comm_of_two nN nM cN cM (((Nat.coprime_primes hp hq).2 hpq).pow_left 2) h0 hG
      (comm_of_prime_sq hp cN) (comm_of_prime hq cM)
  · intro com
    have nor : ∀ K : Subgroup G, K.Normal := fun K => ⟨fun n hn g => by
      rwa [com g n, mul_inv_cancel_right]⟩
    have := Fact.mk hp
    have := Fact.mk hq
    obtain ⟨N, hN⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) p (n := 2) (hG ▸ dvd_mul_right _ _)
    obtain ⟨M, hM⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) q (n := 1)
      (by rw [hG, pow_one]; exact dvd_mul_left _ _)
    exact ⟨⟨N, nor N, hN⟩, ⟨M, nor M, by rw [hM, pow_one]⟩⟩

end Counting

/-! ### Groups to work with -/

/-- The residues modulo `n`, written multiplicatively: the cyclic group with `n` elements for `n > 0`, and an infinite
cyclic group for `n = 0`. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The homomorphism from `C n` that sends the generator `Multiplicative.ofAdd 1` to `a`, for `a ^ n = 1`. -/
def fromC (n : ℕ) {A : Type*} [Group A] (a : A) (h : a ^ n = 1) : C n →* A :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive A) (Additive.ofMul a), by
    simp [← ofMul_pow, h]⟩)

theorem fromC_gen (n : ℕ) {A : Type*} [Group A] (a : A) (h : a ^ n = 1) :
    fromC n a h (Multiplicative.ofAdd 1) = a := by
  change (ZMod.lift n _ (1 : ZMod n) : Additive A).toMul = a
  have := ZMod.lift_coe n (A := Additive A) ⟨zmultiplesHom (Additive A) (Additive.ofMul a), by
    simp [← ofMul_pow, h]⟩ 1
  rw [Int.cast_one] at this
  rw [this]
  simp

/-- A semidirect product with a non-trivial action is not commutative. -/
theorem semidirect_not_comm {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} (h : φ ≠ 1) :
    ¬ ∀ x y : N ⋊[φ] H, x * y = y * x := by
  intro com
  refine h (MonoidHom.ext fun k => MulEquiv.ext fun n => ?_)
  have := congrArg SemidirectProduct.left (com (SemidirectProduct.inr k) (SemidirectProduct.inl n))
  simpa using this

/-! ### What the counts allow -/

/-- Multiplication by `2` on the residues modulo `5`. -/
def double : MulAut (C 5) :=
  { toFun := fun x => x ^ 2, invFun := fun x => x ^ 3
    left_inv := by unfold Function.LeftInverse; decide
    right_inv := by unfold Function.RightInverse Function.LeftInverse; decide
    map_mul' := by decide }

theorem conditions_twenty (G : Type*) [Group G] (hG : Nat.card G = 20) :
    (subgroupsOfOrder G 5 ∣ 4 ∧ subgroupsOfOrder G 5 % 5 = 1) ∧
    (subgroupsOfOrder G 4 ∣ 5 ∧ subgroupsOfOrder G 4 % 2 = 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact ⟨sylow_conditions (p := 5) (k := 1) (by norm_num) (by rw [hG]; norm_num) (by norm_num),
    sylow_conditions (p := 2) (k := 2) (by norm_num) (by rw [hG]; norm_num) (by norm_num)⟩

theorem conditions_eighteen (G : Type*) [Group G] (hG : Nat.card G = 18) :
    (subgroupsOfOrder G 9 ∣ 2 ∧ subgroupsOfOrder G 9 % 3 = 1) ∧
    (subgroupsOfOrder G 2 ∣ 9 ∧ subgroupsOfOrder G 2 % 2 = 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact ⟨sylow_conditions (p := 3) (k := 2) (by norm_num) (by rw [hG]; norm_num) (by norm_num),
    sylow_conditions (p := 2) (k := 1) (by norm_num) (by rw [hG]; norm_num) (by norm_num)⟩

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/largest-number-allowed`. The largest numbers
that satisfy the two conditions are 1, 5, 1 and 9. All numbers that satisfy them are 1; 1 and 5; 1; and
1, 3 and 9. In every group with 20 or 18 elements the numbers of subgroups satisfy these conditions, and
each of the numbers allowed occurs in some group. -/
theorem largest_number_allowed :
    (IsGreatest {n : ℕ | n ∣ 4 ∧ n % 5 = 1} 1 ∧ IsGreatest {n : ℕ | n ∣ 5 ∧ n % 2 = 1} 5 ∧
      IsGreatest {n : ℕ | n ∣ 2 ∧ n % 3 = 1} 1 ∧ IsGreatest {n : ℕ | n ∣ 9 ∧ n % 2 = 1} 9) ∧
    (∀ n : ℕ, (n ∣ 4 ∧ n % 5 = 1 ↔ n = 1) ∧ (n ∣ 5 ∧ n % 2 = 1 ↔ n = 1 ∨ n = 5) ∧
      (n ∣ 2 ∧ n % 3 = 1 ↔ n = 1) ∧ (n ∣ 9 ∧ n % 2 = 1 ↔ n = 1 ∨ n = 3 ∨ n = 9)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 20 →
      (subgroupsOfOrder G 5 ∣ 4 ∧ subgroupsOfOrder G 5 % 5 = 1) ∧
      (subgroupsOfOrder G 4 ∣ 5 ∧ subgroupsOfOrder G 4 % 2 = 1)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 18 →
      (subgroupsOfOrder G 9 ∣ 2 ∧ subgroupsOfOrder G 9 % 3 = 1) ∧
      (subgroupsOfOrder G 2 ∣ 9 ∧ subgroupsOfOrder G 2 % 2 = 1)) ∧
    (∀ n ∈ ({1, 5} : Set ℕ), ∃ (G : Type) (_ : Group G),
      Nat.card G = 20 ∧ subgroupsOfOrder G 5 = 1 ∧ subgroupsOfOrder G 4 = n) ∧
    (∀ n ∈ ({1, 3, 9} : Set ℕ), ∃ (G : Type) (_ : Group G),
      Nat.card G = 18 ∧ subgroupsOfOrder G 9 = 1 ∧ subgroupsOfOrder G 2 = n) := by
  have L : ∀ n : ℕ, (n ∣ 4 ∧ n % 5 = 1 ↔ n = 1) ∧ (n ∣ 5 ∧ n % 2 = 1 ↔ n = 1 ∨ n = 5) ∧
      (n ∣ 2 ∧ n % 3 = 1 ↔ n = 1) ∧ (n ∣ 9 ∧ n % 2 = 1 ↔ n = 1 ∨ n = 3 ∨ n = 9) := by
    intro n
    by_cases hn : n ≤ 9
    · interval_cases n <;> decide
    · have : ∀ m, 0 < m → m ≤ 9 → ¬ n ∣ m := fun m h0 hm h => hn ((Nat.le_of_dvd h0 h).trans hm)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        exact ⟨fun h => absurd h.1 (this _ (by norm_num) (by norm_num)), fun h => by omega⟩
  have two : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      subgroupsOfOrder G 2 = (Finset.univ.filter fun g : G => g * g = 1 ∧ g ≠ 1).card := by
    intro G _ _ _
    have h := card_elements (G := G) Nat.prime_two
    rw [show 2 - 1 = 1 from rfl, mul_one] at h
    rw [← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by rw [orderOf_eq_prime_iff, pow_two])
  refine ⟨⟨⟨by simp, fun n h => ?_⟩, ⟨by simp, fun n h => ?_⟩, ⟨by simp, fun n h => ?_⟩,
    ⟨by simp, fun n h => ?_⟩⟩, L, conditions_twenty, conditions_eighteen, ?_, ?_⟩
  · exact (((L n).1.1 h)).le
  · rcases (L n).2.1.1 h with h | h <;> omega
  · exact (((L n).2.2.1.1 h)).le
  · rcases (L n).2.2.2.1 h with h | h | h <;> omega
  · have mk : ∀ (G : Type) [Group G], Nat.card G = 20 → ∀ n, subgroupsOfOrder G 4 = n →
        ∃ (G : Type) (_ : Group G),
          Nat.card G = 20 ∧ subgroupsOfOrder G 5 = 1 ∧ subgroupsOfOrder G 4 = n :=
      fun G _ hG n hn => ⟨G, _, hG, (L _).1.1 (conditions_twenty G hG).1, hn⟩
    rintro n (rfl | rfl)
    · have c : Nat.card (C 20) = 20 := by simp
      refine mk (C 20) c _ ?_
      obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := C 20) 2 (n := 2)
        (by rw [c]; norm_num)
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun A B => Subtype.ext ?_⟩, ⟨⟨K, hK⟩⟩⟩
      exact IsCyclic.subgroup_eq_iff_card_eq.2 (A.2.trans B.2.symm)
    · let φ : C 4 →* MulAut (C 5) := fromC 4 double (by ext x; revert x; decide)
      have c : Nat.card (C 5 ⋊[φ] C 4) = 20 := by rw [SemidirectProduct.card]; simp
      refine mk (C 5 ⋊[φ] C 4) c _ (((L _).2.1.1 (conditions_twenty _ c).2).resolve_left fun h => ?_)
      have s := (Nat.card_eq_one_iff_unique.1 h).1
      let g : C 4 := Multiplicative.ofAdd 1
      let n : C 5 := Multiplicative.ofAdd 1
      let H : Subgroup (C 5 ⋊[φ] C 4) := (SemidirectProduct.inr : C 4 →* C 5 ⋊[φ] C 4).range
      have cH : Nat.card H = 4 := by
        rw [← Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).toEquiv]; simp
      have nor := normal_of_one h cH
      have := nor.conj_mem (SemidirectProduct.inr g) ⟨g, rfl⟩ (SemidirectProduct.inl n)
      obtain ⟨k, hk⟩ := this
      have hl := congrArg SemidirectProduct.left hk
      have hg : φ g = double := fromC_gen 4 double _
      simp only [SemidirectProduct.left_inr, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, mul_one,
        SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul, ← map_inv, hg] at hl
      revert hl
      decide
  · have mk : ∀ (G : Type) [Group G], Nat.card G = 18 → ∀ n, subgroupsOfOrder G 2 = n →
        ∃ (G : Type) (_ : Group G),
          Nat.card G = 18 ∧ subgroupsOfOrder G 9 = 1 ∧ subgroupsOfOrder G 2 = n :=
      fun G _ hG n hn => ⟨G, _, hG, (L _).2.2.1.1 (conditions_eighteen G hG).1, hn⟩
    rintro n (rfl | rfl | rfl)
    · exact mk (C 18) (by simp) _ (by rw [two]; decide)
    · exact mk (Equiv.Perm (Fin 3) × C 3) (by simp [Fintype.card_perm, Nat.factorial])
        _ (by rw [two]; decide +kernel)
    · exact mk (DihedralGroup 9) (by rw [DihedralGroup.nat_card]) _ (by rw [two]; decide +kernel)

/-! ### Orders that force a group to be abelian -/

/-- The maps `x ↦ c x + d` modulo `7` with `c ^ 3 = 1`. -/
def affineSeven : Subgroup (Equiv.Perm (ZMod 7)) where
  carrier := {f | ∃ c d : ZMod 7, c ^ 3 = 1 ∧ ∀ x, f x = c * x + d}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨c, d, hc, hf⟩ ⟨c', d', hc', hg⟩
    refine ⟨c * c', c * d' + d, by rw [mul_pow, hc, hc', one_mul], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]; ring
  inv_mem' := by
    rintro f ⟨c, d, hc, hf⟩
    refine ⟨c ^ 2, -(c ^ 2 * d), by rw [← pow_mul, mul_comm 2 3, pow_mul, hc, one_pow], fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    linear_combination (-x + d) * hc

theorem card_affineSeven : Nat.card affineSeven = 21 := by
  let f : {c : ZMod 7 // c ^ 3 = 1} × ZMod 7 → affineSeven := fun p =>
    ⟨⟨fun x => p.1.1 * x + p.2, fun x => p.1.1 ^ 2 * (x - p.2),
      fun x => by linear_combination x * p.1.2,
      fun x => by linear_combination (x - p.2) * p.1.2⟩, p.1.1, p.2, p.1.2, fun x => rfl⟩
  have b : Function.Bijective f := by
    constructor
    · rintro ⟨⟨c, hc⟩, d⟩ ⟨⟨c', hc'⟩, d'⟩ h
      have e : ∀ x : ZMod 7, c * x + d = c' * x + d' := fun x =>
        congrArg (fun s : affineSeven => s.1 x) h
      have h0 := e 0
      have h1 := e 1
      simp only [mul_zero, zero_add, mul_one] at h0 h1
      subst h0
      have := add_right_cancel h1
      subst this
      rfl
    · rintro ⟨g, c, d, hc, hg⟩
      exact ⟨⟨⟨c, hc⟩, d⟩, Subtype.ext (Equiv.ext fun x => (hg x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f b), Nat.card_eq_fintype_card]
  decide

/-- The rule `(x, y) ↦ (-y, x - y)` on pairs of residues modulo `5`. -/
def turn : MulAut (Multiplicative (ZMod 5 × ZMod 5)) :=
  AddEquiv.toMultiplicative
    { toFun := fun v => (-v.2, v.1 - v.2)
      invFun := fun v => (v.2 - v.1, -v.1)
      left_inv := fun v => by ext <;> simp
      right_inv := fun v => by ext <;> simp
      map_add' := fun v w => by ext <;> simp <;> ring }

theorem turn_apply (a b : ZMod 5) :
    turn (Multiplicative.ofAdd (a, b)) = Multiplicative.ofAdd (-b, a - b) := rfl

theorem turn_cube : turn ^ 3 = 1 := by
  refine MulEquiv.ext fun v => ?_
  obtain ⟨a, b⟩ := v
  change turn (turn (turn (Multiplicative.ofAdd (a, b)))) = Multiplicative.ofAdd (a, b)
  rw [turn_apply, turn_apply, turn_apply]
  congr 2 <;> ring

/-- If the two conditions leave only the number `1` for both primes, a group with `p ^ 2 * q` elements is abelian. -/
theorem both_unique_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h1 : ∀ n, n ∣ q → n % p = 1 → n = 1) (h2 : ∀ n, n ∣ p ^ 2 → n % q = 1 → n = 1)
    (G : Type*) [Group G] (hG : Nat.card G = p ^ 2 * q) :
    (subgroupsOfOrder G (p ^ 2) = 1 ∧ subgroupsOfOrder G q = 1) ∧ ∀ x y : G, x * y = y * x := by
  have : Finite G := Nat.finite_of_card_ne_zero
    (hG ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero)
  obtain ⟨d1, m1⟩ := sylow_conditions (k := 2) hp hG
    fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 h)
  obtain ⟨d2, m2⟩ := sylow_conditions (k := 1) (m := p ^ 2) hq (by rw [hG]; ring)
    fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  rw [pow_one] at d2 m2
  have u1 := h1 _ d1 m1
  have u2 := h2 _ d2 m2
  refine ⟨⟨u1, u2⟩, (both_iff_comm hp hq hpq hG).1 ⟨?_, ?_⟩⟩
  · obtain ⟨K⟩ := (Nat.card_eq_one_iff_unique.1 u1).2
    exact ⟨K.1, normal_of_one u1 K.2, K.2⟩
  · obtain ⟨K⟩ := (Nat.card_eq_one_iff_unique.1 u2).2
    exact ⟨K.1, normal_of_one u2 K.2, K.2⟩

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/orders-that-force-abelian`. Every group with
45 or 153 elements has only one Sylow subgroup for each prime, and it is abelian. The witnesses of the
explanation have 20, 63 and 75 elements and are not abelian: the symmetries of a regular decagon, the
maps `x ↦ c x + d` modulo 7 with `c ^ 3 = 1` times a cyclic group with three elements, and the
semidirect product in which an element of order 3 acts by `(x, y) ↦ (-y, x - y)` on the pairs of residues
modulo 5. -/
theorem orders_that_force_abelian :
    ((∀ (G : Type*) [Group G], Nat.card G = 45 →
        (subgroupsOfOrder G 9 = 1 ∧ subgroupsOfOrder G 5 = 1) ∧ ∀ x y : G, x * y = y * x) ∧
      (Nat.card (DihedralGroup 10) = 20 ∧ ¬ ∀ x y : DihedralGroup 10, x * y = y * x) ∧
      (Nat.card (affineSeven × C 3) = 63 ∧ ¬ ∀ x y : affineSeven × C 3, x * y = y * x) ∧
      (∀ (G : Type*) [Group G], Nat.card G = 153 →
        (subgroupsOfOrder G 9 = 1 ∧ subgroupsOfOrder G 17 = 1) ∧ ∀ x y : G, x * y = y * x) ∧
      (Nat.card (Multiplicative (ZMod 5 × ZMod 5) ⋊[fromC 3 turn turn_cube] C 3) = 75 ∧
        ¬ ∀ x y : Multiplicative (ZMod 5 × ZMod 5) ⋊[fromC 3 turn turn_cube] C 3,
          x * y = y * x)) := by
  have small : ∀ m r : ℕ, 0 < m → (∀ n ≤ m, n ∣ m → n % r = 1 → n = 1) →
      ∀ n, n ∣ m → n % r = 1 → n = 1 := fun m r h0 h n hn => h n (Nat.le_of_dvd h0 hn) hn
  refine ⟨?_, ⟨by rw [DihedralGroup.nat_card], fun h => ?_⟩, ⟨?_, fun h => ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro G _ hG
    exact both_unique_comm (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
      (small _ _ (by norm_num) (by decide)) (small _ _ (by norm_num) (by decide)) G hG
  · exact absurd (h (.r 1) (.sr 0)) (by decide)
  · rw [Nat.card_prod, card_affineSeven]; simp
  · let a : affineSeven := ⟨Equiv.addRight 1, 1, 1, by decide, fun x => by simp⟩
    let b : affineSeven := ⟨⟨fun x => 2 * x, fun x => 4 * x, by unfold Function.LeftInverse; decide,
      by unfold Function.RightInverse Function.LeftInverse; decide⟩,
      2, 0, by decide, fun x => by simp⟩
    have := congrArg (fun s : affineSeven × C 3 => s.1.1 0) (h (a, 1) (b, 1))
    revert this
    change ¬ ((2 : ZMod 7) * 0 + 1 = 2 * (0 + 1))
    decide
  · intro G _ hG
    exact both_unique_comm (p := 3) (q := 17) (by norm_num) (by norm_num) (by norm_num)
      (small _ _ (by norm_num) (by decide)) (small _ _ (by norm_num) (by decide)) G hG
  · rw [SemidirectProduct.card]; simp
  · refine semidirect_not_comm fun h => ?_
    have e := fromC_gen 3 turn turn_cube
    rw [h, MonoidHom.one_apply] at e
    have := congrArg (fun f : MulAut (Multiplicative (ZMod 5 × ZMod 5)) =>
      (f (Multiplicative.ofAdd (1, 0))).toAdd) e
    revert this
    change ¬ (((1, 0) : ZMod 5 × ZMod 5) = (-0, 1 - 0))
    decide

/-! ### Two groups side by side -/

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/subgroups-of-prime-order`. The product of
two cyclic groups with 5 elements has 24 elements of order 5 and 6 subgroups of order 5. A cyclic group
with 25 elements has 4 and 1. In the product each element other than `e` has order 5. In every group two
different subgroups with 5 elements have only `e` in common. Among the residues modulo 25 the elements of
order 5 are the multiples of 5 other than 0. -/
theorem subgroups_of_prime_order :
    (∀ (A B : Type*) [Group A] [Group B] [IsCyclic A] [IsCyclic B], Nat.card A = 5 →
      Nat.card B = 5 →
      Nat.card {x : A × B // orderOf x = 5} = 24 ∧ subgroupsOfOrder (A × B) 5 = 6 ∧
      ∀ x : A × B, x ≠ 1 → orderOf x = 5) ∧
    (∀ (D : Type*) [Group D] [IsCyclic D], Nat.card D = 25 →
      Nat.card {x : D // orderOf x = 5} = 4 ∧ subgroupsOfOrder D 5 = 1) ∧
    (∀ (G : Type*) [Group G] (K L : Subgroup G), Nat.card K = 5 → Nat.card L = 5 → K ≠ L →
      K ⊓ L = ⊥) ∧
    (∀ x : ZMod 25, addOrderOf x = 5 ↔ x ≠ 0 ∧ ∃ k : ZMod 25, x = 5 * k) := by
  have p5 : Nat.Prime 5 := by norm_num
  have := Fact.mk p5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B _ _ _ _ hA hB
    have cG : Nat.card (A × B) = 25 := by rw [Nat.card_prod, hA, hB]
    have : Finite (A × B) := Nat.finite_of_card_ne_zero (by omega)
    have o : ∀ x : A × B, x ≠ 1 → orderOf x = 5 := fun x hx =>
      orderOf_eq_prime (Prod.ext (by simpa [hA] using pow_card_eq_one' (x := x.1))
        (by simpa [hB] using pow_card_eq_one' (x := x.2))) hx
    have c : Nat.card {x : A × B // orderOf x = 5} = 24 := by
      let _ := Fintype.ofFinite (A × B)
      classical
      rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun x : A × B => x ≠ 1) fun x =>
        ⟨fun h e => by simp [e] at h, o x⟩), Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, cG]
    refine ⟨c, ?_, o⟩
    have := card_elements (G := A × B) p5
    omega
  · intro D _ _ hD
    have : Finite D := Nat.finite_of_card_ne_zero (by omega)
    let _ := Fintype.ofFinite D
    classical
    have c : Nat.card {x : D // orderOf x = 5} = 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient
        (by rw [← Nat.card_eq_fintype_card, hD]; norm_num)]
      decide
    refine ⟨c, ?_⟩
    have := card_elements (G := D) p5
    omega
  · intro G _ K L hK hL ne
    by_contra h
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have : Finite L := Nat.finite_of_card_ne_zero (by omega)
    have d := Subgroup.card_dvd_of_le (inf_le_left : K ⊓ L ≤ K)
    rw [hK] at d
    have c := ((Nat.dvd_prime p5).1 d).resolve_left fun e => h (Subgroup.card_eq_one.1 e)
    exact ne ((Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)))
  · intro x
    rw [addOrderOf_eq_prime_iff]
    revert x
    decide +kernel

/-! ### Another second factor -/

/-- The subgroup of the pairs `(x, e)` in `S₃ × C₂`. -/
def firstFactor : Subgroup (Equiv.Perm (Fin 3) × C 2) := Subgroup.prod ⊤ ⊥

/-- Subgroups with two elements correspond to elements of order two. -/
theorem card_two {G : Type*} [Group G] (P : Subgroup G → Prop) :
    Nat.card {K : Subgroup G // Nat.card K = 2 ∧ P K} =
      Nat.card {g : G // orderOf g = 2 ∧ P (Subgroup.zpowers g)} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨Subgroup.zpowers g.1,
    (Nat.card_zpowers _).trans g.2.1, g.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨g, hg, _⟩ ⟨k, hk, _⟩ h
    have e : Subgroup.zpowers g = Subgroup.zpowers k := congrArg Subtype.val h
    have m : g ∈ Subgroup.zpowers k := e ▸ Subgroup.mem_zpowers g
    have g1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
    refine Subtype.ext ?_
    obtain ⟨i, hi⟩ := (Subgroup.mem_zpowers_iff).1 m
    rw [← zpow_mod_orderOf, hk] at hi
    rcases Int.emod_two_eq_zero_or_one i with h | h
    · rw [Nat.cast_ofNat, h, zpow_zero] at hi; exact absurd hi.symm g1
    · rw [Nat.cast_ofNat, h, zpow_one] at hi; exact hi.symm
  · rintro ⟨K, hK, hP⟩
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    have := Fact.mk Nat.prime_two
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 hK.symm.dvd
    have e : Subgroup.zpowers (g : G) = K := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.2 g.2) (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hg, hK])
    exact ⟨⟨g, by rw [Subgroup.orderOf_coe, hg], by rwa [e]⟩, Subtype.ext e⟩

theorem eq_gen_two : ∀ z : C 2, z ≠ 1 → z = Multiplicative.ofAdd 1 := by decide

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/complements-in-a-product`. In `S₃ × C₂`
there are 4 subgroups `H` with two elements that meet `N` only in the identity, and for 1 of them every
element of `H` commutes with every element of `N`. These `H` are the subgroups `{e, (x, h)}` with
`x ^ 2 = e`, and such `x` are `e` and the three exchanges; `(x, h)` commutes with all of `N` exactly when
`x = e`; `N` is normal, and it is completed by each of the four `H` to the whole group. -/
theorem complements_in_a_product :
    Nat.card {H : Subgroup (Equiv.Perm (Fin 3) × C 2) //
      Nat.card H = 2 ∧ H ⊓ firstFactor = ⊥} = 4 ∧
    Nat.card {H : Subgroup (Equiv.Perm (Fin 3) × C 2) //
      Nat.card H = 2 ∧ H ⊓ firstFactor = ⊥ ∧ ∀ h ∈ H, ∀ n ∈ firstFactor, h * n = n * h} = 1 ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 3) × C 2), Nat.card H = 2 ∧ H ⊓ firstFactor = ⊥ ↔
      ∃ x : Equiv.Perm (Fin 3), x * x = 1 ∧
        H = Subgroup.zpowers (x, Multiplicative.ofAdd 1)) ∧
    (∀ x : Equiv.Perm (Fin 3), x * x = 1 ↔ x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨
      x = Equiv.swap 1 2) ∧
    (∀ x : Equiv.Perm (Fin 3), (∀ n ∈ firstFactor, (x, Multiplicative.ofAdd (1 : ZMod 2)) * n =
      n * (x, Multiplicative.ofAdd 1)) ↔ x = 1) ∧
    (firstFactor.Normal ∧ ∀ H : Subgroup (Equiv.Perm (Fin 3) × C 2),
      Nat.card H = 2 ∧ H ⊓ firstFactor = ⊥ → firstFactor.IsComplement' H) := by
  have mem : ∀ g, g ∈ firstFactor ↔ g.2 = 1 := fun g => by simp [firstFactor, Subgroup.mem_prod]
  have pw : ∀ g : Equiv.Perm (Fin 3) × C 2, orderOf g = 2 → ∀ h,
      h ∈ Subgroup.zpowers g ↔ h = 1 ∨ h = g := by
    intro g hg h
    constructor
    · intro m
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 m
      rw [← zpow_mod_orderOf, hg, Nat.cast_ofNat]
      rcases Int.emod_two_eq_zero_or_one i with h | h <;> rw [h] <;> simp
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  have inf : ∀ g : Equiv.Perm (Fin 3) × C 2, orderOf g = 2 →
      (Subgroup.zpowers g ⊓ firstFactor = ⊥ ↔ g.2 ≠ 1) := by
    intro g hg
    rw [Subgroup.eq_bot_iff_forall]
    constructor
    · intro h e
      have := h g ⟨Subgroup.mem_zpowers g, (mem g).2 e⟩
      rw [this, orderOf_one] at hg
      omega
    · rintro h k ⟨hk, hk'⟩
      exact ((pw g hg k).1 hk).resolve_right fun e => h (e ▸ (mem k).1 hk')
  have ord : ∀ g : Equiv.Perm (Fin 3) × C 2, orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := by
    have := Fact.mk Nat.prime_two
    intro g; rw [orderOf_eq_prime_iff, pow_two]
  have com : ∀ g : Equiv.Perm (Fin 3) × C 2, orderOf g = 2 →
      ((∀ h ∈ Subgroup.zpowers g, ∀ n ∈ firstFactor, h * n = n * h) ↔
        ∀ n : Equiv.Perm (Fin 3) × C 2, n.2 = 1 → g * n = n * g) := by
    intro g hg
    constructor
    · exact fun h n hn => h g (Subgroup.mem_zpowers g) n ((mem n).2 hn)
    · intro h k hk n hn
      rcases (pw g hg k).1 hk with rfl | rfl
      · simp
      · exact h n ((mem n).1 hn)
  have nor : firstFactor.Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [mem] at hn ⊢
    simp [hn]
  refine ⟨?_, ?_, ?_, by decide, ?_, nor, ?_⟩
  · rw [card_two fun H => H ⊓ firstFactor = ⊥,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => (g * g = 1 ∧ g ≠ 1) ∧ g.2 ≠ 1)
        fun g => by rw [ord]; exact and_congr_right fun h => inf g ((ord g).2 h)),
      Nat.card_eq_fintype_card]
    decide +kernel
  · rw [card_two fun H => H ⊓ firstFactor = ⊥ ∧ ∀ h ∈ H, ∀ n ∈ firstFactor, h * n = n * h,
      Nat.card_congr (Equiv.subtypeEquivRight (q := fun g => (g * g = 1 ∧ g ≠ 1) ∧ g.2 ≠ 1 ∧
          ∀ n : Equiv.Perm (Fin 3) × C 2, n.2 = 1 → g * n = n * g)
        fun g => by
          rw [ord]
          exact and_congr_right fun h =>
            and_congr (inf g ((ord g).2 h)) (com g ((ord g).2 h))),
      Nat.card_eq_fintype_card]
    decide +kernel
  · intro H
    constructor
    · rintro ⟨c, h⟩
      have : Finite H := Nat.finite_of_card_ne_zero (by omega)
      have := Fact.mk Nat.prime_two
      obtain ⟨⟨⟨x, y⟩, hg⟩, o⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 c.symm.dvd
      rw [Subgroup.orderOf_mk] at o
      have e : Subgroup.zpowers (x, y) = H := Subgroup.eq_of_le_of_card_ge
        (Subgroup.zpowers_le.2 hg) (by rw [Nat.card_zpowers, o, c])
      subst e
      have y1 := (inf _ o).1 h
      have := eq_gen_two y y1
      subst this
      exact ⟨x, congrArg Prod.fst ((ord _).1 o).1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have o : orderOf (x, Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
        rw [ord]; revert x; decide
      exact ⟨(Nat.card_zpowers _).trans o, (inf _ o).2 (by simp only; decide)⟩
  · intro x
    constructor
    · have centre : ∀ x : Equiv.Perm (Fin 3), (∀ n, x * n = n * x) → x = 1 := by decide
      exact fun h => centre x fun n => congrArg Prod.fst (h (n, 1) ((mem _).2 rfl))
    · rintro rfl n _
      exact Prod.ext (by simp) (mul_comm _ _)
  · rintro H ⟨c, h⟩
    have cN : Nat.card firstFactor = 6 := by
      rw [firstFactor, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]
      simp [Fintype.card_perm, Nat.factorial]
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_
      (disjoint_iff.2 ((inf_comm firstFactor H).trans h))
    rw [cN, c, Nat.card_prod]
    simp [Fintype.card_perm, Nat.factorial]

/-! ### Isomorphism classes -/

/-- Groups are put in one class if they are isomorphic. -/
instance isoSetoid : Setoid GrpCat.{0} where
  r G H := Nonempty (G ≃* H)
  iseqv := ⟨fun G => ⟨MulEquiv.refl G⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The isomorphism class of a group. -/
def isoClass (G : Type) [Group G] : Quotient isoSetoid := ⟦GrpCat.of G⟧

theorem isoClass_eq {G H : Type} [Group G] [Group H] :
    isoClass G = isoClass H ↔ Nonempty (G ≃* H) := Quotient.eq

/-- The isomorphism classes of the groups with the property `P`. -/
def classesWith (P : ∀ (G : Type) [Group G], Prop) : Set (Quotient isoSetoid) :=
  {c | ∃ (G : Type) (_ : Group G), P G ∧ isoClass G = c}

/-- The number of groups with the property `P`, up to isomorphism, if there are only finitely many classes. For
infinitely many `ncard` gives `0`. -/
noncomputable def numberOfGroups (P : ∀ (G : Type) [Group G], Prop) : ℕ := (classesWith P).ncard

/-- Up to isomorphism there are only finitely many groups with a given finite number of elements. -/
theorem finite_classes (n : ℕ) (h : n ≠ 0) : (classesWith fun G _ => Nat.card G = n).Finite := by
  have f : Finite (Group (Fin n)) :=
    Finite.of_injective (fun g : Group (Fin n) => g.mul) fun a b hab => Group.ext hab
  refine (Set.finite_range fun g : Group (Fin n) => @isoClass (Fin n) g).subset ?_
  rintro _ ⟨G, _, hG, rfl⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ h)
  let e : Fin n ≃ G := (Finite.equivFinOfCardEq hG).symm
  let g : Group (Fin n) := e.group
  exact ⟨g, isoClass_eq.2 ⟨e.mulEquiv⟩⟩

/-! ### Structure of the groups with `p ^ 2` and `p ^ 2 * q` elements -/

/-- The two groups with `p ^ 2` elements. -/
theorem order_sq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* C (p ^ 2)) ∨ Nonempty (G ≃* C p × C p) := by
  have := Fact.mk hp
  have fin : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
  by_cases h : IsCyclic G
  · exact .inl ⟨((zmodCyclicMulEquiv h).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hG).toAddEquiv))⟩
  · right
    let _ := IsPGroup.commGroupOfCardEqPrimeSq hG
    have pw : ∀ x : G, x ^ p = 1 := by
      intro x
      obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ orderOf_dvd_natCard x)
      interval_cases i
      · rw [pow_zero, orderOf_eq_one_iff] at e; rw [e, one_pow]
      · rw [pow_one] at e; rw [← e, pow_orderOf_eq_one]
      · exact absurd (isCyclic_of_orderOf_eq_card x (e.trans hG.symm)) h
    have nt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1
      (hG ▸ Nat.one_lt_pow two_ne_zero hp.one_lt)
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    have ox : Nat.card (Subgroup.zpowers x) = p := by
      rw [Nat.card_zpowers]; exact orderOf_eq_prime (pw x) hx
    have : ∃ y, y ∉ Subgroup.zpowers x := by
      by_contra! all
      exact h ⟨x, all⟩
    obtain ⟨y, hy⟩ := this
    let f : C p × C p →* G := (fromC p x (pw x)).coprod (fromC p y (pw y))
    have fx : f (Multiplicative.ofAdd 1, 1) = x := by simp [f, fromC_gen]
    have fy : f (1, Multiplicative.ofAdd 1) = y := by simp [f, fromC_gen]
    have le : Subgroup.zpowers x ≤ f.range := Subgroup.zpowers_le.2 ⟨_, fx⟩
    have top : f.range = ⊤ := by
      refine Subgroup.eq_top_of_card_eq _ ?_
      obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ Subgroup.card_subgroup_dvd_card f.range)
      have d := Subgroup.card_dvd_of_le le
      interval_cases i
      · rw [ox, e, pow_zero] at d; exact absurd (Nat.dvd_one.1 d) hp.one_lt.ne'
      · refine absurd ?_ hy
        rw [Subgroup.eq_of_le_of_card_ge le (by rw [ox, e, pow_one])]
        exact ⟨_, fy⟩
      · rw [e, hG]
    have b : Function.Bijective f := (Nat.bijective_iff_surjective_and_card f).2
      ⟨MonoidHom.range_eq_top.1 top, by rw [Nat.card_prod, hG]; simp [pow_two]⟩
    exact ⟨(MulEquiv.ofBijective f b).symm⟩

/-- Two complementary normal subgroups make the group their direct product. -/
theorem direct {G : Type*} [Group G] {N M : Subgroup G} (hN : N.Normal) (hM : M.Normal)
    (c : N.IsComplement' M) : Nonempty (N × M ≃* G) :=
  ⟨MulEquiv.ofBijective (N.subtype.noncommCoprod M.subtype fun n m =>
    Subgroup.commute_of_normal_of_disjoint N M hN hM c.disjoint n m n.2 m.2) c⟩

theorem equiv_C {G : Type*} [Group G] {q : ℕ} (hq : q.Prime) (h : Nat.card G = q) :
    Nonempty (G ≃* C q) := by
  have := Fact.mk hq
  exact ⟨((zmodCyclicMulEquiv (isCyclic_of_prime_card h)).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr h).toAddEquiv))⟩

theorem card_C (n : ℕ) : Nat.card (C n) = n := Nat.card_zmod n

theorem pow_C (n : ℕ) (x : C n) : x ^ n = 1 := by
  have := pow_card_eq_one' (x := x)
  rwa [card_C] at this

/-- The elements of order `p ^ 2` are missing from `C_p × C_p × C_q`. -/
theorem no_order_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x : (C p × C p) × C q) : orderOf x ≠ p ^ 2 := by
  intro h
  have e : x ^ (p * q) = 1 := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change x.1.1 ^ (p * q) = 1; rw [pow_mul, pow_C, one_pow]
    · change x.1.2 ^ (p * q) = 1; rw [pow_mul, pow_C, one_pow]
    · change x.2 ^ (p * q) = 1; rw [mul_comm, pow_mul, pow_C, one_pow]
  have d := orderOf_dvd_of_pow_eq_one e
  rw [h, pow_two] at d
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos d))

/-- The abelian groups with `p ^ 2 * q` elements: a cyclic one, and one in which no element has order
`p ^ 2`. -/
theorem abelian_list {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {G : Type*} [Group G]
    (hG : Nat.card G = p ^ 2 * q) (com : ∀ x y : G, x * y = y * x) :
    Nonempty (G ≃* C (p ^ 2 * q)) ∨ Nonempty (G ≃* (C p × C p) × C q) := by
  have h0 : p ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero
  have fin : Finite G := Nat.finite_of_card_ne_zero (hG ▸ h0)
  have cop : (p ^ 2).Coprime q := ((Nat.coprime_primes hp hq).2 hpq).pow_left 2
  obtain ⟨⟨N, nN, cN⟩, ⟨M, nM, cM⟩⟩ := (both_iff_comm hp hq hpq hG).2 com
  obtain ⟨e⟩ := direct nN nM (Subgroup.isComplement'_of_coprime (by rw [cN, cM, hG])
    (by rwa [cN, cM]))
  obtain ⟨f⟩ := equiv_C hq cM
  rcases order_sq hp cN with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · exact .inl ⟨(e.symm.trans (g.prodCongr f)).trans ((MulEquiv.prodMultiplicative _ _).symm.trans
      (AddEquiv.toMultiplicative (ZMod.chineseRemainder cop).symm.toAddEquiv))⟩
  · exact .inr ⟨e.symm.trans (g.prodCongr f)⟩

theorem abelian_different {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ Nonempty (C (p ^ 2 * q) ≃* (C p × C p) × C q) := by
  rintro ⟨e⟩
  have h0 : p ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero
  have : NeZero (p ^ 2 * q) := ⟨h0⟩
  refine no_order_sq hp hq hpq (e (Multiplicative.ofAdd ((q : ℕ) : ZMod (p ^ 2 * q)))) ?_
  rw [MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ h0,
    Nat.gcd_mul_left_left, Nat.mul_div_cancel _ hq.pos]

theorem normal_transport {G H : Type*} [Group G] [Group H] (e : G ≃* H) {d : ℕ}
    (h : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) :
    ∃ N : Subgroup H, N.Normal ∧ Nat.card N = d := by
  obtain ⟨N, nN, cN⟩ := h
  exact ⟨N.map e.toMonoidHom, nN.map _ e.surjective,
    by rw [← cN]; exact (Nat.card_congr (e.subgroupMap N).toEquiv).symm⟩

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/two-lists`. Let `m` be the number of groups
with `p ^ 2 * q` elements, up to isomorphism, that have a normal subgroup of order `p ^ 2`, and `n` the
number of those that have one of order `q`. Then there are `m + n - 2` groups with `p ^ 2 * q` elements,
for all primes `p ≠ q`, and this is neither `m + n` nor `m + n - 1`. Both `m` and `n` are at least `2`,
so nothing is cut off in the subtraction.
The reasons: each such group has one of the two normal subgroups; it has both exactly when it is abelian;
and it is abelian exactly when it is isomorphic to the cyclic group `C (p ^ 2 * q)` or to
`C p × C p × C q`. These two are not isomorphic, and the second has no element of order `p ^ 2`. -/
theorem two_lists (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∀ m n : ℕ,
      numberOfGroups (fun G _ => Nat.card G = p ^ 2 * q ∧
        ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2) = m →
      numberOfGroups (fun G _ => Nat.card G = p ^ 2 * q ∧
        ∃ N : Subgroup G, N.Normal ∧ Nat.card N = q) = n →
      2 ≤ m ∧ 2 ≤ n ∧
      numberOfGroups (fun G _ => Nat.card G = p ^ 2 * q) = m + n - 2 ∧
      numberOfGroups (fun G _ => Nat.card G = p ^ 2 * q) ≠ m + n ∧
      numberOfGroups (fun G _ => Nat.card G = p ^ 2 * q) ≠ m + n - 1) ∧
    (∀ (G : Type*) [Group G], Nat.card G = p ^ 2 * q →
      ((∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2) ∨
        (∃ M : Subgroup G, M.Normal ∧ Nat.card M = q)) ∧
      (((∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2) ∧
        (∃ M : Subgroup G, M.Normal ∧ Nat.card M = q)) ↔ ∀ x y : G, x * y = y * x) ∧
      ((∀ x y : G, x * y = y * x) ↔
        Nonempty (G ≃* C (p ^ 2 * q)) ∨ Nonempty (G ≃* (C p × C p) × C q))) ∧
    (Nat.card (C (p ^ 2 * q)) = p ^ 2 * q ∧ Nat.card ((C p × C p) × C q) = p ^ 2 * q ∧
      ¬ Nonempty (C (p ^ 2 * q) ≃* (C p × C p) × C q) ∧
      IsCyclic (C (p ^ 2 * q)) ∧ ∀ x : (C p × C p) × C q, orderOf x ≠ p ^ 2) := by
  have h0 : p ^ 2 * q ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero
  have cA : Nat.card (C (p ^ 2 * q)) = p ^ 2 * q := card_C _
  have cB : Nat.card ((C p × C p) × C q) = p ^ 2 * q := by
    rw [Nat.card_prod, Nat.card_prod, card_C, card_C, pow_two]
  have dif := abelian_different hp hq hpq
  refine ⟨?_, ?_, cA, cB, dif, inferInstance, no_order_sq hp hq hpq⟩
  · rintro m n rfl rfl
    let S₁ := classesWith (fun G _ => Nat.card G = p ^ 2 * q ∧
        ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ 2)
    let S₂ := classesWith (fun G _ => Nat.card G = p ^ 2 * q ∧
        ∃ N : Subgroup G, N.Normal ∧ Nat.card N = q)
    let S := classesWith (fun G _ => Nat.card G = p ^ 2 * q)
    have fS : S.Finite := finite_classes _ h0
    have s1 : S₁ ⊆ S := by rintro _ ⟨G, i, h, rfl⟩; exact ⟨G, i, h.1, rfl⟩
    have s2 : S₂ ⊆ S := by rintro _ ⟨G, i, h, rfl⟩; exact ⟨G, i, h.1, rfl⟩
    have u : S₁ ∪ S₂ = S := by
      refine Set.Subset.antisymm (Set.union_subset s1 s2) ?_
      rintro _ ⟨G, i, h, rfl⟩
      rcases one_is_normal hp hq hpq h with k | k
      · exact .inl ⟨G, i, ⟨h, k⟩, rfl⟩
      · exact .inr ⟨G, i, ⟨h, k⟩, rfl⟩
    have both : S₁ ∩ S₂ = {isoClass (C (p ^ 2 * q)), isoClass ((C p × C p) × C q)} := by
      ext c
      constructor
      · rintro ⟨⟨G, _, ⟨hG, h1⟩, rfl⟩, ⟨H, _, ⟨_, h2⟩, e⟩⟩
        obtain ⟨e⟩ := isoClass_eq.1 e
        have com := (both_iff_comm hp hq hpq hG).1 ⟨h1, normal_transport e h2⟩
        rcases abelian_list hp hq hpq hG com with h | h
        · exact .inl (isoClass_eq.2 h)
        · exact .inr (isoClass_eq.2 h)
      · rintro (rfl | rfl)
        · have := (both_iff_comm hp hq hpq cA).2 mul_comm
          exact ⟨⟨_, _, ⟨cA, this.1⟩, rfl⟩, ⟨_, _, ⟨cA, this.2⟩, rfl⟩⟩
        · have := (both_iff_comm hp hq hpq cB).2 mul_comm
          exact ⟨⟨_, _, ⟨cB, this.1⟩, rfl⟩, ⟨_, _, ⟨cB, this.2⟩, rfl⟩⟩
    have c2 : (S₁ ∩ S₂).ncard = 2 := by
      rw [both]; exact Set.ncard_pair fun h => dif (isoClass_eq.1 h)
    have l1 := Set.ncard_le_ncard (Set.inter_subset_left : S₁ ∩ S₂ ⊆ S₁) (fS.subset s1)
    have l2 := Set.ncard_le_ncard (Set.inter_subset_right : S₁ ∩ S₂ ⊆ S₂) (fS.subset s2)
    have t := Set.ncard_union_add_ncard_inter S₁ S₂ (fS.subset s1) (fS.subset s2)
    rw [u, c2] at t
    rw [c2] at l1 l2
    change 2 ≤ S₁.ncard ∧ 2 ≤ S₂.ncard ∧ S.ncard = S₁.ncard + S₂.ncard - 2 ∧
      S.ncard ≠ S₁.ncard + S₂.ncard ∧ S.ncard ≠ S₁.ncard + S₂.ncard - 1
    omega
  · intro G _ hG
    refine ⟨one_is_normal hp hq hpq hG, both_iff_comm hp hq hpq hG,
      abelian_list hp hq hpq hG, ?_⟩
    rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩) x y
    · exact e.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)
    · exact e.injective (by rw [map_mul, map_mul]; exact mul_comm _ _)

/-! ### The groups with 63 elements -/

/-- The residues modulo `7` other than `0` act on `C 7` by multiplication, and these are all the
automorphisms. -/
noncomputable def scale : (ZMod 7)ˣ ≃* MulAut (C 7) :=
  ((MulAutMultiplicative (ZMod 7)).trans (ZMod.AddAutEquivUnits 7).toMultiplicative).symm

/-- The residue `2` modulo `7`. Its cube is `1`. -/
def w : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩

theorem cube_roots : ∀ a c : (ZMod 7)ˣ, a ^ 3 = 1 → c ^ 3 = 1 → c ≠ 1 →
    a = 1 ∨ a = c ∨ a = c⁻¹ := by decide

theorem ninth : ∀ a : (ZMod 7)ˣ, a ^ 9 = 1 → a ^ 3 = 1 := by decide

section Homs

variable {A : Type*} [Group A]

theorem hom_ext {n : ℕ} {f g : C n →* A}
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  have : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by
    rw [← ofAdd_zsmul, zsmul_one, hk]; rfl
  rw [this, map_zpow, map_zpow, h]

/-- A homomorphism from `C n` is known if one knows an element `a` with `a ^ n = 1`, to which the
generator goes. -/
def homsFromC (n : ℕ) : (C n →* A) ≃ {a : A // a ^ n = 1} where
  toFun f := ⟨f (Multiplicative.ofAdd 1), by rw [← map_pow, pow_C, map_one]⟩
  invFun a := fromC n a.1 a.2
  left_inv f := hom_ext (fromC_gen _ _ _)
  right_inv a := Subtype.ext (fromC_gen _ _ _)

/-- A homomorphism from `C 3 × C 3` to a commutative group is a pair of homomorphisms from `C 3`. -/
def pairHoms (A : Type*) [CommGroup A] : (C 3 × C 3 →* A) ≃ (C 3 →* A) × (C 3 →* A) where
  toFun f := (f.comp (.inl _ _), f.comp (.inr _ _))
  invFun p := p.1.coprod p.2
  left_inv f := by simp [← MonoidHom.comp_coprod]
  right_inv p := by simp

end Homs

theorem pair_ext {A : Type*} [Group A] {f g : C 3 × C 3 →* A}
    (h1 : f (Multiplicative.ofAdd 1, 1) = g (Multiplicative.ofAdd 1, 1))
    (h2 : f (1, Multiplicative.ofAdd 1) = g (1, Multiplicative.ofAdd 1)) : f = g := by
  refine MonoidHom.ext fun x => ?_
  have a := DFunLike.congr_fun (hom_ext (f := f.comp (.inl _ _)) (g := g.comp (.inl _ _)) h1) x.1
  have b := DFunLike.congr_fun (hom_ext (f := f.comp (.inr _ _)) (g := g.comp (.inr _ _)) h2) x.2
  have e : x = (x.1, 1) * (1, x.2) := by simp
  rw [e, map_mul, map_mul]
  exact congrArg₂ (· * ·) a b

/-- The automorphism of `C 3 × C 3` that comes from an invertible additive rule on pairs of residues. -/
def rule (f g : ZMod 3 × ZMod 3 →+ ZMod 3 × ZMod 3) (h : ∀ x, g (f x) = x) (k : ∀ x, f (g x) = x) :
    C 3 × C 3 ≃* C 3 × C 3 where
  toFun x := (.ofAdd (f (x.1.toAdd, x.2.toAdd)).1, .ofAdd (f (x.1.toAdd, x.2.toAdd)).2)
  invFun x := (.ofAdd (g (x.1.toAdd, x.2.toAdd)).1, .ofAdd (g (x.1.toAdd, x.2.toAdd)).2)
  left_inv x := by
    change (Multiplicative.ofAdd (g (f (x.1.toAdd, x.2.toAdd))).1,
      Multiplicative.ofAdd (g (f (x.1.toAdd, x.2.toAdd))).2) = x
    rw [h]; rfl
  right_inv x := by
    change (Multiplicative.ofAdd (f (g (x.1.toAdd, x.2.toAdd))).1,
      Multiplicative.ofAdd (f (g (x.1.toAdd, x.2.toAdd))).2) = x
    rw [k]; rfl
  map_mul' x y := by
    have := f.map_add (x.1.toAdd, x.2.toAdd) (y.1.toAdd, y.2.toAdd)
    exact Prod.ext (congrArg (fun v => Multiplicative.ofAdd v.1) this)
      (congrArg (fun v => Multiplicative.ofAdd v.2) this)

/-- The rule `(x, y) ↦ (a x + b y, c x + d y)`. -/
def lin (a b c d : ZMod 3) : ZMod 3 × ZMod 3 →+ ZMod 3 × ZMod 3 where
  toFun v := (a * v.1 + b * v.2, c * v.1 + d * v.2)
  map_zero' := by simp
  map_add' v v' := by ext <;> simp <;> ring

/-- Two non-trivial homomorphisms from `C 9` to the units modulo `7` differ at most by `h ↦ h⁻¹`. -/
theorem nine_hom {φ ψ : C 9 →* (ZMod 7)ˣ} (hφ : φ ≠ 1) (hψ : ψ ≠ 1) :
    φ = ψ ∨ φ = ψ.comp (MulEquiv.inv (C 9)).toMonoidHom := by
  have c : ∀ φ : C 9 →* (ZMod 7)ˣ, φ (.ofAdd 1) ^ 3 = 1 := fun φ =>
    ninth _ (by rw [← map_pow, pow_C, map_one])
  have n : ∀ φ : C 9 →* (ZMod 7)ˣ, φ ≠ 1 → φ (.ofAdd 1) ≠ 1 := fun φ h e =>
    h (hom_ext (by rw [e, MonoidHom.one_apply]))
  rcases cube_roots _ _ (c φ) (c ψ) (n ψ hψ) with h | h | h
  · exact absurd h (n φ hφ)
  · exact .inl (hom_ext h)
  · refine .inr (hom_ext ?_)
    rw [h, ← map_inv]; rfl

/-- The homomorphism that sends the first generator of `C 3 × C 3` to `a` and the second to `1`. -/
def firstTo {A : Type*} [Group A] (a : A) (h : a ^ 3 = 1) : C 3 × C 3 →* A :=
  (fromC 3 a h).comp (MonoidHom.fst _ _)

/-- After a change of generators each non-trivial homomorphism from `C 3 × C 3` to the units modulo `7` sends the first
generator to a given element of order `3` and the second to `1`. -/
theorem pair_hom {φ : C 3 × C 3 →* (ZMod 7)ˣ} (hφ : φ ≠ 1) {a : (ZMod 7)ˣ} (ha : a ^ 3 = 1)
    (h1 : a ≠ 1) : ∃ β : C 3 × C 3 ≃* C 3 × C 3, φ = (firstTo a ha).comp β.toMonoidHom := by
  have c1 := cube_roots (φ (.ofAdd 1, 1)) a (by rw [← map_pow, Prod.pow_mk, pow_C, one_pow]
                                                exact map_one φ) ha h1
  have c2 := cube_roots (φ (1, .ofAdd 1)) a (by rw [← map_pow, Prod.pow_mk, one_pow, pow_C]
                                                exact map_one φ) ha h1
  have v0 : fromC 3 a ha (.ofAdd 0) = 1 := map_one _
  have v1 : fromC 3 a ha (.ofAdd 1) = a := fromC_gen _ _ _
  have v2 : fromC 3 a ha (.ofAdd 2) = a⁻¹ := by
    have h : (Multiplicative.ofAdd 2 : C 3) = (Multiplicative.ofAdd 1)⁻¹ := by decide
    rw [h, map_inv, v1]
  have fin : ∀ (i j : ZMod 3) (β : C 3 × C 3 ≃* C 3 × C 3),
      (β (.ofAdd 1, 1)).1 = .ofAdd i → (β (1, .ofAdd 1)).1 = .ofAdd j →
      φ (.ofAdd 1, 1) = fromC 3 a ha (.ofAdd i) → φ (1, .ofAdd 1) = fromC 3 a ha (.ofAdd j) →
      ∃ β : C 3 × C 3 ≃* C 3 × C 3, φ = (firstTo a ha).comp β.toMonoidHom := by
    intro i j β b1 b2 e1 e2
    refine ⟨β, pair_ext ?_ ?_⟩
    · rw [e1, ← b1]; rfl
    · rw [e2, ← b2]; rfl
  rcases c1 with e1 | e1 | e1
  · rcases c2 with e2 | e2 | e2
    · exact absurd (pair_ext (by rw [e1]; rfl) (by rw [e2]; rfl)) hφ
    · exact fin 0 1 (rule (lin 0 1 1 0) (lin 0 1 1 0) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v0]) (by rw [e2, v1])
    · exact fin 0 2 (rule (lin 0 2 1 0) (lin 0 1 2 0) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v0]) (by rw [e2, v2])
  · rcases c2 with e2 | e2 | e2
    · exact fin 1 0 (rule (lin 1 0 0 1) (lin 1 0 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v1]) (by rw [e2, v0])
    · exact fin 1 1 (rule (lin 1 1 0 1) (lin 1 2 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v1]) (by rw [e2, v1])
    · exact fin 1 2 (rule (lin 1 2 0 1) (lin 1 1 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v1]) (by rw [e2, v2])
  · rcases c2 with e2 | e2 | e2
    · exact fin 2 0 (rule (lin 2 0 0 1) (lin 2 0 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v2]) (by rw [e2, v0])
    · exact fin 2 1 (rule (lin 2 1 0 1) (lin 2 1 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v2]) (by rw [e2, v1])
    · exact fin 2 2 (rule (lin 2 2 0 1) (lin 2 2 0 1) (by decide) (by decide)) (by decide)
        (by decide) (by rw [e1, v2]) (by rw [e2, v2])

/-- The semidirect product of `C 7` and `H` in which `h` multiplies the residues modulo `7` by
`χ h`. -/
abbrev Twist {H : Type} [Group H] (χ : H →* (ZMod 7)ˣ) : Type :=
  C 7 ⋊[scale.toMonoidHom.comp χ] H

theorem twist_congr {H : Type} [Group H] (χ : H →* (ZMod 7)ˣ) (β : H ≃* H) :
    Nonempty (Twist (χ.comp β.toMonoidHom) ≃* Twist χ) :=
  ⟨SemidirectProduct.congr (MulEquiv.refl _) β fun _ => rfl⟩

theorem w_nine : w ^ 9 = 1 := by decide
theorem w_three : w ^ 3 = 1 := by decide
theorem w_ne : w ≠ 1 := by decide

/-- The cyclic group with `63` elements, as a product. -/
abbrev G₁ : Type := C 7 × C 9
/-- A generator of `C 9` doubles the residues modulo `7`. -/
abbrev G₂ : Type := Twist (fromC 9 w w_nine)
/-- The other abelian group with `63` elements. -/
abbrev G₃ : Type := C 7 × (C 3 × C 3)
/-- The first generator of `C 3 × C 3` doubles the residues modulo `7`, the second does nothing. -/
abbrev G₄ : Type := Twist (firstTo w w_three)

/-- The normal subgroup with `7` elements and a subgroup with `9` elements that completes it. -/
theorem split_sixty_three {G : Type*} [Group G] (hG : Nat.card G = 63) :
    subgroupsOfOrder G 7 = 1 ∧ ∃ N H : Subgroup G, N.Normal ∧ Nat.card N = 7 ∧ Nat.card H = 9 ∧
      N.IsComplement' H := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fact.mk Nat.prime_three
  obtain ⟨d, m⟩ := sylow_conditions (G := G) (p := 7) (k := 1) (m := 9) (by norm_num)
    (by rw [hG]; norm_num) (by norm_num)
  rw [pow_one] at d m
  have one : subgroupsOfOrder G 7 = 1 := by
    have l := Nat.le_of_dvd (by norm_num) d
    generalize subgroupsOfOrder G 7 = n at *
    interval_cases n <;> revert d m <;> decide
  obtain ⟨⟨N, cN⟩⟩ := (Nat.card_eq_one_iff_unique.1 one).2
  obtain ⟨H, cH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := 2) (by rw [hG]; norm_num)
  norm_num at cH
  exact ⟨one, N, H, normal_of_one one cN, cN, cH,
    Subgroup.isComplement'_of_coprime (by rw [cN, cH, hG]) (by rw [cN, cH]; norm_num)⟩

/-- A semidirect product of a normal subgroup with `7` elements is a `Twist`. -/
theorem to_twist {G : Type*} [Group G] {N H : Subgroup G} (hN : N.Normal) (cN : Nat.card N = 7)
    (c : N.IsComplement' H) {K : Type} [Group K] (e : H ≃* K) :
    ∃ χ : K →* (ZMod 7)ˣ, Nonempty (G ≃* Twist χ) := by
  obtain ⟨f⟩ := equiv_C (by norm_num : Nat.Prime 7) cN
  let s := SemidirectProduct.mulEquivSubgroup c
  let t := SemidirectProduct.congr' (φ₁ := (N.normalizerMonoidHom).comp
    (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top))) f e
  let ψ := MonoidHom.comp (MulAut.congr f).toMonoidHom (((N.normalizerMonoidHom).comp
    (Subgroup.inclusion (N.normalizer_eq_top ▸ le_top : H ≤ _))).comp e.symm.toMonoidHom)
  refine ⟨scale.symm.toMonoidHom.comp ψ, ⟨(s.symm.trans t).trans
    (SemidirectProduct.congr (MulEquiv.refl _) (MulEquiv.refl _) fun k => ?_)⟩⟩
  refine MulEquiv.ext fun x => ?_
  change _ = scale (scale.symm (ψ k)) x
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem twist_one {H : Type} [Group H] : Nonempty (Twist (1 : H →* (ZMod 7)ˣ) ≃* C 7 × H) := by
  have e : scale.toMonoidHom.comp (1 : H →* (ZMod 7)ˣ) = 1 := MonoidHom.comp_one _
  unfold Twist
  rw [e]
  exact ⟨SemidirectProduct.mulEquivProd⟩

theorem cyclic_case {G : Type*} [Group G] (hG : Nat.card G = 63) {H : Subgroup G}
    (cH : Nat.card H = 9) (h : IsCyclic H) : Nonempty (G ≃* G₁) ∨ Nonempty (G ≃* G₂) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨-, N, -, nN, cN, -, -⟩ := split_sixty_three hG
  have c : N.IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [cN, cH, hG]) (by rw [cN, cH]; norm_num)
  obtain ⟨χ, ⟨e⟩⟩ := to_twist nN cN c ((zmodCyclicMulEquiv h).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr cH).toAddEquiv))
  by_cases h1 : χ = 1
  · subst h1
    obtain ⟨f⟩ := twist_one (H := C 9)
    exact .inl ⟨e.trans f⟩
  · right
    have h2 : fromC 9 w w_nine ≠ 1 := fun h => w_ne (by
      rw [← fromC_gen 9 w w_nine, h, MonoidHom.one_apply])
    rcases nine_hom h1 h2 with rfl | rfl
    · exact ⟨e⟩
    · obtain ⟨f⟩ := twist_congr (fromC 9 w w_nine) (MulEquiv.inv (C 9))
      exact ⟨e.trans f⟩

theorem not_cyclic_case {G : Type*} [Group G] (hG : Nat.card G = 63) {H : Subgroup G}
    (cH : Nat.card H = 9) (h : ¬ IsCyclic H) : Nonempty (G ≃* G₃) ∨ Nonempty (G ≃* G₄) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨-, N, -, nN, cN, -, -⟩ := split_sixty_three hG
  have c : N.IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [cN, cH, hG]) (by rw [cN, cH]; norm_num)
  obtain ⟨f⟩ := (order_sq (G := H) Nat.prime_three (by rw [cH]; norm_num)).resolve_left
    fun ⟨f⟩ => h (isCyclic_of_surjective f.symm f.symm.surjective)
  obtain ⟨χ, ⟨e⟩⟩ := to_twist nN cN c f
  by_cases h1 : χ = 1
  · subst h1
    obtain ⟨f⟩ := twist_one (H := C 3 × C 3)
    exact .inl ⟨e.trans f⟩
  · obtain ⟨β, rfl⟩ := pair_hom h1 w_three w_ne
    obtain ⟨f⟩ := twist_congr (firstTo w w_three) β
    exact .inr ⟨e.trans f⟩

theorem card_G : Nat.card G₁ = 63 ∧ Nat.card G₂ = 63 ∧ Nat.card G₃ = 63 ∧ Nat.card G₄ = 63 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [SemidirectProduct.card, Nat.card_prod, card_C]

theorem comm_G : (∀ x y : G₁, x * y = y * x) ∧ (¬ ∀ x y : G₂, x * y = y * x) ∧
    (∀ x y : G₃, x * y = y * x) ∧ ¬ ∀ x y : G₄, x * y = y * x := by
  have key : ∀ {H : Type} [Group H] (χ : H →* (ZMod 7)ˣ) (h : H), χ h = w →
      ¬ ∀ x y : Twist χ, x * y = y * x := by
    intro H _ χ h hw
    refine semidirect_not_comm fun e => w_ne ?_
    have := DFunLike.congr_fun e h
    change scale (χ h) = 1 at this
    rwa [hw, map_eq_one_iff _ scale.injective] at this
  exact ⟨mul_comm, key _ _ (fromC_gen 9 w w_nine), mul_comm,
    key _ (.ofAdd 1, 1) (fromC_gen 3 w w_three)⟩

/-- In a group with `x ^ 21 = 1` for all `x` no subgroup with nine elements is cyclic. -/
theorem not_cyclic_of_pow {G : Type*} [Group G] (h : ∀ x : G, x ^ 21 = 1) (H : Subgroup G)
    (cH : Nat.card H = 9) : ¬ IsCyclic H := by
  intro hc
  obtain ⟨x, hx⟩ := hc.exists_ofOrder_eq_natCard
  have := orderOf_dvd_of_pow_eq_one (h x)
  rw [Subgroup.orderOf_coe, hx, cH] at this
  revert this
  decide

theorem pow_G : (∀ x : G₃, x ^ 21 = 1) ∧ ∀ x : G₄, x ^ 21 = 1 := by
  constructor
  · intro x
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x.1 ^ (7 * 3) = 1; rw [pow_mul, pow_C, one_pow]
    · change x.2.1 ^ (3 * 7) = 1; rw [pow_mul, pow_C, one_pow]
    · change x.2.2 ^ (3 * 7) = 1; rw [pow_mul, pow_C, one_pow]
  · intro x
    have r : (x ^ 3).right = 1 := by
      change SemidirectProduct.rightHom (x ^ 3) = 1
      rw [map_pow]
      exact Prod.ext (pow_C 3 _) (pow_C 3 _)
    have e : x ^ 3 = SemidirectProduct.inl (x ^ 3).left :=
      SemidirectProduct.ext rfl r
    rw [show 21 = 3 * 7 from rfl, pow_mul, e, ← map_pow, pow_C, map_one]

theorem cyclic_nine : (∃ H : Subgroup G₁, Nat.card H = 9 ∧ IsCyclic H) ∧
    ∃ H : Subgroup G₂, Nat.card H = 9 ∧ IsCyclic H := by
  have key : ∀ {G : Type} [Group G] (f : C 9 →* G), Function.Injective f →
      ∃ H : Subgroup G, Nat.card H = 9 ∧ IsCyclic H := fun f hf =>
    ⟨f.range, by rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, card_C],
      isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective⟩
  exact ⟨key (MonoidHom.inr (C 7) (C 9)) fun _ _ h => congrArg Prod.snd h,
    key SemidirectProduct.inr SemidirectProduct.inr_injective⟩

theorem different_G : ¬ Nonempty (G₁ ≃* G₂) ∧ ¬ Nonempty (G₁ ≃* G₃) ∧ ¬ Nonempty (G₁ ≃* G₄) ∧
    ¬ Nonempty (G₂ ≃* G₃) ∧ ¬ Nonempty (G₂ ≃* G₄) ∧ ¬ Nonempty (G₃ ≃* G₄) := by
  have com : ∀ {G H : Type} [Group G] [Group H], (∀ x y : G, x * y = y * x) →
      (¬ ∀ x y : H, x * y = y * x) → ¬ Nonempty (G ≃* H) := by
    rintro G H _ _ h k ⟨e⟩
    exact k fun x y => e.symm.injective (by rw [map_mul, map_mul, h])
  have cyc : ∀ {G H : Type} [Group G] [Group H], (∃ K : Subgroup G, Nat.card K = 9 ∧ IsCyclic K) →
      (∀ x : H, x ^ 21 = 1) → ¬ Nonempty (G ≃* H) := by
    rintro G H _ _ ⟨K, cK, hK⟩ h ⟨e⟩
    exact not_cyclic_of_pow (fun x => e.injective (by rw [map_pow, h, map_one])) K cK hK
  exact ⟨com comm_G.1 comm_G.2.1, cyc cyclic_nine.1 pow_G.1, cyc cyclic_nine.1 pow_G.2,
    cyc cyclic_nine.2 pow_G.1, cyc cyclic_nine.2 pow_G.2, com comm_G.2.2.1 comm_G.2.2.2⟩

/-- The automorphisms of a group with seven elements. -/
theorem aut_seven {N : Type*} [Group N] (cN : Nat.card N = 7) :
    Nonempty (MulAut N ≃* (ZMod 7)ˣ) := by
  obtain ⟨f⟩ := equiv_C (by norm_num : Nat.Prime 7) cN
  exact ⟨(MulAut.congr f).trans scale.symm⟩

theorem card_homs {N H K : Type*} [Group N] [Group H] [Group K] (cN : Nat.card N = 7)
    (e : H ≃* K) : Nat.card (H →* MulAut N) = Nat.card (K →* (ZMod 7)ˣ) := by
  obtain ⟨f⟩ := aut_seven cN
  exact Nat.card_congr (e.monoidHomCongrLeftEquiv.trans f.monoidHomCongrRightEquiv)

/-- Drill `dev.grp.classification.order-p-squared-q.two-runs/sixty-three`. First the four numbers of the
key: for every group `N` with 7 elements there are 3 homomorphisms from a cyclic group with 9 elements
to the automorphisms of `N`, and 9 from `C₃ × C₃`; up to isomorphism there are 2 groups with 63 elements
that have a cyclic subgroup with 9 elements, and 4 groups with 63 elements in all.
Then: 2 groups with a subgroup with 9 elements that is not cyclic; every group with 63 elements has only
one subgroup with 7 elements, it is normal and is completed by a subgroup with 9 elements, and the group
is isomorphic to one of `G₁`, `G₂`, `G₃`, `G₄`; the automorphisms of `N` form a cyclic group with 6
elements, of which 3 satisfy `a ^ 3 = 1`; two non-trivial homomorphisms from `C₉` are equal or differ by
`h ↦ h⁻¹`; for a non-trivial homomorphism from `C₃ × C₃` and a given `a` of order 3 there are generators
`u` and `v` such that `u` goes to `a` and `v` to the identity. -/
theorem sixty_three :
    ((∀ (N H : Type*) [Group N] [Group H], Nat.card N = 7 → Nat.card H = 9 → IsCyclic H →
        Nat.card (H →* MulAut N) = 3) ∧
      numberOfGroups (fun G _ => Nat.card G = 63 ∧
        ∃ H : Subgroup G, Nat.card H = 9 ∧ IsCyclic H) = 2 ∧
      (∀ (N H : Type*) [Group N] [Group H], Nat.card N = 7 → Nonempty (H ≃* C 3 × C 3) →
        Nat.card (H →* MulAut N) = 9) ∧
      numberOfGroups (fun G _ => Nat.card G = 63) = 4) ∧
    numberOfGroups (fun G _ => Nat.card G = 63 ∧
      ∃ H : Subgroup G, Nat.card H = 9 ∧ ¬ IsCyclic H) = 2 ∧
    (∀ (G : Type*) [Group G], Nat.card G = 63 →
      (subgroupsOfOrder G 7 = 1 ∧ ∃ N H : Subgroup G, N.Normal ∧ Nat.card N = 7 ∧
        Nat.card H = 9 ∧ N.IsComplement' H) ∧
      (Nonempty (G ≃* G₁) ∨ Nonempty (G ≃* G₂) ∨ Nonempty (G ≃* G₃) ∨ Nonempty (G ≃* G₄))) ∧
    (∀ (N : Type*) [Group N], Nat.card N = 7 →
      (IsCyclic (MulAut N) ∧ Nat.card (MulAut N) = 6 ∧
        Nat.card {a : MulAut N // a ^ 3 = 1} = 3) ∧
      (∀ φ ψ : C 9 →* MulAut N, φ ≠ 1 → ψ ≠ 1 → φ = ψ ∨ ∀ h, φ h = ψ h⁻¹) ∧
      (∀ (φ : C 3 × C 3 →* MulAut N) (a : MulAut N), φ ≠ 1 → orderOf a = 3 →
        ∃ u v : C 3 × C 3, Subgroup.closure {u, v} = ⊤ ∧ φ u = a ∧ φ v = 1)) := by
  obtain ⟨c1, c2, c3, c4⟩ := card_G
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := different_G
  have ne : ∀ {G H : Type} [Group G] [Group H], ¬ Nonempty (G ≃* H) → isoClass G ≠ isoClass H :=
    fun h e => h (isoClass_eq.1 e)
  have cyc : classesWith (fun G _ => Nat.card G = 63 ∧
      ∃ H : Subgroup G, Nat.card H = 9 ∧ IsCyclic H) = {isoClass G₁, isoClass G₂} := by
    ext c
    constructor
    · rintro ⟨G, _, ⟨hG, H, cH, h⟩, rfl⟩
      exact (cyclic_case hG cH h).imp isoClass_eq.2 isoClass_eq.2
    · rintro (rfl | rfl)
      · exact ⟨_, _, ⟨c1, cyclic_nine.1⟩, rfl⟩
      · exact ⟨_, _, ⟨c2, cyclic_nine.2⟩, rfl⟩
  have non : classesWith (fun G _ => Nat.card G = 63 ∧
      ∃ H : Subgroup G, Nat.card H = 9 ∧ ¬ IsCyclic H) = {isoClass G₃, isoClass G₄} := by
    ext c
    constructor
    · rintro ⟨G, _, ⟨hG, H, cH, h⟩, rfl⟩
      exact (not_cyclic_case hG cH h).imp isoClass_eq.2 isoClass_eq.2
    · rintro (rfl | rfl)
      · obtain ⟨-, -, H, -, -, cH, -⟩ := split_sixty_three c3
        exact ⟨_, _, ⟨c3, H, cH, not_cyclic_of_pow pow_G.1 H cH⟩, rfl⟩
      · obtain ⟨-, -, H, -, -, cH, -⟩ := split_sixty_three c4
        exact ⟨_, _, ⟨c4, H, cH, not_cyclic_of_pow pow_G.2 H cH⟩, rfl⟩
  have all : classesWith (fun G _ => Nat.card G = 63) =
      {isoClass G₁, isoClass G₂, isoClass G₃, isoClass G₄} := by
    ext c
    constructor
    · rintro ⟨G, _, hG, rfl⟩
      obtain ⟨-, -, H, -, -, cH, -⟩ := split_sixty_three hG
      by_cases h : IsCyclic H
      · rcases cyclic_case hG cH h with h | h
        · exact .inl (isoClass_eq.2 h)
        · exact .inr (.inl (isoClass_eq.2 h))
      · rcases not_cyclic_case hG cH h with h | h
        · exact .inr (.inr (.inl (isoClass_eq.2 h)))
        · exact .inr (.inr (.inr (isoClass_eq.2 h)))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, _, c1, rfl⟩, ⟨_, _, c2, rfl⟩, ⟨_, _, c3, rfl⟩, ⟨_, _, c4, rfl⟩]
  have r3 : Nat.card {a : (ZMod 7)ˣ // a ^ 3 = 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have r9 : Nat.card {a : (ZMod 7)ˣ // a ^ 9 = 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro N H _ _ cN cH h
    rw [card_homs cN ((zmodCyclicMulEquiv h).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr cH).toAddEquiv)),
      Nat.card_congr (homsFromC 9), r9]
  · rw [numberOfGroups, cyc, Set.ncard_pair (ne d12)]
  · rintro N H _ _ cN ⟨e⟩
    rw [card_homs cN e, Nat.card_congr (pairHoms _),
      Nat.card_prod, Nat.card_congr (homsFromC 3), r3]
  · rw [numberOfGroups, all, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_pair (ne d34)]
    · rintro (h | h)
      exacts [ne d23 h, ne d24 h]
    · rintro (h | h | h)
      exacts [ne d12 h, ne d13 h, ne d14 h]
  · rw [numberOfGroups, non, Set.ncard_pair (ne d34)]
  · intro G _ hG
    refine ⟨split_sixty_three hG, ?_⟩
    obtain ⟨-, -, H, -, -, cH, -⟩ := split_sixty_three hG
    by_cases h : IsCyclic H
    · rcases cyclic_case hG cH h with h | h
      exacts [.inl h, .inr (.inl h)]
    · rcases not_cyclic_case hG cH h with h | h
      exacts [.inr (.inr (.inl h)), .inr (.inr (.inr h))]
  · intro N _ cN
    obtain ⟨e⟩ := aut_seven cN
    have := Fact.mk (by norm_num : Nat.Prime 7)
    have ne1 : ∀ {K : Type} [Group K] (φ : K →* MulAut N), φ ≠ 1 → e.toMonoidHom.comp φ ≠ 1 := by
      intro K _ φ h k
      exact h (MonoidHom.ext fun x => e.injective
        ((DFunLike.congr_fun k x).trans (map_one e).symm))
    refine ⟨⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_, ?_⟩, ?_, ?_⟩
    · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
    · refine Eq.trans ?_ r3
      exact Nat.card_congr (e.toEquiv.subtypeEquiv fun a => by
        change _ ↔ e a ^ 3 = 1
        rw [← map_pow, map_eq_one_iff _ e.injective])
    · intro φ ψ hφ hψ
      refine (nine_hom (ne1 φ hφ) (ne1 ψ hψ)).imp (fun h => ?_) fun h x => ?_
      · exact MonoidHom.ext fun x => e.injective (DFunLike.congr_fun h x)
      · exact e.injective (DFunLike.congr_fun h x)
    · intro φ a hφ ha
      have a3 : e a ^ 3 = 1 := by rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
      have a1 : e a ≠ 1 := fun h => by
        rw [map_eq_one_iff _ e.injective] at h
        rw [h, orderOf_one] at ha
        omega
      obtain ⟨β, h⟩ := pair_hom (ne1 φ hφ) a3 a1
      have val : ∀ x, e (φ (β.symm x)) = fromC 3 (e a) a3 x.1 := fun x => by
        have := DFunLike.congr_fun h (β.symm x)
        refine this.trans ?_
        change fromC 3 (e a) a3 (β (β.symm x)).1 = _
        rw [β.apply_symm_apply]
      refine ⟨β.symm (.ofAdd 1, 1), β.symm (1, .ofAdd 1), ?_, ?_, ?_⟩
      · have g : Subgroup.closure {((.ofAdd 1, 1) : C 3 × C 3), (1, .ofAdd 1)} = ⊤ := by
          rw [Subgroup.eq_top_iff']
          intro x
          have : ∀ x : C 3 × C 3, ∃ i j : Fin 3,
              x = (.ofAdd 1, 1) ^ (i : ℕ) * (1, .ofAdd 1) ^ (j : ℕ) := by decide
          obtain ⟨i, j, rfl⟩ := this x
          exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
            (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) _)
        have := congrArg (Subgroup.map β.symm.toMonoidHom) g
        rw [MonoidHom.map_closure, Set.image_pair,
          Subgroup.map_top_of_surjective _ β.symm.surjective] at this
        exact this
      · exact e.injective ((val _).trans (fromC_gen _ _ _))
      · exact e.injective ((val _).trans ((map_one _).trans (map_one e).symm))

end Arche.Drills.Items.TwoRunsPSquaredQ
