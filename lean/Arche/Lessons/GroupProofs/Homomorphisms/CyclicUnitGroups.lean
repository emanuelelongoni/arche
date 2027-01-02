import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# When the units modulo `n` are cyclic

Two proofs that a modulus with cyclic unit group is `1`, `2`, `4`, `p ^ e` or `2 * p ^ e`: by two
elements of order two, and by comparing the orders of the cyclic factors.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.CyclicUnitGroups

/-- `n` is `1`, `2`, `4`, `p ^ e` or `2 * p ^ e` with `p` an odd prime and `e ≥ 1`. -/
def Listed (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨
    ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e ∧ (n = p ^ e ∨ n = 2 * p ^ e)

/-- An `n` that is not listed is divisible by `8`, or by two odd primes, or exactly by `4` and by
an odd prime. -/
theorem listed_or_case {n : ℕ} (hn : n ≠ 0) :
    Listed n ∨ 3 ≤ n.factorization 2 ∨
      (∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p ≠ 2 ∧ p' ≠ 2 ∧ p ≠ p' ∧ p ∣ n ∧ p' ∣ n) ∨
      (n.factorization 2 = 2 ∧ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n) := by
  by_cases h3 : 3 ≤ n.factorization 2
  · exact Or.inr (Or.inl h3)
  by_cases h2 : ∃ p p' : ℕ, p.Prime ∧ p'.Prime ∧ p ≠ 2 ∧ p' ≠ 2 ∧ p ≠ p' ∧ p ∣ n ∧ p' ∣ n
  · exact Or.inr (Or.inr (Or.inl h2))
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 ^ n.factorization 2 := ⟨_, rfl⟩
  have hnm : 2 ^ n.factorization 2 * m = n := hm ▸ Nat.ordProj_mul_ordCompl_eq_self n 2
  have hodd : ¬ 2 ∣ m := hm ▸ Nat.not_dvd_ordCompl Nat.prime_two hn
  have hmn : m ∣ n := ⟨_, (mul_comm _ _).trans hnm |>.symm⟩
  have hm0 : m ≠ 0 := fun h => hodd (h ▸ dvd_zero 2)
  generalize n.factorization 2 = e at *
  by_cases hm1 : m = 1
  · left
    subst hm1
    interval_cases e
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
  · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hp2 : p ≠ 2 := by rintro rfl; exact hodd hpm
    have hpow : m = p ^ m.primeFactorsList.length := by
      refine Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun {q} hq hqm => ?_
      by_contra hne
      have hq2 : q ≠ 2 := by rintro rfl; exact hodd hqm
      exact h2 ⟨q, p, hq, hp, hq2, hp2, hne, hqm.trans hmn, hpm.trans hmn⟩
    have ha : 1 ≤ m.primeFactorsList.length := by
      by_contra h
      have h0 : m.primeFactorsList.length = 0 := by omega
      rw [h0, pow_zero] at hpow
      exact hm1 hpow
    interval_cases e
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨p, _, hp, hp2, ha, Or.inl (by omega)⟩)))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨p, _, hp, hp2, ha, Or.inr (by omega)⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, p, hp, hp2, hpm.trans hmn⟩))

/-- The product of the unit groups of the prime powers exactly dividing `n`. -/
abbrev Factors (n : ℕ) : Type :=
  (p : n.primeFactors) → (ZMod ((p : ℕ) ^ n.factorization p))ˣ

/-- The decomposition of the units modulo `n`. -/
noncomputable def split {n : ℕ} (hn : n ≠ 0) : (ZMod n)ˣ ≃* Factors n :=
  (Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

/-- An odd prime divisor of `n` contributes a factor with modulus greater than `2`. -/
theorem two_lt_factor {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) :
    2 < p ^ n.factorization p := by
  have h1 : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn hpn).ne'
  have h2 := hp.two_le
  have h3 : p ≤ p ^ n.factorization p := Nat.le_self_pow h1 p
  omega

/-! ## Proof A: two elements of order two -/

/-- Two different elements of order two. -/
def TwoInvolutions (G : Type*) [Group G] : Prop :=
  ∃ x y : G, x ≠ y ∧ orderOf x = 2 ∧ orderOf y = 2

/-- A finite cyclic group has at most one element of order two. -/
theorem not_twoInvolutions (G : Type*) [Group G] [Finite G] [IsCyclic G] : ¬ TwoInvolutions G := by
  classical
  have := Fintype.ofFinite G
  rintro ⟨x, y, hxy, hx, hy⟩
  have hx1 : x ≠ 1 := by rintro rfl; simp at hx
  have hy1 : y ≠ 1 := by rintro rfl; simp at hy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter fun a => a ^ 2 = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ a, ?_⟩
    rcases ha with rfl | rfl | rfl
    · exact one_pow 2
    · rw [← hx, pow_orderOf_eq_one]
    · rw [← hy, pow_orderOf_eq_one]
  have h3 : ({1, x, y} : Finset G).card = 3 :=
    Finset.card_eq_three.mpr ⟨1, x, y, hx1.symm, hy1.symm, hxy, rfl⟩
  have h := (Finset.card_le_card hsub).trans (IsCyclic.card_pow_eq_one_le (α := G) two_pos)
  omega

/-- An isomorphism keeps orders. -/
theorem TwoInvolutions.of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : TwoInvolutions H) : TwoInvolutions G := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  exact ⟨e.symm x, e.symm y, fun h => hxy (e.symm.injective h),
    by rw [MulEquiv.orderOf_eq, hx], by rw [MulEquiv.orderOf_eq, hy]⟩

/-- `-1` has order two modulo `q > 2`. -/
theorem orderOf_neg_one_unit {q : ℕ} (hq : 2 < q) : orderOf (-1 : (ZMod q)ˣ) = 2 := by
  have : Fact (2 < q) := ⟨hq⟩
  refine orderOf_eq_prime (by simp) fun h => ZMod.neg_one_ne_one (n := q) ?_
  simpa using congrArg Units.val h

/-- For `e ≥ 3`, `-1` and `2 ^ (e - 1) + 1` are different elements of order two modulo `2 ^ e`. -/
theorem twoInvolutions_two_pow {e : ℕ} (he : 3 ≤ e) : TwoInvolutions (ZMod (2 ^ e))ˣ := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 3 := ⟨e - 3, by omega⟩
  have hk : 0 < 2 ^ k := by positivity
  have hpow : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have hval : ((2 ^ (k + 2) + 1 : ℕ) : ZMod (2 ^ (k + 3))) * ((2 ^ (k + 2) + 1 : ℕ) : ZMod _) = 1 := by
    have h : (2 ^ (k + 2) + 1) * (2 ^ (k + 2) + 1) = 2 ^ (k + 3) * (2 ^ (k + 1) + 1) + 1 := by ring
    rw [← Nat.cast_mul, h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
      Nat.cast_one]
  let u : (ZMod (2 ^ (k + 3)))ˣ := ⟨_, _, hval, hval⟩
  have hu1 : u ≠ 1 := by
    intro h
    have h' : ((2 ^ (k + 2) + 1 : ℕ) : ZMod (2 ^ (k + 3))) = 1 := congrArg Units.val h
    rw [Nat.cast_add, Nat.cast_one, add_eq_right, ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by positivity) h'
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega
  have hum : (-1 : (ZMod (2 ^ (k + 3)))ˣ) ≠ u := by
    intro h
    have h' : (-1 : ZMod (2 ^ (k + 3))) = ((2 ^ (k + 2) + 1 : ℕ) : ZMod (2 ^ (k + 3))) := by
      exact congrArg Units.val h
    have h'' : ((2 ^ (k + 2) + 1 + 1 : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
      rw [Nat.cast_add, ← h', Nat.cast_one, neg_add_cancel]
    rw [ZMod.natCast_eq_zero_iff] at h''
    have := Nat.le_of_dvd (by positivity) h''
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega
  exact ⟨-1, u, hum, orderOf_neg_one_unit (by omega),
    orderOf_eq_prime (Units.ext (by rw [pow_two]; exact hval)) hu1⟩

/-- Two different elements of order two in one factor give two in the product. -/
theorem twoInvolutions_of_factor {n : ℕ} (i : n.primeFactors)
    (h : TwoInvolutions (ZMod ((i : ℕ) ^ n.factorization i))ˣ) : TwoInvolutions (Factors n) := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have inj : Function.Injective (MonoidHom.mulSingle
      (fun p : n.primeFactors => (ZMod ((p : ℕ) ^ n.factorization p))ˣ) i) :=
    fun _ _ h => Pi.mulSingle_injective i h
  exact ⟨_, _, inj.ne hxy, (orderOf_injective _ inj x).trans hx,
    (orderOf_injective _ inj y).trans hy⟩

/-- Two factors with modulus greater than `2` give `δ(-1)` in two different places. -/
theorem twoInvolutions_of_two_factors {n : ℕ} (i j : n.primeFactors) (hij : i ≠ j)
    (hi : 2 < (i : ℕ) ^ n.factorization i) (hj : 2 < (j : ℕ) ^ n.factorization j) :
    TwoInvolutions (Factors n) := by
  have inj : ∀ i, Function.Injective (MonoidHom.mulSingle
      (fun p : n.primeFactors => (ZMod ((p : ℕ) ^ n.factorization p))ˣ) i) :=
    fun i _ _ h => Pi.mulSingle_injective i h
  have hx := orderOf_neg_one_unit hi
  refine ⟨MonoidHom.mulSingle _ i (-1), MonoidHom.mulSingle _ j (-1), fun h => ?_,
    (orderOf_injective _ (inj i) _).trans hx,
    (orderOf_injective _ (inj j) _).trans (orderOf_neg_one_unit hj)⟩
  have h' := congrFun h i
  simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij] at h'
  rw [h', orderOf_one] at hx
  omega

/-- The listed moduli give cyclic groups. For `2 p ^ e` the first factor of the decomposition is
trivial. -/
theorem isCyclic_of_listed {n : ℕ} (h : Listed n) : IsCyclic (ZMod n)ˣ := by
  rcases h with rfl | rfl | rfl | ⟨p, e, hp, hp2, -, rfl | rfl⟩
  · exact ZMod.isCyclic_units_one
  · exact ZMod.isCyclic_units_two
  · exact ZMod.isCyclic_units_four
  · exact ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  · have hc : Nat.Coprime 2 (p ^ e) :=
      Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm)
    let E : (ZMod (2 * p ^ e))ˣ ≃* (ZMod 2)ˣ × (ZMod (p ^ e))ˣ :=
      (Units.mapEquiv (ZMod.chineseRemainder hc).toMulEquiv).trans MulEquiv.prodUnits
    have := ZMod.isCyclic_units_of_prime_pow p hp hp2 e
    refine isCyclic_of_surjective (E.symm.toMonoidHom.comp (MonoidHom.inr _ _)) fun u => ?_
    refine ⟨(E u).2, ?_⟩
    change E.symm (1, (E u).2) = u
    rw [MulEquiv.symm_apply_eq]
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- Proof A of the converse, by contraposition through the three cases. -/
theorem listed_by_involutions {n : ℕ} (hn : n ≠ 0) (hc : IsCyclic (ZMod n)ˣ) : Listed n := by
  have : NeZero n := ⟨hn⟩
  have no : ¬ TwoInvolutions (Factors n) := fun h =>
    not_twoInvolutions (ZMod n)ˣ (h.of_equiv (split hn))
  have mem : ∀ {p : ℕ}, p.Prime → p ∣ n → p ∈ n.primeFactors := fun hp h =>
    Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩
  have mem2 : n.factorization 2 ≠ 0 → 2 ∈ n.primeFactors := fun h =>
    mem Nat.prime_two (Nat.dvd_of_factorization_pos h)
  rcases listed_or_case hn with h | h | ⟨p, p', hp, hp', h2, h2', hne, hd, hd'⟩ | ⟨h, p, hp, h2, hd⟩
  · exact h
  · exact (no (twoInvolutions_of_factor ⟨2, mem2 (by omega)⟩ (twoInvolutions_two_pow h))).elim
  · exact (no (twoInvolutions_of_two_factors ⟨p, mem hp hd⟩ ⟨p', mem hp' hd'⟩
      (fun h => hne (congrArg Subtype.val h)) (two_lt_factor hn hp h2 hd)
      (two_lt_factor hn hp' h2' hd'))).elim
  · refine (no (twoInvolutions_of_two_factors ⟨2, mem2 (by omega)⟩ ⟨p, mem hp hd⟩
      (fun h => h2 (congrArg Subtype.val h).symm) ?_ (two_lt_factor hn hp h2 hd))).elim
    change 2 < 2 ^ n.factorization 2
    rw [h]
    norm_num

/-- `grp.homs.cyclic-unit-groups.proof-count-involutions`. The criterion, its reading for the
automorphisms of any cyclic group of order `n`, and the convention for `n = 1`. -/
theorem cyclic_unit_groups :
    (∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ Listed n)) ∧
    (∀ (C : Type*) [Group C] [IsCyclic C] (n : ℕ), 1 ≤ n → Nat.card C = n →
      (IsCyclic (MulAut C) ↔ Listed n)) ∧
    ((∀ x : ZMod 1, x = 0) ∧ (0 : ZMod 1) = 1 ∧ (∀ u : (ZMod 1)ˣ, u = 1) ∧ IsCyclic (ZMod 1)ˣ ∧
      ∀ (C : Type*) [Group C], Nat.card C = 1 → Nonempty ((ZMod 1)ˣ ≃* MulAut C)) := by
  have crit : ∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ Listed n) := fun n hn =>
    ⟨listed_by_involutions (by omega), isCyclic_of_listed⟩
  refine ⟨crit, ?_, fun x => Subsingleton.elim _ _, rfl, fun u => Subsingleton.elim _ _,
    ZMod.isCyclic_units_one, ?_⟩
  · rintro C _ _ n hn rfl
    rw [(IsCyclic.mulAutMulEquiv C).isCyclic]
    exact crit _ hn
  · intro C _ hC
    have : IsCyclic C := by
      have := (Nat.card_eq_one_iff_unique.mp hC).1
      infer_instance
    exact ⟨hC ▸ (IsCyclic.mulAutMulEquiv C).symm⟩

/-! ## Proof B: the orders of the cyclic factors -/

/-- `φ` of an odd prime power `p ^ a`, `a ≥ 1`, is `p ^ (a - 1) (p - 1)`, which is even. -/
theorem even_totient_odd_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) :
    Even (p ^ a).totient := by
  rw [Nat.totient_prime_pow hp ha]
  exact (hp.even_sub_one hp2).mul_left _

/-- Two different factors of a cyclic product have coprime orders. -/
theorem coprime_totients {n : ℕ} (hc : IsCyclic (Factors n)) (i j : n.primeFactors) (hij : i ≠ j) :
    Nat.Coprime ((i : ℕ) ^ n.factorization i).totient ((j : ℕ) ^ n.factorization j).totient := by
  have ne : ∀ i : n.primeFactors, NeZero ((i : ℕ) ^ n.factorization i) := fun i =>
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
  have := ne i
  have := ne j
  -- the projection onto the two factors
  let f : Factors n →* (ZMod ((i : ℕ) ^ n.factorization i))ˣ × (ZMod ((j : ℕ) ^ n.factorization j))ˣ :=
    (Pi.evalMonoidHom _ i).prod (Pi.evalMonoidHom _ j)
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.mulSingle i x * Pi.mulSingle j y, Prod.ext ?_ ?_⟩
    · change (Pi.mulSingle i x * Pi.mulSingle j y : Factors n) i = x
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij, mul_one]
    · change (Pi.mulSingle i x * Pi.mulSingle j y : Factors n) j = y
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm, one_mul]
  have := isCyclic_of_surjective f hf
  have h := coprime_card_of_isCyclic_prod (ZMod ((i : ℕ) ^ n.factorization i))ˣ
    (ZMod ((j : ℕ) ^ n.factorization j))ˣ
  simpa only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using h

/-- `grp.homs.cyclic-unit-groups.proof-coprime-cyclic-factors`. Every factor is cyclic, so `8` does
not divide `n`; two factors have coprime orders, so at most one of them has even order. -/
theorem possible_moduli (n : ℕ) (hn : 0 < n) (hc : IsCyclic (ZMod n)ˣ) :
    n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p e : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ e ∧ (n = p ^ e ∨ n = 2 * p ^ e) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hP : IsCyclic (Factors n) := (split hn0).isCyclic.mp hc
  have mem : ∀ {p : ℕ}, p.Prime → p ∣ n → p ∈ n.primeFactors := fun hp h =>
    Nat.mem_primeFactors.mpr ⟨hp, h, hn0⟩
  have mem2 : n.factorization 2 ≠ 0 → 2 ∈ n.primeFactors := fun h =>
    mem Nat.prime_two (Nat.dvd_of_factorization_pos h)
  have clash : ∀ i j : n.primeFactors, i ≠ j → Even ((i : ℕ) ^ n.factorization i).totient →
      Even ((j : ℕ) ^ n.factorization j).totient → False := by
    intro i j hij hi hj
    have h := Nat.dvd_gcd hi.two_dvd hj.two_dvd
    rw [coprime_totients hP i j hij] at h
    omega
  have even : ∀ {p : ℕ}, p.Prime → p ≠ 2 → p ∣ n → Even (p ^ n.factorization p).totient :=
    fun hp h2 hd => even_totient_odd_prime_pow hp h2 (hp.factorization_pos_of_dvd hn0 hd)
  rcases listed_or_case hn0 with h | h | ⟨p, p', hp, hp', h2, h2', hne, hd, hd'⟩ | ⟨h, p, hp, h2, hd⟩
  · exact h
  · -- the factor of `2 ^ e` is cyclic, so `e ≤ 2`
    have h8 : IsCyclic (ZMod (2 ^ n.factorization 2))ˣ :=
      isCyclic_of_surjective
        (Pi.evalMonoidHom (fun p : n.primeFactors => (ZMod ((p : ℕ) ^ n.factorization p))ˣ)
          ⟨2, mem2 (by omega)⟩) (Function.surjective_eval _)
    have := (ZMod.isCyclic_units_two_pow_iff _).mp h8
    omega
  · exact (clash ⟨p, mem hp hd⟩ ⟨p', mem hp' hd'⟩ (fun h => hne (congrArg Subtype.val h))
      (even hp h2 hd) (even hp' h2' hd')).elim
  · refine (clash ⟨2, mem2 (by omega)⟩ ⟨p, mem hp hd⟩
      (fun h => h2 (congrArg Subtype.val h).symm) ?_ (even hp h2 hd)).elim
    change Even (2 ^ n.factorization 2).totient
    rw [h]
    decide

end Arche.Lessons.GroupProofs.Homomorphisms.CyclicUnitGroups
