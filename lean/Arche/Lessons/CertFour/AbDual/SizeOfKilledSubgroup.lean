import Arche.Lessons.CertFour.AbDual.Shared

namespace Arche.Lessons.CertFour.AbDual.SizeOfKilledSubgroup
open Shared

/-- One cyclic factor: `x ^ n = 1` has `gcd(n, N)` solutions in a cyclic group of order `N`. -/
theorem card_tors_cyclic (Z : Type*) [CommGroup Z] [Finite Z] [hZ : IsCyclic Z] (n : ℕ)
    (hn : 0 < n) : Nat.card (tors Z n) = n.gcd (Nat.card Z) := by
  obtain ⟨z, hz⟩ := hZ.exists_generator
  have hord : orderOf z = Nat.card Z := orderOf_eq_card_of_forall_mem_zpowers hz
  set N := Nat.card Z with hN
  have hNpos : 0 < N := Nat.card_pos
  set d := n.gcd N with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨N', hN'⟩ : d ∣ N := Nat.gcd_dvd_right _ _
  -- `(z ^ a) ^ n = 1` exactly when `N' = N / d` divides `a`
  have key : ∀ a : ℕ, (z ^ a) ^ n = 1 ↔ N' ∣ a := by
    intro a
    obtain ⟨n', N'', hcop, h1, h2⟩ := Nat.exists_coprime n N
    have hN'' : N'' = N' := by
      apply Nat.eq_of_mul_eq_mul_right hdpos
      rw [← h2, hN', mul_comm]
    rw [hN''] at h2 hcop
    have h3 : N ∣ a * n ↔ N' * d ∣ a * n' * d := by rw [mul_assoc, ← h1, ← h2]
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord, h3, Nat.mul_dvd_mul_iff_right hdpos]
    exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_right h, fun h => h.mul_right _⟩
  have h : tors Z n = Subgroup.zpowers (z ^ N') := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ Submonoid.powers z := mem_powers_iff_mem_zpowers.2 (hz x)
      obtain ⟨a, rfl⟩ := hx'
      obtain ⟨c, hc⟩ := (key a).1 hx
      exact ⟨c, by simp [hc, pow_mul]⟩
    · intro hx
      obtain ⟨c, rfl⟩ := mem_powers_iff_mem_zpowers.2 hx
      have : ((z ^ N') ^ c) ^ n = 1 := by rw [← pow_mul z, key]; exact dvd_mul_right _ _
      exact this
  have hN'pos : N' ≠ 0 := by rintro rfl; simp at hN'; omega
  rw [h, Nat.card_zpowers, orderOf_pow_of_dvd hN'pos (by rw [hord, hN']; exact dvd_mul_left _ _),
    hord, hN', Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hN'pos)]

/-- In one cyclic factor, the `n`-th powers number `N / gcd(n, N)`. -/
theorem card_pows_cyclic (Z : Type*) [CommGroup Z] [Finite Z] [IsCyclic Z] (n : ℕ)
    (hn : 0 < n) : Nat.card (pows Z n) = Nat.card Z / n.gcd (Nat.card Z) := by
  apply Nat.eq_div_of_mul_eq_right (Nat.gcd_pos_of_pos_left _ hn).ne'
  rw [← card_tors_cyclic Z n hn, card_tors_mul_card_pows]

/-- Subgroups of the factors: the set `S` of products of elements of `B i ≤ Z i` is their internal
product, because expressions are unique already in `G`. -/
theorem sub_internal {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] {Z : ι → Subgroup G}
    (hZ : IsInternalProduct Z) (B : ∀ i, Subgroup (Z i)) (S : Subgroup G)
    (hS : ∀ a : ∀ i, Z i, hZ.equiv a ∈ S ↔ ∀ i, a i ∈ B i) :
    (∀ i, (B i).map (Z i).subtype ≤ S) ∧
    IsInternalProduct (fun i => ((B i).map (Z i).subtype).subgroupOf S) ∧
    Nat.card S = ∏ i, Nat.card (B i) := by
  classical
  have hle : ∀ i, (B i).map (Z i).subtype ≤ S := by
    rintro i _ ⟨b, hb, rfl⟩
    have h1 : hZ.equiv (Pi.mulSingle i b) = b :=
      Subgroup.noncommPiCoprod_mulSingle (hcomm := hZ.comm) i b
    change (b : G) ∈ S
    rw [← h1, hS]
    intro j
    by_cases hj : j = i
    · subst hj; rw [Pi.mulSingle_eq_same]; exact hb
    · rw [Pi.mulSingle_eq_of_ne hj]; exact one_mem _
  have hint : IsInternalProduct (fun i => ((B i).map (Z i).subtype).subgroupOf S) := by
    apply isInternalProduct_of_bijective
    have lift : ∀ (i) (x : ((B i).map (Z i).subtype).subgroupOf S), ∃ b : Z i, b ∈ B i ∧
        (b : G) = ((x : S) : G) := by
      rintro i ⟨x, hx⟩
      obtain ⟨b, hb, h⟩ := hx
      exact ⟨b, hb, h⟩
    constructor
    · intro a a' h
      choose b hb hb' using fun i => lift i (a i)
      choose b' _ hb'' using fun i => lift i (a' i)
      have h1 : hZ.equiv b = hZ.equiv b' := by
        rw [hZ.equiv_apply, hZ.equiv_apply]
        have := congrArg Subtype.val h
        simpa [hb', hb''] using this
      have h2 := hZ.equiv.injective h1
      funext i
      apply Subtype.ext
      apply Subtype.ext
      rw [← hb', ← hb'', h2]
    · intro g
      obtain ⟨a, ha⟩ := hZ.equiv.surjective (g : G)
      have h1 := (hS a).1 (ha ▸ g.2)
      refine ⟨fun i => ⟨⟨a i, hle i ⟨a i, h1 i, rfl⟩⟩, ⟨a i, h1 i, rfl⟩⟩, Subtype.ext ?_⟩
      rw [← ha, hZ.equiv_apply]
      simp
  refine ⟨hle, hint, ?_⟩
  rw [hint.card]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle i)).toEquiv,
    ← Nat.card_congr ((B i).equivMapOfInjective _ (Z i).subtype_injective).toEquiv]

theorem tors_mem {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] {Z : ι → Subgroup G}
    (hZ : IsInternalProduct Z) (n : ℕ) (a : ∀ i, Z i) :
    hZ.equiv a ∈ tors G n ↔ ∀ i, a i ∈ tors (Z i) n := by
  rw [mem_tors, ← map_pow, map_eq_one_iff _ hZ.equiv.injective, funext_iff]
  rfl

theorem pows_mem {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] {Z : ι → Subgroup G}
    (hZ : IsInternalProduct Z) (n : ℕ) (a : ∀ i, Z i) :
    hZ.equiv a ∈ pows G n ↔ ∀ i, a i ∈ pows (Z i) n := by
  constructor
  · rintro ⟨g, hg⟩ i
    obtain ⟨b, rfl⟩ := hZ.equiv.surjective g
    have h1 : hZ.equiv (b ^ n) = hZ.equiv a := by rw [map_pow]; exact hg
    exact ⟨b i, by rw [← hZ.equiv.injective h1]; rfl⟩
  · intro h
    choose b hb using h
    refine ⟨hZ.equiv b, ?_⟩
    change (hZ.equiv b) ^ n = _
    rw [← map_pow]
    exact congrArg _ (funext hb)

/-- `gcd(p ^ (k+1), q) = p ^ [p ^ (k+1) ∣ q] gcd(p ^ k, q)` for a prime power `q`. -/
theorem gcd_step (p : ℕ) (hp : p.Prime) (k q : ℕ) (hq : IsPrimePow q) :
    (p ^ (k + 1)).gcd q = p ^ (if p ^ (k + 1) ∣ q then 1 else 0) * (p ^ k).gcd q := by
  obtain ⟨l, f, hl, -, rfl⟩ := hq
  replace hl := hl.nat_prime
  by_cases hpl : p = l
  · subst hpl
    simp only [Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    have h1 : ∀ a b : ℕ, (p ^ a).gcd (p ^ b) = p ^ min a b := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
      · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]
    rw [h1, h1, ← pow_add]
    congr 1
    split_ifs with h <;> omega
  · have hc : ∀ a, (p ^ a).gcd (l ^ f) = 1 := fun a =>
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hl).2 hpl)
    have hnd : ¬ p ^ (k + 1) ∣ l ^ f := fun h => by
      have h1 := Nat.gcd_eq_left h
      rw [hc] at h1
      exact (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.one_lt).ne h1
    rw [hc, hc, ite_eq_right hnd, pow_zero, mul_one]

/-- Sizes of the killed subgroup. -/
theorem card_tors {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] {Z : ι → Subgroup G}
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i)) (hf : ∀ i, Finite (Z i)) (n : ℕ)
    (hn : 0 < n) : Nat.card (tors G n) = ∏ i, n.gcd (Nat.card (Z i)) := by
  rw [(sub_internal hZ (fun i => tors (Z i) n) (tors G n) (tors_mem hZ n)).2.2]
  exact Finset.prod_congr rfl fun i _ => card_tors_cyclic (Z i) n hn

/-- The quotient of consecutive counts. -/
theorem card_step {G : Type*} [CommGroup G] {ι : Type*} [Fintype ι] {Z : ι → Subgroup G}
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i)) (hf : ∀ i, Finite (Z i))
    (hq : ∀ i, IsPrimePow (Nat.card (Z i))) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.card (tors G (p ^ (k + 1))) =
      p ^ (Finset.univ.filter fun i => p ^ (k + 1) ∣ Nat.card (Z i)).card *
        Nat.card (tors G (p ^ k)) := by
  rw [card_tors hZ hc hf _ (pow_pos hp.pos _), card_tors hZ hc hf _ (pow_pos hp.pos _),
    Finset.prod_congr rfl fun i _ => gcd_step p hp k _ (hq i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.card_filter]

/-- Source: `grp.abelian.size-of-killed-subgroup.proof-count-in-each-factor`. -/
theorem sizeOfKilledSubgroup {G : Type*} [CommGroup G] {s : ℕ} (Z : Fin s → Subgroup G)
    (hZ : IsInternalProduct Z) (hc : ∀ i, IsCyclic (Z i)) (hf : ∀ i, Finite (Z i)) :
    (∀ n : ℕ, 0 < n →
      ((∀ i, (tors (Z i) n).map (Z i).subtype ≤ tors G n) ∧
        IsInternalProduct fun i => ((tors (Z i) n).map (Z i).subtype).subgroupOf (tors G n)) ∧
      ((∀ i, (pows (Z i) n).map (Z i).subtype ≤ pows G n) ∧
        IsInternalProduct fun i => ((pows (Z i) n).map (Z i).subtype).subgroupOf (pows G n)) ∧
      Nat.card (tors G n) = ∏ i, n.gcd (Nat.card (Z i)) ∧
      Nat.card (pows G n) = ∏ i, Nat.card (Z i) / n.gcd (Nat.card (Z i))) ∧
    ((∀ i, IsPrimePow (Nat.card (Z i))) → ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
      (Nat.card (tors G (p ^ k)) : ℚ) / Nat.card (tors G (p ^ (k - 1))) =
        (p : ℚ) ^ (Finset.univ.filter fun i => p ^ k ∣ Nat.card (Z i)).card) := by
  refine ⟨fun n hn => ?_, fun hq p hp k hk => ?_⟩
  · have ht := sub_internal hZ (fun i => tors (Z i) n) (tors G n) (tors_mem hZ n)
    have hp := sub_internal hZ (fun i => pows (Z i) n) (pows G n) (pows_mem hZ n)
    refine ⟨⟨ht.1, ht.2.1⟩, ⟨hp.1, hp.2.1⟩, card_tors hZ hc hf n hn, ?_⟩
    rw [hp.2.2]
    exact Finset.prod_congr rfl fun i _ => card_pows_cyclic (Z i) n hn
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have hfin : 0 < Nat.card (tors G (p ^ k)) := by
      rw [card_tors hZ hc hf _ (pow_pos hp.pos _)]
      exact Finset.prod_pos fun i _ => Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)
    rw [Nat.add_sub_cancel, card_step hZ hc hf hq p hp k, Nat.cast_mul, Nat.cast_pow,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hfin.ne')]

end Arche.Lessons.CertFour.AbDual.SizeOfKilledSubgroup
