import Mathlib

/-!
Certificates for solutions in the foundations cluster: the mixed sheet (24, 25) and the
exercises on the order of an element.
-/

namespace Arche.Lessons.Sol.L1.B24

universe u

/-! ### Mixed sheet 24 -/

theorem cyclic_of_fifteen (G : Type u) [Group G] (h : Nat.card G = 15) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h3 : Nat.card (Sylow 3 G) = 1 := by
    have h1 := card_sylow_modEq_one 3 G
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have h2 := P.card_dvd_index
    have hP : Nat.card (P : Subgroup G) = 3 := by
      rw [P.card_eq_multiplicity, h]
      have : Nat.factorization 15 3 = 1 := by
        rw [show (15:ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization, Nat.prime_three, Nat.prime_five]
      rw [this, pow_one]
    have hi : (P : Subgroup G).index = 5 := by
      have := (P : Subgroup G).card_mul_index
      rw [hP, h] at this; omega
    rw [hi] at h2
    rcases (Nat.dvd_prime Nat.prime_five).1 h2 with h4 | h4
    · exact h4
    · rw [h4] at h1; exact absurd h1 (by decide)
  have h5 : Nat.card (Sylow 5 G) = 1 := by
    have h1 := card_sylow_modEq_one 5 G
    obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
    have h2 := P.card_dvd_index
    have hP : Nat.card (P : Subgroup G) = 5 := by
      rw [P.card_eq_multiplicity, h]
      have : Nat.factorization 15 5 = 1 := by
        rw [show (15:ℕ) = 3 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num)]
        simp [Nat.Prime.factorization, Nat.prime_three, Nat.prime_five]
      rw [this, pow_one]
    have hi : (P : Subgroup G).index = 3 := by
      have := (P : Subgroup G).card_mul_index
      rw [hP, h] at this; omega
    rw [hi] at h2
    rcases (Nat.dvd_prime Nat.prime_three).1 h2 with h4 | h4
    · exact h4
    · rw [h4] at h1; exact absurd h1 (by decide)
  have s3 : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h3).1
  have s5 : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 h5).1
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 5 (by rw [h]; norm_num)
  have px : IsPGroup 3 (Subgroup.zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have py : IsPGroup 5 (Subgroup.zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  obtain ⟨P, hxP⟩ := px.exists_le_sylow
  obtain ⟨Q, hyQ⟩ := py.exists_le_sylow
  have nP : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
  have nQ : (Q : Subgroup G).Normal := Sylow.normal_of_subsingleton Q
  have dis : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    IsPGroup.disjoint_of_ne 3 5 (by norm_num) _ _ P.isPGroup Q.isPGroup
  have com : Commute x y := Subgroup.commute_of_normal_of_disjoint _ _ nP nQ dis x y
    (hxP (Subgroup.mem_zpowers x)) (hyQ (Subgroup.mem_zpowers y))
  have : orderOf (x * y) = 15 := by
    rw [com.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  exact isCyclic_of_orderOf_eq_card (x * y) (by rw [this, h])

theorem noncyclic_of_gcd (n : ℕ) (hn : 0 < n) (hg : 1 < Nat.gcd n n.totient) :
    ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ IsCyclic G := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hg)
  have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpt : p ∣ n.totient := hpd.trans (Nat.gcd_dvd_right _ _)
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.totient_eq_div_primeFactors_mul] at hpt
  rcases (hp.dvd_mul).1 hpt with h1 | h1
  · have hrad : ∏ q ∈ n.primeFactors, q ∣ n := Nat.prod_primeFactors_dvd n
    have hprad : p ∣ ∏ q ∈ n.primeFactors, q :=
      Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩)
    have hp2 : p * p ∣ n := by
      have := Nat.mul_dvd_mul h1 hprad
      rwa [Nat.div_mul_cancel hrad] at this
    have hm : p ∣ n / p := Nat.dvd_div_of_mul_dvd hp2
    have hm0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos).ne'
    have : NeZero (n / p) := ⟨hm0⟩
    refine ⟨Multiplicative (ZMod p × ZMod (n / p)), inferInstance, ?_, ?_⟩
    · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
        Nat.mul_div_cancel' hpn]
    · rw [isCyclic_multiplicative_iff]
      intro hc
      have := (AddGroup.isAddCyclic_prod_iff.1 hc).2.2
      rw [Nat.card_zmod, Nat.card_zmod] at this
      have h2 := Nat.dvd_gcd (dvd_refl p) hm
      rw [this.gcd_eq_one, Nat.dvd_one] at h2
      exact hp.one_lt.ne' h2
  · obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h1
    obtain ⟨hqp, hqn, -⟩ := Nat.mem_primeFactors.1 hq
    have : Fact q.Prime := ⟨hqp⟩
    have hne : p ≠ q := by
      rintro rfl
      have h2 : p ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hpq
      have := hp.two_le; omega
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod q)ˣ) p
      (by rwa [ZMod.card_units])
    let φ : Subgroup.zpowers u →* MulAut (Multiplicative (ZMod q)) :=
      (MulAutMultiplicative (ZMod q)).symm.toMonoidHom.comp
        ((DistribMulAction.toAddAut (ZMod q)ˣ (ZMod q)).comp (Subgroup.zpowers u).subtype)
    have hpqn : p * q ∣ n := (Nat.coprime_primes hp hqp).2 hne |>.mul_dvd_of_dvd_of_dvd hpn hqn
    have hm0 : n / (p * q) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hn hpqn) (Nat.mul_pos hp.pos hqp.pos)).ne'
    have : NeZero (n / (p * q)) := ⟨hm0⟩
    refine ⟨(Multiplicative (ZMod q) ⋊[φ] Subgroup.zpowers u) ×
      Multiplicative (ZMod (n / (p * q))), inferInstance, ?_, ?_⟩
    · rw [Nat.card_prod, SemidirectProduct.card, Nat.card_zpowers, hu,
        Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, Nat.card_zmod, Nat.mul_comm q p, Nat.mul_div_cancel' hpqn]
    · intro hc
      let _ := hc.commGroup
      have h2 := mul_comm
        ((SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod q)),
          1) : (Multiplicative (ZMod q) ⋊[φ] Subgroup.zpowers u) ×
            Multiplicative (ZMod (n / (p * q))))
        (SemidirectProduct.inr ⟨u, Subgroup.mem_zpowers u⟩, 1)
      have h3 : Multiplicative.ofAdd (1 : ZMod q) * φ 1 1
          = 1 * φ ⟨u, Subgroup.mem_zpowers u⟩ (Multiplicative.ofAdd (1 : ZMod q)) := by
        have := congrArg (fun z => z.1.left) h2
        simpa [SemidirectProduct.mul_left] using this
      rw [map_one (φ 1), mul_one, one_mul] at h3
      have h4 : (1 : ZMod q) = (u : ZMod q) * 1 := congrArg Multiplicative.toAdd h3
      rw [mul_one] at h4
      have : u = 1 := Units.ext h4.symm
      rw [this, orderOf_one] at hu
      exact hp.one_lt.ne hu

/-- x.grp.foundations.mixed-sheet.24.solution -/
theorem mixed_sheet_24 :
    (∀ n ∈ [1, 2, 3, 5, 7, 11, 13, 15], ∀ (G : Type u) [Group G], Nat.card G = n → IsCyclic G) ∧
    (∀ n ∈ [4, 6, 8, 9, 10, 12, 14],
      ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ IsCyclic G) ∧
    (∀ n ∈ List.range' 1 15, (Nat.gcd n n.totient = 1 ↔ n ∈ [1, 2, 3, 5, 7, 11, 13, 15])) ∧
    (∀ n : ℕ, 0 < n → 1 < Nat.gcd n n.totient →
      ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ IsCyclic G) := by
  have hg : ∀ n ∈ List.range' 1 15,
      (Nat.gcd n n.totient = 1 ↔ n ∈ [1, 2, 3, 5, 7, 11, 13, 15]) := by decide
  refine ⟨?_, ?_, hg, fun n hn h => noncyclic_of_gcd n hn h⟩
  · intro n hn G _ h
    have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → IsCyclic G := by
      intro p hp hc
      have : Fact p.Prime := ⟨hp⟩
      exact isCyclic_of_prime_card hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
      infer_instance
    · exact prime _ (by norm_num) h
    · exact prime _ (by norm_num) h
    · exact prime _ (by norm_num) h
    · exact prime _ (by norm_num) h
    · exact prime _ (by norm_num) h
    · exact prime _ (by norm_num) h
    · exact cyclic_of_fifteen G h
  · have key : ∀ n ∈ [4, 6, 8, 9, 10, 12, 14], 0 < n ∧ 1 < Nat.gcd n n.totient := by decide
    intro n hn
    exact noncyclic_of_gcd n (key n hn).1 (key n hn).2

/-! ### Mixed sheet 25 -/

def Listed (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)

theorem neg_one_ne_one (a : ℕ) (ha : 3 ≤ a) : (-1 : ZMod a) ≠ 1 := by
  have : Fact (2 < a) := ⟨by omega⟩
  exact ZMod.neg_one_ne_one

theorem extra_root (n : ℕ) (hn : 3 ≤ n) (h : ¬ Listed n) :
    ∃ t : ZMod n, t * t = 1 ∧ t ≠ 1 ∧ t ≠ -1 := by
  by_cases hodd : ∃ p, p.Prime ∧ Odd p ∧ p ∣ n
  · obtain ⟨p, hp, hpo, hpn⟩ := hodd
    have hn0 : n ≠ 0 := by omega
    have hk : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn0 hpn
    obtain ⟨a, b, ha, hab, hcop⟩ : ∃ a b : ℕ, a = p ^ n.factorization p ∧ a * b = n ∧
        Nat.Coprime a b :=
      ⟨_, _, rfl, Nat.ordProj_mul_ordCompl_eq_self n p, (Nat.coprime_ordCompl hp hn0).pow_left _⟩
    have ha3 : 3 ≤ a := by
      have h3 : 3 ≤ p := by
        rcases hpo with ⟨m, hm⟩; have := hp.two_le; omega
      calc 3 ≤ p := h3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ a := ha ▸ Nat.pow_le_pow_right hp.pos hk
    have hb3 : 3 ≤ b := by
      by_contra hc
      have hb0 : b ≠ 0 := by rintro h0; rw [h0, mul_zero] at hab; exact hn0 hab.symm
      apply h
      refine Or.inr (Or.inr (Or.inr ⟨p, n.factorization p, hp, hpo, hk, ?_⟩))
      rcases (show b = 1 ∨ b = 2 by omega) with h1 | h1
      · left; rw [← ha, ← hab, h1, mul_one]
      · right; rw [← ha, ← hab, h1, mul_comm]
    subst hab
    let e := ZMod.chineseRemainder hcop
    refine ⟨e.symm (1, -1), ?_, ?_, ?_⟩
    · apply e.injective; simp [Prod.ext_iff]
    · intro hc
      have := congrArg e hc
      simp [Prod.ext_iff] at this
      exact neg_one_ne_one b hb3 this
    · intro hc
      have := congrArg e hc
      simp [Prod.ext_iff] at this
      exact neg_one_ne_one a ha3 this.symm
  · have h2 : ∀ {d}, d.Prime → d ∣ n → d = 2 := by
      intro d hd hdn
      rcases hd.eq_two_or_odd' with h2 | h2
      · exact h2
      · exact absurd ⟨d, hd, h2, hdn⟩ hodd
    obtain ⟨k, hk⟩ : ∃ k, n = 2 ^ k :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (p := 2) (by omega) h2⟩
    have hk3 : 3 ≤ k := by
      by_contra hc
      interval_cases k
      · omega
      · omega
      · exact h (Or.inr (Or.inr (Or.inl hk)))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have hA : 4 ≤ 2 ^ (j + 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hn2 : n = 2 * 2 ^ (j + 2) := by rw [hk, ← pow_succ']
    have lt : ∀ m, 0 < m → m < n → (m : ZMod n) ≠ 0 := by
      intro m hm hmn h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact absurd (Nat.le_of_dvd hm h0) (by omega)
    refine ⟨((2 ^ (j + 2) + 1 : ℕ) : ZMod n), ?_, ?_, ?_⟩
    · have : (2 ^ (j + 2) + 1) * (2 ^ (j + 2) + 1) = 1 + n * (2 ^ (j + 1) + 1) := by
        rw [hn2]; ring
      rw [← Nat.cast_mul, this]
      push_cast [ZMod.natCast_self]
      ring
    · intro hc
      apply lt (2 ^ (j + 2)) (by positivity) (by omega)
      push_cast at hc ⊢
      linear_combination hc
    · intro hc
      apply lt (2 ^ (j + 2) + 2) (by positivity) (by omega)
      push_cast at hc ⊢
      linear_combination hc

theorem prod_eq_prod_roots {M : Type*} [CommGroup M] [Fintype M] [DecidableEq M] :
    ∏ x : M, x = ∏ x ∈ Finset.univ.filter (fun x : M => x * x = 1), x := by
  have h : ∏ x ∈ Finset.univ.filter (fun x : M => ¬ x * x = 1), x = 1 := by
    refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro a _; exact mul_inv_cancel a
    · intro a ha _ hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      apply ha
      nth_rewrite 1 [← hc]
      exact inv_mul_cancel a
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rwa [← mul_inv, inv_eq_one]
    · intro a _; exact inv_inv a
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : M => x * x = 1), h, mul_one]

theorem prod_roots_mul {M : Type*} [CommGroup M] [DecidableEq M] (t : M) (ht : t * t = 1)
    (ht1 : t ≠ 1) (S : Finset M) (hS : ∀ x ∈ S, x * x = 1) (hcl : ∀ x ∈ S, t * x ∈ S) :
    ∃ m : ℕ, S.card = 2 * m ∧ ∏ x ∈ S, x = t ^ m := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp at hn; omega, by simp⟩
    have hta : t * a ≠ a := fun h => ht1 (mul_right_cancel (h.trans (one_mul a).symm))
    have htamem : t * a ∈ S.erase a := Finset.mem_erase.2 ⟨hta, hcl a ha⟩
    have htt : ∀ x : M, t * (t * x) = x := fun x => by rw [← mul_assoc, ht, one_mul]
    set T := (S.erase a).erase (t * a) with hT
    have hcard : T.card + 2 = S.card := by
      have h1 := Finset.card_erase_add_one htamem
      have h2 := Finset.card_erase_add_one ha
      rw [hT]; omega
    obtain ⟨m, hm, hp⟩ := ih T.card (by omega) T
      (fun x hx => hS x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      (fun x hx => by
        simp only [hT, Finset.mem_erase] at hx ⊢
        obtain ⟨h1, h2, h3⟩ := hx
        refine ⟨fun h => h2 (mul_left_cancel h), fun h => h1 ?_, hcl x h3⟩
        rw [← h, htt]) rfl
    refine ⟨m + 1, by omega, ?_⟩
    have haa : a * (t * a) = t := by
      rw [mul_left_comm, hS a ha, mul_one]
    rw [← Finset.mul_prod_erase S _ ha, ← Finset.mul_prod_erase _ _ htamem, ← hT, hp,
      ← mul_assoc, haa, pow_succ']

theorem w_neg (n : ℕ) [NeZero n] (h : Listed n) : ∏ x : (ZMod n)ˣ, x = -1 := by
  have hcyc : IsCyclic (ZMod n)ˣ := by
    rw [ZMod.isCyclic_units_iff]
    rcases h with h | h | h | ⟨p, k, hp, ho, hk, h | h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, k, hp, ho, hk, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, k, hp, ho, hk, Or.inr h⟩)))
  by_cases h3 : 3 ≤ n
  swap
  · have : n = 1 ∨ n = 2 := by have := NeZero.ne n; omega
    have hs : Subsingleton (ZMod n)ˣ := by
      rcases this with rfl | rfl <;> infer_instance
    exact Subsingleton.elim _ _
  have hne : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro hc
    exact neg_one_ne_one n h3 (by simpa using congrArg Units.val hc)
  have hS : Finset.univ.filter (fun x : (ZMod n)ˣ => x * x = 1) = {1, -1} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · rw [Finset.card_pair hne.symm]
      have := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) (by norm_num)
      simpa [pow_two] using this
  rw [prod_eq_prod_roots, hS, Finset.prod_pair hne.symm, one_mul]

theorem w_one (n : ℕ) [NeZero n] (hn : 1 ≤ n) (h : ¬ Listed n) : ∏ x : (ZMod n)ˣ, x = 1 := by
  have h3 : 3 ≤ n := by
    by_contra hc
    have : n = 1 ∨ n = 2 := by omega
    rcases this with h1 | h1
    · exact h (Or.inl h1)
    · exact h (Or.inr (Or.inl h1))
  obtain ⟨t, htt, ht1, htm⟩ := extra_root n h3 h
  let s : (ZMod n)ˣ := ⟨t, t, htt, htt⟩
  have hs : s * s = 1 := Units.ext htt
  have hs1 : s ≠ 1 := fun hc => ht1 (congrArg Units.val hc)
  have hsm : s ≠ -1 := fun hc => htm (by simpa [s] using congrArg Units.val hc)
  have hm1 : (-1 : (ZMod n)ˣ) ≠ 1 := by
    intro hc
    exact neg_one_ne_one n h3 (by simpa using congrArg Units.val hc)
  set S := Finset.univ.filter (fun x : (ZMod n)ˣ => x * x = 1) with hSdef
  have mem : ∀ x : (ZMod n)ˣ, x ∈ S ↔ x * x = 1 := fun x => by simp [hSdef]
  have closed : ∀ r : (ZMod n)ˣ, r * r = 1 → ∀ x ∈ S, r * x ∈ S := by
    intro r hr x hx
    rw [mem] at hx ⊢
    rw [mul_mul_mul_comm, hr, hx, one_mul]
  have hm1' : (-1 : (ZMod n)ˣ) * -1 = 1 := by simp
  obtain ⟨m, hm, hp⟩ := prod_roots_mul s hs hs1 S (fun x hx => (mem x).1 hx) (closed s hs)
  obtain ⟨m', hm', hp'⟩ := prod_roots_mul (-1) hm1' hm1 S (fun x hx => (mem x).1 hx)
    (closed _ hm1')
  have : m' = m := by omega
  subst this
  rw [prod_eq_prod_roots, ← hSdef]
  rcases Nat.even_or_odd m' with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hp, hj, ← two_mul, pow_mul, pow_two, hs, one_pow]
  · have h1 : s ^ m' = s := by rw [hj, pow_succ, pow_mul, pow_two, hs, one_pow, one_mul]
    have h2 : (-1 : (ZMod n)ˣ) ^ m' = -1 := Odd.neg_one_pow ⟨j, hj⟩
    exact absurd (h1.symm.trans (hp.symm.trans (hp'.trans h2))) hsm

/-- x.grp.foundations.mixed-sheet.25.solution -/
theorem mixed_sheet_25 (n : ℕ) [NeZero n] (hn : 1 ≤ n) :
    ((n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)) →
      ∏ x : (ZMod n)ˣ, x = -1) ∧
    (¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k)) →
      ∏ x : (ZMod n)ˣ, x = 1) :=
  ⟨w_neg n, w_one n hn⟩

/-! ### Order of an element -/

/-- x.grp.foundations.order-of-element.01.solution -/
theorem order_01 (G : Type u) [Group G] :
    (∀ g : G, orderOf g = 30 → orderOf (g ^ 12) = 5 ∧ orderOf (g ^ 25) = 6 ∧
      orderOf (g ^ 7) = 30 ∧ orderOf (g ^ (-18 : ℤ)) = 5 ∧ orderOf (g ^ 30) = 1) ∧
    (∀ h : G, orderOf h = 18 → ∀ k : ℕ, k ≤ 17 →
      (orderOf (h ^ k) = 6 ↔ k = 3 ∨ k = 15) ∧
      (orderOf (h ^ k) = 18 ↔ k = 1 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 ∨ k = 17)) := by
  have key : ∀ (g : G) (N k : ℕ), orderOf g = N → 0 < N → orderOf (g ^ k) = N / Nat.gcd N k := by
    intro g N k h h0
    have : IsOfFinOrder g := orderOf_pos_iff.1 (h ▸ h0)
    rw [this.orderOf_pow, h]
  refine ⟨fun g h => ?_, fun g h k hk => ?_⟩
  · have e : g ^ (-18 : ℤ) = (g ^ 18)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [e, orderOf_inv, key g 30 12 h (by norm_num), key g 30 25 h (by norm_num),
      key g 30 7 h (by norm_num), key g 30 18 h (by norm_num), key g 30 30 h (by norm_num)]
    decide
  · rw [key g 18 k h (by norm_num)]
    interval_cases k <;> decide

/-- x.grp.foundations.order-of-element.02.solution -/
theorem order_02 :
    ((12 : ℕ) • (6 : ZMod 12) = 0 ∧ addOrderOf (6 : ZMod 12) = 2) ∧
    (∀ (G : Type u) [Group G] (g : G), g ^ 12 = 1 → g ^ 18 = 1 → g ^ 6 = 1) ∧
    (∀ (G : Type u) [Group G] (g : G), g ^ 4 ≠ 1 → g ^ 8 = 1 → orderOf g = 8) ∧
    ((6 : ℕ) • (3 : ZMod 12) ≠ 0 ∧ (12 : ℕ) • (3 : ZMod 12) = 0 ∧
      addOrderOf (3 : ZMod 12) = 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨by decide, addOrderOf_eq_prime (by decide) (by decide)⟩, ?_, ?_,
    by decide, by decide, ?_⟩
  · intro G _ g h1 h2
    have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
    exact orderOf_dvd_iff_pow_eq_one.1 this
  · intro G _ g h1 h2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 2) h1 h2
  · exact addOrderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

/-- x.grp.foundations.order-of-element.05.solution -/
theorem order_05 (G : Type u) [Group G] (a b : G) :
    (∀ k : ℕ, 1 ≤ k →
      (a * b) ^ k = a * (b * a) ^ (k - 1) * b ∧
      a⁻¹ * (a * b) ^ k * a = (b * a) ^ k ∧
      ((a * b) ^ k = 1 → (b * a) ^ (k - 1) = a⁻¹ * b⁻¹ ∧
        (b * a) ^ k = (b * a) ^ (k - 1) * (b * a) ∧
        (b * a) ^ (k - 1) * (b * a) = a⁻¹ * b⁻¹ * b * a ∧
        a⁻¹ * b⁻¹ * b * a = 1)) ∧
    orderOf (a * b) = orderOf (b * a) := by
  have conj : ∀ k : ℕ, a⁻¹ * (a * b) ^ k * a = (b * a) ^ k := by
    intro k
    have h := conj_pow (i := k) (a := a⁻¹) (b := a * b)
    rw [inv_inv] at h
    rw [← h]
    congr 1
    group
  have first : ∀ k : ℕ, 1 ≤ k → (a * b) ^ k = a * (b * a) ^ (k - 1) * b := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have : (a * b) ^ j * a = a * (b * a) ^ j := by
      rw [← conj j]; group
    rw [pow_succ, ← mul_assoc, this]
  refine ⟨fun k hk => ⟨first k hk, conj k, fun h => ?_⟩, ?_⟩
  · have h2 : (b * a) ^ (k - 1) = a⁻¹ * b⁻¹ := by
      rw [first k hk] at h
      have := congrArg (fun z => a⁻¹ * z * b⁻¹) h
      simpa [mul_assoc] using this
    refine ⟨h2, ?_, by rw [h2]; group, by group⟩
    rw [← pow_succ, Nat.sub_add_cancel hk]
  · rw [orderOf_eq_orderOf_iff]
    intro n
    rw [← conj n]
    constructor
    · intro h; rw [h]; group
    · intro h
      have := congrArg (fun z => a * z * a⁻¹) h
      simpa [mul_assoc] using this

/-- x.grp.foundations.order-of-element.06.solution -/
theorem order_06 (G : Type u) [Group G] (g : G) (m n : ℤ) (_h0 : ¬ (m = 0 ∧ n = 0))
    (hm : g ^ m = 1) (hn : g ^ n = 1) : g ^ Int.gcd m n = 1 := by
  rw [← zpow_natCast, Int.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, hm, hn, one_zpow,
    one_zpow, one_mul]

/-- x.grp.foundations.order-of-element.08.solution -/
theorem order_08 (G : Type u) [Group G] (a : G) :
    (∀ r s : ℕ, 0 < r → 0 < s → orderOf a = r * s → orderOf (a ^ r) = s) ∧
    (orderOf a = 4 → orderOf (a ^ 2) = 2 ∧
      ¬ ∃ i j : ℤ, orderOf (a ^ i) = 2 ∧ orderOf (a ^ j) = 2 ∧ a = a ^ i * a ^ j) ∧
    (orderOf a = 12 → ∀ d : ℕ, 0 < d → d ∣ 12 → orderOf (a ^ (12 / d)) = d) := by
  have main : ∀ r s : ℕ, 0 < r → 0 < s → orderOf a = r * s → orderOf (a ^ r) = s := by
    intro r s hr hs h
    rw [orderOf_pow_of_dvd hr.ne' (h ▸ dvd_mul_right r s), h, Nat.mul_div_cancel_left s hr]
  refine ⟨main, fun h => ⟨main 2 2 (by norm_num) (by norm_num) h, ?_⟩, fun h d hd hdd => ?_⟩
  · rintro ⟨i, j, hi, hj, hij⟩
    have c : Commute (a ^ i) (a ^ j) := Commute.zpow_zpow_self a i j
    have h2 : a ^ 2 = 1 := by
      conv_lhs => rw [hij]
      rw [c.mul_pow, ← hi, pow_orderOf_eq_one, hi, ← hj, pow_orderOf_eq_one, one_mul]
    have := orderOf_dvd_of_pow_eq_one h2
    rw [h] at this
    exact absurd this (by decide)
  · exact main (12 / d) d (Nat.div_pos (Nat.le_of_dvd (by norm_num) hdd) hd) hd
      (by rw [h, Nat.div_mul_cancel hdd])

/-- x.grp.foundations.order-of-element.09.solution -/
theorem order_09 :
    (∀ (G : Type u) [Group G] [Finite G],
      (1 : G) ^ 3 = 1 ∧
      (∀ x : G, x ^ 3 = 1 → (x⁻¹) ^ 3 = 1) ∧
      (∀ x : G, x ^ 3 = 1 → (x = x⁻¹ ↔ x = 1)) ∧
      Even (Nat.card {x : G // x ^ 3 = 1 ∧ x ≠ 1}) ∧
      Odd (Nat.card {x : G // x ^ 3 = 1})) ∧
    (Nat.card {x : Equiv.Perm (Fin 4) // x ^ 3 = 1} = 9 ∧
      Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ ¬ 9 ∣ 24 ∧
      orderOf (1 : Equiv.Perm (Fin 4)) = 1) := by
  refine ⟨fun G _ _ => ?_, ?_, ?_, by decide, orderOf_one⟩
  swap
  · rw [Nat.card_eq_fintype_card]; decide
  swap
  · rw [Nat.card_eq_fintype_card]; decide
  classical
  have := Fintype.ofFinite G
  have inv : ∀ x : G, x ^ 3 = 1 → (x⁻¹) ^ 3 = 1 := fun x h => by rw [inv_pow, h, inv_one]
  have fix : ∀ x : G, x ^ 3 = 1 → (x = x⁻¹ ↔ x = 1) := by
    intro x h
    refine ⟨fun hx => ?_, fun hx => by rw [hx, inv_one]⟩
    have h2 : x ^ 2 = 1 := by
      rw [pow_two]; nth_rewrite 2 [hx]; exact mul_inv_cancel x
    rw [pow_succ, h2, one_mul] at h
    exact h
  set T := Finset.univ.filter (fun x : G => x ^ 3 = 1 ∧ x ≠ 1) with hT
  have ev : Even T.card := by
    have h0 : ∑ _x ∈ T, (1 : ZMod 2) = 0 := by
      refine Finset.sum_involution (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
      · intro _ _; decide
      · intro x hx _ hc
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2 ((fix x hx.1).1 hc.symm)
      · intro x hx
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨inv x hx.1, by simpa using hx.2⟩
      · intro x _; exact inv_inv x
    rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at h0
    exact h0
  have c1 : Nat.card {x : G // x ^ 3 = 1 ∧ x ≠ 1} = T.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have c2 : Nat.card {x : G // x ^ 3 = 1} = T.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : T = (Finset.univ.filter (fun x : G => x ^ 3 = 1)).erase 1 := by
      ext x; simp [hT, and_comm]
    rw [this, Finset.card_erase_add_one (by simp)]
  refine ⟨one_pow 3, inv, fix, c1 ▸ ev, c2 ▸ ev.add_one⟩

theorem conj_iterate {G : Type*} [Group G] (a b : G) (k : ℕ) (h : a * b * a⁻¹ = b ^ k) :
    ∀ m : ℕ, a ^ m * b * (a ^ m)⁻¹ = b ^ (k ^ m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have : a ^ (m + 1) * b * (a ^ (m + 1))⁻¹ = a * (a ^ m * b * (a ^ m)⁻¹) * a⁻¹ := by
      rw [pow_succ']; group
    rw [this, ih, ← conj_pow, h, ← pow_mul, pow_succ]
    rw [mul_comm]

/-- x.grp.foundations.order-of-element.10.solution -/
theorem order_10 :
    (∀ (G : Type u) [Group G],
      ¬ ∃ a b : G, orderOf a = 3 ∧ orderOf b = 7 ∧ a * b * a⁻¹ = b ^ 3) ∧
    (∃ a b : Equiv.Perm (ZMod 7), (∀ x, a x = 4 * x) ∧ (∀ x, b x = x + 1) ∧
      orderOf a = 3 ∧ orderOf b = 7 ∧ a * b * a⁻¹ = b ^ 4) ∧
    (∀ (G : Type u) [Group G],
      ¬ ∃ a b : G, orderOf a = 2 ∧ orderOf b = 5 ∧ a * b * a⁻¹ = b ^ 2) ∧
    (orderOf (DihedralGroup.sr 0 : DihedralGroup 5) = 2 ∧
      orderOf (DihedralGroup.r 1 : DihedralGroup 5) = 5 ∧
      (DihedralGroup.sr 0 : DihedralGroup 5) * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹
        = DihedralGroup.r 1 ^ 4) := by
  have no : ∀ (G : Type u) [Group G] (p q k : ℕ), ¬ k ^ p ≡ 1 [MOD q] →
      ¬ ∃ a b : G, orderOf a = p ∧ orderOf b = q ∧ a * b * a⁻¹ = b ^ k := by
    rintro G _ p q k hk ⟨a, b, ha, hb, h⟩
    have h1 := conj_iterate a b k h p
    rw [← ha, pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h1
    have h2 : b ^ (k ^ p) = b ^ 1 := by rw [pow_one, ← ha]; exact h1.symm
    rw [pow_eq_pow_iff_modEq, hb] at h2
    exact hk h2
  refine ⟨fun G _ => no G 3 7 3 (by decide), ?_, fun G _ => no G 2 5 2 (by decide), ?_⟩
  · let a : Equiv.Perm (ZMod 7) :=
      ⟨fun x => 4 * x, fun x => 2 * x, by unfold Function.LeftInverse; decide,
        by unfold Function.RightInverse Function.LeftInverse; decide⟩
    let b : Equiv.Perm (ZMod 7) := Equiv.addRight 1
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    refine ⟨a, b, fun _ => rfl, fun _ => rfl, orderOf_eq_prime ?_ ?_,
      orderOf_eq_prime ?_ ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
    · decide
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨orderOf_eq_prime (by decide) (by decide), DihedralGroup.orderOf_r_one, by decide⟩

/-- x.grp.foundations.order-of-element.11.solution -/
theorem order_11 :
    (∀ (G : Type u) [Group G] (t : G), orderOf t = 2 → (∀ s : G, orderOf s = 2 → s = t) →
      ∀ x : G, x * t = t * x) ∧
    (∀ x : ℝˣ, orderOf x = 2 ↔ x = -1) ∧
    (∀ x : QuaternionGroup 2, orderOf x = 2 ↔ x = QuaternionGroup.a 2) ∧
    (∀ n : ℕ, 0 < n → Even n → ∀ x : ZMod n, addOrderOf x = 2 ↔ x = ((n / 2 : ℕ) : ZMod n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ t ht huniq x
    have h : orderOf (x * t * x⁻¹) = 2 := by
      have := orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective t
      simpa [ht] using this
    have := huniq _ h
    calc x * t = x * t * x⁻¹ * x := by group
      _ = t * x := by rw [this]
  · intro x
    rw [orderOf_eq_prime_iff]
    have m1 : (-1 : ℝˣ) ≠ 1 := by
      intro h
      have := congrArg Units.val h
      norm_num at this
    constructor
    · rintro ⟨h2, h1⟩
      have h3 : (x : ℝ) ^ 2 = 1 := by
        have := congrArg Units.val h2
        simpa using this
      rcases sq_eq_one_iff.1 h3 with h4 | h4
      · exact absurd (Units.ext h4) h1
      · exact Units.ext (by simpa using h4)
    · rintro rfl
      exact ⟨by simp, m1⟩
  · intro x
    rw [orderOf_eq_prime_iff]
    revert x
    decide
  · intro n hn he x
    have : NeZero n := ⟨hn.ne'⟩
    obtain ⟨m, hm⟩ := he
    have hm2 : n / 2 = m := by omega
    rw [hm2, addOrderOf_eq_prime_iff]
    constructor
    · rintro ⟨h2, h0⟩
      have hx : ((2 * x.val : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, ← h2, two_nsmul, two_mul]
      rw [ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨c, hc⟩ := hx
      have hv := ZMod.val_lt x
      have hv0 : x.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero x).1 h)
      have hc2 : c < 2 := by
        by_contra h
        have : n * 2 ≤ n * c := Nat.mul_le_mul_left n (by omega)
        omega
      have hc1 : c = 1 := by
        rcases (show c = 0 ∨ c = 1 by omega) with h | h
        · subst h; omega
        · exact h
      subst hc1
      have : x.val = m := by omega
      rw [← this, ZMod.natCast_zmod_val]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [two_nsmul, ← Nat.cast_add, ← hm, ZMod.natCast_self]
      · intro h
        rw [ZMod.natCast_eq_zero_iff] at h
        have := Nat.le_of_dvd (by omega) h
        omega

theorem part_b (n : ℕ) (hn : 0 < n) :
    ∃ H : Subgroup ℂˣ,
      (∀ x : ℂˣ, x ∈ H ↔ ∃ j < n, ∃ k : ℤ,
        (x : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j * 2 ^ k) ∧
      Infinite H ∧
      (∀ x : H, IsOfFinOrder x ↔
        ∃ j < n, ((x : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j) ∧
      Nat.card {x : H // IsOfFinOrder x} = n := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I / n) with hz
  have prim : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  set ζ : ℂˣ := Units.mk0 z (Complex.exp_ne_zero _) with hζ
  set τ : ℂˣ := Units.mk0 2 two_ne_zero with hτ
  have hζn : ζ ^ n = 1 := Units.ext (by simpa [hζ] using prim.pow_eq_one)
  have hord : orderOf ζ = n := by
    rw [← orderOf_units]; exact prim.eq_orderOf.symm
  have hfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (hord.symm ▸ hn)
  have nz : ‖(ζ : ℂ)‖ = 1 := by
    simpa [hζ] using prim.norm'_eq_one hn.ne'
  have nval : ∀ (j : ℕ) (k : ℤ), ‖((ζ ^ j * τ ^ k : ℂˣ) : ℂ)‖ = (2 : ℝ) ^ k := by
    intro j k
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_pow,
      norm_zpow, nz, one_pow, one_mul]
    simp [hτ]
  have two1 : ∀ k : ℤ, (2 : ℝ) ^ k = 1 → k = 0 := by
    intro k hk
    exact zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) (hk.trans (zpow_zero _).symm)
  set H := Subgroup.closure ({ζ, τ} : Set ℂˣ) with hH
  have hζH : ζ ∈ H := Subgroup.subset_closure (by simp)
  have hτH : τ ∈ H := Subgroup.subset_closure (by simp)
  have form : ∀ x ∈ H, ∃ j < n, ∃ k : ℤ, x = ζ ^ j * τ ^ k := by
    intro x hx
    rw [hH, Subgroup.mem_closure_pair] at hx
    obtain ⟨m, k, h⟩ := hx
    have h0 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have h1 : m % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨(m % (n : ℤ)).toNat, by omega, k, ?_⟩
    rw [← h]
    congr 1
    rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← hord, zpow_mod_orderOf]
  have finiff : ∀ x : H, IsOfFinOrder x ↔ ∃ j : Fin n, (x : ℂˣ) = ζ ^ (j : ℕ) := by
    intro x
    rw [← Submonoid.isOfFinOrder_coe]
    constructor
    · intro h
      obtain ⟨j, hj, k, hx⟩ := form x x.2
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      have hk : k = 0 := by
        have := congrArg (fun w : ℂˣ => ‖(w : ℂ)‖) hm1
        simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
        rw [hx, nval] at this
        rw [← zpow_natCast, ← zpow_mul] at this
        have := two1 _ this
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · omega
      exact ⟨⟨j, hj⟩, by rw [hx, hk, zpow_zero, mul_one]⟩
    · rintro ⟨j, hj⟩
      rw [hj]; exact hfin.pow
  have cast : ∀ (j : ℕ) (k : ℤ), ((ζ ^ j * τ ^ k : ℂˣ) : ℂ) = z ^ j * 2 ^ k := by
    intro j k
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hζ, hτ,
      Units.val_mk0, Units.val_mk0]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j, hj, k, h⟩ := form x hx
      exact ⟨j, hj, k, by rw [h, cast]⟩
    · rintro ⟨j, _, k, h⟩
      have : x = ζ ^ j * τ ^ k := Units.ext (by rw [h, cast])
      rw [this]
      exact H.mul_mem (H.pow_mem hζH _) (H.zpow_mem hτH _)
  · refine Infinite.of_injective (fun k : ℤ => (⟨τ ^ k, H.zpow_mem hτH k⟩ : H)) ?_
    intro k l h
    have h' : τ ^ k = τ ^ l := congrArg Subtype.val h
    have h1 := nval 0 k
    have h2 := nval 0 l
    rw [h'] at h1
    exact zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num) (h1.symm.trans h2)
  · intro x
    rw [finiff]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, j.2, by rw [hj, Units.val_pow_eq_pow_val, hζ, Units.val_mk0]⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨⟨j, hj⟩, Units.ext (by rw [h, Units.val_pow_eq_pow_val, hζ, Units.val_mk0])⟩
  · let f : Fin n → {x : H // IsOfFinOrder x} := fun j =>
      ⟨⟨ζ ^ (j : ℕ), H.pow_mem hζH _⟩, (finiff _).2 ⟨j, rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · intro i j h
        have h' : ζ ^ (i : ℕ) = ζ ^ (j : ℕ) := congrArg (fun y => (y.1 : ℂˣ)) h
        exact Fin.ext (pow_injOn_Iio_orderOf (by rw [hord]; exact i.2)
          (by rw [hord]; exact j.2) h')
      · rintro ⟨x, hx⟩
        obtain ⟨j, hj⟩ := (finiff x).1 hx
        exact ⟨j, Subtype.ext (Subtype.ext hj.symm)⟩
    rw [← Nat.card_eq_of_bijective f bij, Nat.card_fin]

/-- x.grp.foundations.order-of-element.13.solution -/
theorem order_13 :
    (∃ U : Subgroup ℂˣ, (∀ z : ℂˣ, z ∈ U ↔ ∃ m : ℕ, 0 < m ∧ z ^ m = 1) ∧
      Infinite U ∧ (∀ x : U, IsOfFinOrder x) ∧
      ∀ n : ℕ, 0 < n → ∃ x : U, ((x : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ∧ orderOf x = n) ∧
    (∀ n : ℕ, 0 < n →
      ∃ H : Subgroup ℂˣ,
        (∀ x : ℂˣ, x ∈ H ↔ ∃ j < n, ∃ k : ℤ,
          (x : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j * 2 ^ k) ∧
        Infinite H ∧
        (∀ x : H, IsOfFinOrder x ↔
          ∃ j < n, ((x : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ^ j) ∧
        Nat.card {x : H // IsOfFinOrder x} = n) := by
  refine ⟨?_, part_b⟩
  have ex : ∀ n : ℕ, 0 < n → ∃ x : CommGroup.torsion ℂˣ,
      ((x : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / n) ∧ orderOf x = n := by
    intro n hn
    have prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n hn.ne'
    set ζ : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / n)) with hζ
    have hord : orderOf ζ = n := by
      rw [← orderOf_units]; exact prim.eq_orderOf.symm
    have hfin : IsOfFinOrder ζ := orderOf_pos_iff.1 (hord.symm ▸ hn)
    exact ⟨⟨ζ, hfin⟩, rfl, by rw [← Subgroup.orderOf_coe]; exact hord⟩
  refine ⟨CommGroup.torsion ℂˣ, fun z => ?_, ?_, ?_, ex⟩
  · change IsOfFinOrder z ↔ _
    exact isOfFinOrder_iff_pow_eq_one
  · rw [← not_finite_iff_infinite]
    intro h
    obtain ⟨x, _, hx⟩ := ex (Nat.card (CommGroup.torsion ℂˣ) + 1) (Nat.succ_pos _)
    have := orderOf_le_card (x := x)
    omega
  · intro x
    exact Submonoid.isOfFinOrder_coe.1 x.2

/-- x.grp.foundations.order-of-element.14.solution -/
theorem order_14 :
    (∀ (G : Type u) [Group G] [Finite G],
      (Odd (Nat.card G) ↔ Function.Bijective (fun x : G => x ^ 2)) ∧
      (Odd (Nat.card G) → ∀ z : G, (z ^ ((orderOf z + 1) / 2)) ^ 2 = z)) ∧
    ¬ Function.Injective (fun x : Equiv.Perm (Fin 3) => x ^ 2) := by
  have ns : ¬ Function.Injective (fun x : Equiv.Perm (Fin 3) => x ^ 2) := by
    intro h
    have h1 : (Equiv.swap (0 : Fin 3) 1) ^ 2 = (1 : Equiv.Perm (Fin 3)) ^ 2 := by decide
    exact absurd (h h1) (by decide)
  refine ⟨fun G _ _ => ?_, ns⟩
  have root : Odd (Nat.card G) → ∀ z : G, (z ^ ((orderOf z + 1) / 2)) ^ 2 = z := by
    intro h z
    have ho : Odd (orderOf z) := h.of_dvd_nat (orderOf_dvd_natCard z)
    obtain ⟨k, hk⟩ := ho
    rw [← pow_mul, show (orderOf z + 1) / 2 * 2 = orderOf z + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, root⟩
  · exact Finite.surjective_iff_bijective.1 fun z => ⟨_, root h z⟩
  · rw [← Nat.not_even_iff_odd]
    intro he
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 he.two_dvd
    have h1 : t ^ 2 = (1 : G) ^ 2 := by rw [← ht, pow_orderOf_eq_one, one_pow]
    have h2 : t = 1 := h.injective h1
    rw [h2, orderOf_one] at ht
    exact absurd ht (by decide)

end Arche.Lessons.Sol.L1.B24
