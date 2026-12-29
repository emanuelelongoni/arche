import Mathlib

/-!
# Certificates for solutions of exercises on Cauchy's theorem and the class equation
-/

namespace Arche.Lessons.Sol.L3.B04

open Equiv

/-- x.grp.actions.cauchy.18.solution -/
theorem cauchy18 (G : Type*) [Group G] [Fintype G] [DecidableEq G] (m : ℕ)
    (hG : Nat.card G = 2 * m) (hm : Odd m) :
    (∃ t : G, orderOf t = 2 ∧ Perm.sign (MulAction.toPermHom G G t) = -1) ∧
    Function.Surjective (Perm.sign.comp (MulAction.toPermHom G G)) ∧
    ∃ K : Subgroup G, K = (Perm.sign.comp (MulAction.toPermHom G G)).ker ∧
      K.Normal ∧ K.index = 2 ∧ Nat.card K = m ∧ Odd (Nat.card K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 m)
  have ht1 : t ≠ 1 := by
    intro h; rw [h, orderOf_one] at ht; omega
  have hsq : (MulAction.toPermHom G G t) ^ 2 = 1 := by
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have hfix : Function.fixedPoints (MulAction.toPermHom G G t) = ∅ := by
    ext x
    simp only [Function.mem_fixedPoints, Function.IsFixedPt, Set.mem_empty_iff_false, iff_false]
    intro h
    change t * x = x at h
    exact ht1 (by simpa using h)
  have hsign : Perm.sign (MulAction.toPermHom G G t) = -1 := by
    rw [Perm.sign_of_pow_two_eq_one hsq]
    have h0 : Fintype.card (Function.fixedPoints (MulAction.toPermHom G G t)) = 0 := by
      rw [Fintype.card_eq_zero_iff, hfix]; infer_instance
    rw [h0, Fintype.card_eq_nat_card, hG, Nat.sub_zero, Nat.mul_div_cancel_left _ two_pos]
    exact hm.neg_one_pow
  set ε : G →* ℤˣ := Perm.sign.comp (MulAction.toPermHom G G) with hε
  have hsurj : Function.Surjective ε := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨t, hsign⟩
  have hidx : ε.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have hcard : Nat.card ε.ker = m := by
    have := ε.ker.card_mul_index
    rw [hidx, hG] at this
    omega
  exact ⟨⟨t, ht, hsign⟩, hsurj, ε.ker, rfl, inferInstance, hidx, hcard, hcard ▸ hm⟩

/-- x.grp.actions.cauchy.18.solution, the example `S₃`: the kernel is `A₃`. -/
theorem cauchy18_example :
    (Perm.sign.comp (MulAction.toPermHom (Perm (Fin 3)) (Perm (Fin 3)))).ker
      = alternatingGroup (Fin 3) := by
  have h : ∀ g : Perm (Fin 3),
      Perm.sign (MulAction.toPermHom (Perm (Fin 3)) (Perm (Fin 3)) g) = 1 ↔ Perm.sign g = 1 := by
    decide
  ext g
  exact h g

/-- x.grp.actions.cauchy.19.solution -/
theorem cauchy19 (G : Type*) [Group G] (hG : Nat.card G = 15) :
    (∃ N : Subgroup G, Nat.card N = 5 ∧ N.Normal ∧ (∀ H : Subgroup G, Nat.card H = 5 → H = N)) ∧
    (∃ x y : G, orderOf x = 5 ∧ orderOf y = 3 ∧ Commute x y ∧ orderOf (x * y) = 15 ∧
      Subgroup.zpowers (x * y) = ⊤) ∧ IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hfac : (15 : ℕ).factorization 5 = 1 := by
    rw [show (15:ℕ) = 3 * 5 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_self h5.out,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 5 ∣ 3)]
  have hP : ∀ P : Sylow 5 G, Nat.card (P : Subgroup G) = 5 := by
    intro P
    rw [P.card_eq_multiplicity, hG, hfac, pow_one]
  obtain ⟨P⟩ : Nonempty (Sylow 5 G) := inferInstance
  have hone : Nat.card (Sylow 5 G) = 1 := by
    have hmod := card_sylow_modEq_one 5 G
    have hidx : (P : Subgroup G).index = 3 := by
      have := (P : Subgroup G).card_mul_index
      rw [hP P, hG] at this
      omega
    have hdvd := P.card_dvd_index
    rw [hidx] at hdvd
    rcases (Nat.dvd_prime h3.out).mp hdvd with h | h
    · exact h
    · rw [h] at hmod
      exact absurd hmod (by decide)
  have hsub : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.mp hone).1
  set N : Subgroup G := (P : Subgroup G) with hN
  have hNcard : Nat.card N = 5 := hP P
  have hNn : N.Normal := Sylow.normal_of_subsingleton P
  have huniq : ∀ H : Subgroup G, Nat.card H = 5 → H = N := by
    intro H hH
    have hHp : IsPGroup 5 H := IsPGroup.of_card (n := 1) (by rw [hH, pow_one])
    obtain ⟨Q, hQ⟩ := hHp.exists_le_sylow
    rw [Subsingleton.elim Q P] at hQ
    exact Subgroup.eq_of_le_of_card_ge hQ (by rw [hH, ← hNcard])
  have : IsCyclic N := isCyclic_of_prime_card hNcard
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (hG ▸ by norm_num)
  obtain ⟨n, hn⟩ := exists_prime_orderOf_dvd_card' (G := N) 5 (hNcard ▸ dvd_rfl)
  have hx : orderOf (n : G) = 5 := by rw [Subgroup.orderOf_coe, hn]
  set φ : G →* MulAut N := MulAut.conjNormal with hφ
  have hA : Nat.card (MulAut N) = 4 := by
    rw [IsCyclic.card_mulAut, hNcard]; decide
  have h1 : orderOf (φ y) ∣ 3 := hy ▸ orderOf_map_dvd φ y
  have h2 : orderOf (φ y) ∣ 4 := hA ▸ orderOf_dvd_natCard (φ y)
  have h3' : φ y = 1 := by
    rw [← orderOf_eq_one_iff]
    exact Nat.dvd_one.mp (Nat.dvd_gcd h1 h2)
  have hc : Commute (n : G) y := by
    have := congrArg (fun f : MulAut N => ((f n : N) : G)) h3'
    simp only [hφ, MulAut.conjNormal_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hxy : orderOf ((n : G) * y) = 15 := by
    rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  have htop : Subgroup.zpowers ((n : G) * y) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hxy, hG])
  exact ⟨⟨N, hNcard, hNn, huniq⟩, ⟨n, y, hx, hy, hc, hxy, htop⟩,
    isCyclic_of_orderOf_eq_card _ (hxy.trans hG.symm)⟩

/-- x.grp.actions.cauchy.20.solution -/
theorem cauchy20 (G X : Type*) [Group G] [Fintype X] [DecidableEq X] [MulAction G X]
    [MulAction.IsPretransitive G X] (p : ℕ) (hp : p.Prime) (hX : Fintype.card X = p) :
    ∃ g : G, (MulAction.toPermHom G X g).IsCycle ∧
      (MulAction.toPermHom G X g).supportFinset = Finset.univ ∧
      orderOf (MulAction.toPermHom G X g) = p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nonempty X := Fintype.card_pos_iff.mp (hX ▸ hp.pos)
  obtain ⟨x⟩ := ‹Nonempty X›
  set ρ := MulAction.toPermHom G X with hρ
  have hker : ρ.ker ≤ MulAction.stabilizer G x := by
    intro g hg
    have := congrArg (fun f : Perm X => f x) (MonoidHom.mem_ker.mp hg)
    exact this
  have hdvd : p ∣ Nat.card ρ.range := by
    have := Subgroup.index_dvd_of_le hker
    rwa [MulAction.index_stabilizer_of_transitive, Subgroup.index_ker,
      Nat.card_eq_fintype_card (α := X), hX] at this
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := ρ.range) p hdvd
  obtain ⟨g, hg⟩ := σ.2
  have hord : orderOf (ρ g) = p := by rw [hg, Subgroup.orderOf_coe, hσ]
  have hcyc : (ρ g).IsCycle :=
    Perm.isCycle_of_prime_order'' (hX.symm ▸ hp) (hord.trans hX.symm)
  refine ⟨g, hcyc, ?_, hord⟩
  apply Finset.eq_univ_of_card
  rw [← hcyc.orderOf, hord, hX]

/-- x.grp.actions.cauchy.21.solution -/
theorem cauchy21 (G : Type*) [Group G] [Finite G] (p : ℕ) (hp : p.Prime) (hdvd : p ∣ Nat.card G) :
    ((¬ ∀ a b : G, a * b = b * a) →
      ∃ a : G, a ∉ Subgroup.center G ∧ p ∣ Nat.card (Subgroup.centralizer ({a} : Set G))) ∧
    ((∀ a : G, a ∉ Subgroup.center G → ¬ p ∣ Nat.card (Subgroup.centralizer ({a} : Set G))) →
      ∀ a b : G, a * b = b * a) := by
  have key : (∀ a : G, a ∉ Subgroup.center G →
      ¬ p ∣ Nat.card (Subgroup.centralizer ({a} : Set G))) → ∀ a b : G, a * b = b * a := by
    intro h
    have hZ : p ∣ Nat.card (Subgroup.center G) := by
      have ceq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
      have hsum : p ∣ ∑ᶠ x ∈ ConjClasses.noncenter G, Nat.card x.carrier := by
        refine finsum_mem_induction (p ∣ ·) (dvd_zero _) (fun _ _ => dvd_add) ?_
        intro c hc
        obtain ⟨a, rfl⟩ := ConjClasses.exists_rep c
        have ha : a ∉ Subgroup.center G := by
          intro ha
          have : (ConjClasses.mk a).carrier.Subsingleton := by
            have key : ∀ z ∈ (ConjClasses.mk a).carrier, z = a := by
              intro z hz
              rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hz
              obtain ⟨u, hu⟩ := isConj_iff.mp hz.symm
              rw [← hu, Subgroup.mem_center_iff.mp ha, mul_inv_cancel_right]
            intro z hz w hw
            rw [key z hz, key w hw]
          exact Set.not_nontrivial_iff.mpr this hc
        have e1 : Nat.card (ConjClasses.mk a).carrier
            = (Subgroup.centralizer ({a} : Set G)).index := by
          have h1 : (MulAction.stabilizer (ConjAct G) a).index
              = Nat.card (ConjClasses.mk a).carrier := by
            rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq,
              ConjAct.orbit_eq_carrier_conjClasses]
          have h2 := (MulAction.stabilizer (ConjAct G) a).card_mul_index
          rw [← Subgroup.nat_card_centralizer_nat_card_stabilizer, h1] at h2
          have h3 := (Subgroup.centralizer ({a} : Set G)).card_mul_index
          have h4 : Nat.card (ConjAct G) = Nat.card G := rfl
          rw [h4, ← h3] at h2
          exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
        have := (Subgroup.centralizer ({a} : Set G)).index_mul_card
        rw [← this] at hdvd
        rw [e1]
        exact (hp.dvd_mul.mp hdvd).resolve_right (h a ha)
      rw [← ceq] at hdvd
      exact (Nat.dvd_add_left hsum).mp hdvd
    have htop : ∀ a : G, a ∈ Subgroup.center G := by
      intro a
      by_contra ha
      exact h a ha (hZ.trans (Subgroup.card_dvd_of_le (Subgroup.center_le_centralizer _)))
    intro a b
    exact Subgroup.mem_center_iff.mp (htop b) a
  refine ⟨fun hab => ?_, key⟩
  by_contra hne
  push Not at hne
  exact hab (key hne)

/-- x.grp.actions.cauchy.22.solution, part (a). -/
theorem cauchy22a (p : ℕ) (hp : p.Prime) :
    ∃ H : Subgroup ℂˣ, (∀ z, z ∈ H ↔ ∃ k : ℕ, z ^ (p ^ k) = 1) ∧ Infinite H ∧
      (∀ z : H, ∃ k : ℕ, orderOf z = p ^ k) ∧ ¬ ∃ n : ℕ, Nat.card H = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  have mono : ∀ (z : ℂˣ) (k j : ℕ), k ≤ j → z ^ (p ^ k) = 1 → z ^ (p ^ j) = 1 := by
    intro z k j hkj h
    obtain ⟨d, hd⟩ := pow_dvd_pow p hkj
    rw [hd, pow_mul, h, one_pow]
  let H : Subgroup ℂˣ :=
    { carrier := {z | ∃ k : ℕ, z ^ (p ^ k) = 1}
      one_mem' := ⟨0, one_pow _⟩
      mul_mem' := by
        rintro z w ⟨k, hk⟩ ⟨l, hl⟩
        exact ⟨max k l, by
          rw [mul_pow, mono z k _ (le_max_left _ _) hk, mono w l _ (le_max_right _ _) hl, one_mul]⟩
      inv_mem' := by
        rintro z ⟨k, hk⟩
        exact ⟨k, by rw [inv_pow, hk, inv_one]⟩ }
  have hex : ∀ k : ℕ, ∃ z : H, orderOf z = p ^ k := by
    intro k
    have h0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hprim := Complex.isPrimitiveRoot_exp (p ^ k) h0
    obtain ⟨u, hu⟩ := hprim.isUnit h0
    rw [← hu, IsPrimitiveRoot.coe_units_iff] at hprim
    refine ⟨⟨u, k, hprim.pow_eq_one⟩, ?_⟩
    rw [← Subgroup.orderOf_coe]
    exact hprim.eq_orderOf.symm
  have hinf : Infinite H := by
    choose f hf using hex
    refine Infinite.of_injective f (fun a b h => ?_)
    have : p ^ a = p ^ b := by rw [← hf a, ← hf b, h]
    exact Nat.pow_right_injective hp.two_le this
  refine ⟨H, fun z => Iff.rfl, hinf, ?_, ?_⟩
  · rintro ⟨z, k, hk⟩
    have : orderOf (⟨z, k, hk⟩ : H) ∣ p ^ k := by
      rw [← Subgroup.orderOf_coe]; exact orderOf_dvd_of_pow_eq_one hk
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp this
    exact ⟨j, hj⟩
  · rintro ⟨n, hn⟩
    rw [Nat.card_eq_zero_of_infinite] at hn
    exact pow_ne_zero n hp.ne_zero hn.symm

/-- x.grp.actions.cauchy.22.solution, part (b). -/
theorem cauchy22b : Infinite ℤ ∧ (∀ n : ℤ, n ≠ 0 → ∀ k : ℕ, 1 ≤ k → k • n ≠ 0) ∧
    ∀ n : ℤ, n ≠ 0 → ¬ IsOfFinAddOrder n := by
  have h : ∀ n : ℤ, n ≠ 0 → ∀ k : ℕ, 1 ≤ k → k • n ≠ 0 := by
    intro n hn k hk
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (by omega : k ≠ 0)) hn
  refine ⟨inferInstance, h, fun n hn hf => ?_⟩
  obtain ⟨k, hk, h0⟩ := hf.exists_nsmul_eq_zero
  exact h n hn k hk h0

/-- x.grp.actions.cauchy.22.solution, part (c). -/
theorem cauchy22c : ∃ H : Subgroup ℂˣ, (∀ z, z ∈ H ↔ ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1) ∧ Infinite H ∧
    ∀ q : ℕ, q.Prime → ∃ z : H, orderOf z = q := by
  have hmem : ∀ z : ℂˣ, z ∈ CommGroup.torsion ℂˣ ↔ ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1 := by
    intro z
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact Iff.rfl
  have hex : ∀ n : ℕ, n ≠ 0 → ∃ z : CommGroup.torsion ℂˣ, orderOf z = n := by
    intro n h0
    have hprim := Complex.isPrimitiveRoot_exp n h0
    obtain ⟨u, hu⟩ := hprim.isUnit h0
    rw [← hu, IsPrimitiveRoot.coe_units_iff] at hprim
    refine ⟨⟨u, (hmem u).mpr ⟨n, Nat.pos_of_ne_zero h0, hprim.pow_eq_one⟩⟩, ?_⟩
    rw [← Subgroup.orderOf_coe]
    exact hprim.eq_orderOf.symm
  refine ⟨_, hmem, ?_, fun q hq => hex q hq.ne_zero⟩
  choose f hf using fun n : ℕ => hex (n + 1) (Nat.succ_ne_zero n)
  refine Infinite.of_injective f (fun a b h => ?_)
  have : a + 1 = b + 1 := by rw [← hf a, ← hf b, h]
  omega

/-- The number of solutions of `x ^ d = 1`. -/
def s (G : Type*) [Monoid G] [Fintype G] [DecidableEq G] (d : ℕ) : ℕ :=
  (Finset.univ.filter fun x : G => x ^ d = 1).card

/-- x.grp.actions.cauchy.23.solution, part (a): the table, and (b): every entry agrees. -/
theorem cauchy23_table :
    (Fintype.card (Perm (Fin 3)) = 6 ∧
      (Nat.divisors 6).image (fun d => (d, s (Perm (Fin 3)) d))
        = {(1, 1), (2, 4), (3, 3), (6, 6)}) ∧
    (Fintype.card (QuaternionGroup 2) = 8 ∧
      (Nat.divisors 8).image (fun d => (d, s (QuaternionGroup 2) d))
        = {(1, 1), (2, 2), (4, 8), (8, 8)}) ∧
    (Fintype.card (alternatingGroup (Fin 4)) = 12 ∧
      (Nat.divisors 12).image (fun d => (d, s (alternatingGroup (Fin 4)) d))
        = {(1, 1), (2, 4), (3, 9), (4, 4), (6, 12), (12, 12)}) ∧
    (Fintype.card (Perm (Fin 4)) = 24 ∧
      (Nat.divisors 24).image (fun d => (d, s (Perm (Fin 4)) d))
        = {(1, 1), (2, 10), (3, 9), (4, 16), (6, 18), (8, 16), (12, 24), (24, 24)}) ∧
    (∀ d ∈ Nat.divisors 6, d ∣ s (Perm (Fin 3)) d) ∧
    (∀ d ∈ Nat.divisors 8, d ∣ s (QuaternionGroup 2) d) ∧
    (∀ d ∈ Nat.divisors 12, d ∣ s (alternatingGroup (Fin 4)) d) ∧
    (∀ d ∈ Nat.divisors 24, d ∣ s (Perm (Fin 4)) d) := by
  unfold s
  set_option maxRecDepth 20000 in
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide +kernel⟩, by decide, by decide, by decide, by decide +kernel⟩

/-- x.grp.actions.cauchy.23.solution, the orders of the elements of `S₄`. -/
theorem cauchy23_S4_orders :
    (Finset.univ.filter fun x : Perm (Fin 4) => orderOf x = 2).card = 9 ∧
    (Finset.univ.filter fun x : Perm (Fin 4) => orderOf x = 3).card = 8 ∧
    (Finset.univ.filter fun x : Perm (Fin 4) => orderOf x = 4).card = 6 ∧
    (∀ x : Perm (Fin 4), orderOf x = 4 ↔ x.IsCycle ∧ x.supportFinset.card = 4) ∧
    (∀ x : Perm (Fin 4), orderOf x ≠ 6 ∧ orderOf x ≠ 8 ∧ orderOf x ≠ 12 ∧ orderOf x ≠ 24) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have o2 : ∀ x : Perm (Fin 4), orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have o3 : ∀ x : Perm (Fin 4), orderOf x = 3 ↔ x ^ 3 = 1 ∧ x ≠ 1 := fun x => orderOf_eq_prime_iff
  have o4 : ∀ x : Perm (Fin 4), orderOf x = 4 ↔ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
    intro x
    constructor
    · intro h
      have h4 := pow_orderOf_eq_one x
      rw [h] at h4
      refine ⟨h4, fun h2 => ?_⟩
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h2)
      omega
    · rintro ⟨h4, h2⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
  have all : ∀ x : Perm (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 ∨ x ^ 4 = 1 := by decide
  have cyc : ∀ x : Perm (Fin 4), (x ^ 4 = 1 ∧ x ^ 2 ≠ 1) → x.cycleType = {4} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [o2]; decide
  · simp only [o3]; decide
  · simp only [o4]; decide
  · intro x
    constructor
    · intro h
      have hs := cyc x ((o4 x).mp h)
      refine ⟨Perm.card_cycleType_eq_one.mp (by rw [hs]; rfl), ?_⟩
      rw [← Perm.sum_cycleType, hs, Multiset.sum_singleton]
    · rintro ⟨hc, hs⟩
      rw [hc.orderOf, hs]
  · intro x
    have h : orderOf x ≤ 4 := by
      rcases all x with h | h | h <;>
        exact (Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)).trans (by norm_num)
    omega

/-- x.grp.actions.cauchy.23.solution: a prime `p` dividing `|G|` divides `s_{p^k}` for `k ≥ 1`
(so `p ∣ s_p` and `p ∣ s_{p^2}`). -/
theorem cauchy23_prime_power (G : Type*) [Group G] [Fintype G] [DecidableEq G] (p k : ℕ)
    (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ∣ Fintype.card G) : p ∣ s G (p ^ k) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : NeZero (p ^ k) := ⟨hn0⟩
  let σ : Equiv.Perm.vectorsProdEqOne G (p ^ k) → Equiv.Perm.vectorsProdEqOne G (p ^ k) :=
    fun v => Equiv.Perm.VectorsProdEqOne.rotate v 1
  have hiter : ∀ (m : ℕ) (v), σ^[m] v = Equiv.Perm.VectorsProdEqOne.rotate v m := by
    intro m
    induction m with
    | zero => intro v; exact (Equiv.Perm.VectorsProdEqOne.rotate_zero v).symm
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply', ih]
      exact Equiv.Perm.VectorsProdEqOne.rotate_rotate v m 1
  have hσ : σ^[p ^ k] = id :=
    funext fun v => (hiter _ v).trans (Equiv.Perm.VectorsProdEqOne.rotate_length v)
  have hmod := Equiv.Perm.card_fixedPoints_modEq hσ
  have htot : p ∣ Fintype.card (Equiv.Perm.vectorsProdEqOne G (p ^ k)) := by
    rw [Equiv.Perm.VectorsProdEqOne.card]
    have h1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    exact hdvd.trans (dvd_pow_self _ (by omega))
  have hfix : p ∣ Fintype.card (Function.fixedPoints σ) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr htot))
  have hrep : ∀ a : {a : G // a ^ (p ^ k) = 1},
      (List.Vector.replicate (p ^ k) a.1) ∈ Equiv.Perm.vectorsProdEqOne G (p ^ k) := by
    intro a
    change (List.replicate (p ^ k) a.1).prod = 1
    rw [List.prod_replicate]; exact a.2
  let f : {a : G // a ^ (p ^ k) = 1} → Function.fixedPoints σ := fun a =>
    ⟨⟨_, hrep a⟩, Subtype.ext (Subtype.ext (by
      change (List.replicate (p ^ k) a.1).rotate 1 = List.replicate (p ^ k) a.1
      exact List.rotate_replicate _ _ _))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : List.replicate (p ^ k) a.1 = List.replicate (p ^ k) b.1 :=
        congrArg (fun v : Function.fixedPoints σ => v.1.1.1) h
      exact Subtype.ext (List.replicate_right_injective hn0 h')
    · rintro ⟨⟨⟨l, hl⟩, hprod⟩, hfx⟩
      have h1 : l.rotate 1 = l := congrArg (fun v : Equiv.Perm.vectorsProdEqOne G (p ^ k) => v.1.1) hfx
      obtain ⟨a, ha⟩ := List.rotate_one_eq_self_iff_eq_replicate.mp h1
      rw [hl] at ha
      have hpa : a ^ (p ^ k) = 1 := by
        have : l.prod = 1 := hprod
        rwa [ha, List.prod_replicate] at this
      exact ⟨⟨a, hpa⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩
  have hc : Fintype.card (Function.fixedPoints σ) = s G (p ^ k) := by
    rw [← Fintype.card_of_bijective hf, Fintype.card_subtype]
    rfl
  rwa [hc] at hfix

/-- 4-tuples with product `1`. -/
abbrev X4 (G : Type*) [Monoid G] := {t : G × G × G × G // t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = 1}

/-- Rotation by one place. -/
def rot (G : Type*) [Group G] (t : X4 G) : X4 G :=
  ⟨(t.1.2.1, t.1.2.2.1, t.1.2.2.2, t.1.1), by
    obtain ⟨⟨a, b, c, d⟩, h⟩ := t
    change b * c * d * a = 1
    have h' : a * (b * c * d) = 1 := by simpa [mul_assoc] using h
    exact mul_eq_one_comm.mp h'⟩

/-- The orbit of a tuple under the rotations. -/
def orb (G : Type*) [Group G] [DecidableEq G] (t : X4 G) : Finset (X4 G) :=
  {t, rot G t, rot G (rot G t), rot G (rot G (rot G t))}

/-- The set of orbits with `k` elements. -/
def orbitsOfSize (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : ℕ) :
    Finset (Finset (X4 G)) :=
  (Finset.univ.image (orb G)).filter fun O => O.card = k

set_option linter.unusedTactic false in
/-- x.grp.actions.cauchy.23.solution, part (c). -/
theorem cauchy23c (G : Type*) [Group G] [Fintype G] [DecidableEq G] (h4 : 4 ∣ Fintype.card G) :
    Fintype.card (X4 G) = Fintype.card G ^ 3 ∧
    (∀ t : X4 G, rot G t = t ↔ ∃ a : G, a ^ 4 = 1 ∧ t.1 = (a, a, a, a)) ∧
    (∀ t : X4 G, rot G (rot G t) = t ↔ ∃ a b : G, (a * b) ^ 2 = 1 ∧ t.1 = (a, b, a, b)) ∧
    (Finset.univ.filter fun t : X4 G => rot G t = t).card = s G 4 ∧
    (Finset.univ.filter fun t : X4 G => rot G (rot G t) = t).card = Fintype.card G * s G 2 ∧
    (∀ t : X4 G, (orb G t).card = 1 ∨ (orb G t).card = 2 ∨ (orb G t).card = 4) ∧
    (orbitsOfSize G 1).card = s G 4 ∧
    2 * (orbitsOfSize G 2).card = Fintype.card G * s G 2 - s G 4 ∧
    4 * (orbitsOfSize G 4).card = Fintype.card G ^ 3 - Fintype.card G * s G 2 ∧
    2 ∣ (Fintype.card G * s G 2 - s G 4) ∧
    s G 4 ≡ Fintype.card G ^ 3 [MOD 2] ∧
    2 ∣ s G 4 := by
  have r4 : ∀ t : X4 G, rot G (rot G (rot G (rot G t))) = t := fun t => rfl
  have htot : Fintype.card (X4 G) = Fintype.card G ^ 3 := by
    have e : X4 G ≃ G × G × G :=
      { toFun := fun t => (t.1.1, t.1.2.1, t.1.2.2.1)
        invFun := fun u => ⟨(u.1, u.2.1, u.2.2, (u.1 * u.2.1 * u.2.2)⁻¹), mul_inv_cancel _⟩
        left_inv := by
          rintro ⟨⟨a, b, c, d⟩, h⟩
          apply Subtype.ext
          change (a, b, c, (a * b * c)⁻¹) = (a, b, c, d)
          rw [inv_eq_of_mul_eq_one_right h]
        right_inv := fun u => rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
    ring
  have fix1 : ∀ t : X4 G, rot G t = t ↔ ∃ a : G, a ^ 4 = 1 ∧ t.1 = (a, a, a, a) := by
    rintro ⟨⟨a, b, c, d⟩, h⟩
    constructor
    · intro hr
      have hr' := congrArg Subtype.val hr
      simp only [rot, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl, rfl, -⟩ := hr'
      exact ⟨_, by simpa [pow_succ] using h, rfl⟩
    · rintro ⟨x, -, hx⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      rfl
  have fix2 : ∀ t : X4 G, rot G (rot G t) = t ↔
      ∃ a b : G, (a * b) ^ 2 = 1 ∧ t.1 = (a, b, a, b) := by
    rintro ⟨⟨a, b, c, d⟩, h⟩
    constructor
    · intro hr
      have hr' := congrArg Subtype.val hr
      simp only [rot, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl, -, -⟩ := hr'
      exact ⟨c, d, by simpa [pow_two, mul_assoc] using h, rfl⟩
    · rintro ⟨x, y, -, hx⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
      rfl
  have c1 : (Finset.univ.filter fun t : X4 G => rot G t = t).card = s G 4 := by
    symm
    unfold s
    refine Finset.card_bij (fun a ha => ⟨(a, a, a, a), by
      simpa [pow_succ] using (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro a _ b _ h
      exact congrArg (fun t : X4 G => t.1.1) h
    · intro t ht
      obtain ⟨a, ha, he⟩ := (fix1 t).mp (Finset.mem_filter.mp ht).2
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Subtype.ext he.symm⟩
  have c2 : (Finset.univ.filter fun t : X4 G => rot G (rot G t) = t).card
      = Fintype.card G * s G 2 := by
    symm
    unfold s
    rw [← Finset.card_univ, ← Finset.card_product]
    have hp : ∀ a y : G, y ^ 2 = 1 →
        a * (a⁻¹ * y) * a * (a⁻¹ * y) = 1 := by
      intro a y hy
      rw [mul_inv_cancel_left, mul_assoc, mul_inv_cancel_left, ← pow_two, hy]
    refine Finset.card_bij (fun u hu => ⟨(u.1, u.1⁻¹ * u.2, u.1, u.1⁻¹ * u.2),
      hp u.1 u.2 (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).2⟩) ?_ ?_ ?_
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro u _ v _ h
      have h1 : u.1 = v.1 := congrArg (fun t : X4 G => t.1.1) h
      have h2 : u.1⁻¹ * u.2 = v.1⁻¹ * v.2 := congrArg (fun t : X4 G => t.1.2.1) h
      rw [h1] at h2
      exact Prod.ext h1 (mul_left_cancel h2)
    · intro t ht
      obtain ⟨a, b, hab, he⟩ := (fix2 t).mp (Finset.mem_filter.mp ht).2
      refine ⟨(a, a * b), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, Subtype.ext ?_⟩
      simp only [he, inv_mul_cancel_left]
  have mem_orb : ∀ t u : X4 G, u ∈ orb G t → orb G u = orb G t := by
    intro t u hu
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    all_goals
      unfold orb
      ext v
      simp only [r4, Finset.mem_insert, Finset.mem_singleton]
      all_goals tauto
  have self : ∀ t : X4 G, t ∈ orb G t := fun t => Finset.mem_insert_self _ _
  have sizes : ∀ t : X4 G, (rot G t = t ∧ (orb G t).card = 1) ∨
      (rot G t ≠ t ∧ rot G (rot G t) = t ∧ (orb G t).card = 2) ∨
      (rot G (rot G t) ≠ t ∧ (orb G t).card = 4) := by
    intro t
    have inj : Function.Injective (rot G) := by
      intro a b h
      have := congrArg (fun x => rot G (rot G (rot G x))) h
      simpa only [r4] using this
    by_cases h1 : rot G t = t
    · left
      refine ⟨h1, ?_⟩
      simp [orb, h1]
    · right
      by_cases h2 : rot G (rot G t) = t
      · left
        refine ⟨h1, h2, ?_⟩
        have : orb G t = {t, rot G t} := by
          ext v
          simp only [orb, h2, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [this, Finset.card_pair (Ne.symm h1)]
      · right
        refine ⟨h2, ?_⟩
        have n01 : t ≠ rot G t := Ne.symm h1
        have n02 : t ≠ rot G (rot G t) := Ne.symm h2
        have n03 : t ≠ rot G (rot G (rot G t)) := by
          intro h
          exact h1 ((congrArg (rot G) h).trans (r4 t))
        have n12 : rot G t ≠ rot G (rot G t) := fun h => n01 (inj h)
        have n13 : rot G t ≠ rot G (rot G (rot G t)) := fun h => n02 (inj h)
        have n23 : rot G (rot G t) ≠ rot G (rot G (rot G t)) := fun h => n12 (inj h)
        unfold orb
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n23]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨n12, n13⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨n01, n02, n03⟩
  have count : ∀ k : ℕ, (Finset.univ.filter fun t : X4 G => (orb G t).card = k).card
      = k * (orbitsOfSize G k).card := by
    intro k
    rw [Finset.card_eq_sum_card_fiberwise (f := orb G) (t := orbitsOfSize G k),
      Finset.sum_const_nat (m := k), mul_comm]
    · intro O hO
      obtain ⟨hO1, hOk⟩ := Finset.mem_filter.mp hO
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hO1
      have : (Finset.univ.filter fun t : X4 G => (orb G t).card = k).filter
          (fun u => orb G u = orb G t) = orb G t := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h⟩
          exact h ▸ self u
        · intro hu
          have := mem_orb t u hu
          exact ⟨this ▸ hOk, this⟩
      rw [this, hOk]
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (Finset.mem_filter.mp ht).2⟩
  have f1 : (Finset.univ.filter fun t : X4 G => (orb G t).card = 1)
      = Finset.univ.filter fun t : X4 G => rot G t = t := by
    refine Finset.filter_congr fun t _ => ?_
    rcases sizes t with ⟨a, b⟩ | ⟨a, _, b⟩ | ⟨a, b⟩
    · simp [a, b]
    · simp [a, b]
    · have : rot G t ≠ t := fun h => a (by rw [h, h])
      simp [this, b]
  have f2 : (Finset.univ.filter fun t : X4 G => (orb G t).card = 2)
      = (Finset.univ.filter fun t : X4 G => rot G (rot G t) = t)
        \ (Finset.univ.filter fun t : X4 G => rot G t = t) := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sizes t with ⟨a, b⟩ | ⟨a, c, b⟩ | ⟨a, b⟩
    · simp [a, b]
    · simp [a, b, c]
    · simp [a, b]
  have f4 : (Finset.univ.filter fun t : X4 G => (orb G t).card = 4)
      = Finset.univ \ (Finset.univ.filter fun t : X4 G => rot G (rot G t) = t) := by
    ext t
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases sizes t with ⟨a, b⟩ | ⟨_, c, b⟩ | ⟨a, b⟩
    · have : rot G (rot G t) = t := by rw [a, a]
      simp [this, b]
    · simp [b, c]
    · simp [a, b]
  have sub : (Finset.univ.filter fun t : X4 G => rot G t = t)
      ⊆ Finset.univ.filter fun t : X4 G => rot G (rot G t) = t := by
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h, h]⟩
  have o1 : (orbitsOfSize G 1).card = s G 4 := by
    have := count 1
    rw [f1, c1, one_mul] at this
    exact this.symm
  have o2 : 2 * (orbitsOfSize G 2).card = Fintype.card G * s G 2 - s G 4 := by
    rw [← count 2, f2, Finset.card_sdiff_of_subset sub, c1, c2]
  have o4 : 4 * (orbitsOfSize G 4).card = Fintype.card G ^ 3 - Fintype.card G * s G 2 := by
    rw [← count 4, f4, Finset.card_sdiff_of_subset (Finset.subset_univ _), c2, Finset.card_univ, htot]
  have hle : s G 4 ≤ Fintype.card G * s G 2 := c1 ▸ c2 ▸ Finset.card_le_card sub
  have h2G : 2 ∣ Fintype.card G := dvd_trans (by norm_num) h4
  have heven : 2 ∣ s G 4 := by
    have a : 2 ∣ Fintype.card G * s G 2 := h2G.mul_right _
    have b : 2 ∣ Fintype.card G * s G 2 - s G 4 := ⟨_, o2.symm⟩
    omega
  refine ⟨htot, fix1, fix2, c1, c2, fun t => ?_, o1, o2, o4, ⟨_, o2.symm⟩, ?_, heven⟩
  · rcases sizes t with ⟨_, b⟩ | ⟨_, _, b⟩ | ⟨_, b⟩
    · exact Or.inl b
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr b)
  · have h3 : 2 ∣ Fintype.card G ^ 3 := dvd_pow h2G (by norm_num)
    exact (Nat.modEq_zero_iff_dvd.mpr heven).trans (Nat.modEq_zero_iff_dvd.mpr h3).symm

/-- x.grp.actions.class-equation.02.solution -/
theorem classEq02 (G : Type*) [Group G] :
    (∀ z : G, z ∈ Subgroup.center G ↔ conjugatesOf z = {z}) ∧
    (Subgroup.center G : Set G) = ⋃₀ {C | ∃ a : G, C = conjugatesOf a ∧ C = {a}} ∧
    (Subgroup.center G).Normal := by
  have key : ∀ z : G, z ∈ Subgroup.center G ↔ conjugatesOf z = {z} := by
    intro z
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      ext x
      change IsConj z x ↔ x ∈ ({z} : Set G)
      rw [isConj_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨g, rfl⟩
        rw [h g, mul_inv_cancel_right]
      · rintro rfl
        exact ⟨1, by simp⟩
    · intro h g
      have : g * z * g⁻¹ ∈ conjugatesOf z := show IsConj z _ from isConj_iff.mpr ⟨g, rfl⟩
      rw [h, Set.mem_singleton_iff] at this
      exact mul_inv_eq_iff_eq_mul.mp this
  refine ⟨key, ?_, inferInstance⟩
  ext z
  rw [SetLike.mem_coe, key, Set.mem_sUnion]
  constructor
  · intro h
    exact ⟨_, ⟨z, rfl, h⟩, mem_conjugatesOf_self⟩
  · rintro ⟨C, ⟨a, rfl, ha⟩, hz⟩
    rw [ha, Set.mem_singleton_iff] at hz
    exact hz ▸ ha

/-- x.grp.actions.class-equation.03.solution -/
theorem classEq03 (G : Type*) [Group G] [Nontrivial G] :
    (∀ g : G, g * 1 * g⁻¹ = 1) ∧
    (¬ ∀ x y : G, ∃ g : G, g * x * g⁻¹ = y) ∧
    (∀ x y : G, ∃ g : G, g * x = y) ∧
    ¬ MulAction.IsPretransitive (ConjAct G) G ∧
    MulAction.IsPretransitive G G ∧
    (∀ z ∈ Subgroup.center G, ∀ g : G, g * z * g⁻¹ = z) := by
  have h1 : ∀ g : G, g * 1 * g⁻¹ = 1 := fun g => by simp
  have h2 : ¬ ∀ x y : G, ∃ g : G, g * x * g⁻¹ = y := by
    intro h
    obtain ⟨y, hy⟩ := exists_ne (1 : G)
    obtain ⟨g, hg⟩ := h 1 y
    exact hy (hg.symm.trans (h1 g))
  have h3 : ∀ x y : G, ∃ g : G, g * x = y := fun x y => ⟨y * x⁻¹, inv_mul_cancel_right y x⟩
  refine ⟨h1, h2, h3, ?_, ⟨h3⟩, ?_⟩
  · intro h
    refine h2 fun x y => ?_
    obtain ⟨g, hg⟩ := h.exists_smul_eq x y
    exact ⟨ConjAct.ofConjAct g, by rwa [ConjAct.smul_def] at hg⟩
  · intro z hz g
    rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

/-- x.grp.actions.cauchy.18.solution: every part together. -/
theorem cauchy18_all :
    (type_of% @cauchy18) ∧
    (type_of% @cauchy18_example) :=
  ⟨@cauchy18, @cauchy18_example⟩

/-- x.grp.actions.cauchy.22.solution: every part together. -/
theorem cauchy22a_all :
    (type_of% @cauchy22a) ∧
    (type_of% @cauchy22b) ∧
    (type_of% @cauchy22c) :=
  ⟨@cauchy22a, @cauchy22b, @cauchy22c⟩

/-- x.grp.actions.cauchy.23.solution: every part together. -/
theorem cauchy23_table_all :
    (type_of% @cauchy23_table) ∧
    (type_of% @cauchy23_S4_orders) ∧
    (type_of% @cauchy23_prime_power) ∧
    (type_of% @cauchy23c) :=
  ⟨@cauchy23_table, @cauchy23_S4_orders, @cauchy23_prime_power, @cauchy23c⟩

end Arche.Lessons.Sol.L3.B04
