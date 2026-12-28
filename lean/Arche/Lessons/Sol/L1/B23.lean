import Mathlib
import Arche.Lessons.Sol.L1.B05
import Arche.Lessons.GroupProofs.Foundations.CyclicSubgroupCounts

/-! Certificates for the solutions of `x.grp.foundations.mixed-sheet`, exercises 10 to 23. -/

namespace Arche.Lessons.Sol.L1.B23

open Subgroup

/-! ### Exercise 10 -/

theorem pairs_count (G : Type*) [Group G] [Finite G] (d : ℕ) :
    Nat.card {p : G × G // orderOf (p.1 * p.2) = d} = Nat.card G * Nat.card {z : G // orderOf z = d} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun p => (p.1.1, ⟨p.1.1 * p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.1⁻¹ * q.2.1), by simpa using q.2.2⟩
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }

theorem gen_iff (n : ℕ) [NeZero n] (u : ZMod n) :
    orderOf (Multiplicative.ofAdd u) = n ↔ Nat.gcd n u.val = 1 := by
  have hn : n ≠ 0 := NeZero.ne n
  rw [orderOf_ofAdd_eq_addOrderOf]
  conv_lhs => rw [← ZMod.natCast_zmod_val u, ZMod.addOrderOf_coe _ hn]
  constructor
  · intro h
    have h2 := Nat.div_mul_cancel (Nat.gcd_dvd_left n u.val)
    rw [h] at h2
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) (by rw [h2, mul_one])
  · intro h; rw [h, Nat.div_one]

theorem triple_count (n : ℕ) [NeZero n] (G : Type*) [Group G] [IsCyclic G] (hG : Nat.card G = n) :
    Nat.card {p : G × G // orderOf p.1 = n ∧ orderOf p.2 = n ∧ orderOf (p.1 * p.2) = n}
      = (Finset.univ.filter (fun p : ZMod n × ZMod n =>
          Nat.gcd n p.1.val = 1 ∧ Nat.gcd n p.2.val = 1 ∧ Nat.gcd n (p.1 + p.2).val = 1)).card := by
  subst hG
  let e := zmodCyclicMulEquiv (G := G) inferInstance
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.subtypeEquiv
    ((Multiplicative.ofAdd.trans e.toEquiv).prodCongr (Multiplicative.ofAdd.trans e.toEquiv)) ?_)).symm
  intro p
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.trans_apply,
    MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, ← map_mul, MulEquiv.orderOf_eq, ← ofAdd_add,
    gen_iff]

theorem order_pairs (G : Type*) [Group G] [Finite G] [IsCyclic G] (n d : ℕ) (hn : Nat.card G = n)
    (hd : d ∣ n) : Nat.card {p : G × G // orderOf (p.1 * p.2) = d} = n * d.totient := by
  classical
  have := Fintype.ofFinite G
  rw [pairs_count, hn, Nat.card_eq_fintype_card, Fintype.card_subtype,
    IsCyclic.card_orderOf_eq_totient]
  rwa [← Nat.card_eq_fintype_card, hn]

/-- `x.grp.foundations.mixed-sheet.10.solution` -/
theorem sheet10 :
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (n d : ℕ), Nat.card G = n → d ∣ n →
      Nat.card {p : G × G // orderOf (p.1 * p.2) = d} = n * d.totient) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G], Nat.card G = 12 →
      Nat.card {p : G × G // orderOf (p.1 * p.2) = 4} = 24) ∧
    (∀ (G : Type*) [Group G] [Finite G] (d : ℕ),
      Nat.card {p : G × G // orderOf (p.1 * p.2) = d} = Nat.card G * Nat.card {z : G // orderOf z = d}) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 7 →
      Nat.card {p : G × G // orderOf p.1 = 7 ∧ orderOf p.2 = 7 ∧ orderOf (p.1 * p.2) = 7} = 30) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 12 →
      Nat.card {p : G × G // orderOf p.1 = 12 ∧ orderOf p.2 = 12 ∧ orderOf (p.1 * p.2) = 12} = 0) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = 15 →
      Nat.card {p : G × G // orderOf p.1 = 15 ∧ orderOf p.2 = 15 ∧ orderOf (p.1 * p.2) = 15} = 24) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] (n : ℕ), 1 ≤ n → Nat.card G = n →
      ((∃ x y : G, orderOf x = n ∧ orderOf y = n ∧ orderOf (x * y) = n) ↔ Odd n)) := by
  refine ⟨fun G _ _ _ n d hn hd => order_pairs G n d hn hd, ?_, fun G _ _ d => pairs_count G d, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ h
    rw [order_pairs G 12 4 h (by norm_num)]; decide
  · intro G _ _ h
    rw [triple_count 7 G h]; decide
  · intro G _ _ h
    rw [triple_count 12 G h]; decide
  · intro G _ _ h
    rw [triple_count 15 G h]; decide +kernel
  · intro G _ _ n hn hG
    have : NeZero n := ⟨by omega⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    constructor
    · rintro ⟨x, y, hx, hy, hxy⟩
      rw [← Nat.not_even_iff_odd]
      intro heven
      have h2 : 2 ∣ n := even_iff_two_dvd.1 heven
      subst hG
      let e := zmodCyclicMulEquiv (G := G) inferInstance
      have key : ∀ g : G, orderOf g = Nat.card G →
          ZMod.castHom h2 (ZMod 2) (Multiplicative.toAdd (e.symm g)) = 1 := by
        intro g hg
        have h1 : orderOf (Multiplicative.ofAdd (Multiplicative.toAdd (e.symm g))) = Nat.card G := by
          rw [ofAdd_toAdd, MulEquiv.orderOf_eq, hg]
        rw [gen_iff] at h1
        have hu : IsUnit (Multiplicative.toAdd (e.symm g)) := by
          rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd (e.symm g)), ZMod.isUnit_iff_coprime]
          exact Nat.Coprime.symm h1
        have := hu.map (ZMod.castHom h2 (ZMod 2))
        revert this
        generalize ZMod.castHom h2 (ZMod 2) (Multiplicative.toAdd (e.symm g)) = z
        revert z; decide
      have h3 := key _ hxy
      rw [map_mul, toAdd_mul, map_add, key x hx, key y hy] at h3
      exact absurd h3 (by decide)
    · intro hodd
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
      rw [hG] at hg
      refine ⟨g, g, hg, hg, ?_⟩
      rw [← pow_two, Nat.Coprime.orderOf_pow, hg]
      rw [hg]; exact Nat.coprime_two_right.2 hodd

/-! ### Exercise 11 -/

theorem order12 (G : Type*) [Group G] (a b : G) (h : Commute a b) (ha : orderOf a = 4)
    (hb : orderOf b = 6) : orderOf (a * b) = 12 := by
  have ha4 : a ^ 4 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hb6 : b ^ 6 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have h12 : (a * b) ^ 12 = 1 := by
    rw [h.mul_pow, show 12 = 4 * 3 by rfl, pow_mul, ha4, show 4 * 3 = 6 * 2 by rfl, pow_mul, hb6]
    simp
  have h4 : (a * b) ^ 4 ≠ 1 := by
    rw [h.mul_pow, ha4, one_mul, Ne, ← orderOf_dvd_iff_pow_eq_one, hb]; decide
  have h6 : (a * b) ^ 6 ≠ 1 := by
    rw [h.mul_pow, hb6, mul_one, Ne, ← orderOf_dvd_iff_pow_eq_one, ha]; decide
  have hd := orderOf_dvd_of_pow_eq_one h12
  rw [Ne, ← orderOf_dvd_iff_pow_eq_one] at h4 h6
  have hle := Nat.le_of_dvd (by norm_num) hd
  have h0 := Nat.pos_of_dvd_of_pos hd (by norm_num)
  generalize orderOf (a * b) = k at *
  interval_cases k <;> omega

/-- `x.grp.foundations.mixed-sheet.11.solution` -/
theorem sheet11 :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 4 → orderOf b = 6 →
      Nat.card (zpowers a ⊓ zpowers b : Subgroup G) ∣ 2) ∧
    (addOrderOf (3 : ZMod 12) = 4 ∧ addOrderOf (2 : ZMod 12) = 6 ∧
      (2 : ℕ) • (3 : ZMod 12) = (3 : ℕ) • (2 : ZMod 12) ∧ (2 : ℕ) • (3 : ZMod 12) ≠ 0 ∧
      (3 : ZMod 12) + 2 = 5 ∧ addOrderOf (5 : ZMod 12) = 12 ∧
      AddSubgroup.zmultiples (3 : ZMod 12) ⊓ AddSubgroup.zmultiples 2 ≠ ⊥) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute a b → orderOf a = 4 → orderOf b = 6 →
      orderOf (a * b) = 12) := by
  refine ⟨?_, ?_, order12⟩
  · intro G _ a b ha hb
    have h1 := Subgroup.card_dvd_of_le (inf_le_left : zpowers a ⊓ zpowers b ≤ zpowers a)
    have h2 := Subgroup.card_dvd_of_le (inf_le_right : zpowers a ⊓ zpowers b ≤ zpowers b)
    rw [Nat.card_zpowers, ha] at h1
    rw [Nat.card_zpowers, hb] at h2
    exact Nat.dvd_gcd h1 h2
  · have o : ∀ (x : ZMod 12) (k : ℕ), 0 < k → k • x = 0 → (∀ m < k, 0 < m → m • x ≠ 0) →
        addOrderOf x = k := fun x k hk h1 h2 => (addOrderOf_eq_iff hk).2 ⟨h1, h2⟩
    refine ⟨o _ _ (by norm_num) (by decide) (by decide), o _ _ (by norm_num) (by decide) (by decide),
      by decide, by decide, by decide, o _ _ (by norm_num) (by decide) (by decide), ?_⟩
    intro h
    have h6 : (6 : ZMod 12) ∈ AddSubgroup.zmultiples (3 : ZMod 12) ⊓ AddSubgroup.zmultiples 2 :=
      ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩
    rw [h, AddSubgroup.mem_bot] at h6
    exact absurd h6 (by decide)

/-! ### Exercise 12 -/

/-- Heisenberg group over `F_3`: `(a, b, c)` stands for the unitriangular matrix. -/
@[ext] structure Heis where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

instance : Fintype Heis :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3 × ZMod 3)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2⟩, invFun := fun h => (h.a, h.b, h.c)
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem Heis.mul_def (x y : Heis) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl
theorem Heis.one_def : (1 : Heis) = ⟨0, 0, 0⟩ := rfl
theorem Heis.inv_def (x : Heis) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ := rfl

instance : Group Heis := Group.ofLeftAxioms
  (fun x y z => by
    ext <;> simp only [Heis.mul_def] <;> ring)
  (fun x => by
    ext <;> simp [Heis.mul_def, Heis.one_def])
  (fun x => by
    ext <;> simp only [Heis.mul_def, Heis.inv_def, Heis.one_def] <;> ring)

theorem heis_cube : ∀ x : Heis, x ^ 3 = 1 := by decide
theorem heis_noncomm : ¬ ∀ x y : Heis, x * y = y * x := by decide

theorem card_subgroups_eq (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Nat.card (Subgroup G) =
      (Finset.univ.filter (fun s : Finset G => 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s)).card := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun H => ⟨Finset.univ.filter (· ∈ H), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨H.one_mem, fun a ha b hb => H.mul_mem ha hb⟩⟩
      invFun := fun s => subgroupOfIdempotent s.1 ⟨1, s.2.1⟩ (by
        ext x
        rw [Set.mem_mul]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩; exact s.2.2 a ha b hb
        · intro hx; exact ⟨1, s.2.1, x, hx, one_mul x⟩)
      left_inv := fun H => by
        ext x
        change x ∈ Finset.univ.filter (· ∈ H) ↔ x ∈ H
        simp
      right_inv := fun s => by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rfl }

abbrev C33 := Multiplicative (ZMod 3 × ZMod 3)

/-- `x.grp.foundations.mixed-sheet.12.solution` -/
theorem sheet12 :
    (Infinite (ℕ → DihedralGroup 4) ∧ (¬ ∀ x y : ℕ → DihedralGroup 4, x * y = y * x) ∧
      ∀ x : ℕ → DihedralGroup 4, x ^ 4 = 1) ∧
    (Nat.card C33 = 9 ∧ Odd (Nat.card C33) ∧ ¬ IsCyclic C33 ∧
      ∀ H : Subgroup C33, H ≠ ⊤ → IsCyclic H) ∧
    ((∀ x y : C33, x * y = y * x) ∧ ¬ IsCyclic C33 ∧
      (¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x) ∧ ¬ IsCyclic (Equiv.Perm (Fin 3)) ∧
      Nat.card (Subgroup C33) = 6 ∧ Nat.card (Subgroup (Equiv.Perm (Fin 3))) = 6 ∧
      (¬ ∀ x y : QuaternionGroup 2, x * y = y * x) ∧ ¬ IsCyclic (QuaternionGroup 2) ∧
      Nat.card (Subgroup (QuaternionGroup 2)) = 6) ∧
    (Nat.card (Heis × Multiplicative (ZMod 2)) = 54 ∧
      (∀ x y : Heis × Multiplicative (ZMod 2), (x * y) ^ 3 = x ^ 3 * y ^ 3) ∧
      (∃ x : Heis × Multiplicative (ZMod 2), x ^ 3 ≠ 1) ∧
      ¬ ∀ x y : Heis × Multiplicative (ZMod 2), x * y = y * x) := by
  have nc : ¬ IsCyclic C33 := by
    rintro ⟨g, hg⟩
    have h1 : orderOf g = Nat.card C33 := orderOf_eq_card_of_forall_mem_zpowers hg
    have h2 : g ^ 3 = 1 := (by decide : ∀ x : C33, x ^ 3 = 1) g
    have h3 := orderOf_le_of_pow_eq_one (by norm_num) h2
    have h4 : Nat.card C33 = 9 := by simp
    omega
  have dnc : ∀ (G : Type) [Group G], (¬ ∀ x y : G, x * y = y * x) → ¬ IsCyclic G := by
    intro G _ h hc
    exact h fun x y => by
      obtain ⟨g, hg⟩ := hc.exists_generator
      obtain ⟨i, rfl⟩ := hg x
      obtain ⟨j, rfl⟩ := hg y
      exact zpow_mul_comm g i j
  have s3 : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide
  have q8 : ¬ ∀ x y : QuaternionGroup 2, x * y = y * x := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨by simp, by simp; decide, nc, ?_⟩,
    ⟨fun x y => mul_comm x y, nc, s3, dnc _ s3, ?_, ?_, q8, dnc _ q8, ?_⟩, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · intro h
    have h' : ∀ a b : DihedralGroup 4, a * b = b * a := fun a b =>
      congrFun (h (fun _ => a) (fun _ => b)) 0
    exact absurd h' (by decide)
  · intro x
    funext n
    have : ∀ a : DihedralGroup 4, a ^ 4 = 1 := by decide
    exact this (x n)
  · intro H hH
    have h9 : Nat.card C33 = 3 ^ 2 := by simp
    have hd : Nat.card H ∣ 3 ^ 2 := h9 ▸ Subgroup.card_subgroup_dvd_card H
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have : k ≠ 2 := by
      rintro rfl
      exact hH (Subgroup.eq_top_of_card_eq H (he.trans h9.symm))
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.1 (by simpa using he)).1
      infer_instance
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact isCyclic_of_prime_card (p := 3) (by simpa using he)
  · rw [card_subgroups_eq]; decide +kernel
  · rw [card_subgroups_eq]; decide +kernel
  · rw [card_subgroups_eq]; decide +kernel
  · rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide
  · intro x y
    have h1 : ∀ z : Heis × Multiplicative (ZMod 2), z ^ 3 = (1, z.2) := by
      intro z
      ext1
      · exact heis_cube z.1
      · have : ∀ w : Multiplicative (ZMod 2), w ^ 3 = w := by decide
        exact this z.2
    rw [h1, h1, h1]; simp
  · refine ⟨(1, Multiplicative.ofAdd 1), fun h => ?_⟩
    have := congrArg Prod.snd h
    exact absurd this (by decide)
  · intro h
    exact heis_noncomm fun a b => congrArg Prod.fst (h (a, 1) (b, 1))

/-! ### Exercise 14 -/

theorem power_rule (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (n k : ℕ) (hn : Nat.card G = n)
    (a : G) :
    ((∃ x : G, x ^ k = a) ↔ a ^ (n / Nat.gcd k n) = 1) ∧
    ((∃ x : G, x ^ k = a) → Nat.card {x : G // x ^ k = a} = Nat.gcd k n) := by
  have hn0 : n ≠ 0 := hn ▸ Nat.card_pos.ne'
  have hd0 : 0 < Nat.gcd k n := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hn0)
  set d := Nat.gcd k n with hd
  have hdn : d ∣ n := Nat.gcd_dvd_right _ _
  have hker : Nat.card (powMonoidHom k : G →* G).ker = d := by
    rw [IsCyclic.card_powMonoidHom_ker, hn, Nat.gcd_comm]
  have hrange : (powMonoidHom k : G →* G).range = (powMonoidHom (n / d) : G →* G).ker := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, rfl⟩
      change (x ^ k) ^ (n / d) = 1
      rw [← pow_mul, ← Nat.mul_div_assoc _ hdn, Nat.mul_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _),
        pow_mul, ← hn, pow_card_eq_one', one_pow]
    · have h1 := Subgroup.card_mul_index (powMonoidHom k : G →* G).ker
      rw [Subgroup.index_ker, hker, hn] at h1
      rw [IsCyclic.card_powMonoidHom_ker, hn, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdn)]
      exact (Nat.div_eq_of_eq_mul_right hd0 h1.symm).le
  constructor
  · change a ∈ (powMonoidHom k : G →* G).range ↔ a ∈ (powMonoidHom (n / d) : G →* G).ker
    rw [hrange]
  · rintro ⟨x0, hx0⟩
    rw [← hker]
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft x0⁻¹) fun x => ?_)
    change x ^ k = a ↔ (x0⁻¹ * x) ^ k = 1
    rw [mul_pow, inv_pow, hx0, inv_mul_eq_one, eq_comm]

/-- `x.grp.foundations.mixed-sheet.14.solution` -/
theorem sheet14 :
    (∀ (G : Type*) [CommGroup G] [Finite G] [IsCyclic G] (n k : ℕ), Nat.card G = n → 1 ≤ k →
      ∀ a : G, ((∃ x : G, x ^ k = a) ↔ a ^ (n / Nat.gcd k n) = 1) ∧
        ((∃ x : G, x ^ k = a) → Nat.card {x : G // x ^ k = a} = Nat.gcd k n)) ∧
    ((Finset.univ.filter (fun x : ZMod 31 => x ≠ 0 ∧ x ^ 6 = 1)) = {1, 5, 6, 25, 26, 30}) ∧
    ((Finset.univ.filter (fun x : ZMod 31 => x ≠ 0 ∧ x ^ 6 = 2)) = {2, 10, 12, 19, 21, 29}) ∧
    ((Finset.univ.filter (fun x : ZMod 31 => x ≠ 0 ∧ x ^ 10 = 25)).card = 10) ∧
    ((Finset.univ.filter (fun x : ZMod 31 => x ≠ 0 ∧ x ^ 7 = 5)) = {5}) ∧
    ((Finset.univ.filter (fun x : ZMod 31 => x ≠ 0 ∧ x ^ 6 = 3)) = ∅) ∧
    (({1, 5, 6, 25, 26, 30} : Finset (ZMod 31)).card = 6 ∧
      ({2, 10, 12, 19, 21, 29} : Finset (ZMod 31)).card = 6) := by
  refine ⟨fun G _ _ _ n k hn _ a => power_rule G n k hn a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-! ### Exercise 15 -/

/-- `x.grp.foundations.mixed-sheet.15.solution` -/
theorem sheet15 :
    (∀ (G : Type*) [Group G] (g : G) (j k : ℤ), g ^ (j + k) = g ^ j * g ^ k) ∧
    (∀ (G : Type*) [Group G] (g x y : G), g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹)) ∧
    ((∀ (G : Type*) [Group G] (a : G), (∀ x y : G, a * (x * y) = (a * x) * (a * y)) ↔ a = 1) ∧
      ¬ (∀ (G : Type) [Group G] (a x y : G), a * (x * y) = (a * x) * (a * y))) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y)⁻¹ = x⁻¹ * y⁻¹) ↔ (∀ x y : G, x * y = y * x)) ∧
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) ↔ (∀ x y : G, x * y = y * x)) ∧
    ¬ (∀ (G : Type) [Group G], (∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) →
        ∀ x y : G, x * y = y * x) := by
  refine ⟨fun G _ g j k => zpow_add g j k, fun G _ g x y => by group, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ a
    constructor
    · intro h
      have := h 1 1
      simpa using this
    · rintro rfl x y; simp
  · intro h
    exact absurd (h (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1) 1 1) (by decide)
  · intro G _
    constructor
    · intro h x y
      have := h x⁻¹ y⁻¹
      simpa using this.symm
    · intro h x y
      rw [mul_inv_rev]; exact h _ _
  · intro G _
    have key : ∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2 ↔ x * y = y * x := by
      intro x y
      have h1 : (x * y) ^ 2 = x * (y * x) * y := by simp only [pow_two, mul_assoc]
      have h2 : x ^ 2 * y ^ 2 = x * (x * y) * y := by simp only [pow_two, mul_assoc]
      rw [h1, h2, mul_left_inj, mul_right_inj, eq_comm]
    exact forall₂_congr key
  · intro h
    refine heis_noncomm (h Heis fun x y => ?_)
    rw [heis_cube, heis_cube, heis_cube, one_mul]

/-! ### Exercise 16: the rotations of the cube, as `SO(3, ℤ)` -/

abbrev R := Matrix.specialOrthogonalGroup (Fin 3) ℤ

/-- The four space diagonals. -/
def diag : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

def rot (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((∑ i, diag (σ i) r * diag i c) / 4)

def unitVec : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

theorem rot_orth : ∀ σ, rot σ * (rot σ).transpose = 1 := by decide +kernel
theorem rot_det : ∀ σ, (rot σ).det = 1 := by
  simp only [Matrix.det_fin_three]; decide +kernel
theorem rot_mul : ∀ σ τ, rot (σ * τ) = rot σ * rot τ := by decide +kernel
theorem rot_inj : ∀ σ τ, rot σ = rot τ → σ = τ := by decide +kernel

theorem rot_surj_aux : ∀ k : Fin 3 → Fin 6,
    let N : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i => unitVec (k i);
    N * N.transpose = 1 → N 0 0 * N 1 1 * N 2 2 - N 0 0 * N 1 2 * N 2 1 - N 0 1 * N 1 0 * N 2 2
      + N 0 1 * N 1 2 * N 2 0 + N 0 2 * N 1 0 * N 2 1 - N 0 2 * N 1 1 * N 2 0 = 1 →
    ∃ σ, rot σ = N := by decide +kernel

theorem unit_row (a b c : ℤ) (h : a * a + b * b + c * c = 1) : ∃ k, ![a, b, c] = unitVec k := by
  have bound : ∀ x : ℤ, x * x ≤ 1 → -1 ≤ x ∧ x ≤ 1 := by
    intro x hx
    constructor <;> nlinarith
  obtain ⟨a1, a2⟩ := bound a (by nlinarith [mul_self_nonneg b, mul_self_nonneg c])
  obtain ⟨b1, b2⟩ := bound b (by nlinarith [mul_self_nonneg a, mul_self_nonneg c])
  obtain ⟨c1, c2⟩ := bound c (by nlinarith [mul_self_nonneg b, mul_self_nonneg a])
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide

theorem rot_mem (σ) : rot σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℤ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rot_orth σ, rot_det σ⟩

def rotHom : Equiv.Perm (Fin 4) →* R :=
  MonoidHom.mk' (fun σ => ⟨rot σ, rot_mem σ⟩) fun σ τ => Subtype.ext (rot_mul σ τ)

theorem rotHom_bij : Function.Bijective rotHom := by
  refine ⟨fun σ τ h => rot_inj σ τ (congrArg Subtype.val h), ?_⟩
  rintro ⟨M, hM⟩
  have hM' := hM
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hM'
  obtain ⟨ho, hd⟩ := hM'
  have ho : M * M.transpose = 1 := ho
  have hrow : ∀ i, ∃ k, M i = unitVec k := by
    intro i
    have := congrFun (congrFun ho i) i
    rw [Matrix.mul_apply, Fin.sum_univ_three] at this
    simp only [Matrix.transpose_apply, Matrix.one_apply_eq] at this
    obtain ⟨k, hk⟩ := unit_row _ _ _ this
    refine ⟨k, ?_⟩
    rw [← hk]; funext j; fin_cases j <;> rfl
  choose k hk using hrow
  have hN : M = Matrix.of fun i => unitVec (k i) := by
    funext i; exact hk i
  rw [Matrix.det_fin_three] at hd
  obtain ⟨σ, hσ⟩ := rot_surj_aux k (hN ▸ ho) (hN ▸ hd)
  exact ⟨σ, Subtype.ext (hσ.trans hN.symm)⟩

noncomputable def rotEquiv : Equiv.Perm (Fin 4) ≃* R := MulEquiv.ofBijective rotHom rotHom_bij

theorem R_count (p : R → Prop) (q : Equiv.Perm (Fin 4) → Prop) [DecidablePred q]
    (h : ∀ σ, q σ ↔ p (rotEquiv σ)) :
    Nat.card {x : R // p x} = (Finset.univ.filter q).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquiv rotEquiv.toEquiv h)).symm

theorem R_order (d : ℕ) (hd : 0 < d) :
    Nat.card {x : R // orderOf x = d} = (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin 4) => σ ^ d = 1 ∧ ∀ m < d, 0 < m → σ ^ m ≠ 1)).card := by
  refine R_count _ _ fun σ => ?_
  rw [MulEquiv.orderOf_eq, orderOf_eq_iff hd]

theorem R_roots (d : ℕ) :
    Nat.card {x : R // x ^ d = 1} =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => σ ^ d = 1)).card := by
  refine R_count _ _ fun σ => ?_
  rw [← map_pow, MulEquiv.map_eq_one_iff]

theorem R_cyclic (d c t : ℕ) (hd : 1 ≤ d) (ht : d.totient = t) (ht0 : 0 < t)
    (h : Nat.card {x : R // orderOf x = d} = t * c) :
    Nat.card {H : Subgroup R // IsCyclic H ∧ Nat.card H = d} = c := by
  have : Finite R := Finite.of_equiv _ rotEquiv.toEquiv
  have key := ((Arche.Lessons.GroupProofs.Foundations.CyclicSubgroupCounts.elements_by_cyclic_subgroup
    R hd).2.2 this).1
  rw [h, ht] at key
  rw [Nat.eq_of_mul_eq_mul_left ht0 key]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun H => ?_)
  rw [Subgroup.isCyclic_iff_exists_zpowers_eq]

/-- `x.grp.foundations.mixed-sheet.16.solution` -/
theorem sheet16 :
    Nat.card R = 24 ∧
    (Nat.card {x : R // orderOf x = 1} = 1 ∧ Nat.card {x : R // orderOf x = 2} = 9 ∧
      Nat.card {x : R // orderOf x = 3} = 8 ∧ Nat.card {x : R // orderOf x = 4} = 6) ∧
    (∀ x : R, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 4) ∧
    (Nat.card {H : Subgroup R // IsCyclic H ∧ Nat.card H = 1} = 1 ∧
      Nat.card {H : Subgroup R // IsCyclic H ∧ Nat.card H = 2} = 9 ∧
      Nat.card {H : Subgroup R // IsCyclic H ∧ Nat.card H = 3} = 4 ∧
      Nat.card {H : Subgroup R // IsCyclic H ∧ Nat.card H = 4} = 3) ∧
    (Nat.card {x : R // x ^ 1 = 1} = 1 ∧ Nat.card {x : R // x ^ 2 = 1} = 10 ∧
      Nat.card {x : R // x ^ 3 = 1} = 9 ∧ Nat.card {x : R // x ^ 4 = 1} = 16 ∧
      Nat.card {x : R // x ^ 6 = 1} = 18 ∧ Nat.card {x : R // x ^ 8 = 1} = 16 ∧
      Nat.card {x : R // x ^ 12 = 1} = 24 ∧ Nat.card {x : R // x ^ 24 = 1} = 24) ∧
    IsLeast {m : ℕ | 1 ≤ m ∧ ∀ x : R, x ^ m = 1} 12 ∧
    ¬ IsCyclic R ∧ ¬ (∀ x y : R, x * y = y * x) := by
  have o1 : Nat.card {x : R // orderOf x = 1} = 1 := by rw [R_order 1 (by norm_num)]; decide +kernel
  have o2 : Nat.card {x : R // orderOf x = 2} = 9 := by rw [R_order 2 (by norm_num)]; decide +kernel
  have o3 : Nat.card {x : R // orderOf x = 3} = 8 := by rw [R_order 3 (by norm_num)]; decide +kernel
  have o4 : Nat.card {x : R // orderOf x = 4} = 6 := by rw [R_order 4 (by norm_num)]; decide +kernel
  have nab : ¬ (∀ x y : R, x * y = y * x) := by
    intro h
    have h' : ∀ a b : Equiv.Perm (Fin 4), a * b = b * a := fun a b => by
      apply rotEquiv.injective
      rw [map_mul, map_mul]; exact h _ _
    exact absurd h' (by decide +kernel)
  have pows : ∀ σ : Equiv.Perm (Fin 4), σ ^ 1 = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by
    decide +kernel
  refine ⟨?_, ⟨o1, o2, o3, o4⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩, ?_, nab⟩
  · rw [← Nat.card_congr rotEquiv.toEquiv, Nat.card_eq_fintype_card]; decide
  · intro x
    obtain ⟨σ, rfl⟩ := rotEquiv.surjective x
    rw [MulEquiv.orderOf_eq]
    have h4 : ∀ d : ℕ, 0 < d → d ≤ 4 → σ ^ d = 1 →
        orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
      intro d hd hd4 h
      have h1 := orderOf_le_of_pow_eq_one hd h
      have h2 : 0 < orderOf σ := orderOf_pos σ
      omega
    rcases pows σ with h | h | h | h
    · exact h4 1 (by norm_num) (by norm_num) h
    · exact h4 2 (by norm_num) (by norm_num) h
    · exact h4 3 (by norm_num) (by norm_num) h
    · exact h4 4 (by norm_num) (by norm_num) h
  · exact R_cyclic 1 1 1 (by norm_num) (by decide) (by norm_num) (by rw [o1])
  · exact R_cyclic 2 9 1 (by norm_num) (by decide) (by norm_num) (by rw [o2])
  · exact R_cyclic 3 4 2 (by norm_num) (by decide) (by norm_num) (by rw [o3])
  · exact R_cyclic 4 3 2 (by norm_num) (by decide) (by norm_num) (by rw [o4])
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [R_roots] <;> decide +kernel
  · intro x
    obtain ⟨σ, rfl⟩ := rotEquiv.surjective x
    have : ∀ σ : Equiv.Perm (Fin 4), σ ^ 12 = 1 := by decide +kernel
    rw [← map_pow, this, map_one]
  · rintro m ⟨hm, h⟩
    by_contra hlt
    have h' : ∀ σ : Equiv.Perm (Fin 4), σ ^ m = 1 := fun σ => by
      apply rotEquiv.injective
      rw [map_pow, map_one]; exact h _
    have no : ∀ k < 12, 1 ≤ k → ¬ ∀ σ : Equiv.Perm (Fin 4), σ ^ k = 1 := by decide +kernel
    exact no m (by omega) hm h'
  · rintro ⟨g, hg⟩
    exact nab fun x y => by
      obtain ⟨i, rfl⟩ := hg x
      obtain ⟨j, rfl⟩ := hg y
      exact zpow_mul_comm g i j

/-! ### Exercise 17 -/

def evenDiff : AddSubgroup (ℤ × ℤ) where
  carrier := {p | Even (p.1 - p.2)}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq, Int.even_sub, Prod.fst_add, Prod.snd_add, Int.even_add] at *
    tauto
  neg_mem' := by
    intro p hp
    simpa [Int.even_sub] using hp

/-- `x.grp.foundations.mixed-sheet.17.solution` -/
theorem sheet17 :
    (∀ a b : ℤ, (a, b) ≠ 0 →
      (∀ H : AddSubgroup (ℤ × ℤ), ((∃ x, AddSubgroup.zmultiples x = H) ∧ (a, b) ∈ H) ↔
        ∃ d ∈ (Int.gcd a b).divisors, H = AddSubgroup.zmultiples (a / d, b / d)) ∧
      Set.InjOn (fun d : ℕ => AddSubgroup.zmultiples ((a / d, b / d) : ℤ × ℤ))
        (Int.gcd a b).divisors) ∧
    (Nat.card {H : AddSubgroup (ℤ × ℤ) //
        (∃ x, AddSubgroup.zmultiples x = H) ∧ ((12, 18) : ℤ × ℤ) ∈ H} = 4 ∧
      (∀ x ∈ [((12, 18) : ℤ × ℤ), (6, 9), (4, 6)],
        AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples ((2, 3) : ℤ × ℤ))) ∧
    (∃ D : AddSubgroup (ℤ × ℤ), (∀ p : ℤ × ℤ, p ∈ D ↔ Even (p.1 - p.2)) ∧
      D = AddSubgroup.closure {(1, 1), (0, 2)} ∧ ¬ IsAddCyclic D ∧
      (¬ ∃ A B : AddSubgroup ℤ, D = A.prod B) ∧ Nonempty (ℤ × ℤ ≃+ D) ∧ D ≠ ⊤ ∧
      ¬ Nonempty (AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≃+ ℤ × ℤ) ∧
      AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≠ ⊥) := by
  have part : ∀ a b : ℤ, (a, b) ≠ 0 →
      (∀ H : AddSubgroup (ℤ × ℤ), ((∃ x, AddSubgroup.zmultiples x = H) ∧ (a, b) ∈ H) ↔
        ∃ d ∈ (Int.gcd a b).divisors, H = AddSubgroup.zmultiples (a / d, b / d)) ∧
      Set.InjOn (fun d : ℕ => AddSubgroup.zmultiples ((a / d, b / d) : ℤ × ℤ))
        (Int.gcd a b).divisors := by
    intro a b hab
    have hg : Int.gcd a b ≠ 0 := by
      rw [Ne, Int.gcd_eq_zero_iff]
      rintro ⟨rfl, rfl⟩; exact hab rfl
    have hmul : ∀ d ∈ (Int.gcd a b).divisors, (d : ℤ) ≠ 0 ∧ (d : ℤ) * (a / d) = a ∧
        (d : ℤ) * (b / d) = b := by
      intro d hd
      have hdg := (Nat.mem_divisors.1 hd).1
      have h0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      refine ⟨by exact_mod_cast h0, Int.mul_ediv_cancel' ?_, Int.mul_ediv_cancel' ?_⟩
      · exact (Int.natCast_dvd_natCast.2 hdg).trans (Int.gcd_dvd_left _ _)
      · exact (Int.natCast_dvd_natCast.2 hdg).trans (Int.gcd_dvd_right _ _)
    refine ⟨fun H => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨⟨⟨c, f⟩, rfl⟩, hm⟩
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk
      obtain ⟨h1, h2⟩ := hk
      have hk0 : k ≠ 0 := by
        rintro rfl
        simp at h1 h2
        exact hab (by rw [← h1, ← h2]; rfl)
      refine ⟨k.natAbs, Nat.mem_divisors.2 ⟨?_, hg⟩, ?_⟩
      · rw [← Int.natCast_dvd_natCast]
        exact Int.natAbs_dvd.2 (Int.dvd_coe_gcd ⟨c, h1.symm⟩ ⟨f, h2.symm⟩)
      · rcases Int.natAbs_eq k with e | e
        · have hn : (k.natAbs : ℤ) ≠ 0 := by rw [← e]; exact hk0
          rw [e] at h1 h2
          rw [← h1, ← h2, Int.mul_ediv_cancel_left _ hn, Int.mul_ediv_cancel_left _ hn]
        · have hn : (k.natAbs : ℤ) ≠ 0 := by
            intro h; rw [h] at e; exact hk0 (by simpa using e)
          rw [e, neg_mul] at h1 h2
          rw [← h1, ← h2, Int.neg_ediv_of_dvd (dvd_mul_right _ _),
            Int.neg_ediv_of_dvd (dvd_mul_right _ _), Int.mul_ediv_cancel_left _ hn,
            Int.mul_ediv_cancel_left _ hn]
          have : ((-c, -f) : ℤ × ℤ) = -(c, f) := rfl
          rw [this]
          apply le_antisymm <;> rw [AddSubgroup.zmultiples_le]
          · simpa using neg_mem (AddSubgroup.mem_zmultiples (-((c, f) : ℤ × ℤ)))
          · exact neg_mem (AddSubgroup.mem_zmultiples _)
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨_, h1, h2⟩ := hmul d hd
      refine ⟨⟨_, rfl⟩, AddSubgroup.mem_zmultiples_iff.2 ⟨d, ?_⟩⟩
      rw [Prod.smul_mk, smul_eq_mul, smul_eq_mul, h1, h2]
    · intro d hd d' hd' h
      obtain ⟨hd0, h1, h2⟩ := hmul d hd
      obtain ⟨_, h1', h2'⟩ := hmul d' hd'
      have h' : AddSubgroup.zmultiples ((a / d, b / d) : ℤ × ℤ) =
          AddSubgroup.zmultiples (a / d', b / d') := h
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
        (h' ▸ AddSubgroup.mem_zmultiples ((a / d, b / d) : ℤ × ℤ))
      obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1
        (h'.symm ▸ AddSubgroup.mem_zmultiples ((a / d', b / d') : ℤ × ℤ))
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
      have key : ∀ (x x' c : ℤ), k * x' = x → l * x = x' → (d : ℤ) * x = c → (d' : ℤ) * x' = c →
          c ≠ 0 → d = d' := by
        intro x x' c e1 e2 e3 e4 hc
        have hx : x ≠ 0 := by rintro rfl; rw [mul_zero] at e3; exact hc e3.symm
        have hkl : k * l = 1 := by
          have : (k * l) * x = 1 * x := by rw [mul_assoc, e2, e1, one_mul]
          exact mul_right_cancel₀ hx this
        have e5 : (d : ℤ) * k = d' := by
          have hx' : x' ≠ 0 := by rintro rfl; rw [mul_zero] at e4; exact hc e4.symm
          have : ((d : ℤ) * k) * x' = d' * x' := by rw [mul_assoc, e1, e3, e4]
          exact mul_right_cancel₀ hx' this
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hkl with rfl | rfl <;> omega
      rcases (show a ≠ 0 ∨ b ≠ 0 by
        by_contra hc; push Not at hc; exact hab (by rw [hc.1, hc.2]; rfl)) with ha | hb
      · exact key _ _ a hk.1 hl.1 h1 h1' ha
      · exact key _ _ b hk.2 hl.2 h2 h2' hb
  refine ⟨part, ⟨?_, ?_⟩, evenDiff, fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := part 12 18 (by decide)
    have hgcd : Int.gcd 12 18 = 6 := by decide
    classical
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun H =>
      H ∈ (Int.gcd 12 18).divisors.image
        (fun d : ℕ => AddSubgroup.zmultiples ((12 / d, 18 / d) : ℤ × ℤ))) fun H => by
        rw [h1 H, Finset.mem_image]
        exact ⟨fun ⟨d, hd, e⟩ => ⟨d, hd, e.symm⟩, fun ⟨d, hd, e⟩ => ⟨d, hd, e.symm⟩⟩),
      Nat.card_eq_finsetCard, Finset.card_image_of_injOn h2, hgcd]
    decide
  · intro x hx
    rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨6, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  · apply le_antisymm
    · intro p (hp : Even (p.1 - p.2))
      obtain ⟨t, ht⟩ := hp
      have : p = p.1 • ((1, 1) : ℤ × ℤ) + (-t) • ((0, 2) : ℤ × ℤ) := by
        ext <;> simp <;> omega
      rw [this]
      exact add_mem (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
        (zsmul_mem (AddSubgroup.subset_closure (by simp)) _)
    · rw [AddSubgroup.closure_le]
      rintro x (rfl | rfl)
      · change Even ((1 : ℤ) - 1); decide
      · change Even ((0 : ℤ) - 2); decide
  · rintro ⟨⟨⟨c, f⟩, _⟩, hg⟩
    have m1 : ((1, 1) : ℤ × ℤ) ∈ evenDiff := by change Even ((1:ℤ) - 1); decide
    have m2 : ((0, 2) : ℤ × ℤ) ∈ evenDiff := by change Even ((0:ℤ) - 2); decide
    obtain ⟨k, hk⟩ := hg ⟨_, m1⟩
    obtain ⟨l, hl⟩ := hg ⟨_, m2⟩
    have hk' := congrArg Subtype.val hk
    have hl' := congrArg Subtype.val hl
    simp only [AddSubgroup.coe_zsmul, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk' hl'
    have hc : c ≠ 0 := by rintro rfl; simp at hk'
    have hl0 : l = 0 := by
      rcases mul_eq_zero.1 hl'.1 with h | h
      · exact h
      · exact absurd h hc
    rw [hl0] at hl'; simp at hl'
  · rintro ⟨A, B, h⟩
    have m1 : ((1, 1) : ℤ × ℤ) ∈ A.prod B := by
      rw [← h]; change Even ((1:ℤ) - 1); decide
    have m2 : ((1, 0) : ℤ × ℤ) ∈ A.prod B := ⟨m1.1, B.zero_mem⟩
    rw [← h] at m2
    change Even ((1:ℤ) - 0) at m2
    exact absurd m2 (by decide)
  · have mem : ∀ p : ℤ × ℤ, ((p.1, p.1 + 2 * p.2) : ℤ × ℤ) ∈ evenDiff := by
      intro p; change Even (p.1 - (p.1 + 2 * p.2))
      exact ⟨-p.2, by ring⟩
    let f : ℤ × ℤ →+ evenDiff := AddMonoidHom.mk' (fun p => ⟨_, mem p⟩) fun p q => by
      ext <;> simp <;> ring
    refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩⟩
    · intro p q h
      have := congrArg Subtype.val h
      simp only [f, AddMonoidHom.mk'_apply, Prod.mk.injEq] at this
      ext <;> omega
    · rintro ⟨x, hx⟩
      obtain ⟨t, ht⟩ := (show Even (x.1 - x.2) from hx)
      refine ⟨(x.1, -t), Subtype.ext ?_⟩
      ext <;> simp [f] <;> omega
  · intro h
    have : ((1, 0) : ℤ × ℤ) ∈ evenDiff := h ▸ trivial
    change Even ((1:ℤ) - 0) at this
    exact absurd this (by decide)
  · rintro ⟨e⟩
    have : IsAddCyclic (ℤ × ℤ) := isAddCyclic_of_surjective e.toAddMonoidHom e.surjective
    obtain ⟨⟨c, f⟩, hg⟩ := this.exists_generator
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (1, 0))
    obtain ⟨l, hl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (0, 1))
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
    have hc : c ≠ 0 := by rintro rfl; simp at hk
    have hl0 : l = 0 := (mul_eq_zero.1 hl.1).resolve_right hc
    rw [hl0] at hl; simp at hl
  · rw [Ne, AddSubgroup.zmultiples_eq_bot]; decide

/-! ### Exercise 18 -/

theorem sq_preimage (G : Type*) [Group G] (H : Subgroup G)
    (h : ∀ x y : G, x ^ 2 ∈ H → y ^ 2 ∈ H → Commute x y) :
    ∃ K : Subgroup G, ∀ x, x ∈ K ↔ x ^ 2 ∈ H := by
  refine ⟨{ carrier := {x | x ^ 2 ∈ H}, one_mem' := by simp, mul_mem' := ?_, inv_mem' := ?_ },
    fun _ => Iff.rfl⟩
  · intro x y hx hy
    change (x * y) ^ 2 ∈ H
    rw [(h x y hx hy).mul_pow]; exact mul_mem hx hy
  · intro x hx
    change x⁻¹ ^ 2 ∈ H
    rw [inv_pow]; exact inv_mem hx

/-- `x.grp.foundations.mixed-sheet.18.solution` -/
theorem sheet18 :
    (∀ (G : Type*) [Group G] (H : Subgroup G), (1 : G) ^ 2 ∈ H ∧ ∀ x : G, x ^ 2 ∈ H → x⁻¹ ^ 2 ∈ H) ∧
    (∀ (G : Type*) [Group G] (x y : G), (x * y) ^ 2 = x ^ 2 * y ^ 2 ↔ x * y = y * x) ∧
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1;
      let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2;
      (∀ x : Equiv.Perm (Fin 3), x ^ 2 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))) ↔
        x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨ x = Equiv.swap 1 2) ∧
      a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ (a * b) ^ 2 ≠ 1 ∧
      ¬ ∃ K : Subgroup (Equiv.Perm (Fin 3)),
        ∀ x, x ∈ K ↔ x ^ 2 ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (∀ x y : G, x ^ 2 ∈ H → y ^ 2 ∈ H → Commute x y) →
      ∃ K : Subgroup G, ∀ x, x ∈ K ↔ x ^ 2 ∈ H) ∧
    (∀ (G : Type*) [CommGroup G] (H : Subgroup G), ∃ K : Subgroup G, ∀ x, x ∈ K ↔ x ^ 2 ∈ H) := by
  refine ⟨fun G _ H => ⟨by simp, fun x hx => by rw [inv_pow]; exact inv_mem hx⟩, ?_, ?_,
    fun G _ H => ?_, fun G _ H => ?_⟩
  · intro G _ x y
    have h1 : (x * y) ^ 2 = x * (y * x) * y := by simp only [pow_two, mul_assoc]
    have h2 : x ^ 2 * y ^ 2 = x * (x * y) * y := by simp only [pow_two, mul_assoc]
    rw [h1, h2, mul_left_inj, mul_right_inj, eq_comm]
  · intro a b
    have h1 : a ^ 2 = 1 := by decide
    have h2 : b ^ 2 = 1 := by decide
    have h3 : (a * b) ^ 2 ≠ 1 := by decide
    refine ⟨?_, h1, h2, h3, ?_⟩
    · simp only [Subgroup.mem_bot]; decide
    · rintro ⟨K, hK⟩
      have := K.mul_mem ((hK a).2 (by simp [h1])) ((hK b).2 (by simp [h2]))
      rw [hK, Subgroup.mem_bot] at this
      exact h3 this
  · exact sq_preimage G H
  · exact sq_preimage G H fun x y _ _ => mul_comm x y

/-! ### Exercise 20 -/

theorem involution_product (T : Type*) [CommGroup T] [Fintype T] (h2 : ∀ x : T, x ^ 2 = 1)
    (u v : T) (hu : u ≠ 1) (hv : v ≠ 1) (huv : u ≠ v) : ∏ x : T, x = 1 := by
  classical
  have key : ∀ u : T, u ≠ 1 → ∏ x : T, x = u ^ (Fintype.card T / 2) := by
    intro u hu
    have hord : orderOf u = 2 := orderOf_eq_prime (h2 u) hu
    have hz : Nat.card (zpowers u) = 2 := by rw [Nat.card_zpowers, hord]
    have hmem : ∀ x : T, x ∈ zpowers u ↔ x = 1 ∨ x = u := by
      intro x
      constructor
      · rintro ⟨k, rfl⟩
        obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
        · left; change u ^ (2 * m) = 1
          rw [zpow_mul, zpow_ofNat, h2, one_zpow]
        · right; change u ^ (2 * m + 1) = u
          rw [zpow_add_one, zpow_mul, zpow_ofNat, h2, one_zpow, one_mul]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _
    let π : T → T ⧸ zpowers u := QuotientGroup.mk
    have := Fintype.ofFinite (T ⧸ zpowers u)
    have fib : ∀ q : T ⧸ zpowers u, ∏ x ∈ Finset.univ.filter (fun x => π x = q), x = u := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      have : Finset.univ.filter (fun x => π x = π y) = {y, y * u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, π]
        rw [eq_comm, QuotientGroup.eq, hmem, inv_mul_eq_one, inv_mul_eq_iff_eq_mul, eq_comm]
      change (∏ x ∈ Finset.univ.filter (fun x => π x = π y), x) = u
      rw [this, Finset.prod_pair]
      · rw [← mul_assoc, ← pow_two, h2, one_mul]
      · intro h
        exact hu (mul_left_cancel (a := y) (by rw [mul_one]; exact h.symm))
    have hcard : Fintype.card (T ⧸ zpowers u) = Fintype.card T / 2 := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup (zpowers u)
      rw [hz, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
      omega
    rw [← Finset.prod_fiberwise Finset.univ π (fun x => x), Finset.prod_congr rfl fun q _ => fib q,
      Finset.prod_const, Finset.card_univ, hcard]
  have e1 := key u hu
  have e2 := key v hv
  rcases Nat.even_or_odd (Fintype.card T / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [e1, hm, ← two_mul, pow_mul, h2, one_pow]
  · rw [e1, hm, pow_succ, pow_mul, h2, one_pow, one_mul] at e2
    rw [pow_succ, pow_mul, h2, one_pow, one_mul] at e2
    exact absurd e2 huv

theorem prod_one_or_unique (G : Type*) [CommGroup G] [Fintype G] (c : G) (hc : c ^ 2 = 1) (hc1 : c ≠ 1) :
    ∏ x : G, x = 1 ∨ ∏ x : G, x = c := by
  classical
  by_cases h : ∀ v : G, v ^ 2 = 1 → v ≠ 1 → v = c
  · have hP : ∏ x : G, x = ∏ x ∈ Finset.univ.filter (fun x : G => x ^ 2 = 1), x := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : G => x ^ 2 = 1)]
      have : ∏ x ∈ Finset.univ.filter (fun x : G => ¬ x ^ 2 = 1), x = 1 := by
        apply Finset.prod_involution (fun (x : G) _ => x⁻¹)
        · intro x _; exact mul_inv_cancel x
        · intro x hx _ he
          exact (Finset.mem_filter.1 hx).2 (by rw [pow_two]; nth_rw 1 [← he]; exact inv_mul_cancel x)
        · intro x hx; simpa using hx
        · intro x _; exact inv_inv x
      rw [this, mul_one]
    have : Finset.univ.filter (fun x : G => x ^ 2 = 1) = {1, c} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · exact Or.inr (h x hx hx1)
      · rintro (rfl | rfl)
        · simp
        · exact hc
    right
    rw [hP, this, Finset.prod_pair hc1.symm, one_mul]
  · push Not at h
    obtain ⟨v, hv, hv1, hvc⟩ := h
    left
    let T : Subgroup G := (powMonoidHom 2 : G →* G).ker
    have memT : ∀ x : G, x ∈ T ↔ x ^ 2 = 1 := fun _ => Iff.rfl
    have hP : ∏ x : G, x = ∏ x ∈ Finset.univ.filter (fun x : G => x ^ 2 = 1), x := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : G => x ^ 2 = 1)]
      have : ∏ x ∈ Finset.univ.filter (fun x : G => ¬ x ^ 2 = 1), x = 1 := by
        apply Finset.prod_involution (fun (x : G) _ => x⁻¹)
        · intro x _; exact mul_inv_cancel x
        · intro x hx _ he
          exact (Finset.mem_filter.1 hx).2 (by rw [pow_two]; nth_rw 1 [← he]; exact inv_mul_cancel x)
        · intro x hx; simpa using hx
        · intro x _; exact inv_inv x
      rw [this, mul_one]
    have hT : ∏ x : T, x = 1 := by
      refine involution_product T (fun x => Subtype.ext x.2) ⟨v, hv⟩ ⟨c, hc⟩ ?_ ?_ ?_
      · exact fun h => hv1 (congrArg Subtype.val h)
      · exact fun h => hc1 (congrArg Subtype.val h)
      · exact fun h => hvc (congrArg Subtype.val h)
    rw [hP]
    have := congrArg Subtype.val hT
    rw [SubmonoidClass.coe_finsetProd, OneMemClass.coe_one] at this
    refine Eq.trans ?_ this
    exact Finset.prod_subtype (Finset.univ.filter (fun x : G => x ^ 2 = 1)) (p := fun x => x ∈ T)
      (fun x => by rw [Finset.mem_filter, memT]; exact and_iff_right (Finset.mem_univ _))
      (fun x : G => x)

abbrev Qpos := Units.posSubgroup ℚ

theorem not_square_nat (n : ℕ) (hn : ¬ IsSquare n) (q : ℚ) : q * q ≠ n := by
  intro h
  exact hn (Rat.isSquare_natCast_iff.1 ⟨q, h.symm⟩)

theorem qpos_not_cyclic : ¬ IsCyclic Qpos := by
  rintro ⟨g, hg⟩
  have mk : ∀ n : ℕ, 0 < n → ¬ IsSquare n → ∃ m : ℤ, Odd m ∧ ((g : ℚˣ) : ℚ) ^ m = n := by
    intro n hn hns
    have hn' : (n : ℚ) ≠ 0 := by positivity
    have hpos : Units.mk0 (n : ℚ) hn' ∈ Qpos := by
      change (0 : ℚ) < n; positivity
    obtain ⟨m, hm⟩ := hg ⟨_, hpos⟩
    have hm' : ((g : ℚˣ) : ℚ) ^ m = n := by
      have := congrArg (fun x : Qpos => ((x : ℚˣ) : ℚ)) hm
      simpa using this
    refine ⟨m, ?_, hm'⟩
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    apply not_square_nat n hns (((g : ℚˣ) : ℚ) ^ k)
    rw [← zpow_add₀ (Units.ne_zero _), ← hk, hm']
  obtain ⟨a, ha, ea⟩ := mk 2 (by norm_num) Nat.prime_two.not_isSquare
  obtain ⟨b, hb, eb⟩ := mk 3 (by norm_num) Nat.prime_three.not_isSquare
  have h6 : ¬ IsSquare 6 := by
    rintro ⟨k, hk⟩
    have : k < 7 := by nlinarith
    interval_cases k <;> omega
  obtain ⟨k, hk⟩ := ha.add_odd hb
  apply not_square_nat 6 h6 (((g : ℚˣ) : ℚ) ^ k)
  rw [← zpow_add₀ (Units.ne_zero _), ← hk, zpow_add₀ (Units.ne_zero _), ea, eb]
  norm_num

/-- `x.grp.foundations.mixed-sheet.20.solution` -/
theorem sheet20 :
    (∀ (G : Type*) [Group G] [Finite G], (∀ x : G, ∃ y, y ^ 2 = x) → ∀ x : G, ∃ y, y ^ 4 = x) ∧
    (∃ (G : Type) (_ : Group G), Infinite G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Finite H) ∧
    ((∃ x : Equiv.Perm (Fin 3), orderOf x = 2) ∧ (∃ x : Equiv.Perm (Fin 3), orderOf x = 3) ∧
      (¬ ∃ x : Equiv.Perm (Fin 3), orderOf x = 6) ∧ Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      ∀ (G : Type*) [Group G] [Finite G] (x y : G), orderOf x = 2 → orderOf y = 3 → 6 ≤ Nat.card G) ∧
    (∀ (G : Type*) [CommGroup G] (a b : G), orderOf a = 4 → orderOf b = 6 → ∃ x : G, orderOf x = 12) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (n d : ℕ), Nat.card G = n → d ∣ n →
      (Nat.card {x : G // x ^ d = 1} = Nat.card {x : G // orderOf x = d} ↔ d = 1)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      Nat.Coprime (Nat.card H) (Nat.card K) → H ⊓ K = ⊥) ∧
    (∃ H : Subgroup Qpos, H ≠ ⊥ ∧ ¬ Nonempty (Qpos ≃* H)) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ [Fintype (ZMod n)ˣ], (∏ x : (ZMod n)ˣ, x) = 1 ∨ (∏ x : (ZMod n)ˣ, x) = -1) ∧
    (∀ (G : Type*) [Group G] [Finite G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) → IsCyclic G) ∧
    (∀ (G : Type*) [CommGroup G] [Fintype G] (d : ℕ), 3 ≤ d →
      (∏ x ∈ Finset.univ.filter (fun x : G => orderOf x = d), x) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ h x
    obtain ⟨y, rfl⟩ := h x
    obtain ⟨z, rfl⟩ := h y
    exact ⟨z, by rw [← pow_mul]⟩
  · have W := Arche.Lessons.Sol.L1.B05.infinite_group_without_infinite_proper_subgroup
    refine ⟨Arche.Lessons.Sol.L1.B05.muTwo, inferInstance, W.1, fun H hH => ?_⟩
    have hle : H.map Arche.Lessons.Sol.L1.B05.muTwo.subtype ≤ Arche.Lessons.Sol.L1.B05.muTwo :=
      Subgroup.map_subtype_le H
    have hne : H.map Arche.Lessons.Sol.L1.B05.muTwo.subtype ≠ Arche.Lessons.Sol.L1.B05.muTwo := by
      intro e
      apply hH
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have : x ∈ H.map Arche.Lessons.Sol.L1.B05.muTwo.subtype := by rw [e]; exact hx
      obtain ⟨y, hy, rfl⟩ := this
      exact hy
    obtain ⟨k, hk⟩ := (W.2.1 _ hle).1 hne
    have hfin : (H.map Arche.Lessons.Sol.L1.B05.muTwo.subtype : Set ℂˣ).Finite := hk ▸ W.2.2.1 k
    have : Finite (H.map Arche.Lessons.Sol.L1.B05.muTwo.subtype) := hfin.to_subtype
    exact Finite.of_equiv _ (Subgroup.equivMapOfInjective H _ (Subgroup.subtype_injective _)).symm.toEquiv
  · have o : ∀ (x : Equiv.Perm (Fin 3)) (k : ℕ), 0 < k → x ^ k = 1 → (∀ m < k, 0 < m → x ^ m ≠ 1) →
        orderOf x = k := fun x k hk h1 h2 => (orderOf_eq_iff hk).2 ⟨h1, h2⟩
    refine ⟨⟨Equiv.swap 0 1, o _ _ (by norm_num) (by decide) (by decide)⟩,
      ⟨finRotate 3, o _ _ (by norm_num) (by decide) (by decide)⟩, ?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have h6 : ∀ y : Equiv.Perm (Fin 3), y ^ 2 = 1 ∨ y ^ 3 = 1 := by decide
      rcases h6 x with h | h
      · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega
      · have := orderOf_le_of_pow_eq_one (by norm_num) h; omega
    · rw [Nat.card_eq_fintype_card]; decide
    · intro G _ _ x y hx hy
      have h2 := orderOf_dvd_natCard x
      have h3 := orderOf_dvd_natCard y
      rw [hx] at h2; rw [hy] at h3
      exact Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2 h3)
  · intro G _ a b ha hb
    exact ⟨_, order12 G a b (mul_comm a b) ha hb⟩
  · intro G _ _ _ n d hn hd
    have := Fintype.ofFinite G
    have hn0 : n ≠ 0 := hn ▸ Nat.card_pos.ne'
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
    have h1 : Nat.card {x : G // x ^ d = 1} = d := by
      let _ : CommGroup G := IsCyclic.commGroup
      have h := IsCyclic.card_powMonoidHom_ker G d
      rw [hn, Nat.gcd_eq_right hd] at h
      exact (Nat.card_congr (Equiv.subtypeEquivRight fun x => by
        rw [MonoidHom.mem_ker, powMonoidHom_apply])).trans h
    have h2 : Nat.card {x : G // orderOf x = d} = d.totient := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient]
      rwa [← Nat.card_eq_fintype_card, hn]
    rw [h1, h2]
    constructor
    · intro h
      by_contra h1'
      have := Nat.totient_lt d (by omega)
      omega
    · rintro rfl; simp
  · intro G _ _ H K h
    rw [← Subgroup.card_eq_one]
    exact Nat.eq_one_of_dvd_coprimes h (Subgroup.card_dvd_of_le inf_le_left)
      (Subgroup.card_dvd_of_le inf_le_right)
  · have hpos : Units.mk0 (2 : ℚ) two_ne_zero ∈ Qpos := by change (0 : ℚ) < 2; norm_num
    refine ⟨zpowers ⟨_, hpos⟩, ?_, ?_⟩
    · rw [Ne, zpowers_eq_bot]
      intro h
      have := congrArg (fun x : Qpos => ((x : ℚˣ) : ℚ)) h
      simp at this
    · rintro ⟨e⟩
      exact qpos_not_cyclic (isCyclic_of_surjective e.symm e.symm.surjective)
  · intro n hn _
    have : Fact (2 < n) := ⟨by omega⟩
    refine prod_one_or_unique (ZMod n)ˣ (-1) (by simp) fun h => ?_
    have := congrArg Units.val h
    simp only [Units.val_neg, Units.val_one] at this
    exact ZMod.neg_one_ne_one this
  · intro G _ _ h
    have := Fintype.ofFinite G
    obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun x : G => orderOf x)
      ⟨1, Finset.mem_univ _⟩
    refine ⟨x, fun y => ?_⟩
    rcases h (zpowers y) (zpowers x) with hle | hle
    · exact hle (mem_zpowers y)
    · have : zpowers x = zpowers y := Subgroup.eq_of_le_of_card_ge hle
        (by rw [Nat.card_zpowers, Nat.card_zpowers]; exact hx y (Finset.mem_univ _))
      change y ∈ zpowers x
      rw [this]; exact mem_zpowers y
  · intro G _ _ d hd
    apply Finset.prod_involution (fun (x : G) _ => x⁻¹)
    · intro x _; exact mul_inv_cancel x
    · intro x hx _ he
      have h3 := (Finset.mem_filter.1 hx).2
      have h2 : x ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← he]; exact inv_mul_cancel x
      have := orderOf_dvd_of_pow_eq_one h2
      rw [h3] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · intro x hx; simpa using hx
    · intro x _; exact inv_inv x

/-! ### Exercise 21 -/

theorem two_gen (G : Type*) [CommGroup G] (a b : G) (ha : orderOf a = 4) (hb : orderOf b = 6)
    (hgen : closure {a, b} = ⊤) :
    ∃ f : Multiplicative (ZMod 4 × ZMod 6) →* G, Function.Surjective f := by
  have ha4 : a ^ 4 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hb6 : b ^ 6 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have red : ∀ (c : G) (n i j : ℕ), c ^ n = 1 → c ^ ((i + j) % n) = c ^ i * c ^ j := by
    intro c n i j h
    rw [← pow_eq_pow_mod _ h, pow_add]
  let f : Multiplicative (ZMod 4 × ZMod 6) →* G := MonoidHom.mk'
    (fun p => a ^ (Multiplicative.toAdd p).1.val * b ^ (Multiplicative.toAdd p).2.val) (by
      intro p q
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add]
      rw [red a 4 _ _ ha4, red b 6 _ _ hb6]
      exact mul_mul_mul_comm _ _ _ _)
  refine ⟨f, ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, closure_le]
  rintro x (rfl | rfl)
  · refine ⟨Multiplicative.ofAdd (1, 0), ?_⟩
    change x ^ (1 : ZMod 4).val * b ^ (0 : ZMod 6).val = x
    rw [show (1 : ZMod 4).val = 1 from rfl, show (0 : ZMod 6).val = 0 from rfl, pow_one, pow_zero,
      mul_one]
  · refine ⟨Multiplicative.ofAdd (0, 1), ?_⟩
    change a ^ (0 : ZMod 4).val * x ^ (1 : ZMod 6).val = x
    rw [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl, pow_one, pow_zero,
      one_mul]

theorem two_gen_cases (G : Type*) [CommGroup G] (a b : G) (ha : orderOf a = 4) (hb : orderOf b = 6)
    (hgen : closure {a, b} = ⊤) :
    (Nat.card G = 12 ∧ Nonempty (Multiplicative (ZMod 12) ≃* G)) ∨
    (Nat.card G = 24 ∧ Nonempty (Multiplicative (ZMod 4 × ZMod 6) ≃* G)) := by
  obtain ⟨f, hf⟩ := two_gen G a b ha hb hgen
  have : Finite G := Finite.of_surjective f hf
  have hM : Nat.card (Multiplicative (ZMod 4 × ZMod 6)) = 24 := by simp
  have h24 : Nat.card G ∣ 24 := hM ▸ Subgroup.card_dvd_of_surjective hf
  have h12 : orderOf (a * b) = 12 := order12 G a b (mul_comm a b) ha hb
  have h12' : 12 ∣ Nat.card G := h12 ▸ orderOf_dvd_natCard (a * b)
  have : Nat.card G = 12 ∨ Nat.card G = 24 := by
    obtain ⟨k, hk⟩ := h12'
    rw [hk] at h24
    have : k ∣ 2 := Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 12) h24
    have h2 := Nat.le_of_dvd (by norm_num) this
    have h0 := Nat.pos_of_dvd_of_pos this (by norm_num)
    omega
  rcases this with h | h
  · left
    have : IsCyclic G := isCyclic_of_orderOf_eq_card (a * b) (h12.trans h.symm)
    refine ⟨h, ⟨?_⟩⟩
    exact h ▸ zmodCyclicMulEquiv (G := G) inferInstance
  · right
    refine ⟨h, ⟨MulEquiv.ofBijective f ?_⟩⟩
    exact (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hM.trans h.symm⟩

theorem model_count (d : ℕ) (hd : 0 < d) (G : Type*) [Group G]
    (e : Multiplicative (ZMod 4 × ZMod 6) ≃* G) :
    Nat.card {x : G // orderOf x = d} = (Finset.univ.filter
      (fun p : ZMod 4 × ZMod 6 => d • p = 0 ∧ ∀ m < d, 0 < m → m • p ≠ 0)).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.subtypeEquiv (Multiplicative.ofAdd.trans e.toEquiv) fun p => ?_)).symm
  simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.orderOf_eq,
    orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff hd]

/-- `x.grp.foundations.mixed-sheet.21.solution` -/
theorem sheet21 :
    (∀ (G : Type*) [CommGroup G] (a b : G), orderOf a = 4 → orderOf b = 6 → closure {a, b} = ⊤ →
      Nat.card G = 12 ∨ Nat.card G = 24) ∧
    (∃ a b : Multiplicative (ZMod 4 × ZMod 6), orderOf a = 4 ∧ orderOf b = 6 ∧ Subgroup.closure {a, b} = ⊤ ∧
      Nat.card (Multiplicative (ZMod 4 × ZMod 6)) = 24) ∧
    (∃ a b : Multiplicative (ZMod 12), orderOf a = 4 ∧ orderOf b = 6 ∧ Subgroup.closure {a, b} = ⊤ ∧
      Nat.card (Multiplicative (ZMod 12)) = 12) ∧
    (∀ (G : Type*) [CommGroup G] (a b : G), orderOf a = 4 → orderOf b = 6 → closure {a, b} = ⊤ →
      (Nat.card G = 12 →
        Nat.card {x : G // orderOf x = 1} = 1 ∧ Nat.card {x : G // orderOf x = 2} = 1 ∧
        Nat.card {x : G // orderOf x = 3} = 2 ∧ Nat.card {x : G // orderOf x = 4} = 2 ∧
        Nat.card {x : G // orderOf x = 6} = 2 ∧ Nat.card {x : G // orderOf x = 12} = 4) ∧
      (Nat.card G = 24 →
        Nat.card {x : G // orderOf x = 1} = 1 ∧ Nat.card {x : G // orderOf x = 2} = 3 ∧
        Nat.card {x : G // orderOf x = 3} = 2 ∧ Nat.card {x : G // orderOf x = 4} = 4 ∧
        Nat.card {x : G // orderOf x = 6} = 6 ∧ Nat.card {x : G // orderOf x = 12} = 8)) ∧
    (∀ (G G' : Type*) [CommGroup G] [CommGroup G'] (a b : G) (a' b' : G'),
      orderOf a = 4 → orderOf b = 6 → closure {a, b} = ⊤ →
      orderOf a' = 4 → orderOf b' = 6 → closure {a', b'} = ⊤ →
      Nat.card G = Nat.card G' → Nonempty (G ≃* G')) := by
  have gen : ∀ {A : Type} [AddGroup A] (a b : Multiplicative A),
      (∀ z : A, ∃ i j : ℕ, i • a.toAdd + j • b.toAdd = z) → closure {a, b} = ⊤ := by
    intro A _ a b h
    rw [eq_top_iff]
    intro z _
    obtain ⟨i, j, e⟩ := h z.toAdd
    have : z = a ^ i * b ^ j := Multiplicative.toAdd.injective (by rw [toAdd_mul, toAdd_pow, toAdd_pow, e])
    rw [this]
    exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  have o : ∀ {A : Type} [AddGroup A] (x : A) (k : ℕ), 0 < k → k • x = 0 →
      (∀ m < k, 0 < m → m • x ≠ 0) → orderOf (Multiplicative.ofAdd x) = k := by
    intro A _ x k hk h1 h2
    rw [orderOf_ofAdd_eq_addOrderOf]
    exact (addOrderOf_eq_iff hk).2 ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ a b ha hb h
    rcases two_gen_cases G a b ha hb h with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · refine ⟨Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
      o _ _ (by norm_num) (by decide) (by decide), o _ _ (by norm_num) (by decide) (by decide),
      gen _ _ fun z : ZMod 4 × ZMod 6 => ⟨z.1.val, z.2.val, ?_⟩, by simp⟩
    revert z; decide
  · refine ⟨Multiplicative.ofAdd 3, Multiplicative.ofAdd 2,
      o _ _ (by norm_num) (by decide) (by decide), o _ _ (by norm_num) (by decide) (by decide),
      gen _ _ fun z : ZMod 12 => ⟨z.val, z.val * 11, ?_⟩, by simp⟩
    revert z; decide
  · intro G _ a b ha hb h
    constructor
    · intro hc
      rcases two_gen_cases G a b ha hb h with ⟨_, ⟨e⟩⟩ | ⟨h', _⟩
      · have : Finite G := Finite.of_equiv _ e.toEquiv
        have : IsCyclic G := isCyclic_of_surjective e e.surjective
        have := Fintype.ofFinite G
        have cnt : ∀ d : ℕ, d ∣ 12 → Nat.card {x : G // orderOf x = d} = d.totient := by
          intro d hd
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype, IsCyclic.card_orderOf_eq_totient]
          rwa [← Nat.card_eq_fintype_card, hc]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [cnt _ (by norm_num)] <;> decide
      · omega
    · intro hc
      rcases two_gen_cases G a b ha hb h with ⟨h', _⟩ | ⟨_, ⟨e⟩⟩
      · omega
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [model_count _ (by norm_num) G e] <;> decide +kernel
  · intro G G' _ _ a b a' b' ha hb h ha' hb' h' hc
    rcases two_gen_cases G a b ha hb h with ⟨c1, ⟨e⟩⟩ | ⟨c1, ⟨e⟩⟩ <;>
      rcases two_gen_cases G' a' b' ha' hb' h' with ⟨c2, ⟨e'⟩⟩ | ⟨c2, ⟨e'⟩⟩
    · exact ⟨e.symm.trans e'⟩
    · omega
    · omega
    · exact ⟨e.symm.trans e'⟩

/-! ### Exercise 22 -/

theorem six_structure (G : Type*) [Group G] (h6 : Nat.card G = 6) (hnc : ¬ IsCyclic G) :
    ∃ a b : G, a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ b * a = a ^ 2 * b ∧
      Function.Bijective (fun p : Fin 3 × Fin 2 => a ^ p.1.val * b ^ p.2.val) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; norm_num)
  have a3 : a ^ 3 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have b2 : b ^ 2 = 1 := by rw [← hb]; exact pow_orderOf_eq_one b
  have hbA : b ∉ zpowers a := by
    intro h
    have := Subgroup.orderOf_dvd_natCard _ h
    rw [Nat.card_zpowers, ha, hb] at this
    exact absurd this (by decide)
  have hidx : (zpowers a).index = 2 := by
    have := Subgroup.card_mul_index (zpowers a)
    rw [Nat.card_zpowers, ha, h6] at this
    omega
  have hn := Subgroup.normal_of_index_eq_two hidx
  have hconj : b * a * b⁻¹ = a ^ 2 := by
    classical
    have hm := hn.conj_mem a (mem_zpowers a) b
    rw [mem_zpowers_iff_mem_range_orderOf, ha] at hm
    obtain ⟨k, hk, he⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_range] at hk
    interval_cases k
    · rw [pow_zero, eq_comm, conj_eq_one_iff] at he
      rw [he, orderOf_one] at ha; omega
    · exfalso
      rw [pow_one, eq_mul_inv_iff_mul_eq] at he
      have hcom : Commute a b := he
      have : orderOf (a * b) = 6 := by
        rw [hcom.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
      exact hnc (isCyclic_of_orderOf_eq_card (a * b) (this.trans h6.symm))
    · exact he.symm
  have rel : b * a = a ^ 2 * b := mul_inv_eq_iff_eq_mul.1 hconj
  refine ⟨a, b, a3, b2, rel, ?_⟩
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [h6]⟩
  have hb1 : b ≠ 1 := by intro h; rw [h, orderOf_one] at hb; omega
  have inj : ∀ i k : Fin 3, a ^ i.val = a ^ k.val → i = k := fun i k h =>
    Fin.ext (pow_injOn_Iio_orderOf (by rw [ha]; exact i.isLt) (by rw [ha]; exact k.isLt) h)
  have out : ∀ i k : Fin 3, a ^ i.val ≠ a ^ k.val * b := by
    intro i k h
    apply hbA
    have : b = (a ^ k.val)⁻¹ * a ^ i.val := by rw [h, inv_mul_cancel_left]
    rw [this]
    exact mul_mem (inv_mem (pow_mem (mem_zpowers a) _)) (pow_mem (mem_zpowers a) _)
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  fin_cases j <;> fin_cases l <;> simp at h
  · rw [inj i k h]
  · exact absurd h (out i k)
  · exact absurd h.symm (out k i)
  · rw [inj i k h]

theorem dihedral_model (G : Type*) [Group G] (h6 : Nat.card G = 6) (hnc : ¬ IsCyclic G) :
    Nonempty (DihedralGroup 3 ≃* G) := by
  obtain ⟨a, b, a3, b2, rel, bij⟩ := six_structure G h6 hnc
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have pw : ∀ i j : ZMod 3, a ^ (i + j).val = a ^ i.val * a ^ j.val := by
    intro i j
    rw [ZMod.val_add, ← pow_eq_pow_mod _ a3, pow_add]
  have swap : ∀ i : ZMod 3, a ^ i.val * b = b * a ^ (-i).val := by
    have rel1 : a * b = b * a ^ 2 := by
      have h2 : b * a ^ 2 = a * b := by
        rw [pow_two, ← mul_assoc, rel, mul_assoc, rel, ← mul_assoc, ← pow_add,
          show 2 + 2 = 3 + 1 from rfl, pow_add, a3, one_mul, pow_one]
      exact h2.symm
    have gen : ∀ n : ℕ, a ^ n * b = b * a ^ (2 * n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_assoc, rel1, ← mul_assoc, ih, mul_assoc, ← pow_add,
          show 2 * (n + 1) = 2 * n + 2 by ring]
    intro i
    rw [gen, pow_eq_pow_mod (2 * i.val) a3]
    congr 2
    revert i; decide
  let φ : DihedralGroup 3 → G := fun x => match x with
    | .r i => a ^ i.val
    | .sr i => b * a ^ i.val
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    have bb : b * b = 1 := by rw [← pow_two, b2]
    rintro (i | i) (j | j)
    · simp only [DihedralGroup.r_mul_r, φ]
      exact pw i j
    · simp only [DihedralGroup.r_mul_sr, φ]
      rw [← mul_assoc, swap, mul_assoc, ← pw, neg_add_eq_sub]
    · simp only [DihedralGroup.sr_mul_r, φ]
      rw [pw, mul_assoc]
    · simp only [DihedralGroup.sr_mul_sr, φ]
      rw [mul_assoc b, ← mul_assoc (a ^ i.val), swap, mul_assoc b, ← pw, ← mul_assoc, bb, one_mul,
        neg_add_eq_sub]
  have hsurj : Function.Surjective φ := by
    intro g
    obtain ⟨⟨i, j⟩, h⟩ := bij.2 g
    dsimp only at h
    have hi : ∃ i' : ZMod 3, a ^ i'.val = a ^ i.val := ⟨(i : ZMod 3), rfl⟩
    obtain ⟨i', hi'⟩ := hi
    fin_cases j
    · refine ⟨.r i', ?_⟩
      change a ^ i'.val = g
      rw [hi', ← h]; simp
    · refine ⟨.sr (-i'), ?_⟩
      change b * a ^ (-i').val = g
      rw [← swap, hi', ← h]; simp
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' φ hmul) ?_⟩
  exact (Nat.bijective_iff_surjective_and_card _).2
    ⟨hsurj, by rw [h6, DihedralGroup.nat_card]⟩

/-- `x.grp.foundations.mixed-sheet.22.solution` -/
theorem sheet22 :
    (∀ (G : Type*) [Group G], Nat.card G = 6 → IsCyclic G ∨
      ∃ a b : G, a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ b * a = a ^ 2 * b ∧
        ∀ g : G, ∃ i ≤ 2, ∃ j ≤ 1, g = a ^ i * b ^ j) ∧
    (∀ (G G' : Type*) [Group G] [Group G'], Nat.card G = 6 → Nat.card G' = 6 →
      ¬ IsCyclic G → ¬ IsCyclic G' → Nonempty (G ≃* G')) ∧
    (IsCyclic (Multiplicative (ZMod 6)) ∧ Nat.card (Multiplicative (ZMod 6)) = 6) ∧
    (¬ IsCyclic (Equiv.Perm (Fin 3)) ∧ Nat.card (Equiv.Perm (Fin 3)) = 6) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 6 → ¬ IsCyclic G → ¬ ∀ x y : G, x * y = y * x) := by
  have s3 : ¬ ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by decide
  refine ⟨?_, ?_, ⟨inferInstance, by simp⟩, ⟨?_, ?_⟩, ?_⟩
  · intro G _ h
    by_cases hc : IsCyclic G
    · exact Or.inl hc
    obtain ⟨a, b, a3, b2, rel, bij⟩ := six_structure G h hc
    refine Or.inr ⟨a, b, a3, b2, rel, fun g => ?_⟩
    obtain ⟨⟨i, j⟩, e⟩ := bij.2 g
    exact ⟨i.val, Nat.le_of_lt_succ i.isLt, j.val, Nat.le_of_lt_succ j.isLt, e.symm⟩
  · intro G G' _ _ h h' c c'
    obtain ⟨e⟩ := dihedral_model G h c
    obtain ⟨e'⟩ := dihedral_model G' h' c'
    exact ⟨e.symm.trans e'⟩
  · intro hc
    exact s3 fun x y => by
      obtain ⟨g, hg⟩ := hc.exists_generator
      obtain ⟨i, rfl⟩ := hg x
      obtain ⟨j, rfl⟩ := hg y
      exact zpow_mul_comm g i j
  · rw [Nat.card_eq_fintype_card]; decide
  · intro G _ h hc hab
    obtain ⟨e⟩ := dihedral_model G h hc
    have : ∀ x y : DihedralGroup 3, x * y = y * x := fun x y => by
      apply e.injective
      rw [map_mul, map_mul]; exact hab _ _
    exact absurd this (by decide)

/-! ### Exercise 23 -/

def Reachable {G : Type*} [Group G] [Fintype G] (p : G) : Prop :=
  ∃ l : List G, l.Perm Finset.univ.toList ∧ l.prod = p

theorem reach_of {G : Type*} [Group G] [Fintype G] [DecidableEq G] (l : List G) (h1 : l.Nodup)
    (h2 : ∀ x, x ∈ l) : Reachable l.prod :=
  ⟨l, (List.perm_ext_iff_of_nodup h1 (Finset.nodup_toList _)).2 (by simp [h2]), rfl⟩

theorem image_prod {G A : Type*} [Group G] [Fintype G] [CommMonoid A] (f : G →* A) (l : List G)
    (h : l.Perm Finset.univ.toList) : f l.prod = ∏ x : G, f x := by
  rw [map_list_prod, (h.map f).prod_eq, Finset.prod_map_toList]

/-- Counts the orderings of `s` (of length `n`) whose product, after `acc`, is `p`. -/
def cnt {α : Type*} [DecidableEq α] [Mul α] (p : α) : ℕ → List α → α → ℕ
  | 0, _, acc => if acc = p then 1 else 0
  | n + 1, s, acc => (s.map fun x => cnt p n (s.erase x) (acc * x)).sum

theorem cnt_spec {G : Type*} [DecidableEq G] [Monoid G] (p : G) :
    ∀ (n : ℕ) (s : List G), s.length = n → s.Nodup → ∀ acc : G,
      Nat.card {l : List G // l.Perm s ∧ acc * l.prod = p} = cnt p n s acc := by
  intro n
  induction n with
  | zero =>
    intro s hs _ acc
    rw [List.length_eq_zero_iff] at hs
    subst hs
    by_cases h : acc = p
    · rw [cnt, ite_eq_left h, Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨[], List.Perm.refl _, by simp [h]⟩⟩⟩
      rw [x.2.1.eq_nil, y.2.1.eq_nil]
    · rw [cnt, ite_eq_right h, Nat.card_eq_zero]
      left
      refine ⟨fun l => h ?_⟩
      have := l.2.2
      rwa [l.2.1.eq_nil, List.prod_nil, mul_one] at this
  | succ n ih =>
    intro s hs hnd acc
    have e : {l : List G // l.Perm s ∧ acc * l.prod = p} ≃
        Σ x : {x // x ∈ s.toFinset},
          {l : List G // l.Perm (s.erase x.1) ∧ (acc * x.1) * l.prod = p} := by
      refine (Equiv.ofBijective (fun q => ⟨q.1.1 :: q.2.1,
        (q.2.2.1.cons _).trans (List.perm_cons_erase (List.mem_toFinset.1 q.1.2)).symm,
        by rw [List.prod_cons, ← mul_assoc]; exact q.2.2.2⟩) ⟨?_, ?_⟩).symm
      · rintro ⟨⟨x, hx⟩, ⟨l, hl⟩⟩ ⟨⟨y, hy⟩, ⟨m, hm⟩⟩ h
        have h' := congrArg Subtype.val h
        simp only [List.cons.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rfl
      · rintro ⟨l, hl, hp⟩
        cases l with
        | nil =>
          have := hl.length_eq
          rw [hs] at this
          exact absurd this (by simp)
        | cons x t =>
          obtain ⟨hx, ht⟩ := List.cons_perm_iff_perm_erase.1 hl
          exact ⟨⟨⟨x, List.mem_toFinset.2 hx⟩, ⟨t, ht, by rw [mul_assoc]; exact hp⟩⟩, rfl⟩
    have fin : ∀ x : {x // x ∈ s.toFinset},
        Finite {l : List G // l.Perm (s.erase x.1) ∧ (acc * x.1) * l.prod = p} := by
      intro x
      have : Finite {l : List G // l ∈ (s.erase x.1).permutations} :=
        (s.erase x.1).permutations.finite_toSet.to_subtype
      exact Finite.of_injective
        (fun l => (⟨l.1, List.mem_permutations.2 l.2.1⟩ :
          {l : List G // l ∈ (s.erase x.1).permutations}))
        fun a b h => Subtype.ext (by simpa using h)
    rw [Nat.card_congr e, Nat.card_sigma, cnt, ← List.sum_toFinset _ hnd,
      ← Finset.sum_coe_sort s.toFinset]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx := List.mem_toFinset.1 x.2
    exact ih _ (by rw [List.length_erase_of_mem hx, hs]; rfl) (hnd.erase _) _

theorem order_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] (s : List G) (h1 : s.Nodup)
    (h2 : ∀ x, x ∈ s) (p : G) :
    Nat.card {l : List G // l.Perm Finset.univ.toList ∧ l.prod = p} = cnt p s.length s 1 := by
  rw [← cnt_spec p s.length s rfl h1 1]
  have hs : s.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup h1 (Finset.nodup_toList _)).2 (by simp [h2])
  refine Nat.card_congr (Equiv.subtypeEquivRight fun l => ?_)
  rw [one_mul]
  exact and_congr_left' ⟨fun h => h.trans hs.symm, fun h => h.trans hs⟩

def d4List : List (DihedralGroup 4) :=
  [.r 0, .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 2, .sr 3]

def q8List : List (QuaternionGroup 2) :=
  [.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3]

set_option maxHeartbeats 1000000 in
/-- `x.grp.foundations.mixed-sheet.23.solution` -/
theorem sheet23 :
    (∀ p : Equiv.Perm (Fin 3), Reachable p ↔
      p = Equiv.swap 0 1 ∨ p = Equiv.swap 0 2 ∨ p = Equiv.swap 1 2) ∧
    (∀ p : DihedralGroup 4, Reachable p ↔ p = 1 ∨ p = DihedralGroup.r 2) ∧
    (∀ (G A : Type*) [Group G] [Fintype G] [CommMonoid A] (f : G →* A) (l : List G),
      l.Perm Finset.univ.toList → f l.prod = ∏ x : G, f x) ∧
    (∀ p : QuaternionGroup 2, Reachable p ↔ p = 1 ∨ p = QuaternionGroup.a 2) ∧
    (Nat.card {l : List (QuaternionGroup 2) // l.Perm Finset.univ.toList ∧ l.prod = 1} = 18816 ∧
      Nat.card {l : List (QuaternionGroup 2) // l.Perm Finset.univ.toList ∧
        l.prod = QuaternionGroup.a 2} = 21504 ∧
      Nat.card {l : List (DihedralGroup 4) // l.Perm Finset.univ.toList ∧ l.prod = 1} = 18816 ∧
      Nat.card {l : List (DihedralGroup 4) // l.Perm Finset.univ.toList ∧
        l.prod = DihedralGroup.r 2} = 21504) := by
  refine ⟨?_, ?_, fun G A _ _ _ f l h => image_prod f l h, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨l, hl, rfl⟩
      have h := image_prod Equiv.Perm.sign l hl
      have hs : ∏ x : Equiv.Perm (Fin 3), Equiv.Perm.sign x = -1 := by decide +kernel
      rw [hs] at h
      have odd : ∀ q : Equiv.Perm (Fin 3), Equiv.Perm.sign q = -1 →
          q = Equiv.swap 0 1 ∨ q = Equiv.swap 0 2 ∨ q = Equiv.swap 1 2 := by decide +kernel
      exact odd _ h
    · let c : Equiv.Perm (Fin 3) := finRotate 3
      let x := Equiv.swap (0 : Fin 3) 1
      let y := Equiv.swap (0 : Fin 3) 2
      let z := Equiv.swap (1 : Fin 3) 2
      have mk : ∀ l : List (Equiv.Perm (Fin 3)), l.Nodup → (∀ q, q ∈ l) → ∀ q, l.prod = q →
          Reachable q := fun l h1 h2 q e => e ▸ reach_of l h1 h2
      rintro (rfl | rfl | rfl)
      · have h : ∃ a b d : Equiv.Perm (Fin 3), [1, c, c ^ 2, a, b, d].Nodup ∧
            (∀ q, q ∈ [1, c, c ^ 2, a, b, d]) ∧ [1, c, c ^ 2, a, b, d].prod = Equiv.swap 0 1 := by
          decide +kernel
        obtain ⟨a, b, d, h1, h2, h3⟩ := h
        exact mk _ h1 h2 _ h3
      · have h : ∃ a b d : Equiv.Perm (Fin 3), [1, c, c ^ 2, a, b, d].Nodup ∧
            (∀ q, q ∈ [1, c, c ^ 2, a, b, d]) ∧ [1, c, c ^ 2, a, b, d].prod = Equiv.swap 0 2 := by
          decide +kernel
        obtain ⟨a, b, d, h1, h2, h3⟩ := h
        exact mk _ h1 h2 _ h3
      · have h : ∃ a b d : Equiv.Perm (Fin 3), [1, c, c ^ 2, a, b, d].Nodup ∧
            (∀ q, q ∈ [1, c, c ^ 2, a, b, d]) ∧ [1, c, c ^ 2, a, b, d].prod = Equiv.swap 1 2 := by
          decide +kernel
        obtain ⟨a, b, d, h1, h2, h3⟩ := h
        exact mk _ h1 h2 _ h3
  · intro p
    constructor
    · rintro ⟨l, hl, rfl⟩
      let f : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) := MonoidHom.mk'
        (fun x => match x with
          | .r i => Multiplicative.ofAdd (0, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i)
          | .sr i => Multiplicative.ofAdd (1, ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i))
        (by decide +kernel)
      have h := image_prod f l hl
      have hs : ∏ x : DihedralGroup 4, f x = 1 := by decide +kernel
      rw [hs] at h
      have ker : ∀ q, f q = 1 → q = 1 ∨ q = DihedralGroup.r 2 := by decide +kernel
      exact ker _ h
    · rintro (rfl | rfl)
      · have h := reach_of d4List (by decide) (by decide)
        rwa [show d4List.prod = 1 by decide] at h
      · have h := reach_of [(.r 0 : DihedralGroup 4), .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 3, .sr 2]
          (by decide) (by decide)
        rwa [show [(.r 0 : DihedralGroup 4), .r 1, .r 2, .r 3, .sr 0, .sr 1, .sr 3, .sr 2].prod
          = .r 2 by decide] at h
  · intro p
    constructor
    · rintro ⟨l, hl, rfl⟩
      let f : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) := MonoidHom.mk'
        (fun x => match x with
          | .a i => Multiplicative.ofAdd (0, ((i : ZMod 4).val : ZMod 2))
          | .xa i => Multiplicative.ofAdd (1, ((i : ZMod 4).val : ZMod 2)))
        (by decide +kernel)
      have h := image_prod f l hl
      have hs : ∏ x : QuaternionGroup 2, f x = 1 := by decide +kernel
      rw [hs] at h
      have ker : ∀ q, f q = 1 → q = 1 ∨ q = QuaternionGroup.a 2 := by decide +kernel
      exact ker _ h
    · have two : ∃ l m : List (QuaternionGroup 2), (l.Nodup ∧ (∀ x, x ∈ l) ∧ l.prod = 1) ∧
          (m.Nodup ∧ (∀ x, x ∈ m) ∧ m.prod = QuaternionGroup.a 2) := by
        refine ⟨[.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3],
          [.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 3, .xa 2], ?_, ?_⟩ <;> decide +kernel
      obtain ⟨l, m, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩ := two
      rintro (rfl | rfl)
      · exact h3 ▸ reach_of l h1 h2
      · exact g3 ▸ reach_of m g1 g2
  · have nq : q8List.Nodup ∧ ∀ x, x ∈ q8List := by decide
    have nd : d4List.Nodup ∧ ∀ x, x ∈ d4List := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [order_count q8List nq.1 nq.2]; decide +kernel
    · rw [order_count q8List nq.1 nq.2]; decide +kernel
    · rw [order_count d4List nd.1 nd.2]; decide +kernel
    · rw [order_count d4List nd.1 nd.2]; decide +kernel

end Arche.Lessons.Sol.L1.B23
