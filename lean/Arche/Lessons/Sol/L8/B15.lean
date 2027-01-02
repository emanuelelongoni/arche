import Mathlib

/-!
Solutions of exercises on dicyclic groups and on the dihedral group of order 8 (zoo cluster).
The dicyclic group of order `4n` is Mathlib's `QuaternionGroup n`: `a i` is `a^i`, `xa i` is `b a^i`.
-/

namespace Arche.Lessons.Sol.L8.B15

open QuaternionGroup
open scoped Matrix

/-! ### Exercise 12: automorphisms -/

lemma unit_mul_n (n : ℕ) [NeZero n] (u : (ZMod (2 * n))ˣ) :
    (u : ZMod (2 * n)) * (n : ZMod (2 * n)) = n := by
  have hc : Nat.Coprime (u : ZMod (2 * n)).val (2 * n) := ZMod.val_coe_unit_coprime u
  have h2 : Nat.Coprime (u : ZMod (2 * n)).val 2 := Nat.Coprime.coprime_mul_right_right hc
  have hodd : Odd (u : ZMod (2 * n)).val := Nat.coprime_two_right.mp h2
  obtain ⟨k, hk⟩ := hodd
  have h0 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
  push_cast at h0
  rw [← ZMod.natCast_zmod_val (u : ZMod (2 * n)), hk]
  push_cast
  linear_combination (k : ZMod (2 * n)) * h0

def autoFun (n : ℕ) (u t : ZMod (2 * n)) : QuaternionGroup n → QuaternionGroup n
  | a i => a (u * i)
  | xa i => xa (t + u * i)

def auto (n : ℕ) [NeZero n] (u : (ZMod (2 * n))ˣ) (t : ZMod (2 * n)) : MulAut (QuaternionGroup n) where
  toFun := autoFun n u t
  invFun := autoFun n (u⁻¹ : (ZMod (2 * n))ˣ) (-((u⁻¹ : (ZMod (2 * n))ˣ) * t))
  left_inv x := by
    cases x with
    | a i => simp [autoFun]
    | xa i =>
      simp only [autoFun, xa.injEq]
      linear_combination i * u.inv_mul
  right_inv x := by
    cases x with
    | a i => simp [autoFun]
    | xa i =>
      simp only [autoFun, xa.injEq]
      linear_combination (i - t) * u.mul_inv
  map_mul' x y := by
    have hn := unit_mul_n n u
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [autoFun, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, a.injEq, xa.injEq]
    · ring
    · ring
    · ring
    · linear_combination hn

lemma aut_count (n : ℕ) (h3 : 3 ≤ n) :
    Nat.card (MulAut (QuaternionGroup n)) = 2 * n * Nat.totient (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  let F : (ZMod (2 * n))ˣ × ZMod (2 * n) → MulAut (QuaternionGroup n) := fun p => auto n p.1 p.2
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨u, t⟩ ⟨u', t'⟩ h
      have h1 := DFunLike.congr_fun h (a 1)
      have h2 := DFunLike.congr_fun h (xa 0)
      change autoFun n u t (a 1) = autoFun n u' t' (a 1) at h1
      change autoFun n u t (xa 0) = autoFun n u' t' (xa 0) at h2
      simp only [autoFun, mul_one, a.injEq, mul_zero, add_zero, xa.injEq] at h1 h2
      rw [Units.ext h1, h2]
    · intro φ
      have ho : orderOf (φ (a 1)) = 2 * n := by rw [MulEquiv.orderOf_eq, orderOf_a_one]
      obtain ⟨k, hk⟩ : ∃ k, φ (a 1) = a k := by
        rcases h : φ (a 1) with k | k
        · exact ⟨k, rfl⟩
        · rw [h, orderOf_xa] at ho; omega
      have hku : IsUnit k := by
        rw [hk, orderOf_a] at ho
        have hg : Nat.gcd (2 * n) k.val = 1 := by
          have hd := Nat.gcd_dvd_left (2 * n) k.val
          have := Nat.div_mul_cancel hd
          rw [ho] at this
          exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 * n by omega) (by omega)
        have := (ZMod.isUnit_iff_coprime k.val (2 * n)).mpr (Nat.Coprime.symm hg)
        rwa [ZMod.natCast_zmod_val] at this
      obtain ⟨u, rfl⟩ := hku
      have ha : ∀ i : ZMod (2 * n), φ (a i) = a ((u : ZMod (2 * n)) * i) := by
        intro i
        have : (a i : QuaternionGroup n) = (a 1) ^ i.val := by
          rw [a_one_pow, ZMod.natCast_zmod_val]
        rw [this, map_pow, hk, ← ZMod.natCast_zmod_val (u : ZMod (2 * n)), ← a_one_pow,
          ← pow_mul, a_one_pow]
        push_cast
        rw [ZMod.natCast_zmod_val i]
      obtain ⟨t, ht⟩ : ∃ t, φ (xa 0) = xa t := by
        rcases h : φ (xa 0) with m | m
        · exfalso
          have h1 := ha ((u⁻¹ : (ZMod (2 * n))ˣ) * m)
          rw [u.mul_inv_cancel_left, ← h] at h1
          have := φ.injective h1
          simp at this
        · exact ⟨m, rfl⟩
      refine ⟨(u, t), ?_⟩
      apply MulEquiv.ext
      intro x
      change autoFun n u t x = φ x
      cases x with
      | a i => rw [ha]; rfl
      | xa i =>
        have : (xa i : QuaternionGroup n) = xa 0 * a i := by simp
        rw [this, map_mul, ht, ha, xa_mul_a]
        simp [autoFun]
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, mul_comm]

def q8Fun (x y : QuaternionGroup 2) : QuaternionGroup 2 → QuaternionGroup 2
  | a i => x ^ (ZMod.val (n := 4) i)
  | xa i => y * x ^ (ZMod.val (n := 4) i)

abbrev Good (p : QuaternionGroup 2 × QuaternionGroup 2) : Prop :=
  p.1 ^ 2 ≠ 1 ∧ p.2 ^ 2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.2 ≠ p.1⁻¹

lemma q8_good : ∀ p : QuaternionGroup 2 × QuaternionGroup 2, Good p →
    (∀ g h, q8Fun p.1 p.2 (g * h) = q8Fun p.1 p.2 g * q8Fun p.1 p.2 h) ∧
      Function.Bijective (q8Fun p.1 p.2) ∧ q8Fun p.1 p.2 (a 1) = p.1 ∧
      q8Fun p.1 p.2 (xa 0) = p.2 := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

lemma q8_gens : Good (a 1, xa 0) := by decide

lemma q8_ext (φ : MulAut (QuaternionGroup 2)) (x : QuaternionGroup 2) :
    φ x = q8Fun (φ (a 1)) (φ (xa 0)) x := by
  have ha : ∀ i : ZMod (2 * 2), (a i : QuaternionGroup 2) = (a 1) ^ (ZMod.val (n := 4) i) := by
    decide
  have hx : ∀ i : ZMod (2 * 2), (xa i : QuaternionGroup 2) = xa 0 * (a 1) ^ (ZMod.val (n := 4) i) := by
    decide
  cases x with
  | a i => conv_lhs => rw [ha i, map_pow]
           rfl
  | xa i => conv_lhs => rw [hx i, map_mul, map_pow]
            rfl

lemma aut_count_two : Nat.card (MulAut (QuaternionGroup 2)) = 24 := by
  have hg : ∀ φ : MulAut (QuaternionGroup 2), Good (φ (a 1), φ (xa 0)) := by
    intro φ
    obtain ⟨h1, h2, h3, h4⟩ := q8_gens
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_pow]; exact fun h => h1 (φ.injective (h.trans (map_one φ).symm))
    · rw [← map_pow]; exact fun h => h2 (φ.injective (h.trans (map_one φ).symm))
    · exact fun h => h3 (φ.injective h)
    · simp only
      rw [← map_inv]; exact fun h => h4 (φ.injective h)
  let F : MulAut (QuaternionGroup 2) → {p // Good p} := fun φ => ⟨(φ (a 1), φ (xa 0)), hg φ⟩
  have hF : Function.Bijective F := by
    constructor
    · intro φ ψ h
      have h' := congrArg Subtype.val h
      simp only [F, Prod.mk.injEq] at h'
      apply MulEquiv.ext
      intro x
      rw [q8_ext φ x, q8_ext ψ x, h'.1, h'.2]
    · rintro ⟨p, hp⟩
      obtain ⟨hm, hb, h1, h2⟩ := q8_good p hp
      refine ⟨MulEquiv.mk' (Equiv.ofBijective _ hb) hm, ?_⟩
      apply Subtype.ext
      exact Prod.ext h1 h2
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card]
  decide

/-- `x.grp.zoo.dicyclic-groups.12.solution` -/
theorem automorphisms_of_dicyclic :
    Nat.card (MulAut (QuaternionGroup 3)) = 12 ∧
    (∀ n, 3 ≤ n → Nat.card (MulAut (QuaternionGroup n)) = 2 * n * Nat.totient (2 * n)) ∧
    Nat.card (MulAut (QuaternionGroup 2)) = 24 ∧
    (Nat.card (Subgroup.zpowers (xa 0 : QuaternionGroup 2)) = 4 ∧
      Subgroup.zpowers (xa 0 : QuaternionGroup 2) ≠ Subgroup.zpowers (a 1)) ∧
    (∃ φ : MulAut (QuaternionGroup 2), φ (a 1) = xa 0) := by
  refine ⟨?_, aut_count, aut_count_two, ⟨?_, ?_⟩, ?_⟩
  · rw [aut_count 3 le_rfl]; decide
  · rw [Nat.card_zpowers, orderOf_xa]
  · intro h
    have : (xa 0 : QuaternionGroup 2) ∈ Subgroup.zpowers (a 1) := h ▸ Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp this
    have e : ∀ k : ℤ, ∃ m, (a 1 : QuaternionGroup 2) ^ k = a m := by
      intro k
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · exact ⟨k, by rw [zpow_natCast, a_one_pow]⟩
      · refine ⟨-(k : ZMod (2 * 2)), ?_⟩
        rw [zpow_neg, zpow_natCast, a_one_pow]
        rfl
    obtain ⟨m, hm⟩ := e k
    rw [hm] at hk
    cases hk
  · have hg : Good (xa 0, a 1) := by decide
    obtain ⟨hm, hb, h1, -⟩ := q8_good _ hg
    exact ⟨MulEquiv.mk' (Equiv.ofBijective _ hb) hm, h1⟩

/-! ### Exercise 13: the smallest symmetric group containing Dic_3 -/

def px : Equiv.Perm (Fin 7) :=
  c[0, 1, 2] * c[3, 5] * c[4, 6]

def py : Equiv.Perm (Fin 7) :=
  c[0, 1] * c[3, 4, 5, 6]

def f7Fun : QuaternionGroup 3 → Equiv.Perm (Fin 7)
  | a i => px ^ (ZMod.val (n := 6) i)
  | xa i => py * px ^ (ZMod.val (n := 6) i)

def f7 : QuaternionGroup 3 →* Equiv.Perm (Fin 7) :=
  MonoidHom.mk' f7Fun (by decide)

lemma no_small (m : ℕ) (f : QuaternionGroup 3 →* Equiv.Perm (Fin m))
    (hf : Function.Injective f) : 7 ≤ m := by
  classical
  let _ : MulAction (QuaternionGroup 3) (Fin m) := MulAction.compHom (Fin m) f
  have smul_def : ∀ (g : QuaternionGroup 3) (p : Fin m), g • p = f g p := fun _ _ => rfl
  have moved : ∀ g : QuaternionGroup 3, g ≠ 1 → ∃ p : Fin m, g • p ≠ p := by
    intro g hg
    by_contra h
    push Not at h
    apply hg
    apply hf
    rw [map_one]
    exact Equiv.ext h
  have hG : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, card]
  have os : ∀ p : Fin m, Nat.card (MulAction.orbit (QuaternionGroup 3) p) *
      Nat.card (MulAction.stabilizer (QuaternionGroup 3) p) = 12 := by
    intro p
    rw [← hG, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup _ p)
  obtain ⟨p, hp⟩ := moved (a 3) (by decide)
  obtain ⟨q, hq⟩ := moved (a 2) (by decide)
  have o1 : Nat.card (MulAction.orbit (QuaternionGroup 3) p) = 12 ∨
      Nat.card (MulAction.orbit (QuaternionGroup 3) p) = 4 := by
    have hodd : ¬ 2 ∣ Nat.card (MulAction.stabilizer (QuaternionGroup 3) p) := by
      intro h
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 h
      have hg2 : orderOf (g : QuaternionGroup 3) = 2 := by rw [Subgroup.orderOf_coe, hg]
      have key : ∀ x : QuaternionGroup 3, x ^ 2 = 1 → x ≠ 1 → x = a 3 := by decide
      have h1 : (g : QuaternionGroup 3) ^ 2 = 1 := by
        have := pow_orderOf_eq_one (g : QuaternionGroup 3)
        rwa [hg2] at this
      have h2 : (g : QuaternionGroup 3) ≠ 1 := by
        intro h; rw [h, orderOf_one] at hg2; omega
      have := g.2
      rw [MulAction.mem_stabilizer_iff, key _ h1 h2] at this
      exact hp this
    have h := os p
    have hd : Nat.card (MulAction.stabilizer (QuaternionGroup 3) p) ∣ 12 := ⟨_, by rw [mul_comm]; exact h.symm⟩
    have hle := Nat.le_of_dvd (by omega) hd
    generalize Nat.card (MulAction.stabilizer (QuaternionGroup 3) p) = s at *
    generalize Nat.card (MulAction.orbit (QuaternionGroup 3) p) = o at *
    interval_cases s <;> omega
  have o2 : Nat.card (MulAction.orbit (QuaternionGroup 3) q) = 12 ∨
      Nat.card (MulAction.orbit (QuaternionGroup 3) q) = 6 ∨
      Nat.card (MulAction.orbit (QuaternionGroup 3) q) = 3 := by
    have h3 : ¬ 3 ∣ Nat.card (MulAction.stabilizer (QuaternionGroup 3) q) := by
      intro h
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 h
      have hg3 : orderOf (g : QuaternionGroup 3) = 3 := by rw [Subgroup.orderOf_coe, hg]
      have key : ∀ x : QuaternionGroup 3, x ^ 3 = 1 → x ≠ 1 → x = a 2 ∨ x ^ 2 = a 2 := by decide
      have h1 : (g : QuaternionGroup 3) ^ 3 = 1 := by
        have := pow_orderOf_eq_one (g : QuaternionGroup 3)
        rwa [hg3] at this
      have h2 : (g : QuaternionGroup 3) ≠ 1 := by
        intro h; rw [h, orderOf_one] at hg3; omega
      have hmem : a 2 ∈ MulAction.stabilizer (QuaternionGroup 3) q := by
        rcases key _ h1 h2 with e | e
        · exact e ▸ g.2
        · exact e ▸ pow_mem g.2 2
      exact hq (MulAction.mem_stabilizer_iff.mp hmem)
    have h := os q
    have hd : Nat.card (MulAction.stabilizer (QuaternionGroup 3) q) ∣ 12 := ⟨_, by rw [mul_comm]; exact h.symm⟩
    have hle := Nat.le_of_dvd (by omega) hd
    generalize Nat.card (MulAction.stabilizer (QuaternionGroup 3) q) = s at *
    generalize Nat.card (MulAction.orbit (QuaternionGroup 3) q) = o at *
    interval_cases s <;> omega
  have le_m : ∀ s : Set (Fin m), Nat.card s ≤ m := fun s => by
    simpa using Finite.card_subtype_le (fun x => x ∈ s)
  by_cases h : MulAction.orbit (QuaternionGroup 3) p = MulAction.orbit (QuaternionGroup 3) q
  · have := le_m (MulAction.orbit (QuaternionGroup 3) p)
    rw [← h] at o2
    omega
  · have hd : Disjoint (MulAction.orbit (QuaternionGroup 3) p)
        (MulAction.orbit (QuaternionGroup 3) q) :=
      (MulAction.orbit.eq_or_disjoint p q).resolve_left h
    have := le_m (MulAction.orbit (QuaternionGroup 3) p ∪ MulAction.orbit (QuaternionGroup 3) q)
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq hd, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq] at this
    omega

/-- `x.grp.zoo.dicyclic-groups.13.solution` -/
theorem smallest_symmetric_group_with_dic3 :
    IsLeast {m : ℕ | ∃ f : QuaternionGroup 3 →* Equiv.Perm (Fin m), Function.Injective f} 7 ∧
    orderOf px = 6 ∧ orderOf py = 4 ∧ px ^ 3 = py ^ 2 ∧ py * px * py⁻¹ = px⁻¹ ∧
    (∃ f : QuaternionGroup 3 →* Equiv.Perm (Fin 7), Function.Injective f ∧
      f (a 1) = px ∧ f (xa 0) = py ∧ f.range = Subgroup.closure {px, py}) ∧
    (Finset.univ.image fun g => f7 g 0).card = 3 ∧
    (Finset.univ.image fun g => f7 g 3).card = 4 := by
  have inj : Function.Injective f7 := by
    unfold Function.Injective; decide
  have h1 : f7 (a 1) = px := by decide
  have h2 : f7 (xa 0) = py := by decide
  have hr : f7.range = Subgroup.closure {px, py} := by
    have mx : px ∈ Subgroup.closure ({px, py} : Set (Equiv.Perm (Fin 7))) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have my : py ∈ Subgroup.closure ({px, py} : Set (Equiv.Perm (Fin 7))) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      cases g with
      | a i => exact pow_mem mx _
      | xa i => exact mul_mem my (pow_mem mx _)
    · rw [Subgroup.closure_le]
      intro z hz
      rcases hz with rfl | rfl
      · exact ⟨_, h1⟩
      · exact ⟨_, h2⟩
  refine ⟨⟨⟨f7, inj⟩, fun m ⟨f, hf⟩ => no_small m f hf⟩, ?_, ?_, by decide, by decide,
    ⟨f7, inj, h1, h2, hr⟩, by decide, by decide⟩
  · rw [orderOf_eq_iff (by omega)]
    refine ⟨by decide, fun k hk hk0 => ?_⟩
    interval_cases k <;> decide
  · rw [orderOf_eq_iff (by omega)]
    refine ⟨by decide, fun k hk hk0 => ?_⟩
    interval_cases k <;> decide

/-! ### Exercise 14: a false characterisation -/

abbrev W := Multiplicative (ZMod 3) × QuaternionGroup 2

/-- `x.grp.zoo.dicyclic-groups.14.solution` -/
theorem not_every_such_group_dicyclic :
    (Nat.card W = 24 ∧ ¬ IsCyclic W ∧ (∃ H : Subgroup W, IsCyclic H ∧ H.index = 2) ∧
      (∃! x : W, orderOf x = 2) ∧ Nat.card (Subgroup.center W) = 6 ∧
      (∀ m, IsEmpty (W ≃* QuaternionGroup m))) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G], ¬ IsCyclic G →
      (∃ H : Subgroup G, IsCyclic H ∧ H.index = 2) → (∃! x : G, orderOf x = 2) →
      ∃ m, Nonempty (G ≃* QuaternionGroup m)) ∧
    (let g : W := (Multiplicative.ofAdd 1, a 1)
     let j : W := (1, xa 0)
     j * g * j⁻¹ = g ^ 7 ∧ g ^ 7 ≠ g ^ 11 ∧ g⁻¹ = g ^ 11) := by
  have hcard : Nat.card W = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hncomm : ¬ ∀ x y : W, x * y = y * x := by decide
  have hnc : ¬ IsCyclic W := by
    intro h
    exact hncomm (fun x y => (IsCyclic.commGroup (α := W)).mul_comm x y)
  have hH : ∃ H : Subgroup W, IsCyclic H ∧ H.index = 2 := by
    let g : W := (Multiplicative.ofAdd 1, a 1)
    refine ⟨Subgroup.zpowers g, inferInstance, ?_⟩
    have ho : orderOf g = 12 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by decide, fun k hk hk0 => ?_⟩
      interval_cases k <;> decide
    have := Subgroup.card_mul_index (Subgroup.zpowers g)
    rw [Nat.card_zpowers, ho, hcard] at this
    omega
  have h2 : ∃! x : W, orderOf x = 2 := by
    have key : ∀ x : W, (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = (1, a 2) := by decide
    have eq : ∀ x : W, orderOf x = 2 ↔ (x ^ 2 = 1 ∧ x ≠ 1) := fun x => orderOf_eq_prime_iff
    exact ⟨(1, a 2), (eq _).mpr ((key _).mpr rfl), fun y hy => (key y).mp ((eq y).mp hy)⟩
  have hz : Nat.card (Subgroup.center W) = 6 := by
    have key : ∀ z : W, (∀ g : W, g * z = z * g) ↔ (z.2 = 1 ∨ z.2 = a 2) := by decide
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun z : W => z.2 = 1 ∨ z.2 = a 2)
      (fun z => by rw [Subgroup.mem_center_iff]; exact key z)), Nat.card_eq_fintype_card]
    decide
  have hnd : ∀ m, IsEmpty (W ≃* QuaternionGroup m) := by
    intro m
    refine ⟨fun e => ?_⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hcard] at hc
    rcases eq_or_ne m 0 with rfl | hm
    · have : Finite (QuaternionGroup 0) := Finite.of_equiv W e.toEquiv
      have h0 := orderOf_a_one (n := 0)
      exact absurd h0 (orderOf_pos (a 1 : QuaternionGroup 0)).ne'
    have : NeZero m := ⟨hm⟩
    rw [Nat.card_eq_fintype_card (α := QuaternionGroup m), card] at hc
    obtain rfl : m = 6 := by omega
    have hz' : Nat.card (Subgroup.center (QuaternionGroup 6)) = 6 := by
      exact (Nat.card_congr (Subgroup.centerCongr e).toEquiv).symm.trans hz
    have key : ∀ z : QuaternionGroup 6, (∀ g, g * z = z * g) ↔ (z = 1 ∨ z = a 6) := by decide
    have set : (Subgroup.center (QuaternionGroup 6) : Set (QuaternionGroup 6)) = {1, a 6} := by
      ext z
      rw [SetLike.mem_coe, Subgroup.mem_center_iff, key]
      rfl
    have two : Nat.card (Subgroup.center (QuaternionGroup 6)) = 2 := by
      change Nat.card (Subgroup.center (QuaternionGroup 6) : Set (QuaternionGroup 6)) = 2
      rw [set, Nat.card_coe_set_eq, Set.ncard_pair (show (1 : QuaternionGroup 6) ≠ a 6 by decide)]
    omega
  refine ⟨⟨hcard, hnc, hH, h2, hz, hnd⟩, ?_, by decide⟩
  intro h
  obtain ⟨m, ⟨e⟩⟩ := h W hnc hH h2
  exact (hnd m).false e

/-! ### Exercise 15: three quotients -/

abbrev C (m : ℕ) := Multiplicative (ZMod m)

def invAct (m : ℕ) : C 4 →* MulAut (C m) where
  toFun j := if Even (ZMod.val (n := 4) j.toAdd) then 1 else MulEquiv.inv (C m)
  map_one' := ite_eq_left (by decide)
  map_mul' j k := by
    have h : ∀ j k : ZMod 4, Even (j + k).val ↔ (Even j.val ↔ Even k.val) := by decide
    simp only [toAdd_mul]
    by_cases h1 : Even (ZMod.val (n := 4) j.toAdd) <;>
      by_cases h2 : Even (ZMod.val (n := 4) k.toAdd) <;>
      simp only [h, h1, h2, ite_true, ite_false, iff_true, iff_false, not_true, not_false_eq_true,
        one_mul, mul_one]
    ext x
    simp [MulAut.mul_apply]

/-- `C m ⋊ C_4` with a generator of `C_4` acting by inversion. -/
abbrev K (m : ℕ) := SemidirectProduct (C m) (C 4) (invAct m)

def el (m : ℕ) (i : ZMod m) (j : ZMod 4) : K m := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩

lemma el_surj (m : ℕ) (x : K m) : ∃ i j, x = el m i j :=
  ⟨x.left.toAdd, x.right.toAdd, rfl⟩

lemma el_inj {m : ℕ} {i i' : ZMod m} {j j' : ZMod 4} : el m i j = el m i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : K m => x.left.toAdd) h, congrArg (fun x : K m => x.right.toAdd) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma el_one (m : ℕ) : (1 : K m) = el m 0 0 := rfl

lemma el_mul (m : ℕ) (i k : ZMod m) (j l : ZMod 4) :
    el m i j * el m k l = el m (i + if Even j.val then k else -k) (j + l) := by
  apply SemidirectProduct.ext
  · change Multiplicative.ofAdd i * (if Even (ZMod.val (n := 4) j) then (1 : MulAut (C m))
      else MulEquiv.inv (C m)) (Multiplicative.ofAdd k) = _
    change _ = Multiplicative.ofAdd (i + if Even j.val then k else -k)
    split_ifs <;> rfl
  · rfl

section FQ
variable (n : ℕ) (e : ZMod (2 * n) →+ ZMod (2 * n))

def fq (x : K (2 * n)) : QuaternionGroup n :=
  match (generalizing := false) (x.right.toAdd : Fin 4) with
  | 0 => a (e x.left.toAdd)
  | 1 => xa (-e x.left.toAdd)
  | 2 => a (e x.left.toAdd + n)
  | 3 => xa (-(e x.left.toAdd + n))

lemma two_n : ((n : ZMod (2 * n)) + n) = 0 := by
  have h0 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self _
  push_cast at h0
  linear_combination h0

def FQ : K (2 * n) →* QuaternionGroup n :=
  MonoidHom.mk' (fq n e) (by
    intro x y
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    obtain ⟨k, l, rfl⟩ := el_surj _ y
    have h := two_n n
    rw [el_mul]
    have v1 : Even (ZMod.val (0 : ZMod 4)) := by decide
    have v2 : ¬ Even (ZMod.val (1 : ZMod 4)) := by decide
    have v3 : Even (ZMod.val (2 : ZMod 4)) := by decide
    have v4 : ¬ Even (ZMod.val (3 : ZMod 4)) := by decide
    have s : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases s j with rfl | rfl | rfl | rfl <;> rcases s l with rfl | rfl | rfl | rfl <;>
      simp only [v1, v2, v3, v4, ite_true, ite_false] <;>
      simp only [show (0 : ZMod 4) + 0 = 0 from rfl, show (0 : ZMod 4) + 1 = 1 from rfl,
        show (0 : ZMod 4) + 2 = 2 from rfl, show (0 : ZMod 4) + 3 = 3 from rfl,
        show (1 : ZMod 4) + 0 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (1 : ZMod 4) + 2 = 3 from rfl, show (1 : ZMod 4) + 3 = 0 from rfl,
        show (2 : ZMod 4) + 0 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) + 3 = 1 from rfl,
        show (3 : ZMod 4) + 0 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl,
        show (3 : ZMod 4) + 2 = 1 from rfl, show (3 : ZMod 4) + 3 = 2 from rfl] <;>
      change _ = (_ : QuaternionGroup n) * _ <;>
      simp only [fq, el, toAdd_ofAdd, map_add, map_neg, a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa] <;>
      congr 1 <;>
      first
        | ring1
        | linear_combination h
        | linear_combination -h)

lemma FQ_el (i : ZMod (2 * n)) :
    FQ n e (el _ i 0) = a (e i) ∧ FQ n e (el _ i 1) = xa (-e i) ∧
    FQ n e (el _ i 2) = a (e i + (n : ZMod (2 * n))) ∧
    FQ n e (el _ i 3) = xa (-(e i + (n : ZMod (2 * n)))) :=
  ⟨rfl, rfl, rfl, rfl⟩

lemma FQ_eq_one (i : ZMod (2 * n)) (j : ZMod 4) :
    FQ n e (el _ i j) = 1 ↔ (j = 0 ∧ e i = 0) ∨ (j = 2 ∧ e i + n = 0) := by
  have s : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  obtain ⟨h0, h1, h2, h3⟩ := FQ_el n e i
  have n1 : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 := by decide
  have n3 : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 2 := by decide
  have n0 : (0 : ZMod 4) ≠ 2 := by decide
  have n2 : (2 : ZMod 4) ≠ 0 := by decide
  rcases s j with rfl | rfl | rfl | rfl
  · rw [h0, one_def, a.injEq]; simp [n0]
  · rw [h1, one_def]; simp [n1.1, n1.2, -a_zero]
  · rw [h2, one_def, a.injEq]; simp [n2]
  · rw [h3, one_def]; simp [n3.1, n3.2, -a_zero]

end FQ

lemma quot_of (G H : Type) [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f)
    (z : G) [(Subgroup.zpowers z).Normal] (hz : z ^ 2 = 1)
    (hk : ∀ x, f x = 1 ↔ x = 1 ∨ x = z) :
    Nonempty (G ⧸ Subgroup.zpowers z ≃* H) := by
  have : Subgroup.zpowers z = f.ker := by
    apply le_antisymm
    · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, hk]
      exact Or.inr rfl
    · intro x hx
      rcases (hk x).mp hx with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
  exact ⟨(QuotientGroup.quotientMulEquivOfEq this).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩

lemma normal_of_central {G : Type*} [Group G] (z : G) (h : z ∈ Subgroup.center G) :
    (Subgroup.zpowers z).Normal := by
  constructor
  intro x hx g
  have : x ∈ Subgroup.center G := (Subgroup.zpowers_le.mpr h) hx
  rw [Subgroup.mem_center_iff.mp this g, mul_inv_cancel_right]
  exact hx

lemma central_el (m : ℕ) (i : ZMod m) (j : ZMod 4) (hi : -i = i) (hj : Even j.val) :
    el m i j ∈ Subgroup.center (K m) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨k, l, rfl⟩ := el_surj _ g
  rw [el_mul, el_mul, ite_eq_left hj, el_inj]
  refine ⟨?_, add_comm _ _⟩
  split_ifs
  · exact add_comm _ _
  · rw [hi, add_comm]

lemma zmod2n_two (n : ℕ) [NeZero n] (i : ZMod (2 * n)) : i + i = 0 ↔ i = 0 ∨ i = n := by
  constructor
  · intro h
    have h1 : ((i.val + i.val : ℕ) : ZMod (2 * n)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : n ∣ i.val := by
      have : 2 * n ∣ 2 * i.val := by rwa [two_mul i.val]
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) this
    obtain ⟨c, hc⟩ := h2
    have hlt : i.val < 2 * n := ZMod.val_lt i
    have : c < 2 := by
      by_contra h3
      have : n * 2 ≤ n * c := Nat.mul_le_mul_left n (by omega)
      omega
    have hi := ZMod.natCast_zmod_val i
    rcases c with _ | _ | c
    · left; rw [← hi, hc]; simp
    · right; rw [← hi, hc]; simp
    · omega
  · rintro (rfl | rfl)
    · simp
    · exact two_n n

lemma n_ne_zero (n : ℕ) [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (NeZero.pos n) h
  have := NeZero.pos n
  omega

lemma neg_n (n : ℕ) : -(n : ZMod (2 * n)) = n := by
  linear_combination -(two_n n)

lemma order_two_iff {G : Type*} [Group G] (x : G) : orderOf x = 2 ↔ x ^ 2 = 1 ∧ x ≠ 1 :=
  orderOf_eq_prime_iff

lemma dic_order_two (n : ℕ) [NeZero n] :
    {x : QuaternionGroup n | orderOf x = 2} = {a (n : ZMod (2 * n))} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, order_two_iff]
  cases x with
  | a i =>
    rw [sq, a_mul_a, one_def, a.injEq, Ne, a.injEq, a.injEq, zmod2n_two]
    constructor
    · rintro ⟨h | h, h0⟩
      · exact absurd h h0
      · exact h
    · rintro rfl
      exact ⟨Or.inr rfl, n_ne_zero n⟩
  | xa i =>
    constructor
    · rintro ⟨h, -⟩
      rw [xa_sq, one_def, a.injEq] at h
      exact absurd h (n_ne_zero n)
    · intro h; cases h

lemma dih_order_two (n : ℕ) [NeZero n] :
    {x : DihedralGroup (2 * n) | orderOf x = 2}.ncard = 2 * n + 1 := by
  have : {x : DihedralGroup (2 * n) | orderOf x = 2} =
      insert (DihedralGroup.r (n : ZMod (2 * n))) (Set.range DihedralGroup.sr) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_range]
    cases x with
    | r i =>
      rw [order_two_iff, sq, DihedralGroup.r_mul_r, DihedralGroup.one_def, Ne,
        DihedralGroup.r.injEq, DihedralGroup.r.injEq, DihedralGroup.r.injEq, zmod2n_two]
      constructor
      · rintro ⟨h | h, h0⟩
        · exact absurd h h0
        · exact Or.inl h
      · rintro (rfl | ⟨_, h⟩)
        · exact ⟨Or.inr rfl, n_ne_zero n⟩
        · cases h
    | sr i =>
      simp [DihedralGroup.orderOf_sr]
  rw [this, Set.ncard_insert_of_notMem (by rintro ⟨_, h⟩; cases h),
    Set.ncard_range_of_injective (fun _ _ h => DihedralGroup.sr.inj h), Nat.card_zmod]

lemma M_order_two_iff (n : ℕ) (i : ZMod n) (j : ZMod 4) :
    orderOf (el n i j) = 2 ↔ (j = 0 ∧ i + i = 0 ∧ i ≠ 0) ∨ (j = 2 ∧ i + i = 0) := by
  rw [order_two_iff, sq, el_mul, el_one, el_inj, Ne, el_inj]
  have s : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have v1 : Even (ZMod.val (0 : ZMod 4)) := by decide
  have v2 : ¬ Even (ZMod.val (1 : ZMod 4)) := by decide
  have v3 : Even (ZMod.val (2 : ZMod 4)) := by decide
  have v4 : ¬ Even (ZMod.val (3 : ZMod 4)) := by decide
  rcases s j with rfl | rfl | rfl | rfl
  · simp only [v1, if_true, show (0 : ZMod 4) + 0 = 0 from rfl,
      show (0 : ZMod 4) ≠ 2 by decide, false_and, or_false, and_true, true_and]
  · simp only [show (1 : ZMod 4) + 1 ≠ 0 by decide, show (1 : ZMod 4) ≠ 0 by decide,
      show (1 : ZMod 4) ≠ 2 by decide, and_false, false_and, or_false]
  · simp only [v3, if_true, show (2 : ZMod 4) + 2 = 0 from rfl, show (2 : ZMod 4) ≠ 0 by decide,
      and_false, false_and, false_or, not_false_eq_true, and_true, true_and]
  · simp only [show (3 : ZMod 4) + 3 ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 2 by decide, and_false, false_and, or_false]

lemma M_order_two_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    {x : K n | orderOf x = 2} = {el n 0 2} := by
  have h2 : ∀ i : ZMod n, i + i = 0 ↔ i = 0 := by
    intro i
    constructor
    · intro h
      have hu : IsUnit ((2 : ℕ) : ZMod n) :=
        (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)
      push_cast at hu
      rw [← two_mul] at h
      exact (hu.mul_right_eq_zero).mp h
    · rintro rfl; simp
  ext x
  obtain ⟨i, j, rfl⟩ := el_surj _ x
  rw [Set.mem_setOf_eq, Set.mem_singleton_iff, M_order_two_iff, el_inj, h2]
  constructor
  · rintro (⟨-, h, h'⟩ | ⟨h, h'⟩)
    · exact absurd h h'
    · exact ⟨h', h⟩
  · rintro ⟨h, h'⟩
    exact Or.inr ⟨h', h⟩

lemma M_order_two_even (n : ℕ) [NeZero n] (hn : Even n) :
    {x : K n | orderOf x = 2}.ncard = 3 := by
  obtain ⟨k, hk⟩ := hn
  obtain rfl : n = 2 * k := by omega
  have : NeZero k := ⟨fun h => NeZero.ne (2 * k) (by omega)⟩
  have : {x : K (2 * k) | orderOf x = 2} =
      {el _ (k : ZMod (2 * k)) 0, el _ 0 2, el _ (k : ZMod (2 * k)) 2} := by
    ext x
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    rw [Set.mem_setOf_eq, M_order_two_iff, zmod2n_two]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, el_inj]
    constructor
    · rintro (⟨h, h1 | h1, h2⟩ | ⟨h, h1 | h1⟩)
      · exact absurd h1 h2
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inr ⟨h1, h⟩)
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩)
      · exact Or.inl ⟨h, Or.inr h1, h1 ▸ n_ne_zero k⟩
      · exact Or.inr ⟨h, Or.inl h1⟩
      · exact Or.inr ⟨h, Or.inr h1⟩
  have e02 : (0 : ZMod 4) ≠ 2 := by decide
  rw [this, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · rw [Ne, el_inj]
    exact fun h => n_ne_zero k h.1.symm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, el_inj]
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact e02 h

lemma not_iso_of_count {G H : Type*} [Group G] [Group H]
    (h : {x : G | orderOf x = 2}.ncard ≠ {x : H | orderOf x = 2}.ncard) : IsEmpty (G ≃* H) := by
  refine ⟨fun e => h ?_⟩
  have : {x : H | orderOf x = 2} = e '' {x : G | orderOf x = 2} := by
    ext y
    constructor
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Set.mem_setOf_eq, MulEquiv.orderOf_eq]; exact hy
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_setOf_eq, MulEquiv.orderOf_eq]; exact hx
  rw [this, Set.ncard_image_of_injective _ e.injective]

def dhFun (m : ℕ) (x : K m) : DihedralGroup m :=
  if Even (ZMod.val (n := 4) x.right.toAdd) then .r x.left.toAdd else .sr (-x.left.toAdd)

def dh (m : ℕ) : K m →* DihedralGroup m :=
  MonoidHom.mk' (dhFun m) (by
    intro x y
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    obtain ⟨k, l, rfl⟩ := el_surj _ y
    rw [el_mul]
    have h : ∀ j l : ZMod 4, Even (j + l).val ↔ (Even j.val ↔ Even l.val) := by decide
    simp only [dhFun, el, toAdd_ofAdd]
    by_cases h1 : Even j.val <;> by_cases h2 : Even l.val <;>
      simp only [h, h1, h2, ite_true, ite_false, iff_true, iff_false, not_true, not_false_eq_true,
        DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] <;>
      congr 1 <;> ring)

def mpr (n : ℕ) : K (2 * n) →* K n :=
  MonoidHom.mk' (fun x => el n (ZMod.castHom (dvd_mul_left n 2) (ZMod n) x.left.toAdd) x.right.toAdd) (by
    intro x y
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    obtain ⟨k, l, rfl⟩ := el_surj _ y
    rw [el_mul]
    simp only [el, toAdd_ofAdd]
    change el n _ (j + l) = el n _ j * el n _ l
    rw [el_mul]
    congr 1
    rw [map_add]
    split_ifs <;> simp only [map_neg])

/-- `x.grp.zoo.dicyclic-groups.15.solution` -/
theorem three_quotients (n : ℕ) [NeZero n] :
    ∃ (_ : (Subgroup.zpowers (el (2 * n) (n : ZMod (2 * n)) 2)).Normal)
      (_ : (Subgroup.zpowers (el (2 * n) 0 2)).Normal)
      (_ : (Subgroup.zpowers (el (2 * n) (n : ZMod (2 * n)) 0)).Normal),
      Nonempty (K (2 * n) ⧸ Subgroup.zpowers (el (2 * n) (n : ZMod (2 * n)) 2) ≃*
        QuaternionGroup n) ∧
      Nonempty (K (2 * n) ⧸ Subgroup.zpowers (el (2 * n) 0 2) ≃* DihedralGroup (2 * n)) ∧
      Nonempty (K (2 * n) ⧸ Subgroup.zpowers (el (2 * n) (n : ZMod (2 * n)) 0) ≃* K n) ∧
      (n = 1 → IsKleinFour (DihedralGroup (2 * n))) ∧
      {x : QuaternionGroup n | orderOf x = 2}.ncard = 1 ∧
      {x : DihedralGroup (2 * n) | orderOf x = 2}.ncard = 2 * n + 1 ∧
      (Odd n → {x : K n | orderOf x = 2}.ncard = 1) ∧
      (Even n → {x : K n | orderOf x = 2}.ncard = 3) ∧
      IsEmpty (DihedralGroup (2 * n) ≃* QuaternionGroup n) ∧
      IsEmpty (DihedralGroup (2 * n) ≃* K n) ∧
      (Nonempty (K n ≃* QuaternionGroup n) ↔ Odd n) := by
  have h2 : Even (ZMod.val (2 : ZMod 4)) := by decide
  have h0 : Even (ZMod.val (0 : ZMod 4)) := by decide
  have N1 := normal_of_central _ (central_el (2 * n) (n : ZMod (2 * n)) 2 (neg_n n) h2)
  have N2 := normal_of_central _ (central_el (2 * n) 0 2 neg_zero h2)
  have N3 := normal_of_central _ (central_el (2 * n) (n : ZMod (2 * n)) 0 (neg_n n) h0)
  have sq_z : ∀ (i : ZMod (2 * n)) (j : ZMod 4), Even j.val → i + i = 0 → j + j = 0 →
      (el (2 * n) i j) ^ 2 = 1 := by
    intro i j hj hi hj'
    rw [sq, el_mul, ite_eq_left hj, el_one, el_inj]
    exact ⟨hi, hj'⟩
  have s : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hq : ∀ x : K (2 * n), FQ n (AddMonoidHom.id _) x = 1 ↔
      x = 1 ∨ x = el (2 * n) (n : ZMod (2 * n)) 2 := by
    intro x
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    rw [FQ_eq_one, el_one, el_inj, el_inj, AddMonoidHom.id_apply]
    have : i + (n : ZMod (2 * n)) = 0 ↔ i = n := by
      constructor
      · intro h; linear_combination h - two_n n
      · rintro rfl; exact two_n n
    rw [this]
    tauto
  have sq_surj : Function.Surjective (FQ n (AddMonoidHom.id _)) := by
    intro y
    cases y with
    | a i => exact ⟨el _ i 0, rfl⟩
    | xa i =>
      refine ⟨el _ (-i) 1, ?_⟩
      rw [(FQ_el n _ (-i)).2.1, AddMonoidHom.id_apply, neg_neg]
  have I1 := quot_of _ _ _ sq_surj _ (sq_z _ 2 h2 (two_n n) rfl) hq
  have hd : ∀ x : K (2 * n), dh (2 * n) x = 1 ↔ x = 1 ∨ x = el (2 * n) 0 2 := by
    intro x
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    change dhFun (2 * n) (el (2 * n) i j) = 1 ↔ _
    rw [el_one, el_inj, el_inj, ← and_or_left, DihedralGroup.one_def]
    simp only [dhFun, el, toAdd_ofAdd]
    have key : Even j.val ↔ j = 0 ∨ j = 2 := by revert j; decide
    by_cases h : Even (ZMod.val (n := 4) j)
    · simp [h, ← key]
      rw [DihedralGroup.one_def, DihedralGroup.r.injEq]
    · simp [h, ← key]
      intro c
      rw [DihedralGroup.one_def] at c
      cases c
  have dsurj : Function.Surjective (dh (2 * n)) := by
    intro y
    cases y with
    | r i => exact ⟨el _ i 0, by simp [dh, dhFun, el, h0]⟩
    | sr i =>
      refine ⟨el _ (-i) 1, ?_⟩
      change dhFun (2 * n) (el (2 * n) (-i) 1) = _
      have : ¬ Even (ZMod.val (1 : ZMod 4)) := by decide
      simp only [dhFun, el, toAdd_ofAdd, ite_eq_right this, neg_neg]
  have I2 := quot_of _ _ _ dsurj _ (sq_z 0 2 h2 (add_zero 0) rfl) hd
  have cz : ∀ i : ZMod (2 * n), ZMod.castHom (dvd_mul_left n 2) (ZMod n) i = 0 ↔
      i = 0 ∨ i = n := by
    intro i
    rw [← zmod2n_two]
    have hi := ZMod.natCast_zmod_val i
    have e1 : ZMod.castHom (dvd_mul_left n 2) (ZMod n) i = (i.val : ZMod n) := by
      conv_lhs => rw [← hi]
      rw [map_natCast]
    have e2 : i + i = ((2 * i.val : ℕ) : ZMod (2 * n)) := by
      rw [two_mul i.val, Nat.cast_add]; simp only [hi]
    rw [e1, e2, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
      Nat.mul_dvd_mul_iff_left (by norm_num)]
  have hm : ∀ x : K (2 * n), mpr n x = 1 ↔ x = 1 ∨ x = el (2 * n) (n : ZMod (2 * n)) 0 := by
    intro x
    obtain ⟨i, j, rfl⟩ := el_surj _ x
    change el n (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i) j = 1 ↔ _
    rw [el_one, el_inj, el_one, el_inj, el_inj, cz]
    tauto
  have msurj : Function.Surjective (mpr n) := by
    intro y
    obtain ⟨i, j, rfl⟩ := el_surj _ y
    obtain ⟨i', rfl⟩ := ZMod.castHom_surjective (dvd_mul_left n 2) i
    exact ⟨el _ i' j, rfl⟩
  have zn : (el (2 * n) (n : ZMod (2 * n)) 0) ^ 2 = 1 := sq_z _ 0 h0 (two_n n) rfl
  have I3 := quot_of _ _ _ msurj _ zn hm
  have c1 : {x : QuaternionGroup n | orderOf x = 2}.ncard = 1 := by
    rw [dic_order_two, Set.ncard_singleton]
  have c2 := dih_order_two n
  have c3 : Odd n → {x : K n | orderOf x = 2}.ncard = 1 := fun h => by
    rw [M_order_two_odd n h, Set.ncard_singleton]
  have c4 := M_order_two_even n
  have npos := NeZero.pos n
  have ND : IsEmpty (DihedralGroup (2 * n) ≃* QuaternionGroup n) := by
    apply not_iso_of_count
    rw [c1, c2]; omega
  have NM : IsEmpty (DihedralGroup (2 * n) ≃* K n) := by
    apply not_iso_of_count
    rw [c2]
    rcases Nat.even_or_odd n with h | h
    · rw [c4 h]
      obtain ⟨k, hk⟩ := h; omega
    · rw [c3 h]; omega
  have oddiso : Odd n → Nonempty (K n ≃* QuaternionGroup n) := by
    intro hodd
    let e : ZMod (2 * n) →+ ZMod (2 * n) := AddMonoidHom.id _ + AddMonoidHom.id _
    have ee : ∀ i, e i = i + i := fun _ => rfl
    have notn : ∀ i : ZMod (2 * n), i + i + (n : ZMod (2 * n)) ≠ 0 := by
      intro i h
      have := congrArg (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)) h
      rw [map_add, map_add, map_natCast, map_zero] at this
      have hn2 : (n : ZMod 2) = 1 := by
        obtain ⟨k, hk⟩ := hodd
        rw [hk]; push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
      have tw : ∀ z : ZMod 2, z + z + 1 ≠ 0 := by decide
      rw [hn2] at this
      exact tw _ this
    have hk : ∀ x : K (2 * n), FQ n e x = 1 ↔ x = 1 ∨ x = el (2 * n) (n : ZMod (2 * n)) 0 := by
      intro x
      obtain ⟨i, j, rfl⟩ := el_surj _ x
      rw [FQ_eq_one, el_one, el_inj, el_inj, ee, zmod2n_two]
      have := notn i
      tauto
    have key : ∀ m : ZMod (2 * n), ∃ i : ZMod (2 * n), i + i = m ∨ i + i + n = m := by
      intro m
      have hm := ZMod.natCast_zmod_val m
      obtain ⟨t, ht⟩ := hodd
      rcases Nat.even_or_odd m.val with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, Or.inl (by rw [← hm, hk]; push_cast; ring)⟩
      · refine ⟨(k : ZMod (2 * n)) - t, Or.inr ?_⟩
        have hn : (n : ZMod (2 * n)) = 2 * t + 1 := by
          have := congrArg (fun k : ℕ => (k : ZMod (2 * n))) ht
          push_cast at this
          exact this
        rw [← hm, hk]; push_cast; rw [hn]; ring
    have surj : Function.Surjective (FQ n e) := by
      intro y
      cases y with
      | a m =>
        obtain ⟨i, h | h⟩ := key m
        · exact ⟨el _ i 0, by rw [(FQ_el n e i).1, ee, h]⟩
        · exact ⟨el _ i 2, by rw [(FQ_el n e i).2.2.1, ee, h]⟩
      | xa m =>
        obtain ⟨i, h | h⟩ := key (-m)
        · exact ⟨el _ i 1, by rw [(FQ_el n e i).2.1, ee, h, neg_neg]⟩
        · exact ⟨el _ i 3, by rw [(FQ_el n e i).2.2.2, ee, h, neg_neg]⟩
    obtain ⟨J⟩ := quot_of _ _ _ surj _ zn hk
    obtain ⟨J'⟩ := I3
    exact ⟨J'.symm.trans J⟩
  refine ⟨N1, N2, N3, I1, I2, I3, ?_, c1, c2, c3, c4, ND, NM, ?_, oddiso⟩
  · rintro rfl
    exact inferInstanceAs (IsKleinFour (DihedralGroup 2))
  · rintro ⟨J⟩
    rcases Nat.even_or_odd n with h | h
    · have : IsEmpty (K n ≃* QuaternionGroup n) := by
        apply not_iso_of_count
        rw [c4 h, c1]; omega
      exact (this.false J).elim
    · exact h

/-! ### Exercise 16: the subgroups of Dic_n -/

section Sub
variable (n : ℕ)

/-- `<a^d>`, described by residues. -/
def R (d : ℕ) (h : d ∣ 2 * n) : Subgroup (QuaternionGroup n) where
  carrier := {x | match x with
    | a m => ZMod.castHom h (ZMod d) m = 0
    | xa _ => False}
  one_mem' := map_zero (ZMod.castHom h (ZMod d))
  mul_mem' := by
    rintro (m | m) (k | k) hm hk
    · change ZMod.castHom h (ZMod d) (m + k) = 0
      rw [map_add, show ZMod.castHom h (ZMod d) m = 0 from hm,
        show ZMod.castHom h (ZMod d) k = 0 from hk, add_zero]
    · exact hk.elim
    · exact hm.elim
    · exact hm.elim
  inv_mem' := by
    rintro (m | m) hm
    · change ZMod.castHom h (ZMod d) (-m) = 0
      rw [map_neg, show ZMod.castHom h (ZMod d) m = 0 from hm, neg_zero]
    · exact hm.elim

/-- The set `{a^{dk}} ∪ {a^{dk+i} b}`. -/
def T (d : ℕ) (h : d ∣ n) (i : ZMod d) : Subgroup (QuaternionGroup n) where
  carrier := {x | match x with
    | a m => ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d) m = 0
    | xa m => ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d) m = -i}
  one_mem' := map_zero (ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d))
  mul_mem' := by
    have hn : ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d) (n : ZMod (2 * n)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact h
    rintro (m | m) (k | k) hm hk
    · change ZMod.castHom _ (ZMod d) (m + k) = 0
      rw [map_add, show ZMod.castHom _ (ZMod d) m = 0 from hm,
        show ZMod.castHom _ (ZMod d) k = 0 from hk, add_zero]
    · change ZMod.castHom _ (ZMod d) (k - m) = -i
      rw [map_sub, show ZMod.castHom _ (ZMod d) m = 0 from hm,
        show ZMod.castHom _ (ZMod d) k = -i from hk, sub_zero]
    · change ZMod.castHom _ (ZMod d) (m + k) = -i
      rw [map_add, show ZMod.castHom _ (ZMod d) m = -i from hm,
        show ZMod.castHom _ (ZMod d) k = 0 from hk, add_zero]
    · change ZMod.castHom _ (ZMod d) ((n : ZMod (2 * n)) + k - m) = 0
      rw [map_sub, map_add, hn, show ZMod.castHom _ (ZMod d) m = -i from hm,
        show ZMod.castHom _ (ZMod d) k = -i from hk, zero_add, sub_self]
  inv_mem' := by
    have hn : ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d) (n : ZMod (2 * n)) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact h
    rintro (m | m) hm
    · change ZMod.castHom _ (ZMod d) (-m) = 0
      rw [map_neg, show ZMod.castHom _ (ZMod d) m = 0 from hm, neg_zero]
    · change ZMod.castHom _ (ZMod d) ((n : ZMod (2 * n)) + m) = -i
      rw [map_add, hn, show ZMod.castHom _ (ZMod d) m = -i from hm, zero_add]

lemma a_nat_mul (d k : ℕ) : (a ((d * k : ℕ) : ZMod (2 * n)) : QuaternionGroup n) =
    (a (d : ZMod (2 * n))) ^ k := by
  rw [← a_one_pow, pow_mul, a_one_pow]

lemma cast_zero_iff [NeZero n] (d : ℕ) (h : d ∣ 2 * n) (m : ZMod (2 * n)) :
    ZMod.castHom h (ZMod d) m = 0 ↔ d ∣ m.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val m]
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

lemma R_eq [NeZero n] (d : ℕ) (h : d ∣ 2 * n) :
    R n d h = Subgroup.zpowers (a (d : ZMod (2 * n))) := by
  apply le_antisymm
  · rintro (m | m) hm
    · change ZMod.castHom h (ZMod d) m = 0 at hm
      rw [cast_zero_iff] at hm
      obtain ⟨k, hk⟩ := hm
      rw [← ZMod.natCast_zmod_val m, hk, a_nat_mul]
      exact Subgroup.npow_mem_zpowers _ _
    · exact hm.elim
  · rw [Subgroup.zpowers_le]
    change ZMod.castHom h (ZMod d) (d : ZMod (2 * n)) = 0
    rw [map_natCast, ZMod.natCast_self]

lemma H_eq_T [NeZero n] (d : ℕ) (h : d ∣ n) (i : ℕ) :
    Subgroup.closure {(a 1 : QuaternionGroup n) ^ d, (a 1) ^ i * xa 0} = T n d h (i : ZMod d) := by
  have hy : (a 1 : QuaternionGroup n) ^ i * xa 0 = xa (-(i : ZMod (2 * n))) := by
    rw [a_one_pow, a_mul_xa, zero_sub]
  rw [a_one_pow, hy]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    · change ZMod.castHom _ (ZMod d) (d : ZMod (2 * n)) = 0
      rw [map_natCast, ZMod.natCast_self]
    · change ZMod.castHom _ (ZMod d) (-(i : ZMod (2 * n))) = -(i : ZMod d)
      rw [map_neg, map_natCast]
  · have key : ∀ m : ZMod (2 * n), ZMod.castHom (dvd_mul_of_dvd_right h 2) (ZMod d) m = 0 →
        a m ∈ Subgroup.closure ({a (d : ZMod (2 * n)), xa (-(i : ZMod (2 * n)))} :
          Set (QuaternionGroup n)) := by
      intro m hm
      rw [cast_zero_iff] at hm
      obtain ⟨k, hk⟩ := hm
      rw [← ZMod.natCast_zmod_val m, hk, a_nat_mul]
      exact pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
    rintro (m | m) hm
    · exact key m hm
    · have e : (xa m : QuaternionGroup n) = xa (-(i : ZMod (2 * n))) * a (m + (i : ZMod (2 * n))) := by
        rw [xa_mul_a]; congr 1; ring
      rw [e]
      refine mul_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) (key _ ?_)
      change ZMod.castHom _ (ZMod d) m = -(i : ZMod d) at hm
      rw [map_add, hm, map_natCast, neg_add_cancel]

lemma classify [NeZero n] (H : Subgroup (QuaternionGroup n)) :
    (∃ (d : ℕ) (h : d ∣ 2 * n), H = R n d h) ∨
    (∃ (d : ℕ) (h : d ∣ n) (i : ZMod d), H = T n d h i) := by
  let S : AddSubgroup ℤ :=
    { carrier := {z | a (z : ZMod (2 * n)) ∈ H}
      zero_mem' := by
        change a ((0 : ℤ) : ZMod (2 * n)) ∈ H
        rw [Int.cast_zero, a_zero]; exact one_mem _
      add_mem' := by
        intro x y hx hy
        change a ((x + y : ℤ) : ZMod (2 * n)) ∈ H
        rw [Int.cast_add, ← a_mul_a]; exact mul_mem hx hy
      neg_mem' := by
        intro x hx
        change a ((-x : ℤ) : ZMod (2 * n)) ∈ H
        rw [Int.cast_neg]; exact inv_mem hx }
  obtain ⟨g, hg⟩ : ∃ g : ℤ, S = AddSubgroup.zmultiples g := by
    have : IsAddCyclic S := AddSubgroup.isAddCyclic S
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := S)
    refine ⟨g, le_antisymm (fun x hx => ?_) (AddSubgroup.zmultiples_le.mpr g.2)⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, congrArg Subtype.val hk⟩
  have hS : ∀ z : ℤ, a (z : ZMod (2 * n)) ∈ H ↔ (g.natAbs : ℤ) ∣ z := by
    intro z
    change z ∈ S ↔ _
    rw [hg, Int.mem_zmultiples_iff, Int.natAbs_dvd]
  have hdiv : g.natAbs ∣ 2 * n := by
    have : a (((2 * n : ℕ) : ℤ) : ZMod (2 * n)) ∈ H := by
      rw [Int.cast_natCast, ZMod.natCast_self, a_zero]; exact one_mem _
    rw [hS] at this
    exact Int.natCast_dvd_natCast.mp this
  have hA : ∀ (e : ℕ) (he : e ∣ 2 * n), e = g.natAbs → ∀ m : ZMod (2 * n),
      a m ∈ H ↔ ZMod.castHom he (ZMod e) m = 0 := by
    intro e he hee m
    have hm := ZMod.natCast_zmod_val m
    have : a (((m.val : ℕ) : ℤ) : ZMod (2 * n)) ∈ H ↔ a m ∈ H := by
      rw [Int.cast_natCast, hm]
    rw [← this, hS, cast_zero_iff, Int.natCast_dvd_natCast, hee]
  by_cases hx : ∃ j, xa j ∈ H
  · right
    obtain ⟨j, hj⟩ := hx
    have hn : g.natAbs ∣ n := by
      have : a (((n : ℕ) : ℤ) : ZMod (2 * n)) ∈ H := by
        rw [Int.cast_natCast, ← xa_sq j]; exact pow_mem hj 2
      rw [hS] at this
      exact Int.natCast_dvd_natCast.mp this
    refine ⟨g.natAbs, hn, -(ZMod.castHom hdiv (ZMod g.natAbs) j), ?_⟩
    ext (m | m)
    · exact hA _ hdiv rfl m
    · have e : (xa m : QuaternionGroup n) = xa j * a (m - j) := by
        rw [xa_mul_a]; congr 1; ring
      change xa m ∈ H ↔ ZMod.castHom (dvd_mul_of_dvd_right hn 2) (ZMod g.natAbs) m = -(-_)
      rw [neg_neg, e, mul_mem_cancel_left hj, hA _ hdiv rfl, map_sub, sub_eq_zero]
  · left
    refine ⟨g.natAbs, hdiv, ?_⟩
    ext (m | m)
    · exact hA _ hdiv rfl m
    · constructor
      · exact fun h => (hx ⟨m, h⟩).elim
      · exact fun h => h.elim

lemma R_inj (d d' : ℕ) (h : d ∣ 2 * n) (h' : d' ∣ 2 * n) (e : R n d h = R n d' h') : d = d' := by
  have key : ∀ (x y : ℕ) (hx : x ∣ 2 * n) (hy : y ∣ 2 * n), R n x hx ≤ R n y hy → y ∣ x := by
    intro x y hx hy le
    have m : a (x : ZMod (2 * n)) ∈ R n x hx := by
      change ZMod.castHom hx (ZMod x) (x : ZMod (2 * n)) = 0
      rw [map_natCast, ZMod.natCast_self]
    have := le m
    change ZMod.castHom hy (ZMod y) (x : ZMod (2 * n)) = 0 at this
    rwa [map_natCast, ZMod.natCast_eq_zero_iff] at this
  exact Nat.dvd_antisymm (key _ _ h' h e.ge) (key _ _ h h' e.le)

lemma xa_mem_T [NeZero n] (d : ℕ) [NeZero d] (h : d ∣ n) (i : ZMod d) :
    xa (-(i.val : ZMod (2 * n))) ∈ T n d h i := by
  change ZMod.castHom _ (ZMod d) (-(i.val : ZMod (2 * n))) = -i
  rw [map_neg, map_natCast, ZMod.natCast_zmod_val]

lemma T_inj [NeZero n] (d d' : ℕ) [NeZero d] [NeZero d'] (h : d ∣ n) (h' : d' ∣ n)
    (i : ZMod d) (i' : ZMod d') (e : T n d h i = T n d' h' i') :
    (⟨d, i⟩ : Σ d, ZMod d) = ⟨d', i'⟩ := by
  have key : ∀ (x y : ℕ) (hx : x ∣ n) (hy : y ∣ n) (s : ZMod x) (t : ZMod y),
      T n x hx s ≤ T n y hy t → y ∣ x := by
    intro x y hx hy s t le
    have m : a (x : ZMod (2 * n)) ∈ T n x hx s := by
      change ZMod.castHom _ (ZMod x) (x : ZMod (2 * n)) = 0
      rw [map_natCast, ZMod.natCast_self]
    have := le m
    change ZMod.castHom _ (ZMod y) (x : ZMod (2 * n)) = 0 at this
    rwa [map_natCast, ZMod.natCast_eq_zero_iff] at this
  obtain rfl : d = d' := Nat.dvd_antisymm (key _ _ h' h _ _ e.ge) (key _ _ h h' _ _ e.le)
  have := e ▸ xa_mem_T n d h i
  change ZMod.castHom _ (ZMod d) (-(i.val : ZMod (2 * n))) = -i' at this
  rw [map_neg, map_natCast, ZMod.natCast_zmod_val, neg_inj] at this
  rw [this]

lemma T_ne_R [NeZero n] (d d' : ℕ) [NeZero d] (h : d ∣ n) (i : ZMod d) (h' : d' ∣ 2 * n) :
    T n d h i ≠ R n d' h' := by
  intro e
  have := e ▸ xa_mem_T n d h i
  exact this

lemma T_dicyclic [NeZero n] (d : ℕ) [NeZero d] (h : d ∣ n) (i : ℕ) :
    ∃ f : QuaternionGroup (n / d) →* QuaternionGroup n, Function.Injective f ∧
      f.range = T n d h (i : ZMod d) ∧ f (a 1) = a 1 ^ d ∧ f (xa 0) = a 1 ^ i * xa 0 := by
  have hdn : d * (n / d) = n := Nat.mul_div_cancel' h
  have h2 : d * (2 * (n / d)) = 2 * n := by rw [mul_left_comm, hdn]
  have hd : 0 < d := NeZero.pos d
  let g : ℤ →+ ZMod (2 * n) := (AddMonoidHom.mulLeft (d : ZMod (2 * n))).comp (Int.castAddHom _)
  have hg : g ((2 * (n / d) : ℕ) : ℤ) = 0 := by
    change (d : ZMod (2 * n)) * (((2 * (n / d) : ℕ) : ℤ) : ZMod (2 * n)) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, h2, ZMod.natCast_self]
  let e : ZMod (2 * (n / d)) →+ ZMod (2 * n) := ZMod.lift _ ⟨g, hg⟩
  have ez : ∀ z : ℤ, e (z : ZMod (2 * (n / d))) = (d : ZMod (2 * n)) * z := fun z => by
    change ZMod.lift _ ⟨g, hg⟩ (z : ZMod (2 * (n / d))) = _
    rw [ZMod.lift_coe]; rfl
  have en : ∀ k : ℕ, e (k : ZMod (2 * (n / d))) = (d : ZMod (2 * n)) * k := fun k => by
    simpa using ez k
  have e_nd : e ((n / d : ℕ) : ZMod (2 * (n / d))) = (n : ZMod (2 * n)) := by
    rw [en, ← Nat.cast_mul, hdn]
  have einj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro m hm
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective m
    rw [ez] at hm
    have : (((d : ℤ) * z : ℤ) : ZMod (2 * n)) = 0 := by push_cast; exact hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← h2] at this
    push_cast [-Nat.cast_mul] at this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_mul_dvd_mul_left (show (d : ℤ) ≠ 0 by omega) (by exact_mod_cast this)
  let F : QuaternionGroup (n / d) → QuaternionGroup n := fun x => match x with
    | a m => a (e m)
    | xa m => xa (e m - (i : ZMod (2 * n)))
  have Fm : ∀ x y, F (x * y) = F x * F y := by
    rintro (m | m) (k | k)
    · change a (e (m + k)) = a (e m) * a (e k)
      rw [a_mul_a, map_add]
    · change xa (e (k - m) - (i : ZMod (2 * n))) = a (e m) * xa (e k - (i : ZMod (2 * n)))
      rw [a_mul_xa, map_sub]; congr 1; ring
    · change xa (e (m + k) - (i : ZMod (2 * n))) = xa (e m - (i : ZMod (2 * n))) * a (e k)
      rw [xa_mul_a, map_add]; congr 1; ring
    · change a (e (((n / d : ℕ) : ZMod (2 * (n / d))) + k - m)) = xa (e m - (i : ZMod (2 * n))) * xa (e k - (i : ZMod (2 * n)))
      rw [xa_mul_xa, map_sub, map_add, e_nd]; congr 1; ring
  refine ⟨MonoidHom.mk' F Fm, ?_, ?_, ?_, ?_⟩
  · rintro (m | m) (k | k) hmk
    · exact congrArg a (einj (a.inj hmk))
    · cases hmk
    · cases hmk
    · exact congrArg xa (einj (sub_left_injective (xa.inj hmk)))
  · have dvd : d ∣ 2 * n := dvd_mul_of_dvd_right h 2
    have c0 : ∀ m, ZMod.castHom dvd (ZMod d) (e m) = 0 := by
      intro m
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective m
      rw [ez, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    have lift : ∀ m : ZMod (2 * n), ZMod.castHom dvd (ZMod d) m = 0 → ∃ k, e k = m := by
      intro m hm
      rw [cast_zero_iff] at hm
      obtain ⟨k, hk⟩ := hm
      exact ⟨k, by rw [en, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩
    apply le_antisymm
    · rintro _ ⟨(m | m), rfl⟩
      · exact c0 m
      · change ZMod.castHom dvd (ZMod d) (e m - (i : ZMod (2 * n))) = -(i : ZMod d)
        rw [map_sub, c0, map_natCast, zero_sub]
    · rintro (m | m) hm
      · obtain ⟨k, hk⟩ := lift m hm
        exact ⟨a k, congrArg a hk⟩
      · change ZMod.castHom dvd (ZMod d) m = -(i : ZMod d) at hm
        obtain ⟨k, hk⟩ := lift (m + i) (by rw [map_add, hm, map_natCast, neg_add_cancel])
        refine ⟨xa k, congrArg xa ?_⟩
        rw [hk]; ring
  · have h1 : e 1 = (d : ZMod (2 * n)) := by simpa using en 1
    change a (e 1) = _
    rw [a_one_pow, h1]
  · change xa (e 0 - (i : ZMod (2 * n))) = _
    rw [map_zero, zero_sub, a_one_pow, a_mul_xa, zero_sub]

lemma R_normal (d : ℕ) (h : d ∣ 2 * n) : (R n d h).Normal := by
  constructor
  rintro (m | m) hm g
  · rcases g with k | k
    · have : a k * a m * (a k)⁻¹ = (a m : QuaternionGroup n) := by
        rw [mul_inv_eq_iff_eq_mul, a_mul_a, a_mul_a, add_comm]
      rw [this]; exact hm
    · have : xa k * a m * (xa k)⁻¹ = (a (-m) : QuaternionGroup n) := by
        rw [mul_inv_eq_iff_eq_mul, xa_mul_a, a_mul_xa]
        congr 1; ring
      rw [this]
      exact inv_mem hm
  · exact hm.elim

lemma T_normal_iff [NeZero n] (d : ℕ) [NeZero d] (h : d ∣ n) (i : ZMod d) :
    (T n d h i).Normal ↔ d ∣ 2 := by
  have dvd : d ∣ 2 * n := dvd_mul_of_dvd_right h 2
  have c1 : ∀ k m : ZMod (2 * n), a k * xa m * (a k)⁻¹ = (xa (m - 2 * k) : QuaternionGroup n) := by
    intro k m
    rw [mul_inv_eq_iff_eq_mul, a_mul_xa, xa_mul_a]
    congr 1; ring
  constructor
  · intro hN
    have m1 := xa_mem_T n d h i
    have m2 := hN.conj_mem _ m1 (a 1)
    rw [c1] at m2
    change ZMod.castHom dvd (ZMod d) (-(i.val : ZMod (2 * n))) = -i at m1
    change ZMod.castHom dvd (ZMod d) (-(i.val : ZMod (2 * n)) - 2 * 1) = -i at m2
    rw [map_sub, m1, sub_eq_self, mul_one, map_ofNat] at m2
    exact (ZMod.natCast_eq_zero_iff 2 d).mp (by exact_mod_cast m2)
  · intro h2
    have two : (2 : ZMod d) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 2 d).mpr h2
    have c2 : ∀ k : ZMod (2 * n), ZMod.castHom dvd (ZMod d) (2 * k) = 0 := by
      intro k; rw [map_mul, map_ofNat, two, zero_mul]
    have ii : -i = i := by linear_combination -i * two
    constructor
    rintro (m | m) hm g
    · rcases g with k | k
      · have : a k * a m * (a k)⁻¹ = (a m : QuaternionGroup n) := by
          rw [mul_inv_eq_iff_eq_mul, a_mul_a, a_mul_a, add_comm]
        rw [this]; exact hm
      · have : xa k * a m * (xa k)⁻¹ = (a (-m) : QuaternionGroup n) := by
          rw [mul_inv_eq_iff_eq_mul, xa_mul_a, a_mul_xa]
          congr 1; ring
        rw [this]
        exact inv_mem hm
    · change ZMod.castHom dvd (ZMod d) m = -i at hm
      rcases g with k | k
      · rw [c1]
        change ZMod.castHom dvd (ZMod d) (m - 2 * k) = -i
        rw [map_sub, c2, sub_zero, hm]
      · have : xa k * xa m * (xa k)⁻¹ = (xa (2 * k - m) : QuaternionGroup n) := by
          rw [mul_inv_eq_iff_eq_mul, xa_mul_xa, xa_mul_xa]
          congr 1; ring
        rw [this]
        change ZMod.castHom dvd (ZMod d) (2 * k - m) = -i
        rw [map_sub, c2, hm, zero_sub, neg_neg, ii]

end Sub

/-- `x.grp.zoo.dicyclic-groups.16.solution` -/
theorem subgroups_of_dicyclic (n : ℕ) [NeZero n] :
    let H : ℕ → ℕ → Subgroup (QuaternionGroup n) := fun d i =>
      Subgroup.closure {(a 1) ^ d, (a 1) ^ i * xa 0}
    let A : Subgroup (QuaternionGroup n) := Subgroup.zpowers (a 1)
    (∀ L : Subgroup (QuaternionGroup n), ¬ L ≤ A ↔ ∃ d i, d ∣ n ∧ i < d ∧ L = H d i) ∧
    (∀ d i d' i', d ∣ n → i < d → d' ∣ n → i' < d' → H d i = H d' i' → d = d' ∧ i = i') ∧
    (∀ d i, d ∣ n → i < d → Nat.card (H d i) = 4 * n / d ∧
      ∃ e : QuaternionGroup (n / d) ≃* H d i,
        (e (a 1) : QuaternionGroup n) = a 1 ^ d ∧
        (e (xa 0) : QuaternionGroup n) = a 1 ^ i * xa 0) ∧
    Nat.card (Subgroup (QuaternionGroup n)) = (2 * n).divisors.card + ∑ d ∈ n.divisors, d ∧
    (∀ L : Subgroup (QuaternionGroup n), IsCyclic L ∨ ∃ m, Nonempty (L ≃* QuaternionGroup m)) ∧
    (∀ L : Subgroup (QuaternionGroup n), L ≤ A → L.Normal) ∧
    (∀ d i, d ∣ n → i < d → ((H d i).Normal ↔ d = 1 ∨ d = 2)) ∧
    (H 1 0 = ⊤) ∧
    (2 ∣ n → H 2 0 = Subgroup.closure {(a 1) ^ 2, xa 0} ∧
      H 2 1 = Subgroup.closure {(a 1) ^ 2, a 1 * xa 0} ∧ (H 2 0).index = 2 ∧ (H 2 1).index = 2) ∧
    (Odd n → Nat.card {L : Subgroup (QuaternionGroup n) // L.Normal} = (2 * n).divisors.card + 1) ∧
    (Even n → Nat.card {L : Subgroup (QuaternionGroup n) // L.Normal} =
      (2 * n).divisors.card + 3) := by
  intro H A
  have npos := NeZero.pos n
  have dpos : ∀ d, d ∣ n → NeZero d := fun d hd => ⟨fun h => by
    rw [h, zero_dvd_iff] at hd; omega⟩
  have HT : ∀ d i (hd : d ∣ n), H d i = T n d hd (i : ZMod d) := fun d i hd => H_eq_T n d hd i
  have AR : A = R n 1 (one_dvd _) := by
    rw [R_eq, Nat.cast_one]
  have valc : ∀ (d i : ℕ), i < d → (i : ZMod d).val = i := fun d i hi =>
    ZMod.val_natCast_of_lt hi
  have dic : ∀ d i, d ∣ n → i < d → Nat.card (H d i) = 4 * n / d ∧
      ∃ e : QuaternionGroup (n / d) ≃* H d i,
        (e (a 1) : QuaternionGroup n) = a 1 ^ d ∧
        (e (xa 0) : QuaternionGroup n) = a 1 ^ i * xa 0 := by
    intro d i hd _
    have := dpos d hd
    obtain ⟨f, finj, fr, f1, f2⟩ := T_dicyclic n d hd i
    let e : QuaternionGroup (n / d) ≃* H d i :=
      (MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr (fr.trans (HT d i hd).symm))
    have : NeZero (n / d) := ⟨(Nat.div_pos (Nat.le_of_dvd npos hd) (NeZero.pos d)).ne'⟩
    refine ⟨?_, e, f1, f2⟩
    rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card, Nat.mul_div_assoc _ hd]
  have first : ∀ L : Subgroup (QuaternionGroup n), ¬ L ≤ A ↔
      ∃ d i, d ∣ n ∧ i < d ∧ L = H d i := by
    intro L
    constructor
    · intro hL
      rcases classify n L with ⟨d, hd, rfl⟩ | ⟨d, hd, i, rfl⟩
      · exfalso
        apply hL
        rw [R_eq]
        exact Subgroup.zpowers_le.mpr (by rw [← a_one_pow]; exact Subgroup.npow_mem_zpowers _ _)
      · have := dpos d hd
        refine ⟨d, i.val, hd, ZMod.val_lt i, ?_⟩
        rw [HT d _ hd, ZMod.natCast_zmod_val]
    · rintro ⟨d, i, hd, hi, rfl⟩ le
      have := dpos d hd
      rw [HT d i hd, AR] at le
      exact (le (xa_mem_T n d hd _) : False)
  have uniq : ∀ d i d' i', d ∣ n → i < d → d' ∣ n → i' < d' → H d i = H d' i' →
      d = d' ∧ i = i' := by
    intro d i d' i' hd hi hd' hi' e
    have := dpos d hd
    have := dpos d' hd'
    rw [HT d i hd, HT d' i' hd'] at e
    have s := T_inj n d d' hd hd' _ _ e
    obtain rfl : d = d' := congrArg Sigma.fst s
    refine ⟨rfl, ?_⟩
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at s
    rw [← valc d i hi, ← valc d i' hi', s]
  -- the parametrisation of all subgroups
  have dn : ∀ d : n.divisors, (d : ℕ) ∣ n := fun d => Nat.dvd_of_mem_divisors d.2
  have d2n : ∀ d : (2 * n).divisors, (d : ℕ) ∣ 2 * n := fun d => Nat.dvd_of_mem_divisors d.2
  have ne_n : ∀ d : n.divisors, NeZero (d : ℕ) := fun d => dpos _ (dn d)
  let P : (Σ d : n.divisors, ZMod d) ⊕ (2 * n).divisors → Subgroup (QuaternionGroup n) :=
    Sum.elim (fun p => T n p.1 (dn p.1) p.2) (fun d => R n d (d2n d))
  have Pbij : Function.Bijective P := by
    constructor
    · rintro (⟨⟨d, hd⟩, i⟩ | ⟨d, hd⟩) (⟨⟨d', hd'⟩, i'⟩ | ⟨d', hd'⟩) e
      · have := ne_n ⟨d, hd⟩
        have := ne_n ⟨d', hd'⟩
        have s := T_inj n d d' (dn ⟨d, hd⟩) (dn ⟨d', hd'⟩) i i' e
        obtain rfl : d = d' := congrArg Sigma.fst s
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at s
        subst s
        rfl
      · have := ne_n ⟨d, hd⟩
        exact (T_ne_R n d d' (dn ⟨d, hd⟩) i (d2n ⟨d', hd'⟩) e).elim
      · have := ne_n ⟨d', hd'⟩
        exact (T_ne_R n d' d (dn ⟨d', hd'⟩) i' (d2n ⟨d, hd⟩) e.symm).elim
      · obtain rfl : d = d' := R_inj n d d' _ _ e
        rfl
    · intro L
      rcases classify n L with ⟨d, hd, rfl⟩ | ⟨d, hd, i, rfl⟩
      · exact ⟨Sum.inr ⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, rfl⟩
      · exact ⟨Sum.inl ⟨⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, i⟩, rfl⟩
  have count : Nat.card (Subgroup (QuaternionGroup n)) =
      (2 * n).divisors.card + ∑ d ∈ n.divisors, d := by
    rw [← Nat.card_congr (Equiv.ofBijective P Pbij)]
    have : ∀ d : n.divisors, Finite (ZMod d) := fun d => by
      have := ne_n d; infer_instance
    rw [Nat.card_sum, Nat.card_sigma]
    simp only [Nat.card_zmod]
    rw [Finset.sum_coe_sort n.divisors (fun d => d), Nat.card_eq_finsetCard, add_comm]
  have cyc : ∀ L : Subgroup (QuaternionGroup n),
      IsCyclic L ∨ ∃ m, Nonempty (L ≃* QuaternionGroup m) := by
    intro L
    rcases classify n L with ⟨d, hd, rfl⟩ | ⟨d, hd, i, rfl⟩
    · left; rw [R_eq]; infer_instance
    · right
      have := dpos d hd
      obtain ⟨f, finj, fr, -, -⟩ := T_dicyclic n d hd i.val
      rw [ZMod.natCast_zmod_val] at fr
      exact ⟨n / d, ⟨((MonoidHom.ofInjective finj).trans (MulEquiv.subgroupCongr fr)).symm⟩⟩
  have normA : ∀ L : Subgroup (QuaternionGroup n), L ≤ A → L.Normal := by
    intro L hL
    rcases classify n L with ⟨d, hd, rfl⟩ | ⟨d, hd, i, rfl⟩
    · exact R_normal n d hd
    · have := dpos d hd
      rw [AR] at hL
      exact (hL (xa_mem_T n d hd i) : False).elim
  have d12 : ∀ d : ℕ, d ∣ 2 ↔ d = 1 ∨ d = 2 := fun d => by
    rw [Nat.dvd_prime Nat.prime_two]
  have normH : ∀ d i, d ∣ n → i < d → ((H d i).Normal ↔ d = 1 ∨ d = 2) := by
    intro d i hd _
    have := dpos d hd
    rw [HT d i hd, T_normal_iff, d12]
  have top : H 1 0 = ⊤ := by
    rw [HT 1 0 (one_dvd _), eq_top_iff]
    rintro (m | m) -
    · exact Subsingleton.elim (α := ZMod 1) _ _
    · exact Subsingleton.elim (α := ZMod 1) _ _
  have two : 2 ∣ n → H 2 0 = Subgroup.closure {(a 1) ^ 2, xa 0} ∧
      H 2 1 = Subgroup.closure {(a 1) ^ 2, a 1 * xa 0} ∧ (H 2 0).index = 2 ∧ (H 2 1).index = 2 := by
    intro h2
    have idx : ∀ i, i < 2 → (H 2 i).index = 2 := by
      intro i hi
      have c := (dic 2 i h2 hi).1
      have m := Subgroup.card_mul_index (H 2 i)
      rw [c, Nat.card_eq_fintype_card (α := QuaternionGroup n), card] at m
      obtain ⟨k, hk⟩ := h2
      have e1 : 4 * n / 2 = 2 * n := by omega
      rw [e1, show 4 * n = 2 * n * 2 by ring] at m
      exact Nat.eq_of_mul_eq_mul_left (by omega) m
    exact ⟨by simp only [H, pow_zero, one_mul], by simp only [H, pow_one], idx 0 (by omega),
      idx 1 (by omega)⟩
  have gn : ∀ d : (Nat.gcd n 2).divisors, (d : ℕ) ∣ n ∧ (d : ℕ) ∣ 2 ∧ NeZero (d : ℕ) := by
    intro d
    have := Nat.dvd_of_mem_divisors d.2
    have h1 : (d : ℕ) ∣ n := this.trans (Nat.gcd_dvd_left _ _)
    exact ⟨h1, this.trans (Nat.gcd_dvd_right _ _), dpos _ h1⟩
  let Q : (Σ d : (Nat.gcd n 2).divisors, ZMod d) ⊕ (2 * n).divisors →
      {L : Subgroup (QuaternionGroup n) // L.Normal} :=
    Sum.elim (fun p => ⟨T n p.1 (gn p.1).1 p.2, by
        have := (gn p.1).2.2
        exact (T_normal_iff n _ _ _).mpr (gn p.1).2.1⟩)
      (fun d => ⟨R n d (d2n d), R_normal n _ _⟩)
  have Qbij : Function.Bijective Q := by
    constructor
    · rintro (⟨⟨d, hd⟩, i⟩ | ⟨d, hd⟩) (⟨⟨d', hd'⟩, i'⟩ | ⟨d', hd'⟩) e
      · have := (gn ⟨d, hd⟩).2.2
        have := (gn ⟨d', hd'⟩).2.2
        have s := T_inj n d d' (gn ⟨d, hd⟩).1 (gn ⟨d', hd'⟩).1 i i' (congrArg Subtype.val e)
        obtain rfl : d = d' := congrArg Sigma.fst s
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at s
        subst s
        rfl
      · have := (gn ⟨d, hd⟩).2.2
        exact (T_ne_R n d d' (gn ⟨d, hd⟩).1 i (d2n ⟨d', hd'⟩) (congrArg Subtype.val e)).elim
      · have := (gn ⟨d', hd'⟩).2.2
        exact (T_ne_R n d' d (gn ⟨d', hd'⟩).1 i' (d2n ⟨d, hd⟩)
          (congrArg Subtype.val e).symm).elim
      · obtain rfl : d = d' := R_inj n d d' _ _ (congrArg Subtype.val e)
        rfl
    · rintro ⟨L, hL⟩
      rcases classify n L with ⟨d, hd, rfl⟩ | ⟨d, hd, i, rfl⟩
      · exact ⟨Sum.inr ⟨d, Nat.mem_divisors.mpr ⟨hd, by omega⟩⟩, rfl⟩
      · have := dpos d hd
        have h2 := (T_normal_iff n d hd i).mp hL
        refine ⟨Sum.inl ⟨⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd h2, ?_⟩⟩, i⟩, rfl⟩
        exact (Nat.gcd_pos_of_pos_right _ (by omega)).ne'
  have ncount : Nat.card {L : Subgroup (QuaternionGroup n) // L.Normal} =
      (2 * n).divisors.card + ∑ d ∈ (Nat.gcd n 2).divisors, d := by
    rw [← Nat.card_congr (Equiv.ofBijective Q Qbij)]
    have : ∀ d : (Nat.gcd n 2).divisors, Finite (ZMod d) := fun d => by
      have := (gn d).2.2; infer_instance
    rw [Nat.card_sum, Nat.card_sigma]
    simp only [Nat.card_zmod]
    rw [Finset.sum_coe_sort (Nat.gcd n 2).divisors (fun d => d), Nat.card_eq_finsetCard, add_comm]
  refine ⟨first, uniq, dic, count, cyc, normA, normH, top, two, ?_, ?_⟩
  · intro h
    have : Nat.gcd n 2 = 1 := Nat.coprime_two_right.mpr h
    rw [ncount, this, Nat.divisors_one, Finset.sum_singleton]
  · intro h
    have : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (even_iff_two_dvd.mp h)
    rw [ncount, this, show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by omega)]

/-! ### The dihedral group of order 8, exercise 1 -/

def rz : GL (Fin 2) ℤ := ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by decide, by decide⟩
def sz : GL (Fin 2) ℤ := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by decide, by decide⟩

def toR : GL (Fin 2) ℤ →* GL (Fin 2) ℝ := Units.map (Int.castRingHom ℝ).mapMatrix.toMonoidHom

lemma toR_inj : Function.Injective toR := by
  intro x y h
  have h' := congrArg Units.val h
  apply Units.ext
  ext i j
  have := congrFun (congrFun h' i) j
  exact Int.cast_injective (α := ℝ) this

/-- `x.grp.zoo.dihedral-group-of-order-8.01.solution` -/
theorem symmetries_of_square :
    ∃ r s : GL (Fin 2) ℝ,
      (r : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] ∧
      (s : Matrix (Fin 2) (Fin 2) ℝ) = !![-1, 0; 0, 1] ∧
      [1, r, r ^ 2, r ^ 3, s, s * r, s * r ^ 2, s * r ^ 3].Nodup ∧
      (∃ H : Subgroup (GL (Fin 2) ℝ),
        (H : Set (GL (Fin 2) ℝ)) = {1, r, r ^ 2, r ^ 3, s, s * r, s * r ^ 2, s * r ^ 3} ∧
        Nat.card H = 8) ∧
      orderOf s = 2 ∧ orderOf r = 4 ∧ r * s = s * r ^ 3 := by
  let l : List (GL (Fin 2) ℤ) :=
    [1, rz, rz ^ 2, rz ^ 3, sz, sz * rz, sz * rz ^ 2, sz * rz ^ 3]
  have nd : l.Nodup := by decide
  have mulc : ∀ x ∈ l, ∀ y ∈ l, x * y ∈ l := by decide
  have invc : ∀ x ∈ l, x⁻¹ ∈ l := by decide
  let H0 : Subgroup (GL (Fin 2) ℤ) :=
    { carrier := {x | x ∈ l}
      one_mem' := by change (1 : GL (Fin 2) ℤ) ∈ l; decide
      mul_mem' := fun hx hy => mulc _ hx _ hy
      inv_mem' := fun hx => invc _ hx }
  have lm : l.map toR = [1, toR rz, toR rz ^ 2, toR rz ^ 3, toR sz, toR sz * toR rz,
      toR sz * toR rz ^ 2, toR sz * toR rz ^ 3] := by
    simp only [l, List.map_cons, List.map_nil, map_one, map_mul, map_pow]
  have nd' := nd.map toR_inj
  rw [lm] at nd'
  have carr : (H0.map toR : Set (GL (Fin 2) ℝ)) = {x | x ∈ l.map toR} := by
    ext x
    rw [Subgroup.coe_map]
    change x ∈ toR '' {y | y ∈ l} ↔ x ∈ l.map toR
    rw [List.mem_map]
    rfl
  have os : orderOf sz = 2 := orderOf_eq_prime (by decide) (by decide)
  have or4 : orderOf rz = 4 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have val : ∀ (g : GL (Fin 2) ℤ) (M : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i j, ((g.val i j : ℤ) : ℝ) = M i j) → (toR g).val = M := by
    intro g M h
    ext i j
    exact h i j
  refine ⟨toR rz, toR sz, val _ _ ?_, val _ _ ?_, nd', ⟨H0.map toR, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [rz]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [sz]
  · rw [carr, lm]
    ext x
    simp only [Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
      Set.mem_singleton_iff]
  · have c : Nat.card H0 = 8 := by
      have : (H0 : Set (GL (Fin 2) ℤ)) = (l.toFinset : Set (GL (Fin 2) ℤ)) := by
        ext x; rw [List.coe_toFinset]; rfl
      change Nat.card (H0 : Set (GL (Fin 2) ℤ)) = 8
      rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup nd]
      rfl
    rw [← c]
    exact (Nat.card_congr (H0.equivMapOfInjective toR toR_inj).toEquiv).symm
  · rw [orderOf_injective toR toR_inj, os]
  · rw [orderOf_injective toR toR_inj, or4]
  · rw [← map_pow, ← map_mul, ← map_mul]
    exact congrArg toR (by decide)

/-! ### Exercise 2: centres -/

def U (x y z : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, x, z; 0, 1, y; 0, 0, 1]

def Uni : Set (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
  {M | (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1}

/-- `x.grp.zoo.dihedral-group-of-order-8.02.solution` -/
theorem centres :
    (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) = {1, DihedralGroup.r 2} ∧
    {M | M ∈ Uni ∧ ∀ N ∈ Uni, M * N = N * M} = {1, U 0 0 1} ∧
    U 1 1 0 ^ 2 = U 0 0 1 := by
  refine ⟨?_, ?_, by rw [sq]; decide⟩
  · have key : ∀ z : DihedralGroup 4, (∀ g, g * z = z * g) ↔ z = 1 ∨ z = DihedralGroup.r 2 := by
      decide
    ext z
    rw [SetLike.mem_coe, Subgroup.mem_center_iff, key]
    rfl
  · have mem : ∀ M, M ∈ Uni ↔ ∃ x y z, M = U x y z := by
      intro M
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨M 0 1, M 1 2, M 0 2, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> first
          | rfl
          | exact h1 _
          | exact h0 _ _ (by decide)
      · rintro ⟨x, y, z, rfl⟩
        refine ⟨fun i j h => ?_, fun i => ?_⟩
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | exact absurd h (by decide)
        · fin_cases i <;> rfl
    have key : ∀ x y z : ZMod 2,
        (∀ x' y' z' : ZMod 2, U x y z * U x' y' z' = U x' y' z' * U x y z) ↔
          U x y z = 1 ∨ U x y z = U 0 0 1 := by
      decide
    ext M
    rw [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hM, hc⟩
      obtain ⟨x, y, z, rfl⟩ := (mem M).mp hM
      exact (key x y z).mp fun x' y' z' => hc _ ((mem _).mpr ⟨_, _, _, rfl⟩)
    · intro h
      have hM : M ∈ Uni := by
        rcases h with rfl | rfl
        · exact (mem _).mpr ⟨0, 0, 0, by decide⟩
        · exact (mem _).mpr ⟨_, _, _, rfl⟩
      refine ⟨hM, fun N hN => ?_⟩
      obtain ⟨x, y, z, rfl⟩ := (mem M).mp hM
      obtain ⟨x', y', z', rfl⟩ := (mem N).mp hN
      exact (key x y z).mpr h _ _ _

/-! ### Exercise 3: true or false -/

lemma proper_abelian (H : Subgroup (DihedralGroup 4)) (hH : H ≠ ⊤) (x y : H) : x * y = y * x := by
  have hG : Nat.card (DihedralGroup 4) = 8 := by
    rw [DihedralGroup.nat_card]
  have hd : Nat.card H ∣ 2 ^ 3 := by
    have := Subgroup.card_subgroup_dvd_card H
    rwa [hG] at this
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have k3 : k ≠ 3 := by
    rintro rfl
    exact hH (Subgroup.eq_top_of_card_eq H (e.trans hG.symm))
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rw [pow_zero] at e
    have := (Nat.card_eq_one_iff_unique.mp e).1
    exact Subsingleton.elim _ _
  · rw [pow_one] at e
    have : IsCyclic H := isCyclic_of_prime_card e
    exact (IsCyclic.commGroup (α := H)).mul_comm x y
  · exact (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) e).mul_comm x y

/-- `x.grp.zoo.dihedral-group-of-order-8.03.solution` -/
theorem true_or_false :
    (¬ ∃ H L : Subgroup (DihedralGroup 4), H ≠ ⊥ ∧ H ≠ ⊤ ∧ L ≠ ⊥ ∧ L ≠ ⊤ ∧
      H.Normal ∧ L.Normal ∧ H ⊓ L = ⊥ ∧ H ⊔ L = ⊤) ∧
    (∀ H : Subgroup (DihedralGroup 4), H ≠ ⊤ → ∀ x y : H, x * y = y * x) ∧
    ({x : DihedralGroup 4 | orderOf x = 4}.ncard = 2 ∧
      {x : QuaternionGroup 2 | orderOf x = 4}.ncard = 6 ∧
      {x : DihedralGroup 4 | orderOf x = 2}.ncard = 5 ∧
      {x : QuaternionGroup 2 | orderOf x = 2}.ncard = 1 ∧
      IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o4 : ∀ {G : Type} [Group G] (x : G), orderOf x = 4 ↔ x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by
    intro G _ x
    constructor
    · intro h
      refine ⟨h ▸ pow_orderOf_eq_one x, fun h2 => ?_⟩
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
      omega
    · rintro ⟨h4, h2⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  have cnt : ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] (k : ℕ) (P : G → Prop)
      [DecidablePred P], (∀ x : G, orderOf x = k ↔ P x) →
      {x : G | orderOf x = k}.ncard = (Finset.univ.filter P).card := by
    intro G _ _ _ k P _ h
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [h]
  have d2 : {x : DihedralGroup 4 | orderOf x = 2}.ncard = 5 := by
    rw [cnt 2 _ order_two_iff]; decide
  have q2 : {x : QuaternionGroup 2 | orderOf x = 2}.ncard = 1 := by
    rw [cnt 2 _ order_two_iff]; decide
  refine ⟨?_, proper_abelian, ?_, ?_, d2, q2, ?_⟩
  · rintro ⟨H, L, -, hH, -, hL, nH, nL, hi, hs⟩
    have hcomm : ∀ g h : DihedralGroup 4, g * h = h * g := by
      have dj : Disjoint H L := disjoint_iff.mpr hi
      have c : ∀ x ∈ H, ∀ y ∈ L, Commute x y := fun x hx y hy =>
        Subgroup.commute_of_normal_of_disjoint H L nH nL dj x y hx hy
      intro g h
      obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hs ▸ Subgroup.mem_top g)
      obtain ⟨z, hz, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hs ▸ Subgroup.mem_top h)
      have xz : Commute x z := congrArg Subtype.val (proper_abelian H hH ⟨x, hx⟩ ⟨z, hz⟩)
      have yw : Commute y w := congrArg Subtype.val (proper_abelian L hL ⟨y, hy⟩ ⟨w, hw⟩)
      have xw := c x hx w hw
      have zy := c z hz y hy
      exact (Commute.mul_left (Commute.mul_right xz xw) (Commute.mul_right zy.symm yw)).eq
    have := hcomm (DihedralGroup.r 1) (DihedralGroup.sr 0)
    exact absurd this (by decide)
  · rw [cnt 4 _ o4]; decide
  · rw [cnt 4 _ o4]; decide
  · apply not_iso_of_count
    rw [d2, q2]; omega

end Arche.Lessons.Sol.L8.B15
