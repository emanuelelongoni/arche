import Mathlib
import Arche.Lessons.Astra.SolvableCommutators1.Product

/-!
Certificates for worked solutions: central commutators (10 to 14) and counting fixed points
modulo a prime (01 to 03).
-/

namespace Arche.Lessons.Sol.L8.B61

open Subgroup
open scoped commutatorElement

/-! ### General facts on commutators and power maps -/

section General

variable {G : Type*} [Group G]

theorem comm_of_central (h : commutator G ≤ center G) (x y z : G) : Commute ⁅x, y⁆ z := by
  have : ⁅x, y⁆ ∈ center G :=
    h (by rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top x) (mem_top y))
  exact (mem_center_iff.1 this z).symm

theorem collect (h : commutator G ≤ center G) (x y : G) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n * (n - 1) / 2) :=
  Arche.Lessons.Astra.SolvableCommutators1.Product.certificate x y
    (comm_of_central h x y x) (comm_of_central h x y y) n

def Endo (G : Type*) [Group G] (n : ℤ) : Prop := ∀ x y : G, (x * y) ^ n = x ^ n * y ^ n

theorem endo_iff_comm (h : commutator G ≤ center G) (n : ℤ) :
    Endo G n ↔ ∀ x y : G, ⁅y, x⁆ ^ (n * (n - 1) / 2) = 1 := by
  constructor
  · intro e x y
    have := collect h x y n
    rw [e x y] at this
    exact (mul_eq_left.1 this.symm)
  · intro e x y
    rw [collect h x y n, e x y, mul_one]

theorem endo_iff_exponent (h : commutator G ≤ center G) (n : ℤ) :
    Endo G n ↔ (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2 := by
  rw [endo_iff_comm h, Group.exponent_dvd_iff_forall_zpow_eq_one]
  constructor
  · intro e ⟨g, hg⟩
    apply Subtype.ext
    simp only [SubgroupClass.coe_zpow, OneMemClass.coe_one]
    rw [commutator_eq_closure] at hg
    induction hg using closure_induction with
    | mem g hg =>
      obtain ⟨a, b, rfl⟩ := hg
      exact e b a
    | one => exact one_zpow _
    | mul a b ha hb iha ihb =>
      have hc : a ∈ center G := h (by rw [commutator_eq_closure]; exact ha)
      have : Commute a b := (mem_center_iff.1 hc b).symm
      rw [this.mul_zpow, iha, ihb, one_mul]
    | inv a _ iha => rw [inv_zpow, iha, inv_one]
  · intro e x y
    have m : ⁅y, x⁆ ∈ commutator G := by
      rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    simpa using congrArg Subtype.val (e ⟨_, m⟩)

theorem odd_dvd_half (d : ℕ) (hd : Odd d) (n : ℤ) :
    (d : ℤ) ∣ n * (n - 1) / 2 ↔ (d : ℤ) ∣ n * (n - 1) := by
  have h2 : (2 : ℤ) ∣ n * (n - 1) := (Int.even_mul_pred_self n).two_dvd
  obtain ⟨m, hm⟩ := h2
  rw [hm, Int.mul_ediv_cancel_left _ two_ne_zero]
  have : IsCoprime (d : ℤ) 2 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.2 hd.coprime_two_right)
  exact ⟨fun h => h.mul_left 2, fun h => this.dvd_of_dvd_mul_left h⟩

theorem primepow_dvd_consec {p k : ℕ} (hp : p.Prime) (n : ℤ) :
    ((p ^ k : ℕ) : ℤ) ∣ n * (n - 1) ↔ ((p ^ k : ℕ) : ℤ) ∣ n ∨ ((p ^ k : ℕ) : ℤ) ∣ n - 1 := by
  refine ⟨fun h => ?_, fun h => h.elim (·.mul_right _) (·.mul_left _)⟩
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  push_cast at h ⊢
  by_cases hn : (p : ℤ) ∣ n
  · have : ¬ (p : ℤ) ∣ n - 1 := by
      intro h1
      have := dvd_sub hn h1
      simp at this
      exact hp.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
    exact Or.inl (hp'.pow_dvd_of_dvd_mul_right k this h)
  · exact Or.inr (hp'.pow_dvd_of_dvd_mul_left k hn h)

theorem endo_primepow (h : commutator G ≤ center G) {p k : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd : Monoid.exponent (commutator G) = p ^ k) (n : ℤ) :
    Endo G n ↔ ((p ^ k : ℕ) : ℤ) ∣ n ∨ ((p ^ k : ℕ) : ℤ) ∣ n - 1 := by
  rw [endo_iff_exponent h, hd, odd_dvd_half _ hodd.pow, primepow_dvd_consec hp]

theorem trivial_or_id (n : ℤ) (e : ℕ) (hG : ∀ x : G, x ^ e = 1)
    (h : (e : ℤ) ∣ n ∨ (e : ℤ) ∣ n - 1) : (∀ x : G, x ^ n = 1) ∨ (∀ x : G, x ^ n = x) := by
  have he : ∀ x : G, x ^ (e : ℤ) = 1 := fun x => by rw [zpow_natCast, hG]
  rcases h with ⟨c, hc⟩ | ⟨c, hc⟩
  · left; intro x; rw [hc, zpow_mul, he, one_zpow]
  · right; intro x
    have : n = e * c + 1 := by omega
    rw [this, zpow_add, zpow_mul, he, one_zpow, one_mul, zpow_one]

/-- Facts on a non-abelian group of order `p ^ 3`, `p` odd. -/
theorem cube_facts {p : ℕ} [Fact p.Prime] (hp : Odd p) (hG : Nat.card G = p ^ 3)
    (hn : ¬ ∀ x y : G, x * y = y * x) :
    commutator G = center G ∧ Nat.card (center G) = p ∧ Nat.card (G ⧸ center G) = p ^ 2 ∧
    ¬ IsCyclic (G ⧸ center G) ∧ (∀ q : G ⧸ center G, q ^ p = 1) ∧
    (∀ x y : G, ⁅y, x⁆ ^ p = 1) ∧ (∀ x y : G, (x * y) ^ p = x ^ p * y ^ p) := by
  have pp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ pp.ne_zero)
  have pg : IsPGroup p G := IsPGroup.of_card hG
  have nc : ¬ IsCyclic (G ⧸ center G) := by
    intro hc
    have := hc
    exact hn fun x y => (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm x y
  have hmul : Nat.card G = Nat.card (G ⧸ center G) * Nat.card (center G) :=
    card_eq_card_quotient_mul_card_subgroup _
  have hZ : Nat.card (center G) = p := by
    obtain ⟨k, hk3, hk⟩ := (Nat.dvd_prime_pow pp).1 (hG ▸ card_subgroup_dvd_card (center G))
    have : Nontrivial G := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      exact hn fun x y => Subsingleton.elim _ _
    have k0 : k ≠ 0 := by
      rintro rfl
      have := pg.center_nontrivial
      have := Finite.one_lt_card (α := center G)
      rw [hk] at this; simp at this
    have k3 : k ≠ 3 := by
      rintro rfl
      have : center G = ⊤ := eq_top_of_card_eq _ (by rw [hk, hG])
      exact hn fun x y => (mem_center_iff.1 (this ▸ mem_top y) x)
    have k2 : k ≠ 2 := by
      rintro rfl
      have : Nat.card (G ⧸ center G) = p := by
        rw [hG, hk] at hmul
        have : p * p ^ 2 = Nat.card (G ⧸ center G) * p ^ 2 := by rw [← hmul]; ring
        exact (Nat.eq_of_mul_eq_mul_right (pow_pos pp.pos 2) this).symm
      exact nc (isCyclic_of_prime_card this)
    have : k = 1 := by omega
    rw [hk, this, pow_one]
  have hQ : Nat.card (G ⧸ center G) = p ^ 2 := by
    rw [hG, hZ] at hmul
    have : p ^ 2 * p = Nat.card (G ⧸ center G) * p := by rw [← hmul]; ring
    exact (Nat.eq_of_mul_eq_mul_right pp.pos this).symm
  have le : commutator G ≤ center G := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff]
    have := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ).is_comm.comm
      (a : G ⧸ center G) (b : G ⧸ center G)
    change (QuotientGroup.mk' (center G)) ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact this
  have eq : commutator G = center G := by
    refine eq_of_le_of_card_ge le ?_
    rcases (Nat.dvd_prime pp).1 (hZ ▸ card_dvd_of_le le) with h | h
    · exfalso
      have : commutator G = ⊥ := card_eq_one.1 h
      apply hn
      intro x y
      have m : ⁅x, y⁆ ∈ commutator G := by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
      rw [this, mem_bot, commutatorElement_eq_one_iff_mul_comm] at m
      exact m
    · rw [hZ, h]
  have exp : ∀ q : G ⧸ center G, q ^ p = 1 := by
    intro q
    obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow pp).1 (hQ ▸ orderOf_dvd_natCard q)
    have : k ≠ 2 := by
      rintro rfl
      exact nc (isCyclic_of_orderOf_eq_card q (by rw [ho, hQ]))
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [ho]
    calc p ^ k ∣ p ^ 1 := pow_dvd_pow _ (by omega)
      _ = p := pow_one _
  have cp : ∀ x y : G, ⁅y, x⁆ ^ p = 1 := by
    intro x y
    have m : ⁅y, x⁆ ∈ center G := by
      rw [← eq, _root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    have := pow_card_eq_one' (G := center G) (x := ⟨_, m⟩)
    rw [hZ] at this
    simpa using congrArg Subtype.val this
  refine ⟨eq, hZ, hQ, nc, exp, cp, fun x y => ?_⟩
  have := collect le x y p
  have e : (p : ℤ) * ((p : ℤ) - 1) / 2 = p * (((p - 1) / 2 : ℕ) : ℤ) := by
    obtain ⟨m, hm⟩ := hp
    have h1 : (p - 1) / 2 = m := by omega
    rw [h1, hm]; push_cast
    rw [show (2 * (m : ℤ) + 1) * (2 * (m : ℤ) + 1 - 1) = 2 * ((2 * (m : ℤ) + 1) * m) by ring,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [e, zpow_mul, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, cp,
    one_pow, mul_one] at this
  exact this

/-- Lifts of generators of `G / Z(G)` generate `G` (non-abelian of order `p ^ 3`). -/
theorem cube_generate {p : ℕ} [Fact p.Prime] (hp : Odd p) (hG : Nat.card G = p ^ 3)
    (hn : ¬ ∀ x y : G, x * y = y * x) (x y : G)
    (h : closure {(x : G ⧸ center G), (y : G ⧸ center G)} = ⊤) : closure {x, y} = ⊤ := by
  have pp : p.Prime := Fact.out
  obtain ⟨eq, hZ, -⟩ := cube_facts hp hG hn
  have sup : ∀ g : G, ∃ a ∈ closure {x, y}, ∃ z ∈ center G, g = a * z := by
    intro g
    have m : (g : G ⧸ center G) ∈ (closure {x, y}).map (QuotientGroup.mk' (center G)) := by
      rw [MonoidHom.map_closure, Set.image_pair]
      change _ ∈ closure {(x : G ⧸ center G), (y : G ⧸ center G)}
      rw [h]; trivial
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha, a⁻¹ * g, QuotientGroup.eq.1 e, by group⟩
  have nxy : ⁅x, y⁆ ≠ 1 := by
    intro c
    rw [commutatorElement_eq_one_iff_mul_comm] at c
    have hcomm : ∀ a ∈ closure {x, y}, ∀ b ∈ closure {x, y}, a * b = b * a := by
      have := isMulCommutative_closure (k := {x, y}) (by
        rintro a (rfl | rfl) b (rfl | rfl) h
        exacts [absurd rfl h, c, c.symm, absurd rfl h])
      intro a ha b hb
      exact congrArg Subtype.val (this.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
    apply hn
    intro g g'
    obtain ⟨a, ha, z, hz, rfl⟩ := sup g
    obtain ⟨b, hb, w, hw, rfl⟩ := sup g'
    have cz : ∀ t : G, Commute z t := fun t => (mem_center_iff.1 hz t).symm
    have cw : ∀ t : G, Commute w t := fun t => (mem_center_iff.1 hw t).symm
    exact (Commute.mul_left (Commute.mul_right (hcomm a ha b hb) (cw a).symm)
      (Commute.mul_right (cz b) (cz w))).eq
  have m : ⁅x, y⁆ ∈ center G := by
    rw [← eq, _root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
  have gen : zpowers (⟨_, m⟩ : center G) = ⊤ :=
    zpowers_eq_top_of_prime_card hZ (fun e => nxy (congrArg Subtype.val e))
  have le : center G ≤ closure {x, y} := by
    intro z hz
    have : (⟨z, hz⟩ : center G) ∈ zpowers (⟨_, m⟩ : center G) := by rw [gen]; trivial
    obtain ⟨k, hk⟩ := this
    have hk' : ⁅x, y⁆ ^ k = z := congrArg Subtype.val hk
    rw [← hk', commutatorElement_def]
    have hx : x ∈ closure {x, y} := subset_closure (Or.inl rfl)
    have hy : y ∈ closure {x, y} := subset_closure (Or.inr rfl)
    exact zpow_mem (mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)) k
  rw [eq_top_iff]
  intro g _
  obtain ⟨a, ha, z, hz, rfl⟩ := sup g
  exact mul_mem ha (le hz)

theorem cube_two_generators {p : ℕ} [Fact p.Prime] (hp : Odd p) (hG : Nat.card G = p ^ 3)
    (hn : ¬ ∀ x y : G, x * y = y * x) : ∃ x y : G, closure {x, y} = ⊤ := by
  have pp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ pp.ne_zero)
  obtain ⟨-, -, hQ, nc, exp, -⟩ := cube_facts hp hG hn
  have nt : Nontrivial (G ⧸ center G) :=
    Finite.one_lt_card_iff_nontrivial.1 (by rw [hQ]; exact Nat.one_lt_pow two_ne_zero pp.one_lt)
  obtain ⟨a, ha⟩ := exists_ne (1 : G ⧸ center G)
  have oa : orderOf a = p := orderOf_eq_prime (exp a) ha
  have : zpowers a ≠ ⊤ := fun h => nc ⟨a, fun t => by rw [← mem_zpowers_iff, h]; trivial⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ zpowers a := by
    by_contra h
    push Not at h
    exact this (eq_top_iff.2 fun t _ => h t)
  have top : closure {a, b} = ⊤ := by
    have le : zpowers a ≤ closure {a, b} := zpowers_le.2 (subset_closure (Or.inl rfl))
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow pp).1
      (hQ ▸ card_subgroup_dvd_card (closure {a, b}))
    have k0 : k ≠ 0 := by
      rintro rfl
      have : closure {a, b} = ⊥ := card_eq_one.1 (by rw [e, pow_zero])
      have m : a ∈ closure {a, b} := subset_closure (Or.inl rfl)
      rw [this, mem_bot] at m; exact ha m
    have k1 : k ≠ 1 := by
      rintro rfl
      have : zpowers a = closure {a, b} :=
        eq_of_le_of_card_ge le (by rw [e, Nat.card_zpowers, oa, pow_one])
      exact hb (this ▸ subset_closure (Or.inr rfl))
    have : k = 2 := by omega
    exact eq_top_of_card_eq _ (by rw [e, this, hQ])
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  exact ⟨x, y, cube_generate hp hG hn x y top⟩

/-- In a non-abelian group of order `p ^ 3` with an element `a` with `a ^ p ≠ 1`, the `p`-th
power map is a homomorphism with image the centre and kernel of order `p ^ 2`. -/
theorem cube_power_map {p : ℕ} [Fact p.Prime] (hp : Odd p) (hG : Nat.card G = p ^ 3)
    (hn : ¬ ∀ x y : G, x * y = y * x) (a : G) (ha : a ^ p ≠ 1) :
    ∃ f : G →* G, (∀ x, f x = x ^ p) ∧ f.range = center G ∧ Nat.card f.ker = p ^ 2 := by
  have pp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ pp.ne_zero)
  obtain ⟨-, hZ, -, -, exp, -, hm⟩ := cube_facts hp hG hn
  let f : G →* G := MonoidHom.mk' (fun x => x ^ p) hm
  have le : f.range ≤ center G := by
    rintro _ ⟨x, rfl⟩
    rw [← QuotientGroup.eq_one_iff]
    exact exp (x : G ⧸ center G)
  have rc : Nat.card f.range = p := by
    rcases (Nat.dvd_prime pp).1 (hZ ▸ card_dvd_of_le le) with h | h
    · have : f.range = ⊥ := card_eq_one.1 h
      have m : f a ∈ f.range := ⟨a, rfl⟩
      rw [this, mem_bot] at m
      exact absurd m ha
    · exact h
  refine ⟨f, fun _ => rfl, eq_of_le_of_card_ge le (by rw [hZ, rc]), ?_⟩
  have h1 := card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, rc, hG] at h1
  have : p * p ^ 2 = p * Nat.card f.ker := by rw [← h1]; ring
  exact (Nat.eq_of_mul_eq_mul_left pp.pos this).symm

end General

/-! ### The group `M` -/

section M

variable (p : ℕ) [Fact p.Prime]

theorem pp0 : (p : ZMod (p ^ 2)) * p = 0 := by
  rw [← Nat.cast_mul, ← pow_two, ZMod.natCast_self]

theorem onep (n : ℕ) : (1 + (p : ZMod (p ^ 2))) ^ n = 1 + n * p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 + (p : ZMod (p ^ 2))), ih]; push_cast
    linear_combination (n : ZMod (p ^ 2)) * pp0 p

noncomputable def ch : AddChar (ZMod p) (ZMod (p ^ 2)) :=
  AddChar.zmodChar p (ζ := 1 + (p : ZMod (p ^ 2))) (by rw [onep, pp0, add_zero])

@[ext] structure M (p : ℕ) where
  u : ZMod (p ^ 2)
  k : ZMod p

noncomputable instance : Mul (M p) := ⟨fun a b => ⟨a.u + ch p a.k * b.u, a.k + b.k⟩⟩
instance : One (M p) := ⟨⟨0, 0⟩⟩
noncomputable instance : Inv (M p) := ⟨fun a => ⟨-(ch p (-a.k) * a.u), -a.k⟩⟩

@[simp] theorem mu (a b : M p) : (a * b).u = a.u + ch p a.k * b.u := rfl
@[simp] theorem mk' (a b : M p) : (a * b).k = a.k + b.k := rfl
@[simp] theorem ou : (1 : M p).u = 0 := rfl
@[simp] theorem ok : (1 : M p).k = 0 := rfl

noncomputable instance : Group (M p) :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext
      · simp only [mu, mk', AddChar.map_add_eq_mul]; ring
      · simp only [mk', add_assoc])
    (fun a => by ext <;> simp)
    (fun a => by
      ext
      · change -(ch p (-a.k) * a.u) + ch p (-a.k) * a.u = 0
        ring
      · change -a.k + a.k = 0
        ring)

def eqv : M p ≃ ZMod (p ^ 2) × ZMod p :=
  ⟨fun a => (a.u, a.k), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem cardM : Nat.card (M p) = p ^ 3 := by
  rw [Nat.card_congr (eqv p), Nat.card_prod, Nat.card_zmod, Nat.card_zmod]; ring

theorem ch_one : ch p 1 = 1 + (p : ZMod (p ^ 2)) := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  rw [ch, AddChar.zmodChar_apply, ZMod.val_one, pow_one]

theorem pne : (p : ZMod (p ^ 2)) ≠ 0 := by
  have pp : p.Prime := Fact.out
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd pp.pos h
  have : p < p ^ 2 := by
    have := pp.one_lt
    rw [pow_two]; exact lt_mul_self this
  omega

theorem notab : ¬ ∀ x y : M p, x * y = y * x := by
  intro h
  have := congrArg M.u (h ⟨1, 0⟩ ⟨0, 1⟩)
  simp [ch_one] at this
  exact pne p this

theorem apow (n : ℕ) : (⟨1, 0⟩ : M p) ^ n = ⟨n, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp

theorem bpow (n : ℕ) : (⟨0, 1⟩ : M p) ^ n = ⟨0, n⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih => rw [pow_succ, ih]; ext <;> simp

theorem gen : closure {(⟨1, 0⟩ : M p), ⟨0, 1⟩} = ⊤ := by
  have pp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ pp.ne_zero⟩
  rw [eq_top_iff]
  intro g _
  have e : g = (⟨1, 0⟩ : M p) ^ g.u.val * (⟨0, 1⟩ : M p) ^ g.k.val := by
    rw [apow, bpow]; ext <;> simp
  rw [e]
  exact mul_mem (pow_mem (subset_closure (Or.inl rfl)) _)
    (pow_mem (subset_closure (Or.inr rfl)) _)

theorem aord : orderOf (⟨1, 0⟩ : M p) = p ^ 2 := by
  have pp : p.Prime := Fact.out
  refine orderOf_eq_prime_pow (n := 1) ?_ ?_
  · rw [pow_one, apow]
    intro h
    exact pne p (congrArg M.u h)
  · rw [apow]; ext <;> simp

theorem ap_ne : (⟨1, 0⟩ : M p) ^ p ≠ 1 := by
  rw [apow]
  intro h
  exact pne p (congrArg M.u h)

/-- `M × C_p` has central quotient of type `C_p × C_p` and is not generated by two elements. -/
theorem prod_example (hp : Odd p) :
    Nat.card ((M p × Multiplicative (ZMod p)) ⧸ center (M p × Multiplicative (ZMod p))) = p ^ 2 ∧
    ¬ IsCyclic ((M p × Multiplicative (ZMod p)) ⧸ center (M p × Multiplicative (ZMod p))) ∧
    (∀ q : (M p × Multiplicative (ZMod p)) ⧸ center (M p × Multiplicative (ZMod p)), q ^ p = 1) ∧
    ∀ x y : M p × Multiplicative (ZMod p), closure {x, y} ≠ ⊤ := by
  have pp : p.Prime := Fact.out
  obtain ⟨-, hZ, -, -, exp, -⟩ := cube_facts hp (cardM p) (notab p)
  have hc : center (M p × Multiplicative (ZMod p)) = (center (M p)).prod ⊤ := by
    ext ⟨a, c⟩
    rw [mem_prod, mem_center_iff, mem_center_iff]
    constructor
    · intro h
      exact ⟨fun g => congrArg Prod.fst (h (g, 1)), mem_top _⟩
    · rintro ⟨h, -⟩ ⟨g, d⟩
      exact Prod.ext (h g) (mul_comm _ _)
  have finM : Finite (M p) := Finite.of_equiv _ (eqv p).symm
  have cz : Nat.card (center (M p × Multiplicative (ZMod p))) = p ^ 2 := by
    rw [hc, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, hZ, card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_two]
  have cg : Nat.card (M p × Multiplicative (ZMod p)) = p ^ 4 := by
    rw [Nat.card_prod, cardM, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := card_eq_card_quotient_mul_card_subgroup (center (M p × Multiplicative (ZMod p)))
    rw [cg, cz] at h1
    have : p ^ 2 * p ^ 2 = Nat.card ((M p × Multiplicative (ZMod p)) ⧸
        center (M p × Multiplicative (ZMod p))) * p ^ 2 := by rw [← h1]; ring
    exact (Nat.eq_of_mul_eq_mul_right (pow_pos pp.pos 2) this).symm
  · intro h
    have := h
    have c := isMulCommutative_of_isCyclic_quotient_center_self (M p × Multiplicative (ZMod p))
    exact notab p fun a b => congrArg Prod.fst (c.is_comm.comm (a, 1) (b, 1))
  · intro q
    obtain ⟨⟨a, c⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hc, mem_prod]
    refine ⟨?_, mem_top _⟩
    rw [← QuotientGroup.eq_one_iff]
    exact exp (a : M p ⧸ center (M p))
  · intro x y h
    have pd : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    let π := ZMod.castHom pd (ZMod p)
    have πch : ∀ k, π (ch p k) = 1 := by
      intro k
      rw [ch, AddChar.zmodChar_apply, map_pow, map_add, map_one, map_natCast, ZMod.natCast_self,
        add_zero, one_pow]
    let f : M p × Multiplicative (ZMod p) →* Multiplicative (ZMod p × ZMod p × ZMod p) :=
      MonoidHom.mk' (fun g => Multiplicative.ofAdd (π g.1.u, g.1.k, g.2.toAdd)) (by
        intro a b
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_mul, Prod.snd_mul, mu, mk', map_add, map_mul,
          πch, one_mul, Prod.mk_add_mk])
    have surj : Function.Surjective f := by
      intro v
      obtain ⟨u, hu⟩ := ZMod.castHom_surjective pd v.toAdd.1
      refine ⟨(⟨u, v.toAdd.2.1⟩, Multiplicative.ofAdd v.toAdd.2.2), ?_⟩
      apply Multiplicative.toAdd.injective
      exact Prod.ext hu rfl
    let V := ZMod p × ZMod p × ZMod p
    let S : Submodule (ZMod p) V := Submodule.span (ZMod p) {(f x).toAdd, (f y).toAdd}
    have top : ∀ g : M p × Multiplicative (ZMod p), (f g).toAdd ∈ S := by
      intro g
      have m : g ∈ closure {x, y} := by rw [h]; trivial
      induction m using closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        exacts [Submodule.subset_span (Or.inl rfl), Submodule.subset_span (Or.inr rfl)]
      | one => rw [map_one]; exact S.zero_mem
      | mul a b _ _ iha ihb => rw [map_mul]; exact S.add_mem iha ihb
      | inv a _ iha => rw [map_inv]; exact S.neg_mem iha
    have S_top : S = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨g, hg⟩ := surj (Multiplicative.ofAdd v)
      have := top g
      rwa [hg] at this
    classical
    have h3 : Module.finrank (ZMod p) V = 3 := by
      simp [V, Module.finrank_prod]
    have h2 : Module.finrank (ZMod p) S ≤ 2 :=
      le_trans (finrank_span_le_card _) (by
        rw [Set.toFinset_insert, Set.toFinset_singleton]; exact Finset.card_le_two)
    rw [S_top, finrank_top, h3] at h2
    omega

end M

/-- `x.tech.compute-with-central-commutators.10.solution` -/
theorem solution10 (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    (∀ (G : Type) [Group G], Nat.card G = p ^ 3 → (¬ ∀ x y : G, x * y = y * x) →
      -- step 1
      (commutator G = center G ∧ Nat.card (center G) = p) ∧
      -- step 2
      (∀ x y : G, ⁅y, x⁆ ^ p = 1 ∧ p ∣ p * (p - 1) / 2 ∧ (x * y) ^ p = x ^ p * y ^ p) ∧
      -- step 3
      (∃ K : Subgroup G, ∀ x, x ∈ K ↔ x ^ p = 1) ∧
      -- step 4: the central quotient, and what it really says
      (Nat.card (G ⧸ center G) = p ^ 2 ∧ ¬ IsCyclic (G ⧸ center G) ∧
        (∀ q : G ⧸ center G, q ^ p = 1) ∧ (∀ x : G, x ^ p ∈ center G)) ∧
      -- step 4: the sound half
      (∀ x y : G, closure {(x : G ⧸ center G), (y : G ⧸ center G)} = ⊤ → closure {x, y} = ⊤) ∧
      (∃ x y : G, closure {x, y} = ⊤) ∧
      -- step 5 follows from step 4
      (∀ x y : G, closure {x, y} = ⊤ → x ^ p = 1 → y ^ p = 1 → ∀ g : G, g ^ p = 1)) ∧
    -- the witness
    (∃ (W : Type) (_ : Group W) (a b : W), Nat.card W = p ^ 3 ∧ (¬ ∀ x y : W, x * y = y * x) ∧
      closure {a, b} = ⊤ ∧ (∀ n : ℕ, a ^ n = 1 ↔ p ^ 2 ∣ n) ∧ orderOf a = p ^ 2 ∧
      (∃ K : Subgroup W, (∀ x, x ∈ K ↔ x ^ p = 1) ∧ Nat.card K = p ^ 2) ∧
      (∀ c d : W, orderOf c = p → orderOf d = p → closure {c, d} ≠ ⊤)) ∧
    -- the central quotient alone does not give two generators
    (∃ (H : Type) (_ : Group H), Nat.card (H ⧸ center H) = p ^ 2 ∧ ¬ IsCyclic (H ⧸ center H) ∧
      (∀ q : H ⧸ center H, q ^ p = 1) ∧ ∀ x y : H, closure {x, y} ≠ ⊤) := by
  have pp : p.Prime := Fact.out
  refine ⟨?_, ?_, ?_⟩
  · intro G _ hG hn
    obtain ⟨eq, hZ, hQ, nc, exp, cp, hm⟩ := cube_facts hp hG hn
    have dv : p ∣ p * (p - 1) / 2 := by
      obtain ⟨m, hm'⟩ := hp
      have : p * (p - 1) = 2 * (p * m) := by
        rw [show p - 1 = 2 * m by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ two_pos]; exact dvd_mul_right _ _
    refine ⟨⟨eq, hZ⟩, fun x y => ⟨cp x y, dv, hm x y⟩,
      ⟨(MonoidHom.mk' (fun x : G => x ^ p) hm).ker, fun x => Iff.rfl⟩,
      ⟨hQ, nc, exp, fun x => ?_⟩, cube_generate hp hG hn, cube_two_generators hp hG hn, ?_⟩
    · rw [← QuotientGroup.eq_one_iff]; exact exp (x : G ⧸ center G)
    · intro x y h hx hy g
      let f := MonoidHom.mk' (fun x : G => x ^ p) hm
      have : closure {x, y} ≤ f.ker := by
        rw [closure_le]
        rintro z (rfl | rfl)
        exacts [hx, hy]
      exact this (h ▸ mem_top g)
  · obtain ⟨f, hf, -, hk⟩ := cube_power_map hp (cardM p) (notab p) _ (ap_ne p)
    have mem : ∀ x, x ∈ f.ker ↔ x ^ p = 1 := fun x => by rw [MonoidHom.mem_ker, hf]
    refine ⟨M p, inferInstance, ⟨1, 0⟩, ⟨0, 1⟩, cardM p, notab p, gen p,
      fun n => by rw [← orderOf_dvd_iff_pow_eq_one, aord], aord p, ⟨f.ker, mem, hk⟩, ?_⟩
    intro c d hc hd h
    have : closure {c, d} ≤ f.ker := by
      rw [closure_le]
      rintro z (rfl | rfl)
      · exact (mem _).2 (by have e := pow_orderOf_eq_one z; rw [‹orderOf z = p›] at e; exact e)
      · exact (mem _).2 (by have e := pow_orderOf_eq_one z; rw [‹orderOf z = p›] at e; exact e)
    rw [h] at this
    exact ap_ne p ((mem _).1 (this (mem_top _)))
  · exact ⟨M p × Multiplicative (ZMod p), inferInstance, prod_example p hp⟩

/-- `x.tech.compute-with-central-commutators.11.solution` -/
theorem solution11 :
    (∀ (G : Type*) [Group G], (∀ a b : G, ⁅a, b⁆ ∈ center G) → ∀ x y : G,
      -- B
      (∀ a b w : G, ⁅a * b, w⁆ = (a * ⁅b, w⁆ * a⁻¹) * ⁅a, w⁆) ∧
      -- E
      (∀ a b w : G, a * ⁅b, w⁆ * a⁻¹ = ⁅b, w⁆ ∧ ⁅a * b, w⁆ = ⁅a, w⁆ * ⁅b, w⁆) ∧
      -- G
      (∀ m : ℕ, ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m) ∧
      -- A
      (∀ m : ℤ, m < 0 → 1 = ⁅x ^ (-m) * x ^ m, y⁆ ∧
        ⁅x ^ (-m) * x ^ m, y⁆ = ⁅x ^ (-m), y⁆ * ⁅x ^ m, y⁆ ∧
        ⁅x ^ (-m), y⁆ * ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ (-m) * ⁅x ^ m, y⁆) ∧
      -- D
      (∀ m : ℤ, ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m)) ∧
    -- C and F are false, in the dihedral group of order 8
    (∃ r s : DihedralGroup 4, Nat.card (DihedralGroup 4) = 8 ∧ orderOf r = 4 ∧ orderOf s = 2 ∧
      closure {r, s} = ⊤ ∧ (∀ a b : DihedralGroup 4, ⁅a, b⁆ ∈ center (DihedralGroup 4)) ∧
      ⁅r, s⁆ = r ^ 2 ∧ ⁅r, s⁆ ∈ center (DihedralGroup 4) ∧ ¬ Commute r s ∧
      Commute r ⁅r, s⁆ ∧ r ^ (1 : ℤ) * s ≠ s * r ^ (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · intro G _ h x y
    have B : ∀ a b w : G, ⁅a * b, w⁆ = (a * ⁅b, w⁆ * a⁻¹) * ⁅a, w⁆ := fun a b w => by
      simp only [commutatorElement_def]; group
    have E : ∀ a b w : G, a * ⁅b, w⁆ * a⁻¹ = ⁅b, w⁆ ∧ ⁅a * b, w⁆ = ⁅a, w⁆ * ⁅b, w⁆ := by
      intro a b w
      have e : a * ⁅b, w⁆ * a⁻¹ = ⁅b, w⁆ := by
        rw [mem_center_iff.1 (h b w) a, mul_inv_cancel_right]
      exact ⟨e, by rw [B, e]; exact mem_center_iff.1 (h b w) _ |>.symm⟩
    have G' : ∀ m : ℕ, ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', (E _ _ _).2, ih, ← pow_succ']
    have A : ∀ m : ℤ, m < 0 → 1 = ⁅x ^ (-m) * x ^ m, y⁆ ∧
        ⁅x ^ (-m) * x ^ m, y⁆ = ⁅x ^ (-m), y⁆ * ⁅x ^ m, y⁆ ∧
        ⁅x ^ (-m), y⁆ * ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ (-m) * ⁅x ^ m, y⁆ := by
      intro m hm
      refine ⟨by simp [← zpow_add], (E _ _ _).2, ?_⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = k := ⟨(-m).toNat, by omega⟩
      rw [hk, zpow_natCast, zpow_natCast, G']
    refine ⟨B, E, G', A, fun m => ?_⟩
    rcases lt_or_ge m 0 with hm | hm
    · obtain ⟨h1, h2, h3⟩ := A m hm
      have := (h1.trans (h2.trans h3)).symm
      rw [zpow_neg] at this
      exact (inv_mul_eq_one.1 this).symm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [zpow_natCast, zpow_natCast, G']
  · have cen : ∀ a b : DihedralGroup 4, ∀ g, g * ⁅a, b⁆ = ⁅a, b⁆ * g := by
      unfold commutatorElement; decide
    have c : ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ =
        (DihedralGroup.r 1) ^ 2 := by
      unfold commutatorElement; decide
    refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, ?_, DihedralGroup.orderOf_r_one,
      DihedralGroup.orderOf_sr 0, ?_, fun a b => mem_center_iff.2 (cen a b), c,
      mem_center_iff.2 (cen _ _), ?_, ?_, ?_⟩
    · rw [DihedralGroup.nat_card]
    · rw [eq_top_iff]
      intro g _
      have e : ∀ g : DihedralGroup 4, ∃ i < 4, g = DihedralGroup.r 1 ^ i ∨
          g = DihedralGroup.r 1 ^ i * DihedralGroup.sr 0 := by decide
      obtain ⟨i, -, rfl | rfl⟩ := e g
      · exact pow_mem (subset_closure (Or.inl rfl)) _
      · exact mul_mem (pow_mem (subset_closure (Or.inl rfl)) _) (subset_closure (Or.inr rfl))
    · unfold Commute SemiconjBy; decide
    · rw [c]; exact Commute.self_pow _ _
    · rw [zpow_one]; decide

/-! ### The Heisenberg group `U₃(R)` -/

@[ext] structure H (R : Type*) where
  a : R
  b : R
  z : R

section H

variable {R : Type*} [CommRing R]

instance : Mul (H R) := ⟨fun g h => ⟨g.a + h.a, g.b + h.b, g.z + h.z + g.a * h.b⟩⟩
instance : One (H R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (H R) := ⟨fun g => ⟨-g.a, -g.b, -g.z + g.a * g.b⟩⟩

@[simp] theorem ha (g h : H R) : (g * h).a = g.a + h.a := rfl
@[simp] theorem hb (g h : H R) : (g * h).b = g.b + h.b := rfl
@[simp] theorem hz (g h : H R) : (g * h).z = g.z + h.z + g.a * h.b := rfl
@[simp] theorem h1a : (1 : H R).a = 0 := rfl
@[simp] theorem h1b : (1 : H R).b = 0 := rfl
@[simp] theorem h1z : (1 : H R).z = 0 := rfl
@[simp] theorem hia (g : H R) : g⁻¹.a = -g.a := rfl
@[simp] theorem hib (g : H R) : g⁻¹.b = -g.b := rfl
@[simp] theorem hiz (g : H R) : g⁻¹.z = -g.z + g.a * g.b := rfl

instance : Group (H R) :=
  Group.ofLeftAxioms
    (fun a b c => by ext <;> simp <;> ring)
    (fun a => by ext <;> simp)
    (fun a => by ext <;> simp)

theorem hcomm (g h : H R) : ⁅g, h⁆ = ⟨0, 0, g.a * h.b - h.a * g.b⟩ := by
  rw [commutatorElement_def]; ext <;> simp; ring

theorem hcentral (w : R) : (⟨0, 0, w⟩ : H R) ∈ center (H R) := by
  rw [mem_center_iff]; intro g; ext <;> simp [add_comm]

theorem hle : commutator (H R) ≤ center (H R) := by
  rw [_root_.commutator_def, commutator_le]
  intro a _ b _
  rw [hcomm]; exact hcentral _

theorem hpow (g : H R) (n : ℕ) :
    g ^ n = ⟨n * g.a, n * g.b, n * g.z + (n.choose 2 : ℕ) * (g.a * g.b)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp; ring
    · simp; ring
    · simp [Nat.choose_succ_succ']; ring

theorem hzpow (g : H R) (n : ℤ) :
    g ^ n = ⟨n * g.a, n * g.b, n * g.z + ((n * (n - 1) / 2 : ℤ) : R) * (g.a * g.b)⟩ := by
  have c2 : ∀ k : ℕ, ((k.choose 2 : ℕ) : ℤ) * 2 = k * (k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; linear_combination ih
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · have e : ((k : ℤ) * ((k : ℤ) - 1) / 2) = (k.choose 2 : ℕ) := by
      rw [← c2, Int.mul_ediv_cancel _ two_ne_zero]
    rw [zpow_natCast, hpow, e]
    simp only [Int.cast_natCast]
  · have e : ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2) = (k : ℤ) * k - (k.choose 2 : ℕ) := by
      rw [show (-(k : ℤ)) * (-(k : ℤ) - 1) = ((k : ℤ) * k - (k.choose 2 : ℕ)) * 2 by
        linear_combination c2 k, Int.mul_ediv_cancel _ two_ne_zero]
    rw [zpow_neg, zpow_natCast, hpow, e]
    ext
    · simp
    · simp
    · simp only [hiz, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]; ring

def zhom : Multiplicative R →* H R :=
  MonoidHom.mk' (fun w => ⟨0, 0, w.toAdd⟩) fun a b => by ext <;> simp
def ahom : Multiplicative R →* H R :=
  MonoidHom.mk' (fun w => ⟨w.toAdd, 0, 0⟩) fun a b => by ext <;> simp
def bhom : Multiplicative R →* H R :=
  MonoidHom.mk' (fun w => ⟨0, w.toAdd, 0⟩) fun a b => by ext <;> simp

theorem zzpow (w : R) (k : ℤ) : (⟨0, 0, w⟩ : H R) ^ k = ⟨0, 0, k * w⟩ := by
  have := (map_zpow (zhom (R := R)) (Multiplicative.ofAdd w) k).symm
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this
theorem azpow (w : R) (k : ℤ) : (⟨w, 0, 0⟩ : H R) ^ k = ⟨k * w, 0, 0⟩ := by
  have := (map_zpow (ahom (R := R)) (Multiplicative.ofAdd w) k).symm
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this
theorem bzpow (w : R) (k : ℤ) : (⟨0, w, 0⟩ : H R) ^ k = ⟨0, k * w, 0⟩ := by
  have := (map_zpow (bhom (R := R)) (Multiplicative.ofAdd w) k).symm
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this

/-- The matrix of a triple. -/
def mat : H R →* Matrix (Fin 3) (Fin 3) R where
  toFun g := !![1, g.a, g.z; 0, 1, g.b; 0, 0, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem mat_inj : Function.Injective (mat (R := R)) := by
  intro g h e
  ext
  · simpa [mat] using congrFun (congrFun e 0) 1
  · simpa [mat] using congrFun (congrFun e 1) 2
  · simpa [mat] using congrFun (congrFun e 0) 2

theorem mat_surj (A : Matrix (Fin 3) (Fin 3) R) (hd : ∀ i, A i i = 1)
    (hl : ∀ i j : Fin 3, j < i → A i j = 0) : ∃ g : H R, mat g = A := by
  refine ⟨⟨A 0 1, A 1 2, A 0 2⟩, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, hd, hl]

end H

/-- `x.tech.compute-with-central-commutators.12.solution` -/
theorem solution12 :
    -- `H ℤ` is `U₃(ℤ)`
    (Function.Injective (mat (R := ℤ)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℤ, (∀ i, A i i = 1) → (∀ i j : Fin 3, j < i → A i j = 0) →
        ∃ g : H ℤ, mat g = A)) ∧
    (∀ g h : H ℤ, g * h = ⟨g.a + h.a, g.b + h.b, g.z + h.z + g.a * h.b⟩ ∧
      ⁅g, h⁆ = ⟨0, 0, g.a * h.b - h.a * g.b⟩) ∧
    ∃ X Y C : H ℤ, mat X = 1 + Matrix.single 0 1 1 ∧ mat Y = 1 + Matrix.single 1 2 1 ∧
      ⁅X, Y⁆ = C ∧ mat C = 1 + Matrix.single 0 2 1 ∧ (∀ g : H ℤ, Commute C g) ∧
      (∀ m n : ℤ, ⁅X ^ m, Y ^ n⁆ = C ^ (m * n)) ∧
      (∀ k : ℤ, mat (C ^ k) = 1 + Matrix.single 0 2 k ∧ (C ^ k = 1 ↔ k = 0)) ∧
      (∀ m n : ℤ, mat (X ^ m) = 1 + Matrix.single 0 1 m ∧ mat (Y ^ n) = 1 + Matrix.single 1 2 n ∧
        mat (X ^ m * Y ^ n) = 1 + Matrix.single 0 1 m + Matrix.single 1 2 n
          + Matrix.single 0 2 (m * n) ∧
        mat (Y ^ n * X ^ m) = 1 + Matrix.single 0 1 m + Matrix.single 1 2 n) ∧
      (∀ m n : ℤ, X ^ m * Y ^ n = Y ^ n * X ^ m ↔ m * n = 0) := by
  have ma : ∀ k : ℤ, mat (⟨k, 0, 0⟩ : H ℤ) = 1 + Matrix.single 0 1 k := by
    intro k; ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.single]
  have mb : ∀ k : ℤ, mat (⟨0, k, 0⟩ : H ℤ) = 1 + Matrix.single 1 2 k := by
    intro k; ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.single]
  have mz : ∀ k : ℤ, mat (⟨0, 0, k⟩ : H ℤ) = 1 + Matrix.single 0 2 k := by
    intro k; ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.single]
  refine ⟨⟨mat_inj, mat_surj⟩, fun g h => ⟨rfl, hcomm g h⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩,
    ma 1, mb 1, by rw [hcomm]; simp, mz 1, fun g => ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_center_iff.1 (hcentral (1 : ℤ)) g).symm
  · intro m n
    rw [azpow, bzpow, zzpow, hcomm]; simp
  · intro k
    rw [zzpow]; simp only [Int.cast_id, mul_one]
    refine ⟨mz k, fun h => congrArg H.z h, fun h => by rw [h]; rfl⟩
  · intro m n
    rw [azpow, bzpow]; simp only [Int.cast_id, mul_one]
    refine ⟨ma m, mb n, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.single]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.single]
  · intro m n
    rw [azpow, bzpow]; simp only [Int.cast_id, mul_one]
    constructor
    · intro h
      have := congrArg H.z h
      simpa using this
    · intro h
      ext <;> simp [h, add_comm]

/-! ### Power maps -/

theorem hexp_comm (R : Type*) [CommRing R] :
    Monoid.exponent (commutator (H R)) = AddMonoid.exponent R := by
  have mem : ∀ w : R, (⟨0, 0, w⟩ : H R) ∈ commutator (H R) := by
    intro w
    have e : (⟨0, 0, w⟩ : H R) = ⁅(⟨1, 0, 0⟩ : H R), ⟨0, w, 0⟩⁆ := by rw [hcomm]; simp
    rw [e, _root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
  have form : ∀ g ∈ commutator (H R), g.a = 0 ∧ g.b = 0 := by
    intro g hg
    rw [commutator_eq_closure] at hg
    induction hg using closure_induction with
    | mem g hg =>
      obtain ⟨x, y, rfl⟩ := hg
      rw [hcomm]; exact ⟨rfl, rfl⟩
    | one => exact ⟨rfl, rfl⟩
    | mul a b _ _ iha ihb => simp [iha.1, iha.2, ihb.1, ihb.2]
    | inv a _ iha => simp [iha.1, iha.2]
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    rintro ⟨g, hg⟩
    apply Subtype.ext
    obtain ⟨a0, b0⟩ := form g hg
    have : (AddMonoid.exponent R : R) * g.z = 0 := by
      rw [← nsmul_eq_mul]; exact AddMonoid.exponent_nsmul_eq_zero _
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [hpow]; ext <;> simp [a0, b0, this]
  · apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    intro w
    have := Monoid.pow_exponent_eq_one (⟨_, mem w⟩ : commutator (H R))
    have := congrArg (fun t : commutator (H R) => (t : H R).z) this
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, hpow, h1z, mul_zero, add_zero] at this
    rwa [nsmul_eq_mul]

theorem addexp (n : ℕ) : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n

theorem hexp_zmod (n : ℕ) (hn : Odd n) (h1 : 1 < n) : Monoid.exponent (H (ZMod n)) = n := by
  have : Fact (1 < n) := ⟨h1⟩
  have pw : ∀ g : H (ZMod n), g ^ n = 1 := by
    intro g
    have c : (n.choose 2 : ZMod n) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Nat.choose_two_right]
      obtain ⟨m, hm⟩ := hn
      have : n * (n - 1) = 2 * (n * m) := by
        rw [show n - 1 = 2 * m by omega]; ring
      rw [this, Nat.mul_div_cancel_left _ two_pos]; exact dvd_mul_right _ _
    rw [hpow]; ext <;> simp [c]
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one pw)
  have := Monoid.pow_exponent_eq_one (⟨1, 0, 0⟩ : H (ZMod n))
  rw [hpow] at this
  have := congrArg H.a this
  simpa [ZMod.natCast_eq_zero_iff] using this

def d4hom : DihedralGroup 4 → H (ZMod 2)
  | .r i => if i = 0 then ⟨0, 0, 0⟩ else if i = 1 then ⟨1, 1, 1⟩
      else if i = 2 then ⟨0, 0, 1⟩ else ⟨1, 1, 0⟩
  | .sr i => if i = 0 then ⟨1, 0, 0⟩ else if i = 1 then ⟨0, 1, 0⟩
      else if i = 2 then ⟨1, 0, 1⟩ else ⟨0, 1, 1⟩

instance : DecidableEq (H (ZMod 2)) := fun g h =>
  decidable_of_iff (g.a = h.a ∧ g.b = h.b ∧ g.z = h.z) (by rw [H.ext_iff])

instance : Fintype (H (ZMod 2)) :=
  Fintype.ofSurjective (fun t : ZMod 2 × ZMod 2 × ZMod 2 => ⟨t.1, t.2.1, t.2.2⟩)
    fun g => ⟨(g.a, g.b, g.z), rfl⟩

theorem d4iso : Nonempty (H (ZMod 2) ≃* DihedralGroup 4) := by
  have hm : ∀ x y, d4hom (x * y) = d4hom x * d4hom y := by decide
  have hb : Function.Bijective d4hom := by
    unfold Function.Bijective Function.Injective Function.Surjective; decide
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' d4hom hm) hb).symm⟩

theorem d4_facts : Monoid.exponent (commutator (DihedralGroup 4)) = 2 ∧
    Monoid.exponent (DihedralGroup 4) = 4 ∧ commutator (DihedralGroup 4) ≤ center _ := by
  have cen : ∀ a b : DihedralGroup 4, ∀ g, g * ⁅a, b⁆ = ⁅a, b⁆ * g := by
    unfold commutatorElement; decide
  have le : commutator (DihedralGroup 4) ≤ center _ := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    exact mem_center_iff.2 (cen a b)
  refine ⟨?_, ?_, le⟩
  · have sq : ∀ a b : DihedralGroup 4, ⁅a, b⁆ ^ 2 = 1 := by
      unfold commutatorElement; decide
    have : (Monoid.exponent (commutator (DihedralGroup 4)) : ℤ) ∣ 2 := by
      rw [Group.exponent_dvd_iff_forall_zpow_eq_one]
      rintro ⟨g, hg⟩
      apply Subtype.ext
      simp only [SubgroupClass.coe_zpow, OneMemClass.coe_one]
      change g ^ ((2 : ℕ) : ℤ) = 1
      rw [zpow_natCast]
      rw [commutator_eq_closure] at hg
      induction hg using closure_induction with
      | mem g hg =>
        obtain ⟨a, b, rfl⟩ := hg
        exact sq a b
      | one => exact one_pow _
      | mul a b ha hb iha ihb =>
        have hc : a ∈ center (DihedralGroup 4) := le (by rw [commutator_eq_closure]; exact ha)
        have : Commute a b := (mem_center_iff.1 hc b).symm
        rw [this.mul_pow, iha, ihb, one_mul]
      | inv a _ iha => rw [inv_pow, iha, inv_one]
    rcases (Nat.dvd_prime Nat.prime_two).1 (by exact_mod_cast this) with h | h
    · exfalso
      rw [Monoid.exp_eq_one_iff] at h
      have m : ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ ∈
          commutator (DihedralGroup 4) := by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
      have := congrArg Subtype.val (Subsingleton.elim (⟨_, m⟩ : commutator (DihedralGroup 4)) 1)
      revert this
      change ⁅(DihedralGroup.r 1 : DihedralGroup 4), (DihedralGroup.sr 0 : DihedralGroup 4)⁆ = 1 → False
      unfold commutatorElement; decide
    · exact h
  · rw [DihedralGroup.exponent]; rfl

theorem s3_six : ∀ x : Equiv.Perm (Fin 3), x ^ 6 = 1 := by decide
theorem a4_six : ∀ x : alternatingGroup (Fin 4), x ^ 6 = 1 := by decide

theorem mod6 {G : Type*} [Group G] (h : ∀ x : G, x ^ 6 = 1) (n : ℤ) (x : G) :
    x ^ n = x ^ (n % 6).toNat := by
  have h6 : x ^ (6 : ℤ) = 1 := by exact_mod_cast h x
  conv_lhs => rw [← Int.emod_add_mul_ediv n 6]
  rw [zpow_add, zpow_mul, h6, one_zpow, mul_one, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

theorem six_iff {G : Type*} [Group G] (h : ∀ x : G, x ^ 6 = 1)
    (good : Endo G 0 ∧ Endo G 1) (bad : ∀ k : Fin 6, 2 ≤ k.val →
      ¬ ∀ x y : G, (x * y) ^ k.val = x ^ k.val * y ^ k.val) (n : ℤ) :
    Endo G n ↔ (6 : ℤ) ∣ n ∨ (6 : ℤ) ∣ n - 1 := by
  have e : Endo G n ↔ Endo G (n % 6) := by
    unfold Endo
    have : ∀ x : G, x ^ n = x ^ (n % 6) := fun x => by
      rw [mod6 h n x, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [this]
  rw [e]
  constructor
  · intro hk
    by_contra c
    have lt : (n % 6).toNat < 6 := by omega
    refine bad ⟨_, lt⟩ (by simp only; omega) fun x y => ?_
    have := hk x y
    rwa [show n % 6 = (((n % 6).toNat : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast,
      zpow_natCast] at this
  · rintro (c | c)
    · rw [show n % 6 = 0 by omega]; exact good.1
    · rw [show n % 6 = 1 by omega]; exact good.2

set_option maxRecDepth 100000 in
/-- `x.tech.compute-with-central-commutators.13.solution` -/
theorem solution13 :
    -- (a)
    (∀ (G : Type) [Group G], (∀ a b : G, ⁅a, b⁆ ∈ center G) → Finite (commutator G) →
      ∀ n : ℤ, (∀ x y : G, (x * y) ^ n = x ^ n * y ^ n) ↔
        (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2) ∧
    -- (b): the group `U₃(R)`
    ((∀ (R : Type) [CommRing R],
        Function.Injective (mat (R := R)) ∧
        (∀ A : Matrix (Fin 3) (Fin 3) R, (∀ i, A i i = 1) → (∀ i j : Fin 3, j < i → A i j = 0) →
          ∃ g : H R, mat g = A) ∧
        (∀ g h : H R, ⁅g, h⁆ = ⟨0, 0, g.a * h.b - h.a * g.b⟩) ∧
        (∀ (g : H R) (n : ℤ),
          g ^ n = ⟨n * g.a, n * g.b, n * g.z + ((n * (n - 1) / 2 : ℤ) : R) * (g.a * g.b)⟩) ∧
        (∀ w : R, (∃ g h : H R, ⁅g, h⁆ = ⟨0, 0, w⟩) ∧ (⟨0, 0, w⟩ : H R) ∈ center (H R)) ∧
        Monoid.exponent (commutator (H R)) = AddMonoid.exponent R) ∧
      (∀ (d : ℕ), Odd d → ∀ n : ℤ,
        (d : ℤ) ∣ n * (n - 1) / 2 ↔ (d : ℤ) ∣ n * (n - 1)) ∧
      (∀ p k : ℕ, p.Prime → ∀ n : ℤ, ((p ^ k : ℕ) : ℤ) ∣ n * (n - 1) ↔
        ((p ^ k : ℕ) : ℤ) ∣ n ∨ ((p ^ k : ℕ) : ℤ) ∣ n - 1)) ∧
    -- D₄
    (Monoid.exponent (commutator (DihedralGroup 4)) = 2 ∧
      Monoid.exponent (DihedralGroup 4) = 4 ∧
      (∀ n : ℤ, Endo (DihedralGroup 4) n ↔ (4 : ℤ) ∣ n ∨ (4 : ℤ) ∣ n - 1) ∧
      (∀ n : ℤ, Endo (DihedralGroup 4) n →
        (∀ x : DihedralGroup 4, x ^ n = 1) ∨ (∀ x : DihedralGroup 4, x ^ n = x)) ∧
      Nonempty (H (ZMod 2) ≃* DihedralGroup 4)) ∧
    -- U₃(F_p)
    (∀ p : ℕ, p.Prime → Odd p →
      Monoid.exponent (commutator (H (ZMod p))) = p ∧ Monoid.exponent (H (ZMod p)) = p ∧
      (∀ n : ℤ, Endo (H (ZMod p)) n ↔ (p : ℤ) ∣ n ∨ (p : ℤ) ∣ n - 1) ∧
      (∀ n : ℤ, Endo (H (ZMod p)) n →
        (∀ x : H (ZMod p), x ^ n = 1) ∨ (∀ x : H (ZMod p), x ^ n = x))) ∧
    -- U₃(Z/9)
    (Monoid.exponent (commutator (H (ZMod 9))) = 9 ∧ Monoid.exponent (H (ZMod 9)) = 9 ∧
      (∀ n : ℤ, Endo (H (ZMod 9)) n ↔ (9 : ℤ) ∣ n ∨ (9 : ℤ) ∣ n - 1) ∧
      (∀ n : ℤ, Endo (H (ZMod 9)) n →
        (∀ x : H (ZMod 9), x ^ n = 1) ∨ (∀ x : H (ZMod 9), x ^ n = x))) ∧
    -- U₃(F₃) × C₉
    (let P := H (ZMod 3) × Multiplicative (ZMod 9);
      Monoid.exponent (commutator P) = 3 ∧ Monoid.exponent P = 9 ∧
      (∀ n : ℤ, Endo P n ↔ (3 : ℤ) ∣ n ∨ (3 : ℤ) ∣ n - 1) ∧
      (∀ n ∈ ({3, 4, 6, 7} : Finset ℕ), Endo P n ∧ (¬ ∀ x : P, x ^ n = 1) ∧
        (¬ ∀ x : P, x ^ n = x)) ∧
      (∃ f : P →* P, (∀ x, f x = x ^ 3) ∧ Nat.card f.range = 3)) ∧
    -- the pattern
    (∀ (G : Type) [Group G], (∀ a b : G, ⁅a, b⁆ ∈ center G) → ∀ n : ℤ, Endo G n →
      (¬ ∀ x : G, x ^ n = 1) → (¬ ∀ x : G, x ^ n = x) →
      (Monoid.exponent (commutator G) : ℤ) ∣ n * (n - 1) / 2 ∧
      ¬ (Monoid.exponent G : ℤ) ∣ n ∧ ¬ (Monoid.exponent G : ℤ) ∣ n - 1) ∧
    -- groups of order p³ with an element of order p²
    (∀ (p : ℕ), p.Prime → Odd p → ∀ (G : Type) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ x y : G, x * y = y * x) → (∃ a : G, orderOf a = p ^ 2) →
      ∃ f : G →* G, (∀ x, f x = x ^ p) ∧ f.range = center G) ∧
    -- (c): S₃
    (commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      Monoid.exponent (commutator (Equiv.Perm (Fin 3))) = 3 ∧ (3 : ℤ) ∣ 3 * (3 - 1) / 2 ∧
      (∀ n : ℤ, Endo (Equiv.Perm (Fin 3)) n ↔ (6 : ℤ) ∣ n ∨ (6 : ℤ) ∣ n - 1) ∧
      ¬ Endo (Equiv.Perm (Fin 3)) 3) ∧
    -- (c): A₄
    (let A := alternatingGroup (Fin 4);
      Nat.card (commutator A) = 4 ∧ (∀ g : A, g ∈ commutator A ↔ g ^ 2 = 1) ∧
      Monoid.exponent (commutator A) = 2 ∧ Monoid.exponent A = 6 ∧
      (∀ x : A, x ^ (6 : ℤ) = 1) ∧ (∀ x : A, x ^ (7 : ℤ) = x) ∧ Endo A 6 ∧ Endo A 7 ∧
      Odd (6 * 5 / 2 : ℤ) ∧ Odd (7 * 6 / 2 : ℤ) ∧
      (∀ n : ℤ, Endo A n ↔ (6 : ℤ) ∣ n ∨ (6 : ℤ) ∣ n - 1)) ∧
    -- any group
    (∀ (G : Type) [Group G], (∀ n k : ℤ, Endo G n → Endo G k → Endo G (n * k)) ∧
      (Endo G (-1) ↔ ∀ x y : G, x * y = y * x)) ∧
    -- what else a reader might find
    (∀ (G : Type) [Group G] (n : ℤ), Endo G n →
      ∃ f : G →* G, (∀ x, f x = x ^ n) ∧ (∀ x, x ∈ f.ker ↔ x ^ n = 1) ∧
        (∀ y, y ∈ f.range ↔ ∃ x : G, x ^ n = y) ∧
        (Finite G → Nat.card f.ker * Nat.card f.range = Nat.card G)) ∧
    (∀ (p : ℕ), p.Prime → Odd p → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
      (∀ a b : G, ⁅a, b⁆ ∈ center G) → Monoid.exponent (commutator G) = p →
      (closure {x : G | orderOf x ∣ p} : Set G) = {x : G | x ^ p = 1} ∧
      (closure (Set.range fun x : G => x ^ p) : Set G) = Set.range (fun x : G => x ^ p) ∧
      Nat.card (closure {x : G | orderOf x ∣ p}) *
        Nat.card (closure (Set.range fun x : G => x ^ p)) = Nat.card G) := by
  have central : ∀ (G : Type) [Group G], (∀ a b : G, ⁅a, b⁆ ∈ center G) →
      commutator G ≤ center G := by
    intro G _ h
    rw [_root_.commutator_def, commutator_le]; exact fun a _ b _ => h a b
  refine ⟨fun G _ h _ n => endo_iff_exponent (central G h) n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine ⟨fun R _ => ⟨mat_inj, mat_surj, hcomm, hzpow, fun w => ⟨⟨⟨1, 0, 0⟩, ⟨0, w, 0⟩, by
      rw [hcomm]; simp⟩, hcentral w⟩, hexp_comm R⟩, odd_dvd_half,
      fun p k hp n => primepow_dvd_consec hp n⟩
  · obtain ⟨d2, e4, le⟩ := d4_facts
    have iff : ∀ n : ℤ, Endo (DihedralGroup 4) n ↔ (4 : ℤ) ∣ n ∨ (4 : ℤ) ∣ n - 1 := by
      intro n
      rw [endo_iff_exponent le, d2]
      obtain ⟨m, hm⟩ := (Int.even_mul_pred_self n).two_dvd
      rw [hm, Int.mul_ediv_cancel_left _ two_ne_zero]
      have : (4 : ℤ) ∣ n * (n - 1) ↔ (4 : ℤ) ∣ n ∨ (4 : ℤ) ∣ n - 1 := by
        have := primepow_dvd_consec (p := 2) (k := 2) Nat.prime_two n
        norm_num at this
        exact this
      rw [← this, hm]; push_cast; omega
    refine ⟨d2, e4, iff, fun n h => ?_, d4iso⟩
    refine trivial_or_id n 4 (fun x => ?_) ((iff n).1 h)
    have := Monoid.pow_exponent_eq_one x
    rwa [e4] at this
  · intro p hp hodd
    have d : Monoid.exponent (commutator (H (ZMod p))) = p := by rw [hexp_comm, addexp]
    have e := hexp_zmod p hodd hp.one_lt
    have iff : ∀ n : ℤ, Endo (H (ZMod p)) n ↔ (p : ℤ) ∣ n ∨ (p : ℤ) ∣ n - 1 := by
      intro n
      have := endo_primepow (hle (R := ZMod p)) (k := 1) hp hodd (by rw [d, pow_one]) n
      rwa [pow_one] at this
    refine ⟨d, e, iff, fun n h => trivial_or_id n p (fun x => ?_) ((iff n).1 h)⟩
    have := Monoid.pow_exponent_eq_one x
    rwa [e] at this
  · have d : Monoid.exponent (commutator (H (ZMod 9))) = 9 := by rw [hexp_comm, addexp]
    have e := hexp_zmod 9 (by decide) (by norm_num)
    have iff : ∀ n : ℤ, Endo (H (ZMod 9)) n ↔ (9 : ℤ) ∣ n ∨ (9 : ℤ) ∣ n - 1 :=
      fun n => endo_primepow (hle (R := ZMod 9)) (p := 3) (k := 2) Nat.prime_three
        (by decide) d n
    refine ⟨d, e, iff, fun n h => trivial_or_id n 9 (fun x => ?_) ((iff n).1 h)⟩
    have := Monoid.pow_exponent_eq_one x
    rwa [e] at this
  · intro P
    have d0 : Monoid.exponent (commutator (H (ZMod 3))) = 3 := by rw [hexp_comm, addexp]
    have e3 := hexp_zmod 3 (by decide) (by norm_num)
    have eP : Monoid.exponent P = 9 := by
      have : Monoid.exponent (Multiplicative (ZMod 9)) = 9 := by
        rw [Monoid.exponent_multiplicative, addexp]
      rw [Monoid.exponent_prod, e3, this]; rfl
    have leP : commutator P ≤ center P := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [mem_center_iff]
      intro g
      refine Prod.ext ?_ (mul_comm _ _)
      have : ⁅a, b⁆.1 = ⁅a.1, b.1⁆ := rfl
      change g.1 * ⁅a, b⁆.1 = ⁅a, b⁆.1 * g.1
      rw [this, hcomm]
      exact mem_center_iff.1 (hcentral _) g.1
    have dP : Monoid.exponent (commutator P) = 3 := by
      have key : ∀ n : ℤ, (Monoid.exponent (commutator P) : ℤ) ∣ n ↔
          (Monoid.exponent (commutator (H (ZMod 3))) : ℤ) ∣ n := by
        have c : commutator P = (commutator (H (ZMod 3))).prod ⊥ := by
          have : commutator (Multiplicative (ZMod 9)) = ⊥ := by
            rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
            intro a _
            exact mem_centralizer_iff.2 fun b _ => mul_comm _ _
          rw [← this]
          have t := commutator_prod_prod (⊤ : Subgroup (H (ZMod 3))) ⊤
            (⊤ : Subgroup (Multiplicative (ZMod 9))) ⊤
          rw [top_prod_top] at t
          exact t
        intro n
        rw [Group.exponent_dvd_iff_forall_zpow_eq_one, Group.exponent_dvd_iff_forall_zpow_eq_one]
        constructor
        · intro h ⟨g, hg⟩
          have m : ((g, 1) : P) ∈ commutator P := by rw [c]; exact ⟨hg, one_mem _⟩
          exact Subtype.ext (congrArg (fun t : commutator P => (t : P).1) (h ⟨_, m⟩))
        · intro h ⟨g, hg⟩
          rw [c] at hg
          obtain ⟨h1, h2⟩ := hg
          apply Subtype.ext
          refine Prod.ext (congrArg Subtype.val (h ⟨_, h1⟩)) ?_
          change g.2 ^ n = 1
          rw [mem_bot.1 h2, one_zpow]
      have a := (key (Monoid.exponent (commutator (H (ZMod 3))))).2 dvd_rfl
      have b := (key (Monoid.exponent (commutator P))).1 dvd_rfl
      exact (Nat.dvd_antisymm (by exact_mod_cast a) (by exact_mod_cast b)).trans d0
    have iff : ∀ n : ℤ, Endo P n ↔ (3 : ℤ) ∣ n ∨ (3 : ℤ) ∣ n - 1 := by
      intro n
      have := endo_primepow leP (p := 3) (k := 1) Nat.prime_three (by decide) (by rw [dP]; rfl) n
      simpa using this
    have g9 : orderOf (Multiplicative.ofAdd (1 : ZMod 9)) = 9 := by
      rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have nt : ∀ n : ℕ, ¬ 9 ∣ n → ¬ ∀ x : P, x ^ n = 1 := by
      intro n hn h
      have := congrArg Prod.snd (h (1, Multiplicative.ofAdd 1))
      rw [Prod.pow_snd] at this
      exact hn (g9 ▸ orderOf_dvd_of_pow_eq_one this)
    have nid : ∀ n : ℕ, 1 ≤ n → ¬ 9 ∣ n - 1 → ¬ ∀ x : P, x ^ n = x := by
      intro n h1 hn h
      have := congrArg Prod.snd (h (1, Multiplicative.ofAdd 1))
      rw [Prod.pow_snd] at this
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [pow_add, pow_one] at this
      exact hn (by
        rw [Nat.add_sub_cancel_left, ← g9]
        exact orderOf_dvd_of_pow_eq_one (mul_eq_left.1 this))
    refine ⟨dP, eP, iff, ?_, ?_⟩
    · intro n hn
      have h : Endo P n ∧ ¬ 9 ∣ n ∧ 1 ≤ n ∧ ¬ 9 ∣ n - 1 := by
        rw [iff]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl <;> norm_num
      exact ⟨h.1, nt n h.2.1, nid n h.2.2.1 h.2.2.2⟩
    · have m3 : Endo P 3 := (iff 3).2 (Or.inl dvd_rfl)
      let f : P →* P := MonoidHom.mk' (fun x => x ^ 3) fun x y => by
        have := m3 x y
        exact_mod_cast this
      refine ⟨f, fun _ => rfl, ?_⟩
      have c : ∀ x : P, x ^ 3 = (1, x.2 ^ 3) := by
        intro x
        refine Prod.ext ?_ rfl
        have := Monoid.pow_exponent_eq_one x.1
        rwa [e3] at this
      have r : f.range = zpowers ((1, Multiplicative.ofAdd 3) : P) := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          change x ^ 3 ∈ _
          rw [c]
          refine ⟨(x.2.toAdd.val : ℤ), Prod.ext (one_zpow _) ?_⟩
          change (Multiplicative.ofAdd (3 : ZMod 9)) ^ (x.2.toAdd.val : ℤ) = x.2 ^ 3
          apply Multiplicative.toAdd.injective
          rw [toAdd_zpow, toAdd_pow, toAdd_ofAdd, zsmul_eq_mul, nsmul_eq_mul]
          push_cast
          rw [ZMod.natCast_zmod_val]; ring
        · rw [zpowers_le]
          refine ⟨(1, Multiplicative.ofAdd 1), ?_⟩
          change ((1, Multiplicative.ofAdd 1) : P) ^ 3 = _
          rw [c]
          exact Prod.ext rfl (by decide)
      rw [r, Nat.card_zpowers]
      refine orderOf_eq_prime (Prod.ext (one_pow _) ?_) ?_
      · change (Multiplicative.ofAdd (3 : ZMod 9)) ^ 3 = 1
        decide
      · intro h
        have := congrArg Prod.snd h
        revert this
        change Multiplicative.ofAdd (3 : ZMod 9) = 1 → False
        decide
  · intro G _ h n e h1 h2
    have he : ∀ x : G, x ^ Monoid.exponent G = 1 := Monoid.pow_exponent_eq_one
    refine ⟨(endo_iff_exponent (central G h) n).1 e, fun d => ?_, fun d => ?_⟩
    · obtain ⟨c, hc⟩ := d
      exact h1 fun x => by rw [hc, zpow_mul, zpow_natCast, he, one_zpow]
    · obtain ⟨c, hc⟩ := d
      apply h2
      intro x
      rw [show n = Monoid.exponent G * c + 1 by omega, zpow_add, zpow_mul, zpow_natCast, he,
        one_zpow, one_mul, zpow_one]
  · intro p hp hodd G _ hG hn ⟨a, ha⟩
    have : Fact p.Prime := ⟨hp⟩
    have : a ^ p ≠ 1 := by
      intro c
      have := Nat.le_of_dvd hp.pos (ha ▸ orderOf_dvd_of_pow_eq_one c)
      have := hp.one_lt
      nlinarith
    obtain ⟨f, hf, hr, -⟩ := cube_power_map hodd hG hn a this
    exact ⟨f, hf, hr⟩
  · have ev : ∀ g : Equiv.Perm (Fin 3), Equiv.Perm.sign g = 1 →
        g ^ 3 = 1 ∧ ∃ a b : Equiv.Perm (Fin 3), ⁅a, b⁆ = g := by
      unfold commutatorElement; decide
    have eq : commutator (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
      apply le_antisymm
      · rw [_root_.commutator_def, commutator_le]
        intro a _ b _
        rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm, mul_comm]
      · intro g hg
        obtain ⟨a, b, rfl⟩ := (ev g (Equiv.Perm.mem_alternatingGroup.1 hg)).2
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    refine ⟨eq, ?_, by norm_num, ?_, ?_⟩
    · have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
        rw [Nat.card_eq_fintype_card]; decide
      rw [eq]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have := isCyclic_of_prime_card c3
      rw [IsCyclic.exponent_eq_card, c3]
    · exact six_iff s3_six ⟨fun x y => by simp, fun x y => by simp⟩ (by decide)
    · intro h
      have : ∀ x y : Equiv.Perm (Fin 3), (x * y) ^ 3 = x ^ 3 * y ^ 3 := fun x y => by
        have := h x y; exact_mod_cast this
      revert this; decide
  · intro A
    have iff : ∀ n : ℤ, Endo A n ↔ (6 : ℤ) ∣ n ∨ (6 : ℤ) ∣ n - 1 :=
      six_iff a4_six ⟨fun x y => by simp, fun x y => by simp⟩ (by decide)
    have sqm : ∀ a b : A, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide
    have sqc : ∀ a b : A, ⁅a, b⁆ ^ 2 = 1 := by unfold commutatorElement; decide
    have ex : ∀ g : A, g ^ 2 = 1 → ∃ a b : A, ⁅a, b⁆ = g := by
      unfold commutatorElement; decide
    have mem : ∀ g : A, g ∈ commutator A ↔ g ^ 2 = 1 := by
      intro g
      constructor
      · intro hg
        rw [commutator_eq_closure] at hg
        induction hg using closure_induction with
        | mem g hg =>
          obtain ⟨a, b, rfl⟩ := hg
          exact sqc a b
        | one => exact one_pow _
        | mul a b _ _ iha ihb => exact sqm a b iha ihb
        | inv a _ iha => rw [inv_pow, iha, inv_one]
      · intro hg
        obtain ⟨a, b, rfl⟩ := ex g hg
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
    have c4 : Nat.card (commutator A) = 4 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]; decide
    have e2 : Monoid.exponent (commutator A) = 2 := by
      have d : Monoid.exponent (commutator A) ∣ 2 := by
        apply Monoid.exponent_dvd_of_forall_pow_eq_one
        rintro ⟨g, hg⟩
        exact Subtype.ext ((mem g).1 hg)
      rcases (Nat.dvd_prime Nat.prime_two).1 d with h | h
      · rw [Monoid.exp_eq_one_iff] at h
        have := Finite.card_le_one_iff_subsingleton.2 h
        omega
      · exact h
    have e6 : Monoid.exponent A = 6 := by
      apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one a4_six)
      have h2 : ∃ x : A, x ^ 2 = 1 ∧ x ≠ 1 := by decide
      have h3 : ∃ x : A, x ^ 3 = 1 ∧ x ≠ 1 := by decide
      obtain ⟨x, hx, hx1⟩ := h2
      obtain ⟨y, hy, hy1⟩ := h3
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have a := Monoid.order_dvd_exponent x
      have b := Monoid.order_dvd_exponent y
      rw [orderOf_eq_prime hx hx1] at a
      rw [orderOf_eq_prime hy hy1] at b
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) a b
    have z6 : ∀ x : A, x ^ (6 : ℤ) = 1 := fun x => by exact_mod_cast a4_six x
    refine ⟨c4, mem, e2, e6, z6, fun x => ?_, (iff 6).2 (Or.inl dvd_rfl),
      (iff 7).2 (Or.inr (by norm_num)), by decide, by decide, iff⟩
    rw [show (7 : ℤ) = 6 + 1 from rfl, zpow_add, z6, one_mul, zpow_one]
  · intro G _
    refine ⟨fun n k hn hk x y => by rw [zpow_mul, zpow_mul, zpow_mul, hn, hk], ?_⟩
    constructor
    · intro h x y
      have := h x⁻¹ y⁻¹
      simp only [zpow_neg_one, mul_inv_rev, inv_inv] at this
      exact this.symm
    · intro h x y
      simp only [zpow_neg_one, mul_inv_rev]
      exact h _ _
  · intro G _ n e
    let f : G →* G := MonoidHom.mk' (fun x => x ^ n) e
    refine ⟨f, fun _ => rfl, fun x => Iff.rfl, fun y => Iff.rfl, fun _ => ?_⟩
    rw [card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]
  · intro p hp hodd G _ _ _ h d
    have e : Endo G p := by
      have := endo_primepow (central G h) (k := 1) hp hodd (by rw [d, pow_one]) (p : ℤ)
      rw [this, pow_one]; exact Or.inl dvd_rfl
    let f : G →* G := MonoidHom.mk' (fun x => x ^ p) fun x y => by
      have := e x y; exact_mod_cast this
    have k : closure {x : G | orderOf x ∣ p} = f.ker := by
      have : {x : G | orderOf x ∣ p} = (f.ker : Set G) := by
        ext x
        exact orderOf_dvd_iff_pow_eq_one
      rw [this, closure_eq]
    have r : closure (Set.range fun x : G => x ^ p) = f.range := by
      have : (Set.range fun x : G => x ^ p) = (f.range : Set G) := rfl
      rw [this, closure_eq]
    rw [k, r]
    refine ⟨rfl, rfl, ?_⟩
    rw [card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, mul_comm]

/-- `x.tech.compute-with-central-commutators.14.solution` -/
theorem solution14 :
    -- (a) true
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) →
      ∀ x y : G, x * y = y * x) ∧
    -- cancelling in the cube identity
    (∀ (G : Type*) [Group G], (∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) →
      ∀ x y : G, (y * x) ^ 2 = x ^ 2 * y ^ 2) ∧
    -- (b) false
    (¬ ∀ (G : Type) [Group G], (∀ x y : G, (x * y) ^ 3 = x ^ 3 * y ^ 3) →
      ∀ x y : G, x * y = y * x) ∧
    (Function.Injective (mat (R := ZMod 3)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) (ZMod 3), (∀ i, A i i = 1) →
        (∀ i j : Fin 3, j < i → A i j = 0) → ∃ g : H (ZMod 3), mat g = A) ∧
      (∀ x y : H (ZMod 3), ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ ∧
        ⁅x, y⁆ ∈ center (H (ZMod 3)) ∧ ⁅x, y⁆ ^ 3 = 1 ∧
        (x * y) ^ 3 = x ^ 3 * y ^ 3 * ⁅y, x⁆ ^ 3 ∧ (x * y) ^ 3 = x ^ 3 * y ^ 3 ∧
        (x * y) ^ 3 = 1 ∧ x ^ 3 * y ^ 3 = 1) ∧
      ⁅(⟨1, 0, 0⟩ : H (ZMod 3)), (⟨0, 1, 0⟩ : H (ZMod 3))⁆ = (⟨0, 0, 1⟩ : H (ZMod 3)) ∧
      Monoid.exponent (H (ZMod 3)) = 3) := by
  have e3 := hexp_zmod 3 (by decide) (by norm_num)
  have cube : ∀ g : H (ZMod 3), g ^ 3 = 1 := fun g => by
    have := Monoid.pow_exponent_eq_one g
    rwa [e3] at this
  have one : ⁅(⟨1, 0, 0⟩ : H (ZMod 3)), (⟨0, 1, 0⟩ : H (ZMod 3))⁆ = (⟨0, 0, 1⟩ : H (ZMod 3)) := by
    rw [hcomm]; simp
  refine ⟨?_, ?_, ?_, mat_inj, mat_surj, fun x y => ?_, one, e3⟩
  · intro G _ h x y
    have e := h x y
    rw [pow_two, pow_two, pow_two] at e
    have : x * (y * x) * y = x * (x * y) * y := by
      simpa only [mul_assoc] using e
    exact (mul_left_cancel (mul_right_cancel this)).symm
  · intro G _ h x y
    have e := h x y
    have l : (x * y) ^ 3 = x * (y * x) ^ 2 * y := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have r : x ^ 3 * y ^ 3 = x * (x ^ 2 * y ^ 2) * y := by
      rw [pow_succ' x 2, pow_succ y 2]; simp only [mul_assoc]
    rw [l, r] at e
    exact mul_left_cancel (mul_right_cancel e)
  · intro h
    have := h (H (ZMod 3)) (fun x y => by rw [cube, cube, cube, one_mul])
      ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
    rw [← commutatorElement_eq_one_iff_mul_comm, one] at this
    exact absurd (congrArg H.z this) (by decide : (1 : ZMod 3) ≠ 0)
  · have c3 : ∀ a b : H (ZMod 3), ⁅a, b⁆ ^ 3 = 1 := fun a b => cube _
    refine ⟨hcomm x y, by rw [hcomm]; exact hcentral _, c3 x y, ?_, ?_, cube _,
      by rw [cube, cube, one_mul]⟩
    · rw [cube (x * y), cube x, cube y, c3, one_mul, one_mul]
    · rw [cube, cube, cube, one_mul]

/-! ### Counting fixed points modulo a prime -/

/-- `x.tech.count-fixed-points-mod-p.01.solution` -/
theorem fixed01 :
    (∀ (G α : Type*) [Group G] [MulAction G α], Nat.card G = 25 → Nat.card α = 12 →
      (∀ x : α, Nat.card (MulAction.orbit G x) = 1 ∨ Nat.card (MulAction.orbit G x) = 5 ∨
        Nat.card (MulAction.orbit G x) = 25) ∧
      (∀ x : α, x ∈ MulAction.fixedPoints G α ↔ Nat.card (MulAction.orbit G x) = 1) ∧
      Nat.card (MulAction.fixedPoints G α) ≡ 12 [MOD 5] ∧
      (Nat.card (MulAction.fixedPoints G α) = 2 ∨ Nat.card (MulAction.fixedPoints G α) = 7 ∨
        Nat.card (MulAction.fixedPoints G α) = 12) ∧
      2 ≤ Nat.card (MulAction.fixedPoints G α)) ∧
    (∀ k ≤ 2, ∃ (α : Type) (_ : MulAction (Multiplicative (ZMod 25)) α), Nat.card α = 12 ∧
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod 25)) α) = 12 - 5 * k) := by
  refine ⟨?_, ?_⟩
  · intro G α _ _ hG hα
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have : Finite α := Nat.finite_of_card_ne_zero (by omega)
    have pg : IsPGroup 5 G := IsPGroup.of_card (n := 2) (by rw [hG]; norm_num)
    have m := pg.card_modEq_card_fixedPoints α
    rw [hα] at m
    have le : Nat.card (MulAction.fixedPoints G α) ≤ 12 :=
      hα ▸ Nat.card_le_card_of_injective _ Subtype.val_injective
    refine ⟨fun x => ?_, fun x => ?_, m.symm, ?_, ?_⟩
    · have d : Nat.card (MulAction.orbit G x) ∣ 5 ^ 2 := by
        rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x), show 5 ^ 2 = 25 from rfl,
          ← hG]
        exact card_quotient_dvd_card _
      obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow Nat.prime_five).1 d
      interval_cases k <;> simp [e]
    · have : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
      rw [MulAction.mem_fixedPoints_iff_card_orbit_eq_one, Nat.card_eq_fintype_card]
    all_goals
      unfold Nat.ModEq at m
      omega
  · intro k hk
    let ρ : Multiplicative (ZMod 25) → ZMod 5 := fun g =>
      ZMod.castHom (by norm_num : 5 ∣ 25) (ZMod 5) g.toAdd
    let act : MulAction (Multiplicative (ZMod 25)) (Fin k × ZMod 5 ⊕ Fin (12 - 5 * k)) :=
      { smul := fun g x => Sum.map (fun t => (t.1, ρ g + t.2)) id x
        one_smul := fun x => by
          rcases x with t | t
          · change Sum.inl (t.1, ρ 1 + t.2) = _
            simp [ρ]
          · rfl
        mul_smul := fun a b x => by
          rcases x with t | t
          · change Sum.inl (t.1, ρ (a * b) + t.2) = Sum.inl (t.1, ρ a + (ρ b + t.2))
            simp only [ρ, toAdd_mul, map_add, add_assoc]
          · rfl }
    refine ⟨_, act, ?_, ?_⟩
    · rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_zmod, Nat.card_fin]; omega
    · have e : MulAction.fixedPoints (Multiplicative (ZMod 25))
          (Fin k × ZMod 5 ⊕ Fin (12 - 5 * k)) = Set.range Sum.inr := by
        ext x
        rcases x with t | t
        · constructor
          · intro h
            have := h (Multiplicative.ofAdd 1)
            change Sum.inl (t.1, ρ (Multiplicative.ofAdd 1) + t.2) = Sum.inl t at this
            have := congrArg Prod.snd (Sum.inl.inj this)
            have r : ρ (Multiplicative.ofAdd 1) = 1 := by simp [ρ]
            rw [r] at this
            exact absurd (add_eq_right.1 this) (by decide)
          · rintro ⟨y, hy⟩; exact absurd hy (by simp)
        · exact ⟨fun _ => ⟨t, rfl⟩, fun _ g => rfl⟩
      rw [e, Nat.card_range_of_injective Sum.inr_injective, Nat.card_fin]

/-- `x.tech.count-fixed-points-mod-p.02.solution` -/
theorem fixed02 (G : Type*) [Group G] [Finite G] :
    (∀ x : G, orderOf x = 3 → x⁻¹ = x ^ 2 ∧ orderOf x⁻¹ = 3 ∧ x⁻¹ ≠ x) ∧
    Even (Nat.card {x : G | orderOf x = 3}) ∧
    Nat.card {x : Multiplicative (ZMod 2) | orderOf x = 3} = 0 := by
  have key : ∀ x : G, orderOf x = 3 → x⁻¹ = x ^ 2 ∧ orderOf x⁻¹ = 3 ∧ x⁻¹ ≠ x := by
    intro x hx
    have x3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
    have i : x⁻¹ = x ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact x3)
    refine ⟨i, by rw [orderOf_inv, hx], fun h => ?_⟩
    have x2 : x ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h]; exact inv_mul_cancel x
    have := orderOf_dvd_of_pow_eq_one x2
    rw [hx] at this
    omega
  have c2 : Nat.card {x : Multiplicative (ZMod 2) | orderOf x = 3} = 0 := by
    have : IsEmpty {x : Multiplicative (ZMod 2) | orderOf x = 3} := by
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      have := orderOf_dvd_natCard x
      rw [show orderOf x = 3 from hx, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
      omega
    exact Nat.card_of_isEmpty
  refine ⟨key, ?_, c2⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  let σ : Equiv.Perm {x : G | orderOf x = 3} :=
    Function.Involutive.toPerm (fun x => ⟨x.1⁻¹, (key _ x.2).2.1⟩) fun x =>
      Subtype.ext (inv_inv _)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s2 : (⇑σ)^[2 ^ 1] = id := by
    funext x
    apply Subtype.ext
    change (x.1⁻¹)⁻¹ = x.1
    exact inv_inv _
  have m := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) (f := ⇑σ) s2
  have z : Fintype.card (Function.fixedPoints σ) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨x, hx⟩ => (key _ x.2).2.2 ?_⟩
    exact congrArg Subtype.val hx
  rw [z] at m
  rw [Nat.card_eq_fintype_card, Nat.even_iff]
  exact m

def cyc (a b c : Fin 13) : Equiv.Perm (Fin 13) := Equiv.swap a b * Equiv.swap b c

/-- `x.tech.count-fixed-points-mod-p.03.solution` -/
theorem fixed03 :
    (∀ σ : Equiv.Perm (Fin 13), orderOf σ = σ.cycleType.lcm) ∧
    (∀ σ : Equiv.Perm (Fin 13),
      (orderOf σ = 3 ↔ (∀ n ∈ σ.cycleType, n = 3) ∧ σ.cycleType ≠ 0)) ∧
    (∀ σ : Equiv.Perm (Fin 13), orderOf σ = 3 →
      (∃ k, 1 ≤ k ∧ 3 * k ≤ 13 ∧ σ.cycleType = Multiset.replicate k 3 ∧
        Nat.card (Function.fixedPoints σ) = 13 - 3 * k) ∧
      Nat.card (Function.fixedPoints σ) ≡ 13 [MOD 3]) ∧
    (∀ m : ℕ, (∃ σ : Equiv.Perm (Fin 13), orderOf σ = 3 ∧ Nat.card (Function.fixedPoints σ) = m) ↔
      m = 1 ∨ m = 4 ∨ m = 7 ∨ m = 10) := by
  have iff : ∀ σ : Equiv.Perm (Fin 13),
      (orderOf σ = 3 ↔ (∀ n ∈ σ.cycleType, n = 3) ∧ σ.cycleType ≠ 0) := by
    intro σ
    constructor
    · intro h
      refine ⟨fun n hn => ?_, fun c => ?_⟩
      · have d := Equiv.Perm.dvd_of_mem_cycleType hn
        rw [h] at d
        have := Equiv.Perm.two_le_of_mem_cycleType hn
        rcases (Nat.dvd_prime Nat.prime_three).1 d with e | e <;> omega
      · rw [Equiv.Perm.cycleType_eq_zero] at c
        rw [c, orderOf_one] at h
        omega
    · rintro ⟨h, ne⟩
      rw [← Equiv.Perm.lcm_cycleType]
      apply Nat.dvd_antisymm
      · exact Multiset.lcm_dvd.2 fun n hn => by rw [h n hn]
      · obtain ⟨n, hn⟩ := Multiset.exists_mem_of_ne_zero ne
        have := Multiset.dvd_lcm hn
        rwa [h n hn] at this
  have count : ∀ σ : Equiv.Perm (Fin 13), orderOf σ = 3 →
      (∃ k, 1 ≤ k ∧ 3 * k ≤ 13 ∧ σ.cycleType = Multiset.replicate k 3 ∧
        Nat.card (Function.fixedPoints σ) = 13 - 3 * k) := by
    intro σ h
    obtain ⟨h3, ne⟩ := (iff σ).1 h
    have r : σ.cycleType = Multiset.replicate σ.cycleType.card 3 :=
      Multiset.eq_replicate_card.2 h3
    have s : σ.supportFinset.card = 3 * σ.cycleType.card := by
      rw [← Equiv.Perm.sum_cycleType]
      conv_lhs => rw [r]
      rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    have le : σ.supportFinset.card ≤ 13 := by
      simpa using Finset.card_le_univ σ.supportFinset
    refine ⟨σ.cycleType.card, Multiset.card_pos.2 ne, by omega, r, ?_⟩
    have := Equiv.Perm.card_fixedPoints σ
    rw [Nat.card_eq_fintype_card, this, ← s, r]
    rw [Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul]
    omega
  refine ⟨fun σ => σ.lcm_cycleType.symm, iff, fun σ h => ?_, fun m => ?_⟩
  · obtain ⟨k, h1, h2, h3, h4⟩ := count σ h
    refine ⟨⟨k, h1, h2, h3, h4⟩, ?_⟩
    rw [h4]; unfold Nat.ModEq; omega
  constructor
  · rintro ⟨σ, h, rfl⟩
    obtain ⟨k, h1, h2, -, h4⟩ := count σ h
    omega
  · have ex : ∀ σ : Equiv.Perm (Fin 13), σ ^ 3 = 1 → σ ≠ 1 → ∀ m,
        Fintype.card (Function.fixedPoints σ) = m →
        ∃ σ : Equiv.Perm (Fin 13), orderOf σ = 3 ∧ Nat.card (Function.fixedPoints σ) = m := by
      intro σ h3 h1 m hm
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact ⟨σ, orderOf_eq_prime h3 h1, by rw [Nat.card_eq_fintype_card, hm]⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ex (cyc 0 1 2 * cyc 3 4 5 * cyc 6 7 8 * cyc 9 10 11) (by decide) (by decide) 1
        (by decide)
    · exact ex (cyc 0 1 2 * cyc 3 4 5 * cyc 6 7 8) (by decide) (by decide) 4 (by decide)
    · exact ex (cyc 0 1 2 * cyc 3 4 5) (by decide) (by decide) 7 (by decide)
    · exact ex (cyc 0 1 2) (by decide) (by decide) 10 (by decide)

end Arche.Lessons.Sol.L8.B61
