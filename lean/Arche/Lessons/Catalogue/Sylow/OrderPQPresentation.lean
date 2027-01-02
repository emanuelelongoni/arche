import Arche.Lessons.Catalogue.Sylow.OrderPQ
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic

/-! The groups `⟨a, b | a ^ q = 1, b ^ p = 1, b * a * b⁻¹ = a ^ t⟩` for primes `p < q`: normal form,
order, sameness and completeness, by an action on the normal forms and a change of generator. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderPQPresentation

open Subgroup

universe u

/-- The three relators, in the free group on `a` (`false`) and `b` (`true`). -/
def rels (p q : ℕ) (t : ℤ) : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ q, FreeGroup.of true ^ p,
    FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ t)⁻¹}

/-- The presented group `G_t`. -/
abbrev Gt (p q : ℕ) (t : ℤ) : Type := PresentedGroup (rels p q t)

/-- The first generator `a` of `G_t`. -/
def ga (p q : ℕ) (t : ℤ) : Gt p q t := PresentedGroup.of false

/-- The second generator `b` of `G_t`. -/
def gb (p q : ℕ) (t : ℤ) : Gt p q t := PresentedGroup.of true

/-- The theorem on the presented groups, for the primes `p < q`. "Order `p` modulo `q`" is the
order in the ring of integers modulo `q`. -/
structure Presented (p q : ℕ) : Prop where
  /-- `G_t` depends only on the class of `t` modulo `q`: the relators have one normal closure. -/
  class_only : ∀ s t : ℤ, s ≡ t [ZMOD q] → normalClosure (rels p q s) = normalClosure (rels p q t)
  /-- Part 1, normal form. -/
  normal_form : ∀ (t : ℤ) (g : Gt p q t), ∃ i j : ℕ, i < q ∧ j < p ∧ g = ga p q t ^ i * gb p q t ^ j
  /-- Part 1, the bound. -/
  order_le : ∀ t : ℤ, Finite (Gt p q t) ∧ Nat.card (Gt p q t) ≤ p * q
  /-- Part 2, the order; the normal forms are distinct. -/
  order : ∀ t : ℤ, t ^ p ≡ 1 [ZMOD q] → Nat.card (Gt p q t) = p * q ∧
    (∀ g : Gt p q t, ∃! z : Fin q × Fin p, ga p q t ^ (z.1 : ℕ) * gb p q t ^ (z.2 : ℕ) = g) ∧
    orderOf (ga p q t) = q ∧ orderOf (gb p q t) = p
  /-- Part 2, the group `G_1`. -/
  cyclic_one : IsCyclic (Gt p q 1)
  /-- Part 2, the other admissible `t`. -/
  nonabelian : ∀ t : ℤ, t ^ p ≡ 1 [ZMOD q] → ¬ t ≡ 1 [ZMOD q] →
    ¬ ∀ x y : Gt p q t, x * y = y * x
  /-- Part 3, sameness. -/
  same : ∀ s t : ℤ, orderOf (s : ZMod q) = p → orderOf (t : ZMod q) = p →
    Nonempty (Gt p q s ≃* Gt p q t)
  /-- Part 3, there is an exponent as in the explicit form. -/
  exponent : ∀ s t : ℤ, orderOf (s : ZMod q) = p → orderOf (t : ZMod q) = p →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ s ≡ t ^ k [ZMOD q]
  /-- Part 3, the explicit isomorphism. -/
  same_explicit : ∀ s t : ℤ, orderOf (s : ZMod q) = p → orderOf (t : ZMod q) = p →
    ∀ k : ℕ, 1 ≤ k → k ≤ p - 1 → s ≡ t ^ k [ZMOD q] →
    ∃ e : Gt p q s ≃* Gt p q t, e (ga p q s) = ga p q t ∧ e (gb p q s) = gb p q t ^ k
  /-- Part 4, completeness. -/
  complete : ∀ (G : Type u) [Group G], Nat.card G = p * q → (¬ ∀ x y : G, x * y = y * x) →
    p ∣ q - 1 ∧ ∀ t : ℤ, orderOf (t : ZMod q) = p → Nonempty (G ≃* Gt p q t)
  /-- Part 4, the explicit isomorphism. -/
  complete_explicit : ∀ (G : Type u) [Group G], Nat.card G = p * q →
    (¬ ∀ x y : G, x * y = y * x) → ∀ a b : G, orderOf a = q → orderOf b = p →
    ∀ s : ℤ, b * a * b⁻¹ = a ^ s →
    ∃ e : Gt p q s ≃* G, e (ga p q s) = a ∧ e (gb p q s) = b

variable {p q : ℕ}

/-! ### Relations and von Dyck's theorem -/

theorem ga_pow (t : ℤ) : ga p q t ^ q = 1 :=
  (QuotientGroup.eq_one_iff (N := normalClosure (rels p q t)) (FreeGroup.of false ^ q)).mpr
    (subset_normalClosure (by simp [rels]))

theorem gb_pow (t : ℤ) : gb p q t ^ p = 1 :=
  (QuotientGroup.eq_one_iff (N := normalClosure (rels p q t)) (FreeGroup.of true ^ p)).mpr
    (subset_normalClosure (by simp [rels]))

theorem conj_rel (t : ℤ) : gb p q t * ga p q t * (gb p q t)⁻¹ = ga p q t ^ t :=
  mul_inv_eq_one.mp ((QuotientGroup.eq_one_iff (N := normalClosure (rels p q t))
    (FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
      (FreeGroup.of false ^ t)⁻¹)).mpr (subset_normalClosure (by simp [rels])))

theorem von_dyck {H : Type*} [Group H] {t : ℤ} {x y : H} (hx : x ^ q = 1) (hy : y ^ p = 1)
    (h : y * x * y⁻¹ = x ^ t) :
    ∃ f : Gt p q t →* H, f (ga p q t) = x ∧ f (gb p q t) = y := by
  have hr : ∀ r ∈ rels p q t, FreeGroup.lift (fun c : Bool => cond c y x) r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa using hx
    · simpa using hy
    · simp [h]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩

theorem closure_gens (t : ℤ) : closure {ga p q t, gb p q t} = ⊤ := by
  rw [← PresentedGroup.closure_range_of]
  congr 1
  ext x
  simp [ga, gb]

/-- Exponents of an element with `x ^ n = 1` matter only modulo `n`. -/
theorem zpow_class {H : Type*} [Group H] {x : H} {n : ℕ} (hx : x ^ n = 1) {i j : ℤ}
    (h : i ≡ j [ZMOD n]) : x ^ i = x ^ j :=
  zpow_eq_zpow_iff_modEq.mpr (h.of_dvd (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hx)))

/-- An integer power of an element with `x ^ q = 1` is a natural power with the same residue. -/
theorem zpow_as_pow {H : Type*} [Group H] {x : H} (hq : 0 < q) (hx : x ^ q = 1) (t : ℤ) :
    ∃ n : ℕ, x ^ t = x ^ n ∧ (n : ZMod q) = (t : ZMod q) := by
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have e := Int.toNat_of_nonneg (Int.emod_nonneg t hq0.ne')
  refine ⟨(t % q).toNat, ?_, ?_⟩
  · rw [← zpow_natCast, e]
    exact zpow_class hx (Int.mod_modEq _ _).symm
  · rw [← Int.cast_natCast, e, ZMod.intCast_eq_intCast_iff]
    exact Int.mod_modEq _ _

/-- The normal closure contains the relators for each exponent in the class. -/
theorem closure_le_of_class {s t : ℤ} (h : s ≡ t [ZMOD q]) :
    normalClosure (rels p q s) ≤ normalClosure (rels p q t) := by
  refine normalClosure_le_normal ?_
  rintro r (rfl | rfl | rfl)
  · exact subset_normalClosure (by simp [rels])
  · exact subset_normalClosure (by simp [rels])
  · refine (QuotientGroup.eq_one_iff (N := normalClosure (rels p q t)) _).mp ?_
    change gb p q t * ga p q t * (gb p q t)⁻¹ * (ga p q t ^ s)⁻¹ = 1
    rw [conj_rel, zpow_class (ga_pow t) h, mul_inv_cancel]

/-! ### Part 1: the normal form -/

/-- The products `a ^ i * b ^ j` are stable under left multiplication by `a`, `b` and their
inverses, so they are all elements. -/
theorem normal_form (hp : p.Prime) (hq : q.Prime) (t : ℤ) (g : Gt p q t) :
    ∃ i j : ℕ, i < q ∧ j < p ∧ g = ga p q t ^ i * gb p q t ^ j := by
  have step (n : ℕ) (i : ℤ) (j : ℕ) : gb p q t ^ n * (ga p q t ^ i * gb p q t ^ j) =
      ga p q t ^ (i * t ^ n) * gb p q t ^ (n + j) := by
    rw [← OrderPQ.conjugate_powers (conj_rel t) i n, pow_add]
    group
  have inv : (gb p q t)⁻¹ = gb p q t ^ (p - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le, gb_pow]
  have all : ∃ (i : ℤ) (j : ℕ), g = ga p q t ^ i * gb p q t ^ j := by
    have hg : g ∈ closure {ga p q t, gb p q t} := closure_gens (p := p) (q := q) t ▸ mem_top g
    induction hg using closure_induction_left with
    | one => exact ⟨0, 0, by simp⟩
    | mul_left x hx y _ ih =>
      obtain ⟨i, j, rfl⟩ := ih
      rcases hx with rfl | rfl
      · exact ⟨1 + i, j, by rw [zpow_add, zpow_one, mul_assoc]⟩
      · exact ⟨_, _, by rw [← step 1 i j, pow_one]⟩
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨i, j, rfl⟩ := ih
      rcases hx with rfl | rfl
      · exact ⟨-1 + i, j, by rw [zpow_add, zpow_neg_one, mul_assoc]⟩
      · exact ⟨_, _, by rw [← step (p - 1) i j, inv]⟩
  obtain ⟨i, j, rfl⟩ := all
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have e0 := Int.emod_nonneg i hq0.ne'
  have e1 := Int.emod_lt_of_pos i hq0
  refine ⟨(i % q).toNat, j % p, by omega, Nat.mod_lt _ hp.pos, ?_⟩
  congr 1
  · rw [← zpow_natCast, Int.toNat_of_nonneg e0]
    exact zpow_class (ga_pow t) (Int.mod_modEq _ _).symm
  · rw [← Nat.mod_add_div j p]
    simp [pow_add, pow_mul, gb_pow]

/-- The map from the `pq` pairs of exponents to the normal forms. -/
def nf {H : Type*} [Group H] (p q : ℕ) (a b : H) (z : Fin q × Fin p) : H :=
  a ^ (z.1 : ℕ) * b ^ (z.2 : ℕ)

theorem nf_surjective (hp : p.Prime) (hq : q.Prime) (t : ℤ) :
    Function.Surjective (nf p q (ga p q t) (gb p q t)) := by
  intro g
  obtain ⟨i, j, hi, hj, rfl⟩ := normal_form hp hq t g
  exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩

theorem card_pairs : Nat.card (Fin q × Fin p) = p * q := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]

theorem order_le (hp : p.Prime) (hq : q.Prime) (t : ℤ) :
    Finite (Gt p q t) ∧ Nat.card (Gt p q t) ≤ p * q := by
  have h := nf_surjective hp hq t
  exact ⟨Finite.of_surjective _ h, card_pairs (p := p) (q := q) ▸
    Nat.card_le_card_of_surjective _ h⟩

/-- Part 2 follows once the normal forms are known to be distinct. -/
theorem order_of_injective (hp : p.Prime) (hq : q.Prime) (t : ℤ)
    (h : Function.Injective (nf p q (ga p q t) (gb p q t))) :
    Nat.card (Gt p q t) = p * q ∧
    (∀ g : Gt p q t, ∃! z : Fin q × Fin p, ga p q t ^ (z.1 : ℕ) * gb p q t ^ (z.2 : ℕ) = g) ∧
    orderOf (ga p q t) = q ∧ orderOf (gb p q t) = p := by
  have b : Function.Bijective (nf p q (ga p q t) (gb p q t)) := ⟨h, nf_surjective hp hq t⟩
  have c : Nat.card (Gt p q t) = p * q := by
    rw [← Nat.card_congr (Equiv.ofBijective _ b), card_pairs]
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨c, b.existsUnique, orderOf_eq_prime (ga_pow t) fun e => ?_,
    orderOf_eq_prime (gb_pow t) fun e => ?_⟩
  · have := @h (⟨1, hq.one_lt⟩, ⟨0, hp.pos⟩) (⟨0, hq.pos⟩, ⟨0, hp.pos⟩) (by simp [nf, e])
    simp at this
  · have := @h (⟨0, hq.pos⟩, ⟨1, hp.one_lt⟩) (⟨0, hq.pos⟩, ⟨0, hp.pos⟩) (by simp [nf, e])
    simp at this

/-- A homomorphism that separates the normal forms shows that they are distinct. -/
theorem nf_injective_of_hom {H : Type*} [Group H] {t : ℤ} (f : Gt p q t →* H)
    (h : Function.Injective (nf p q (f (ga p q t)) (f (gb p q t)))) :
    Function.Injective (nf p q (ga p q t) (gb p q t)) := by
  intro z w e
  apply h
  have := congrArg f e
  simpa [nf] using this

theorem nonabelian_of {t : ℤ} (ha : orderOf (ga p q t) = q)
    (ht : ¬ t ≡ 1 [ZMOD q]) : ¬ ∀ x y : Gt p q t, x * y = y * x := by
  intro h
  have e := conj_rel (p := p) (q := q) t
  rw [h, inv_mul_cancel_left] at e
  have e : ga p q t ^ t = ga p q t ^ (1 : ℤ) := by rw [zpow_one]; exact e.symm
  rw [zpow_eq_zpow_iff_modEq, ha] at e
  exact ht e

/-! ### Residues of order `p` -/

theorem pow_class_iff {t : ℤ} {n : ℕ} : t ^ n ≡ 1 [ZMOD q] ↔ (t : ZMod q) ^ n = 1 := by
  rw [← ZMod.intCast_eq_intCast_iff]; simp

theorem class_iff_one {t : ℤ} : t ≡ 1 [ZMOD q] ↔ (t : ZMod q) = 1 := by
  rw [← ZMod.intCast_eq_intCast_iff]; simp

/-- Every `p`-th root of one is a power of a given residue of order `p`. -/
theorem root_is_power (hp : p.Prime) (hq : q.Prime) {c u : ZMod q} (hu : orderOf u = p)
    (hc : c ^ p = 1) : ∃ k < p, u ^ k = c := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have h : IsPrimitiveRoot u p := hu ▸ IsPrimitiveRoot.orderOf u
  exact h.eq_pow_of_pow_eq_one hc

theorem exponent (hp : p.Prime) (hq : q.Prime) (s t : ℤ) (hs : orderOf (s : ZMod q) = p)
    (ht : orderOf (t : ZMod q) = p) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ p - 1 ∧ s ≡ t ^ k [ZMOD q] := by
  obtain ⟨k, hk, e⟩ := root_is_power hp hq ht (c := (s : ZMod q)) (hs ▸ pow_orderOf_eq_one _)
  refine ⟨k, Nat.one_le_iff_ne_zero.mpr ?_, by omega, ?_⟩
  · rintro rfl
    rw [pow_zero] at e
    rw [← e, orderOf_one] at hs
    exact hp.one_lt.ne hs
  · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, e]

theorem ne_zero_of_order (hp : p.Prime) (hq : q.Prime) {u : ZMod q} (hu : orderOf u = p) :
    u ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rintro rfl
  have := pow_orderOf_eq_one (0 : ZMod q)
  rw [hu, zero_pow hp.ne_zero] at this
  exact zero_ne_one this

/-- The exponent `s` in a non-abelian group of order `pq` has order `p` modulo `q`, so `p` divides
`q - 1`. -/
theorem order_of_exponent (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {G : Type*} [Group G]
    (hG : Nat.card G = p * q) (hn : ¬ ∀ x y : G, x * y = y * x) {a b : G} (ha : orderOf a = q)
    (hb : orderOf b = p) {s : ℤ} (h : b * a * b⁻¹ = a ^ s) :
    orderOf (s : ZMod q) = p ∧ p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨⟨r, ⟨⟨r1, r2⟩, hr⟩, _⟩, R⟩ := OrderPQ.relation hp hq hpq hG ha hb
  have o := (R r r1 r2 hr).2.2.2.1.mp hn
  have e : a ^ s = a ^ (r : ℤ) := by rw [← h, hr, zpow_natCast]
  rw [zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast] at e
  rw [e]
  exact ⟨o, o ▸ ZMod.orderOf_dvd_card_sub_one (ne_zero_of_order hp hq o)⟩

/-! ### Proof A: an action on the normal forms, and a new generator -/

/-- `A (i, j) = (i + 1, j)`. -/
def permA (p q : ℕ) : Equiv.Perm (ZMod q × ZMod p) :=
  (Equiv.addRight 1).prodCongr (Equiv.refl _)

/-- `B (i, j) = (t * i, j + 1)`. -/
def permB (p q : ℕ) [Fact q.Prime] (u : ZMod q) (hu : u ≠ 0) : Equiv.Perm (ZMod q × ZMod p) :=
  (Equiv.mulLeft₀ u hu).prodCongr (Equiv.addRight 1)

theorem permA_pow (n : ℕ) (x : ZMod q × ZMod p) : (permA p q ^ n) x = (x.1 + n, x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [permA, add_assoc]

theorem permB_pow [Fact q.Prime] (u : ZMod q) (hu : u ≠ 0) (n : ℕ) (x : ZMod q × ZMod p) :
    (permB p q u hu ^ n) x = (u ^ n * x.1, x.2 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [permB, add_assoc, pow_succ', mul_assoc]

/-- The normal forms are sent to permutations that move `(0, 0)` to different places. -/
theorem distinct_by_action (hp : p.Prime) (hq : q.Prime) {t : ℤ} (ht : t ^ p ≡ 1 [ZMOD q]) :
    Function.Injective (nf p q (ga p q t) (gb p q t)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hu : (t : ZMod q) ^ p = 1 := pow_class_iff.mp ht
  have hu0 : (t : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hu
    exact zero_ne_one hu
  have hA : permA p q ^ q = 1 := by
    ext x : 1
    rw [permA_pow]
    simp
  have hB : permB p q (t : ZMod q) hu0 ^ p = 1 := by
    ext x : 1
    rw [permB_pow, hu]
    simp
  have hR : permB p q (t : ZMod q) hu0 * permA p q * (permB p q (t : ZMod q) hu0)⁻¹ =
      permA p q ^ t := by
    obtain ⟨n, e, c⟩ := zpow_as_pow hq.pos hA t
    rw [mul_inv_eq_iff_eq_mul, e]
    ext x : 1
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, permA_pow, c]
    exact Prod.ext (by change (t : ZMod q) * (x.1 + 1) = t * x.1 + t; ring) rfl
  obtain ⟨ρ, ha, hb⟩ := von_dyck hA hB hR
  apply nf_injective_of_hom ρ
  rw [ha, hb]
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h0 := congrArg (fun s : Equiv.Perm (ZMod q × ZMod p) => s (0, 0)) h
  simp only [nf, Equiv.Perm.mul_apply, permA_pow, permB_pow, mul_zero, zero_add,
    Prod.mk.injEq] at h0
  have e1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h0.1).eq_of_lt_of_lt i.2 i'.2
  have e2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h0.2).eq_of_lt_of_lt j.2 j'.2
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

/-- Replace the generator `b` by `b ^ k`. -/
theorem same_by_new_generator (hp : p.Prime) (hq : q.Prime) (s t : ℤ)
    (hs : orderOf (s : ZMod q) = p) (ht : orderOf (t : ZMod q) = p) (k : ℕ) (hk : 1 ≤ k)
    (hk' : k ≤ p - 1) (h : s ≡ t ^ k [ZMOD q]) :
    ∃ e : Gt p q s ≃* Gt p q t, e (ga p q s) = ga p q t ∧ e (gb p q s) = gb p q t ^ k := by
  have r2 : (gb p q t ^ k) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, gb_pow, one_pow]
  have r3 : gb p q t ^ k * ga p q t * (gb p q t ^ k)⁻¹ = ga p q t ^ s := by
    have := OrderPQ.conjugate_powers (conj_rel (p := p) (q := q) t) 1 k
    rw [zpow_one, one_mul] at this
    rw [this, zpow_class (ga_pow t) h]
  obtain ⟨ψ, ha, hb⟩ := von_dyck (ga_pow t) r2 r3
  have surj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gens, closure_le]
    have hbk : gb p q t ^ k ∈ ψ.range := ⟨_, hb⟩
    obtain ⟨l, hl⟩ := Nat.exists_mul_mod_eq_one_of_coprime (n := k) (k := p)
      ((hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hk (by have := hp.pos; omega))).symm) hp.one_lt
    rintro x (rfl | rfl)
    · exact ⟨_, ha⟩
    · have e : (gb p q t ^ k) ^ l = gb p q t := by
        rw [← pow_mul, ← Nat.mod_add_div (k * l) p, hl.2, pow_add, pow_mul, gb_pow, one_pow,
          mul_one, pow_one]
      rw [← e]
      exact pow_mem hbk l
  have cs := (order_of_injective hp hq s
    (distinct_by_action hp hq (pow_class_iff.mpr (hs ▸ pow_orderOf_eq_one _)))).1
  have ct := (order_of_injective hp hq t
    (distinct_by_action hp hq (pow_class_iff.mpr (ht ▸ pow_orderOf_eq_one _)))).1
  have := (order_le hp hq s).1
  exact ⟨MulEquiv.ofBijective ψ (surj.bijective_of_nat_card_le (cs.trans ct.symm).le), ha, hb⟩

/-- Map the presented group onto the given one and compare orders. -/
theorem complete_by_order (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {G : Type*} [Group G]
    (hG : Nat.card G = p * q) {a b : G} (ha : orderOf a = q) (hb : orderOf b = p) {s : ℤ}
    (h : b * a * b⁻¹ = a ^ s) :
    ∃ e : Gt p q s ≃* G, e (ga p q s) = a ∧ e (gb p q s) = b := by
  obtain ⟨π, h1, h2⟩ := von_dyck (ha ▸ pow_orderOf_eq_one a) (hb ▸ pow_orderOf_eq_one b) h
  have surj : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← OrderPQ.generate hp hq hpq hG ha hb, closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
  have := (order_le hp hq s).1
  exact ⟨MulEquiv.ofBijective π (surj.bijective_of_nat_card_le (hG ▸ (order_le hp hq s).2)),
    h1, h2⟩

/-- In a group of order `pq` the exponent `s` exists. -/
theorem some_exponent (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {G : Type*} [Group G]
    (hG : Nat.card G = p * q) :
    ∃ (a b : G) (s : ℤ), orderOf a = q ∧ orderOf b = p ∧ b * a * b⁻¹ = a ^ s := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := OrderPQ.cauchy hp hq hG
  obtain ⟨⟨r, ⟨_, hr⟩, _⟩, _⟩ := OrderPQ.relation hp hq hpq hG ha hb
  exact ⟨a, b, r, ha, hb, by rw [hr, zpow_natCast]⟩

/-- Proof A: normal forms, an action on them, and a new generator.
Atom: `grp.sylow.order-pq-presentation.proof-normal-forms-and-a-new-generator`. -/
theorem by_normal_forms (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Presented.{u} p q := by
  have ord (t : ℤ) (ht : t ^ p ≡ 1 [ZMOD q]) :=
    order_of_injective hp hq t (distinct_by_action hp hq ht)
  exact {
    class_only := fun s t h => le_antisymm (closure_le_of_class h) (closure_le_of_class h.symm)
    normal_form := normal_form hp hq
    order_le := order_le hp hq
    order := ord
    cyclic_one := by
      obtain ⟨c, _, ha, hb⟩ := ord 1 (by rw [one_pow])
      have e := conj_rel (p := p) (q := q) 1
      rw [zpow_one, mul_inv_eq_iff_eq_mul] at e
      exact OrderPQ.cyclic_of_commute hp hq hpq c ha hb e.symm
    nonabelian := fun t ht h1 => nonabelian_of (ord t ht).2.2.1 h1
    same := fun s t hs ht => by
      obtain ⟨k, h1, h2, h3⟩ := exponent hp hq s t hs ht
      obtain ⟨e, _⟩ := same_by_new_generator hp hq s t hs ht k h1 h2 h3
      exact ⟨e⟩
    exponent := exponent hp hq
    same_explicit := same_by_new_generator hp hq
    complete := fun G _ hG hn => by
      obtain ⟨a, b, s, ha, hb, h⟩ := some_exponent hp hq hpq hG
      obtain ⟨os, d⟩ := order_of_exponent hp hq hpq hG hn ha hb h
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨e, _⟩ := complete_by_order hp hq hpq hG ha hb h
      obtain ⟨k, h1, h2, h3⟩ := exponent hp hq s t os ht
      obtain ⟨e', _⟩ := same_by_new_generator hp hq s t os ht k h1 h2 h3
      exact ⟨e.symm.trans e'⟩
    complete_explicit := fun G _ hG _ a b ha hb s h => complete_by_order hp hq hpq hG ha hb h }

end Arche.Lessons.Catalogue.Sylow.OrderPQPresentation
