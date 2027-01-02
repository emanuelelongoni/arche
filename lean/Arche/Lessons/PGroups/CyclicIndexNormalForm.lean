import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Int.ModEq
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Groups of order `p^n` with a cyclic subgroup of index `p`: data, normal form, existence

A generator `x` of the cyclic subgroup and an element `y` outside it satisfy `y x y⁻¹ = x^r` and
`y^p = x^s`. The pair `(r, s)` determines the group, and every pair that satisfies two congruences
occurs, in a central quotient of a semidirect product.
-/

namespace Arche.Lessons.PGroups.CyclicIndexNormalForm

open Subgroup

/-- The two congruences modulo `N = p^(n-1)`. -/
def Admissible (p n : ℕ) (r s : ℤ) : Prop :=
  r ^ p ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] ∧ s * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)]

/-- `(x, y)` is a pair with data `(r, s)`; the order `p^n` of the group is a separate hypothesis. -/
structure IsPair (p n : ℕ) {G : Type*} [Group G] (x y : G) (r s : ℤ) : Prop where
  order : orderOf x = p ^ (n - 1)
  out : y ∉ zpowers x
  act : y * x * y⁻¹ = x ^ r
  pow : y ^ p = x ^ s

section Data
variable {G : Type*} [Group G] {p n : ℕ} {x y : G} {r s : ℤ}

/-- Powers of `x` agree exactly if the exponents agree modulo `N`. -/
theorem zpow_eq_iff (hx : orderOf x = p ^ (n - 1)) {a b : ℤ} :
    x ^ a = x ^ b ↔ a ≡ b [ZMOD (p : ℤ) ^ (n - 1)] := by
  rw [zpow_eq_zpow_iff_modEq, hx]; push_cast; rfl

theorem conj_zpow_of (act : y * x * y⁻¹ = x ^ r) (m : ℤ) : y * x ^ m * y⁻¹ = x ^ (r * m) := by
  rw [← _root_.conj_zpow, act, zpow_mul]

/-- Formula (1): `y^k x^m y^(-k) = x^(m r^k)`. -/
theorem pow_conj (act : y * x * y⁻¹ = x ^ r) (k : ℕ) (m : ℤ) :
    y ^ k * x ^ m * (y ^ k)⁻¹ = x ^ (m * r ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc y ^ (k + 1) * x ^ m * (y ^ (k + 1))⁻¹ = y * (y ^ k * x ^ m * (y ^ k)⁻¹) * y⁻¹ := by
          rw [pow_succ']; group
      _ = _ := by rw [ih, conj_zpow_of act]; congr 1; ring

theorem pow_mul_zpow (act : y * x * y⁻¹ = x ^ r) (k : ℕ) (m : ℤ) :
    y ^ k * x ^ m = x ^ (m * r ^ k) * y ^ k := by
  rw [← pow_conj act]; group

/-- The product of two normal forms, before the reduction of `b + d`. -/
theorem mul_rule (act : y * x * y⁻¹ = x ^ r) (a c : ℤ) (b d : ℕ) :
    x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c * r ^ b) * y ^ (b + d) := by
  calc x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ a * (y ^ b * x ^ c) * y ^ d := by group
    _ = _ := by rw [pow_mul_zpow act, zpow_add, pow_add]; group

variable [hp : Fact p.Prime]

omit [Group G] in
theorem pos_card (card : Nat.card G = p ^ n) : 0 < Nat.card G :=
  card ▸ pow_pos hp.out.pos n

theorem index_eq (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (hx : orderOf x = p ^ (n - 1)) :
    (zpowers x).index = p := by
  have h := (zpowers x).card_mul_index
  rw [Nat.card_zpowers, hx, card] at h
  have e : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ]; congr 1; omega
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) (h.trans e)

/-- A subgroup of index `p` of a finite `p`-group is normal. -/
theorem normal (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (hx : orderOf x = p ^ (n - 1)) :
    (zpowers x).Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  refine normal_of_index_eq_minFac_card ?_
  rw [index_eq hn card hx, card, hp.out.pow_minFac (by omega)]

/-- `y^j` lies in `⟨x⟩` exactly if `p` divides `j`: the coset of `y` has order `p`. -/
theorem pow_mem_iff (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (hx : orderOf x = p ^ (n - 1))
    (out : y ∉ zpowers x) (j : ℕ) : y ^ j ∈ zpowers x ↔ p ∣ j := by
  have := normal hn card hx
  have idx := index_eq hn card hx
  have ord : orderOf (y : G ⧸ zpowers x) = p := by
    refine orderOf_eq_prime ?_ fun h => out ((QuotientGroup.eq_one_iff y).1 h)
    rw [← idx]; exact pow_card_eq_one'
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← orderOf_dvd_iff_pow_eq_one, ord]

/-- Part 1: the data exist. -/
theorem exists_data (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (hx : orderOf x = p ^ (n - 1))
    (out : y ∉ zpowers x) : ∃ r s, IsPair p n x y r s := by
  obtain ⟨r, hr⟩ := mem_zpowers_iff.1 ((normal hn card hx).conj_mem x (mem_zpowers x) y)
  obtain ⟨s, hs⟩ := mem_zpowers_iff.1 ((pow_mem_iff hn card hx out p).2 dvd_rfl)
  exact ⟨r, s, hx, out, hr.symm, hs.symm⟩

omit hp in
/-- Part 1: the two congruences. -/
theorem admissible (h : IsPair p n x y r s) : Admissible p n r s := by
  constructor
  · -- `y^p` lies in `⟨x⟩`, so it commutes with `x`
    have e := pow_conj h.act p 1
    rw [h.pow, one_mul] at e
    rw [← zpow_eq_iff h.order, ← e]; group
  · -- `y` commutes with `y^p = x^s`
    have e := conj_zpow_of h.act s
    rw [← h.pow, (Commute.self_pow y p).eq, mul_inv_cancel_right, h.pow, zpow_eq_iff h.order] at e
    have := e.symm.sub_right s
    rwa [sub_self, show r * s - s = s * (r - 1) by ring] at this

omit hp in
theorem unique_data (h : IsPair p n x y r s) {r' s' : ℤ} (h' : IsPair p n x y r' s') :
    r' ≡ r [ZMOD (p : ℤ) ^ (n - 1)] ∧ s' ≡ s [ZMOD (p : ℤ) ^ (n - 1)] :=
  ⟨(zpow_eq_iff h.order).1 (h'.act.symm.trans h.act),
    (zpow_eq_iff h.order).1 (h'.pow.symm.trans h.pow)⟩

/-! ### Part 2 -/

/-- The normal forms with reduced exponents run through the group once. -/
theorem normalForm_bijective (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s) :
    Function.Bijective fun ab : Fin (p ^ (n - 1)) × Fin p => x ^ (ab.1 : ℕ) * y ^ (ab.2 : ℕ) := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  have mem_iff := pow_mem_iff hn card h.order h.out
  -- different `b` give different cosets
  have key (a a' : ℕ) (b b' : ℕ) (hb' : b' < p) (le : b ≤ b')
      (e : x ^ a * y ^ b = x ^ a' * y ^ b') : b = b' := by
    have m : y ^ (b' - b) ∈ zpowers x := by
      have : y ^ (b' - b) = (x ^ a')⁻¹ * x ^ a := by
        rw [pow_sub _ le]
        calc y ^ b' * (y ^ b)⁻¹ = (x ^ a')⁻¹ * (x ^ a' * y ^ b') * (y ^ b)⁻¹ := by group
          _ = _ := by rw [← e]; group
      rw [this]
      exact mul_mem (inv_mem (pow_mem (mem_zpowers x) _)) (pow_mem (mem_zpowers x) _)
    have := Nat.eq_zero_of_dvd_of_lt ((mem_iff _).1 m) (by omega)
    omega
  have inj : Function.Injective
      fun ab : Fin (p ^ (n - 1)) × Fin p => x ^ (ab.1 : ℕ) * y ^ (ab.2 : ℕ) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have hb : b = b' := Fin.ext <| by
      rcases le_total (b : ℕ) b' with le | le
      · exact key _ _ _ _ b'.2 le e
      · exact (key _ _ _ _ b.2 le e.symm).symm
    subst hb
    have e := mul_right_cancel e
    refine Prod.ext (Fin.ext ?_) rfl
    exact pow_injOn_Iio_orderOf (by simp [h.order]) (by simp [h.order]) e
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
  rw [card, Nat.card_prod, Nat.card_fin, Nat.card_fin, ← pow_succ]; congr 1; omega

omit hp in
theorem zpow_emod (hx : orderOf x = p ^ (n - 1)) (a : ℤ) : x ^ (a % (p : ℤ) ^ (n - 1)) = x ^ a :=
  (zpow_eq_iff hx).2 (Int.mod_modEq _ _)

/-- Part 2: every element is `x^a y^b` for one `a` in `[0, N)` and one `b` in `[0, p)`. -/
theorem existsUnique_form (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s)
    (g : G) : ∃! ab : ℕ × ℕ, ab.1 < p ^ (n - 1) ∧ ab.2 < p ∧ g = x ^ ab.1 * y ^ ab.2 := by
  obtain ⟨⟨a, b⟩, hab, uniq⟩ := (normalForm_bijective hn card h).existsUnique g
  refine ⟨(a, b), ⟨a.2, b.2, hab.symm⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha, hb, e⟩
  have := uniq (⟨a', ha⟩, ⟨b', hb⟩) e.symm
  rw [Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff] at this
  exact Prod.ext this.1 this.2

/-- Every element is `x^a y^b` with `b < p`. -/
theorem exists_form (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s)
    (g : G) : ∃ (a : ℤ) (b : ℕ), b < p ∧ g = x ^ a * y ^ b := by
  obtain ⟨⟨a, b⟩, ⟨-, hb, e⟩, -⟩ := existsUnique_form hn card h g
  exact ⟨a, b, hb, by simpa using e⟩

omit hp in
/-- Part 2: the carry `y^(b+d) = x^s y^(b+d-p)`. -/
theorem carry (h : IsPair p n x y r s) {k : ℕ} (hk : p ≤ k) : y ^ k = x ^ s * y ^ (k - p) := by
  rw [← h.pow, ← pow_add]; congr 1; omega

end Data

/-! ### Part 3 -/

/-- Part 3: groups with the same data are isomorphic, by `x₁^a y₁^b ↦ x₂^a y₂^b`. -/
theorem exists_iso {G₁ G₂ : Type*} [Group G₁] [Group G₂] {p n : ℕ} [hp : Fact p.Prime]
    (hn : 1 ≤ n) (card₁ : Nat.card G₁ = p ^ n) (card₂ : Nat.card G₂ = p ^ n) {x₁ y₁ : G₁}
    {x₂ y₂ : G₂} {r₁ s₁ r₂ s₂ : ℤ} (h₁ : IsPair p n x₁ y₁ r₁ s₁) (h₂ : IsPair p n x₂ y₂ r₂ s₂)
    (hr : r₁ ≡ r₂ [ZMOD (p : ℤ) ^ (n - 1)]) (hs : s₁ ≡ s₂ [ZMOD (p : ℤ) ^ (n - 1)]) :
    ∃ e : G₁ ≃* G₂, ∀ a b : ℤ, e (x₁ ^ a * y₁ ^ b) = x₂ ^ a * y₂ ^ b := by
  -- we may use the data of the second group for both
  have h₁ : IsPair p n x₁ y₁ r₂ s₂ :=
    ⟨h₁.order, h₁.out, h₁.act.trans ((zpow_eq_iff h₁.order).2 hr),
      h₁.pow.trans ((zpow_eq_iff h₁.order).2 hs)⟩
  let f := (Equiv.ofBijective _ (normalForm_bijective hn card₁ h₁)).symm.trans
    (Equiv.ofBijective _ (normalForm_bijective hn card₂ h₂))
  have base (a : ℤ) (b : ℕ) (hb : b < p) : f (x₁ ^ a * y₁ ^ b) = x₂ ^ a * y₂ ^ b := by
    have posN : (0 : ℤ) < (p : ℤ) ^ (n - 1) := pow_pos (by exact_mod_cast hp.out.pos) _
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a posN.ne')
    have lt : m < p ^ (n - 1) := by
      have := Int.emod_lt_of_pos a posN
      rw [hm] at this; exact_mod_cast this
    have e₁ : x₁ ^ a = x₁ ^ m := by rw [← zpow_emod h₁.order, hm, zpow_natCast]
    have e₂ : x₂ ^ a = x₂ ^ m := by rw [← zpow_emod h₂.order, hm, zpow_natCast]
    rw [e₁, e₂]
    have : (Equiv.ofBijective _ (normalForm_bijective hn card₁ h₁)).symm (x₁ ^ m * y₁ ^ b) =
        (⟨m, lt⟩, ⟨b, hb⟩) := by
      rw [Equiv.symm_apply_eq]; rfl
    change Equiv.ofBijective _ (normalForm_bijective hn card₂ h₂) _ = _
    exact congrArg (Equiv.ofBijective _ (normalForm_bijective hn card₂ h₂)) this
  have base' (a : ℤ) (b : ℕ) (hb : b < p + p) : f (x₁ ^ a * y₁ ^ b) = x₂ ^ a * y₂ ^ b := by
    by_cases lt : b < p
    · exact base a b lt
    · rw [carry h₁ (not_lt.1 lt), carry h₂ (not_lt.1 lt), ← mul_assoc, ← mul_assoc, ← zpow_add,
        ← zpow_add]
      exact base _ _ (by omega)
  let e : G₁ ≃* G₂ :=
    { f with
      map_mul' := fun u w => by
        obtain ⟨a, b, hb, rfl⟩ := exists_form hn card₁ h₁ u
        obtain ⟨c, d, hd, rfl⟩ := exists_form hn card₁ h₁ w
        change f _ = f _ * f _
        rw [mul_rule h₁.act, base' _ _ (by omega), base a b hb, base c d hd, mul_rule h₂.act] }
  have ex : e x₁ = x₂ := by
    change f x₁ = x₂
    simpa using base 1 0 hp.out.pos
  have ey : e y₁ = y₂ := by
    change f y₁ = y₂
    simpa using base 0 1 hp.out.one_lt
  exact ⟨e, fun a b => by rw [map_mul, map_zpow, map_zpow, ex, ey]⟩

/-! ### Part 5 -/

section Powers
variable {G : Type*} [Group G] {p n : ℕ} {x y : G} {r s : ℤ}

/-- Part 5: the powers of `x^c y^b`. -/
theorem form_pow (act : y * x * y⁻¹ = x ^ r) (c : ℤ) (b j : ℕ) :
    (x ^ c * y ^ b) ^ j = x ^ (c * ∑ i ∈ Finset.range j, (r ^ b) ^ i) * y ^ (b * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ih, mul_rule act, Finset.sum_range_succ', Finset.sum_congr rfl
      (fun i _ => pow_succ (r ^ b) i), ← Finset.sum_mul]
    congr 2
    · ring
    · ring

/-- Part 5: `y` replaced by `x^c y`. -/
theorem shift (h : IsPair p n x y r s) (c : ℤ) :
    IsPair p n x (x ^ c * y) r (c * ∑ i ∈ Finset.range p, r ^ i + s) where
  order := h.order
  out m := h.out <| by
    have := mul_mem (zpow_mem (mem_zpowers x) (-c)) m
    rwa [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this
  act := by
    calc x ^ c * y * x * (x ^ c * y)⁻¹ = x ^ c * (y * x * y⁻¹) * (x ^ c)⁻¹ := by group
      _ = x ^ r := by rw [h.act]; group
  pow := by
    have := form_pow h.act c 1 p
    rw [pow_one, pow_one, one_mul] at this
    rw [this, h.pow, zpow_add]

/-- Part 5: `y` replaced by `y^j`. -/
theorem power [Fact p.Prime] (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s)
    {j : ℕ} (hj : ¬ p ∣ j) : IsPair p n x (y ^ j) (r ^ j) (j * s) where
  order := h.order
  out m := hj ((pow_mem_iff hn card h.order h.out j).1 m)
  act := by simpa using pow_conj h.act j 1
  pow := by rw [← pow_mul, mul_comm j, pow_mul, h.pow, ← zpow_natCast, ← zpow_mul, mul_comm s]

/-! ### Part 6 -/

variable [hp : Fact p.Prime]

theorem closure_pair (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s) :
    closure {x, y} = ⊤ := by
  refine (eq_top_iff' _).2 fun g => ?_
  obtain ⟨a, b, -, rfl⟩ := exists_form hn card h g
  exact mul_mem (zpow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)

/-- Part 6: for `r ≡ 1` the group is abelian. -/
theorem comm_of (hn : 1 ≤ n) (card : Nat.card G = p ^ n) (h : IsPair p n x y r s)
    (hr : r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) (g k : G) : g * k = k * g := by
  have e : y * x = x * y := by
    have := h.act.trans ((zpow_eq_iff h.order).2 hr)
    rwa [zpow_one, mul_inv_eq_iff_eq_mul] at this
  obtain ⟨a, b, -, rfl⟩ := exists_form hn card h g
  obtain ⟨c, d, -, rfl⟩ := exists_form hn card h k
  have cxy : Commute x y := e.symm
  have : Commute (x ^ a * y ^ b) (x ^ c * y ^ d) :=
    (((Commute.refl x).zpow_zpow a c).mul_right ((cxy.zpow_left a).pow_right d)).mul_left
      (((cxy.symm.zpow_right c).pow_left b).mul_right ((Commute.refl y).pow_pow b d))
  exact this

/-- Part 6: for `r ≢ 1` only the elements of `⟨x⟩` commute with `x`. -/
theorem mem_zpowers_of_commute (hn : 1 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y r s) (hr : ¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) {g : G}
    (hg : g * x = x * g) : g ∈ zpowers x := by
  obtain ⟨a, b, hb, rfl⟩ := exists_form hn card h g
  rcases Nat.eq_zero_or_pos b with rfl | pos
  · simp
  exfalso
  apply hr
  -- `r^b ≡ 1` and `r^p ≡ 1`, with `b` and `p` coprime
  have e : y ^ b * x ^ (1 : ℤ) * (y ^ b)⁻¹ = x ^ (1 : ℤ) := by
    rw [zpow_one]
    calc y ^ b * x * (y ^ b)⁻¹ = (x ^ a)⁻¹ * (x ^ a * y ^ b * x) * (y ^ b)⁻¹ := by group
      _ = x := by rw [hg]; group
  rw [pow_conj h.act, one_mul, zpow_eq_iff h.order] at e
  have rp := (admissible h).1
  have cast (z : ℤ) : z ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] ↔ (z : ZMod (p ^ (n - 1))) = 1 := by
    have := ZMod.intCast_eq_intCast_iff z 1 (p ^ (n - 1))
    push_cast at this
    exact this.symm
  rw [cast] at e rp ⊢
  push_cast at e rp
  have cop : Nat.Coprime b p :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2
      fun d => absurd (Nat.le_of_dvd pos d) (by omega)))
  have := orderOf_dvd_of_pow_eq_one e
  have := Nat.dvd_gcd this (orderOf_dvd_of_pow_eq_one rp)
  rw [cop, Nat.dvd_one, orderOf_eq_one_iff] at this
  exact this

/-- Part 6: the centre for `r ≢ 1`. -/
theorem mem_center_iff' (hn : 1 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y r s) (hr : ¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) (g : G) :
    g ∈ center G ↔ ∃ a : ℤ, a * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] ∧ g = x ^ a := by
  -- `x^a` commutes with `y` exactly if `a (r - 1) ≡ 0`
  have key (a : ℤ) : y * x ^ a = x ^ a * y ↔ a * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] := by
    rw [← mul_inv_eq_iff_eq_mul, conj_zpow_of h.act, zpow_eq_iff h.order, Int.modEq_iff_dvd,
      Int.modEq_iff_dvd, show a - r * a = 0 - a * (r - 1) by ring]
  constructor
  · intro hg
    obtain ⟨a, rfl⟩ := mem_zpowers_iff.1
      (mem_zpowers_of_commute hn card h hr (mem_center_iff.1 hg x).symm)
    exact ⟨a, (key a).1 (mem_center_iff.1 hg y), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine mem_center_iff.2 fun g => ?_
    have cy : Commute y (x ^ a) := (key a).2 ha
    obtain ⟨c, d, -, rfl⟩ := exists_form hn card h g
    exact (((Commute.refl x).zpow_zpow c a).mul_left (cy.pow_left d))

open scoped commutatorElement in
omit hp in
theorem commutator_eq (h : IsPair p n x y r s) : ⁅y, x⁆ = x ^ (r - 1) := by
  rw [commutatorElement_def, h.act, zpow_sub_one]

/-- Part 6: the derived subgroup is generated by `x^(r-1)`. -/
theorem commutator_eq_zpowers (hn : 1 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y r s) : commutator G = zpowers (x ^ (r - 1)) := by
  apply le_antisymm
  · -- `D = ⟨x^(r-1)⟩` is normal, and `G/D` is abelian
    have stable (z : G) (hz : z ∈ zpowers (x ^ (r - 1))) (g : G) :
        g * z * g⁻¹ ∈ zpowers (x ^ (r - 1)) := by
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hz
      obtain ⟨a, b, -, rfl⟩ := exists_form hn card h g
      refine mem_zpowers_iff.2 ⟨m * r ^ b, ?_⟩
      symm
      calc x ^ a * y ^ b * (x ^ (r - 1)) ^ m * (x ^ a * y ^ b)⁻¹
          = x ^ a * (y ^ b * x ^ ((r - 1) * m) * (y ^ b)⁻¹) * (x ^ a)⁻¹ := by
            rw [zpow_mul]; group
        _ = x ^ ((r - 1) * m * r ^ b) := by rw [pow_conj h.act]; group
        _ = _ := by rw [← zpow_mul]; congr 1; ring
    have nor : (zpowers (x ^ (r - 1))).Normal := ⟨stable⟩
    refine (Normal.quotient_commutative_iff_commutator_le).1 ⟨⟨fun u w => ?_⟩⟩
    induction u using QuotientGroup.induction_on with | H u =>
    induction w using QuotientGroup.induction_on with | H w =>
    obtain ⟨a, b, -, rfl⟩ := exists_form hn card h u
    obtain ⟨c, d, -, rfl⟩ := exists_form hn card h w
    have cxy : Commute (y : G ⧸ zpowers (x ^ (r - 1))) (x : G ⧸ zpowers (x ^ (r - 1))) := by
      have : ((y * x * y⁻¹ * x⁻¹ : G) : G ⧸ zpowers (x ^ (r - 1))) = 1 := by
        rw [QuotientGroup.eq_one_iff, h.act, ← zpow_sub_one]
        exact mem_zpowers _
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
      exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 this))
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_zpow]
    exact (((Commute.refl _).zpow_zpow a c).mul_right ((cxy.symm.zpow_left a).pow_right d)).mul_left
      (((cxy.zpow_right c).pow_left b).mul_right ((Commute.refl _).pow_pow b d))
  · rw [zpowers_le, ← commutator_eq h]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- Part 6: with `d = gcd (r - 1, N)` the centre has order `d` and the derived subgroup has order
`N / d`. -/
theorem card_center_mul (hn : 1 ≤ n) (card : Nat.card G = p ^ n)
    (h : IsPair p n x y r s) (hr : ¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) :
    Nat.card (center G) * Nat.card (commutator G) = p ^ (n - 1) := by
  have : Finite G := Nat.finite_of_card_ne_zero (pos_card card).ne'
  -- the solutions of `a (r - 1) ≡ 0` are the multiples of `N / d`, with `d = gcd (r - 1, N)`
  set N := p ^ (n - 1) with hN
  have posN : 0 < N := pow_pos hp.out.pos _
  set d := Int.gcd (r - 1) N with hd
  have dN : d ∣ N := by exact_mod_cast Int.gcd_dvd_right (r - 1) (N : ℤ)
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dN posN
  obtain ⟨m, hm⟩ := dN
  have mpos : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hm; omega
  have ordC : orderOf (x ^ (r - 1)) = m := by
    have e : (p ^ (n - 1)).gcd (r - 1).natAbs = d := by
      rw [Nat.gcd_comm, hd, Int.gcd, Int.natAbs_natCast]
    rw [orderOf_zpow, h.order, e, ← hN, hm, Nat.mul_div_cancel_left _ dpos]
  have cen : center G = zpowers (x ^ m) := by
    ext g
    rw [mem_center_iff' hn card h hr]
    have solve (a : ℤ) : a * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] ↔ (m : ℤ) ∣ a := by
      have e : x ^ (a * (r - 1)) = (x ^ (r - 1)) ^ a := by rw [mul_comm, zpow_mul]
      rw [← zpow_eq_iff h.order, e, zpow_zero, ← orderOf_dvd_iff_zpow_eq_one, ordC]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := (solve a).1 ha
      exact mem_zpowers_iff.2 ⟨c, by rw [zpow_mul, zpow_natCast]⟩
    · intro hg
      obtain ⟨c, rfl⟩ := mem_zpowers_iff.1 hg
      exact ⟨m * c, (solve _).2 ⟨c, rfl⟩, by rw [zpow_mul, zpow_natCast]⟩
  have ordZ : orderOf (x ^ m) = d := by
    rw [orderOf_pow_of_dvd mpos.ne' (by rw [h.order, ← hN, hm]; exact dvd_mul_left _ _), h.order,
      ← hN, hm, Nat.mul_div_cancel _ mpos]
  rw [cen, commutator_eq_zpowers hn card h, Nat.card_zpowers, Nat.card_zpowers, ordC, ordZ, hm]

end Powers

/-! ### Part 4: the construction -/

section Construction
variable {p n : ℕ} [hp : Fact p.Prime] {r s : ℤ}

omit hp in
theorem cast_pow (h : Admissible p n r s) : (r : ZMod (p ^ (n - 1))) ^ p = 1 := by
  have := (ZMod.intCast_eq_intCast_iff (r ^ p) 1 (p ^ (n - 1))).2 (by push_cast; exact h.1)
  push_cast at this; exact this

omit hp in
theorem cast_mul (h : Admissible p n r s) : (r : ZMod (p ^ (n - 1))) * s = s := by
  have := (ZMod.intCast_eq_intCast_iff (s * (r - 1)) 0 (p ^ (n - 1))).2 (by push_cast; exact h.2)
  push_cast at this
  linear_combination this

/-- The automorphism `a ↦ r a` of the cyclic group of order `N`. -/
def mulBy (h : Admissible p n r s) : MulAut (Multiplicative (ZMod (p ^ (n - 1)))) where
  toFun a := Multiplicative.ofAdd (r * a.toAdd)
  invFun a := Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) ^ (p - 1) * a.toAdd)
  left_inv a := by
    change Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) ^ (p - 1) * (r * a.toAdd)) = a
    rw [← mul_assoc, pow_sub_one_mul hp.out.ne_zero, cast_pow h, one_mul]; rfl
  right_inv a := by
    change Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) * (r ^ (p - 1) * a.toAdd)) = a
    rw [← mul_assoc, mul_pow_sub_one hp.out.ne_zero, cast_pow h, one_mul]; rfl
  map_mul' a b := by
    change Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) * (a.toAdd + b.toAdd)) = _
    rw [mul_add]; rfl

theorem mulBy_pow (h : Admissible p n r s) (k : ℕ) (a : Multiplicative (ZMod (p ^ (n - 1)))) :
    (mulBy h ^ k) a = Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) ^ k * a.toAdd) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih]
    change Multiplicative.ofAdd ((r : ZMod (p ^ (n - 1))) * (r ^ k * a.toAdd)) = _
    rw [← mul_assoc, pow_succ']

theorem mulBy_pow_eq_one (h : Admissible p n r s) : mulBy h ^ (p * p ^ (n - 1)) = 1 := by
  ext a
  rw [mulBy_pow, pow_mul, cast_pow h, one_pow, one_mul]; rfl

/-- The action `k ↦ (a ↦ r^k a)` of the cyclic group of order `pN` on that of order `N`. -/
def action (h : Admissible p n r s) :
    Multiplicative (ZMod (p * p ^ (n - 1))) →* MulAut (Multiplicative (ZMod (p ^ (n - 1)))) :=
  have : NeZero (p * p ^ (n - 1)) := ⟨(Nat.mul_pos hp.out.pos (pow_pos hp.out.pos _)).ne'⟩
  { toFun := fun k => mulBy h ^ k.toAdd.val
    map_one' := by simp
    map_mul' := fun a b => by
      rw [toAdd_mul, ZMod.val_add, ← pow_add]
      exact (pow_eq_pow_mod _ (mulBy_pow_eq_one h)).symm }

/-- The semidirect product `S`, in which the outer element still has order `pN`. -/
abbrev Big (h : Admissible p n r s) : Type :=
  Multiplicative (ZMod (p ^ (n - 1))) ⋊[action h] Multiplicative (ZMod (p * p ^ (n - 1)))

/-- `X = (1, 0)`. -/
def bigX (h : Admissible p n r s) : Big h := SemidirectProduct.inl (Multiplicative.ofAdd 1)

/-- `T = (0, 1)`. -/
def bigT (h : Admissible p n r s) : Big h := SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem ofAdd_one_zpow (M : ℕ) (a : ℤ) :
    (Multiplicative.ofAdd (1 : ZMod M)) ^ a = Multiplicative.ofAdd (a : ZMod M) := by
  rw [← ofAdd_zsmul]; simp

theorem bigX_zpow (h : Admissible p n r s) (a : ℤ) :
    bigX h ^ a = SemidirectProduct.inl (Multiplicative.ofAdd (a : ZMod (p ^ (n - 1)))) := by
  rw [bigX, ← map_zpow, ofAdd_one_zpow]

theorem bigT_zpow (h : Admissible p n r s) (k : ℤ) :
    bigT h ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod (p * p ^ (n - 1)))) := by
  rw [bigT, ← map_zpow, ofAdd_one_zpow]

/-- The element `X^a T^k` determines `a` modulo `N` and `k` modulo `pN`. -/
theorem big_form_eq (h : Admissible p n r s) {a c k l : ℤ}
    (e : bigX h ^ a * bigT h ^ k = bigX h ^ c * bigT h ^ l) :
    a ≡ c [ZMOD (p : ℤ) ^ (n - 1)] ∧ k ≡ l [ZMOD (p : ℤ) * p ^ (n - 1)] := by
  rw [bigX_zpow, bigX_zpow, bigT_zpow, bigT_zpow] at e
  have e1 := congrArg SemidirectProduct.left e
  have e2 := congrArg SemidirectProduct.right e
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.mul_right, SemidirectProduct.right_inl, SemidirectProduct.right_inr, one_mul,
    map_one, mul_one, EmbeddingLike.apply_eq_iff_eq] at e1 e2
  have e1 := (ZMod.intCast_eq_intCast_iff _ _ _).1 e1
  have e2 := (ZMod.intCast_eq_intCast_iff _ _ _).1 e2
  push_cast at e1 e2
  exact ⟨e1, e2⟩

theorem exists_big_form (h : Admissible p n r s) (g : Big h) :
    ∃ a k : ℤ, g = bigX h ^ a * bigT h ^ k := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective g.left.toAdd
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.right.toAdd
  refine ⟨a, k, ?_⟩
  rw [bigX_zpow, bigT_zpow, ha, hk]
  exact (SemidirectProduct.inl_left_mul_inr_right g).symm

theorem big_act (h : Admissible p n r s) : bigT h * bigX h * (bigT h)⁻¹ = bigX h ^ r := by
  have two : 1 < p * p ^ (n - 1) :=
    lt_of_lt_of_le hp.out.one_lt (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _))
  have : Fact (1 < p * p ^ (n - 1)) := ⟨two⟩
  rw [bigX_zpow, bigT, bigX, ← map_inv, ← SemidirectProduct.inl_aut]
  congr 1
  change (mulBy h ^ (1 : ZMod (p * p ^ (n - 1))).val) _ = _
  rw [ZMod.val_one, mulBy_pow]
  simp

/-- `W = X^(-s) T^p`. -/
def bigW (h : Admissible p n r s) : Big h := bigX h ^ (-s) * bigT h ^ (p : ℤ)

theorem bigX_comm (h : Admissible p n r s) : Commute (bigX h ^ (-s)) (bigT h) := by
  have e := conj_zpow_of (big_act h) (-s)
  have e' : bigX h ^ (r * -s) = bigX h ^ (-s) := by
    rw [bigX_zpow, bigX_zpow]
    congr 2
    push_cast
    linear_combination -cast_mul h
  rw [e', mul_inv_eq_iff_eq_mul] at e
  exact e.symm

theorem bigT_comm (h : Admissible p n r s) : Commute (bigT h ^ (p : ℤ)) (bigX h) := by
  have e := pow_conj (big_act h) p 1
  have e' : bigX h ^ (1 * r ^ p) = bigX h := by
    rw [bigX_zpow, bigX]
    congr 2
    push_cast
    rw [cast_pow h, one_mul]
  rw [e', zpow_one, mul_inv_eq_iff_eq_mul] at e
  rw [zpow_natCast]
  exact e

theorem bigW_central (h : Admissible p n r s) (g : Big h) : Commute (bigW h) g := by
  obtain ⟨a, k, rfl⟩ := exists_big_form h g
  have cX : Commute (bigW h) (bigX h) :=
    ((Commute.refl _).zpow_left _).mul_left (bigT_comm h)
  have cT : Commute (bigW h) (bigT h) :=
    (bigX_comm h).mul_left ((Commute.refl _).zpow_left _)
  exact (cX.zpow_right a).mul_right (cT.zpow_right k)

theorem bigW_zpow (h : Admissible p n r s) (k : ℤ) :
    bigW h ^ k = bigX h ^ (-s * k) * bigT h ^ (p * k) := by
  rw [bigW, ((bigX_comm h).zpow_right p).mul_zpow, zpow_mul, zpow_mul]

theorem orderOf_bigW (h : Admissible p n r s) : orderOf (bigW h) = p ^ (n - 1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [← Int.natCast_dvd_natCast, orderOf_dvd_iff_zpow_eq_one, bigW_zpow, bigX_zpow, bigT_zpow]
    push_cast
    rw [show (p : ZMod (p ^ (n - 1))) ^ (n - 1) = 0 by exact_mod_cast ZMod.natCast_self _,
      show (p : ZMod (p * p ^ (n - 1))) * p ^ (n - 1) = 0 by exact_mod_cast ZMod.natCast_self _]
    simp
  · have e : bigX h ^ (-s * (orderOf (bigW h) : ℤ)) * bigT h ^ (p * (orderOf (bigW h) : ℤ)) =
        bigX h ^ (0 : ℤ) * bigT h ^ (0 : ℤ) := by
      rw [← bigW_zpow, zpow_natCast, pow_orderOf_eq_one]; simp
    have := Int.modEq_zero_iff_dvd.1 (big_form_eq h e).2
    have := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.out.ne_zero) this
    exact_mod_cast this

instance (h : Admissible p n r s) : (zpowers (bigW h)).Normal :=
  ⟨fun z hz g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hz
    rw [((bigW_central h g).zpow_left k).symm.eq, mul_inv_cancel_right]
    exact hz⟩

/-- The group with data `(r, s)`: the quotient of `S` by the central subgroup `⟨W⟩`. -/
def Model (h : Admissible p n r s) : Type := Big h ⧸ zpowers (bigW h)

instance (h : Admissible p n r s) : Group (Model h) :=
  inferInstanceAs (Group (Big h ⧸ zpowers (bigW h)))

theorem card_model (hn : 1 ≤ n) (h : Admissible p n r s) : Nat.card (Model h) = p ^ n := by
  have e := (zpowers (bigW h)).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_zpowers, orderOf_bigW, SemidirectProduct.card,
    Nat.card_congr (Multiplicative.toAdd (α := ZMod (p ^ (n - 1)))),
    Nat.card_congr (Multiplicative.toAdd (α := ZMod (p * p ^ (n - 1)))), Nat.card_zmod,
    Nat.card_zmod, mul_comm] at e
  have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) e
  rw [Model, ← this, ← pow_succ']; congr 1; omega

/-- Part 4: the images of `X` and `T` are a pair with data `(r, s)`. -/
theorem isPair_model (h : Admissible p n r s) :
    IsPair p n (QuotientGroup.mk (bigX h) : Model h) (QuotientGroup.mk (bigT h) : Model h) r s := by
  have mem (g : Big h) : (QuotientGroup.mk g : Model h) = 1 ↔ g ∈ zpowers (bigW h) :=
    QuotientGroup.eq_one_iff g
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Nat.dvd_antisymm ?_ ?_
    · rw [← Int.natCast_dvd_natCast, orderOf_dvd_iff_zpow_eq_one]
      change (QuotientGroup.mk (bigX h ^ ((p ^ (n - 1) : ℕ) : ℤ)) : Model h) = 1
      rw [bigX_zpow, Int.cast_natCast, ZMod.natCast_self, ofAdd_zero, map_one]
      rfl
    · have e := pow_orderOf_eq_one (QuotientGroup.mk (bigX h) : Model h)
      generalize orderOf (QuotientGroup.mk (bigX h) : Model h) = a at e ⊢
      change (QuotientGroup.mk (bigX h ^ a) : Model h) = 1 at e
      rw [mem] at e
      obtain ⟨m, hm⟩ := mem_zpowers_iff.1 e
      have e : bigX h ^ (-s * m) * bigT h ^ (p * m) = bigX h ^ (a : ℤ) * bigT h ^ (0 : ℤ) := by
        rw [← bigW_zpow, hm]; simp
      obtain ⟨e1, e2⟩ := big_form_eq h e
      have := Int.modEq_zero_iff_dvd.1 e2
      have := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hp.out.ne_zero) this
      have := Int.modEq_zero_iff_dvd.1 (e1.symm.trans (Int.modEq_zero_iff_dvd.2 (this.mul_left _)))
      exact_mod_cast this
  · intro hm
    obtain ⟨a, ha⟩ := mem_zpowers_iff.1 hm
    have ha : (QuotientGroup.mk (bigX h ^ a) : Model h) = QuotientGroup.mk (bigT h) := ha
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (QuotientGroup.eq.1 ha)
    have e : bigX h ^ (a + -s * m) * bigT h ^ (p * m) = bigX h ^ (0 : ℤ) * bigT h ^ (1 : ℤ) := by
      rw [zpow_add, mul_assoc, ← bigW_zpow, hm]; simp
    have e := (big_form_eq h e).2
    have := (e.of_dvd (dvd_mul_right (p : ℤ) _))
    have := Int.modEq_zero_iff_dvd.1 (this.symm.trans (Int.modEq_zero_iff_dvd.2 (dvd_mul_right _ _)))
    have := Int.natCast_dvd_natCast.1 (by simpa using this : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ))
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  · exact congrArg (QuotientGroup.mk (s := zpowers (bigW h))) (big_act h)
  · symm
    change (QuotientGroup.mk (bigX h ^ s) : Model h) = QuotientGroup.mk (bigT h ^ p)
    refine QuotientGroup.eq.2 (mem_zpowers_iff.2 ⟨1, ?_⟩)
    rw [zpow_one, bigW, zpow_neg, zpow_natCast]

end Construction

/-- grp.pgroups.cyclic-index-p-normal-form.proof-cosets-and-a-central-quotient. For a prime `p`,
`n ≥ 2` and `N = p^(n-1)`: the six parts of the theorem, in the order of the prose. -/
theorem cosets_and_a_central_quotient (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 2 ≤ n) :
    -- 1. data
    (∀ (G : Type*) [Group G] (x y : G), Nat.card G = p ^ n → orderOf x = p ^ (n - 1) →
      y ∉ zpowers x → (zpowers x).Normal ∧ ∃ r s : ℤ, IsPair p n x y r s ∧ Admissible p n r s ∧
        ∀ r' s' : ℤ, y * x * y⁻¹ = x ^ r' ∧ y ^ p = x ^ s' ↔
          r' ≡ r [ZMOD (p : ℤ) ^ (n - 1)] ∧ s' ≡ s [ZMOD (p : ℤ) ^ (n - 1)]) ∧
    -- 2. normal form
    (∀ (G : Type*) [Group G] (x y : G) (r s : ℤ), Nat.card G = p ^ n → IsPair p n x y r s →
      (∀ g : G, ∃! ab : ℕ × ℕ, ab.1 < p ^ (n - 1) ∧ ab.2 < p ∧ g = x ^ ab.1 * y ^ ab.2) ∧
      ∀ (a c : ℤ) (b d : ℕ), b < p → d < p →
        x ^ a * y ^ b * (x ^ c * y ^ d) = x ^ (a + c * r ^ b) * y ^ (b + d) ∧
        (p ≤ b + d → y ^ (b + d) = x ^ s * y ^ (b + d - p))) ∧
    -- 3. uniqueness
    (∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂] (x₁ y₁ : G₁) (x₂ y₂ : G₂) (r₁ s₁ r₂ s₂ : ℤ),
      Nat.card G₁ = p ^ n → Nat.card G₂ = p ^ n → IsPair p n x₁ y₁ r₁ s₁ → IsPair p n x₂ y₂ r₂ s₂ →
      r₁ ≡ r₂ [ZMOD (p : ℤ) ^ (n - 1)] → s₁ ≡ s₂ [ZMOD (p : ℤ) ^ (n - 1)] →
      ∃ e : G₁ ≃* G₂, ∀ a b : ℤ, e (x₁ ^ a * y₁ ^ b) = x₂ ^ a * y₂ ^ b) ∧
    -- 4. existence
    (∀ r s : ℤ, Admissible p n r s → ∃ (G : Type) (_ : Group G) (x y : G),
      Nat.card G = p ^ n ∧ IsPair p n x y r s) ∧
    -- 5. powers
    (∀ (G : Type*) [Group G] (x y : G) (r s : ℤ), Nat.card G = p ^ n → IsPair p n x y r s →
      (∀ (c : ℤ) (b j : ℕ), (x ^ c * y ^ b) ^ j =
        x ^ (c * ∑ i ∈ Finset.range j, (r ^ b) ^ i) * y ^ (b * j)) ∧
      (∀ c : ℤ, (x ^ c * y) ^ p = x ^ (c * ∑ i ∈ Finset.range p, r ^ i + s) ∧
        IsPair p n x (x ^ c * y) r (c * ∑ i ∈ Finset.range p, r ^ i + s)) ∧
      ∀ j : ℕ, ¬ p ∣ j → IsPair p n x (y ^ j) (r ^ j) (j * s)) ∧
    -- 6. centre and derived subgroup
    (∀ (G : Type*) [Group G] (x y : G) (r s : ℤ), Nat.card G = p ^ n → IsPair p n x y r s →
      (r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] → ∀ g k : G, g * k = k * g) ∧
      (¬ r ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)] → (¬ ∀ g k : G, g * k = k * g) ∧
        (center G : Set G) = {g | ∃ a : ℤ, a * (r - 1) ≡ 0 [ZMOD (p : ℤ) ^ (n - 1)] ∧ g = x ^ a} ∧
        commutator G = zpowers (x ^ (r - 1)) ∧ y * x * y⁻¹ * x⁻¹ = x ^ (r - 1) ∧
        Nat.card (center G) * Nat.card (commutator G) = p ^ (n - 1))) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨fun G _ x y card hx out => ⟨normal hn1 card hx, ?_⟩, fun G _ x y r s card h =>
    ⟨existsUnique_form hn1 card h, fun a c b d _ _ => ⟨mul_rule h.act a c b d, carry h⟩⟩,
    fun G₁ G₂ _ _ x₁ y₁ x₂ y₂ r₁ s₁ r₂ s₂ c₁ c₂ h₁ h₂ hr hs => exists_iso hn1 c₁ c₂ h₁ h₂ hr hs,
    fun r s h => ⟨Model h, inferInstance, _, _, card_model hn1 h, isPair_model h⟩,
    fun G _ x y r s card h => ⟨form_pow h.act, fun c => ⟨(shift h c).pow, shift h c⟩,
      fun j hj => power hn1 card h hj⟩,
    fun G _ x y r s card h => ⟨comm_of hn1 card h, fun hr => ⟨fun ab => hr ?_, ?_,
      commutator_eq_zpowers hn1 card h, commutator_eq h, card_center_mul hn1 card h hr⟩⟩⟩
  · obtain ⟨r, s, h⟩ := exists_data hn1 card hx out
    refine ⟨r, s, h, admissible h, fun r' s' => ⟨fun h' => unique_data h ⟨hx, out, h'.1, h'.2⟩,
      fun h' => ⟨h.act.trans ((zpow_eq_iff hx).2 h'.1.symm),
        h.pow.trans ((zpow_eq_iff hx).2 h'.2.symm)⟩⟩⟩
  · rw [← zpow_eq_iff h.order, ← h.act, ab y x, mul_inv_cancel_right, zpow_one]
  · ext g; exact mem_center_iff' hn1 card h hr g

end Arche.Lessons.PGroups.CyclicIndexNormalForm
