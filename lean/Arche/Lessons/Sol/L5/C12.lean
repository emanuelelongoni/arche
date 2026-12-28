import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Arche.Lessons.Catalogue.Sylow.OrderPQ
import Arche.Lessons.Catalogue.Sylow.OrderPQPresentation
import Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ
import Arche.Lessons.Catalogue.Sylow.NonabelianOrderPQIsAffine
import Arche.Lessons.Catalogue.Sylow.SymmetricGroupsByLegendre
import Arche.Lessons.Catalogue.Sylow.SymmetricGroupOfPrimeDegree
import Mathlib

/-! Certificates for worked solutions on groups of order `pq` and Sylow subgroups. -/

namespace Arche.Lessons.Sol.L5.C12

open Subgroup
open Arche.Lessons.Catalogue.Sylow
open scoped commutatorElement

/-! ## Order `pq`: ordering the lines -/

/-- `x.grp.sylow.order-pq.09.solution` -/
theorem pq09 :
    (∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p < q → Nat.card G = p * q →
      (¬ ∀ x y : G, x * y = y * x) → ∀ a b : G, orderOf a = q → orderOf b = p →
      closure {a, b} = ⊤ ∧
      (∃ s : ℕ, b * a * b⁻¹ = a ^ s ∧
        (∀ i : ℤ, b * a ^ i * b⁻¹ = a ^ ((s : ℤ) * i)) ∧
        (∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (s ^ j)) ∧
        a = a ^ (s ^ p) ∧ s ^ p ≡ 1 [MOD q] ∧ orderOf (s : ZMod q) = p) ∧
      a * b * a⁻¹ ∉ zpowers b ∧ ¬ (zpowers b).Normal ∧ p ∣ q - 1) ∧
    (orderOf (2 : ZMod 7) = 3 ∧ (2 : ZMod 7) ^ (7 - 1) = 1 ∧ (3 : ℕ) ≠ 7 - 1) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  swap
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    exact orderOf_eq_prime (by decide) (by decide)
  intro G _ p q hp hq hpq hG na a b ha hb
  have gen := OrderPQ.generate hp hq hpq hG ha hb
  obtain ⟨⟨s, ⟨⟨h1, h2⟩, hs⟩, -⟩, rest⟩ := OrderPQ.relation hp hq hpq hG ha hb
  obtain ⟨pw, mod, -, ord, -⟩ := rest s h1 h2 hs
  have hE : ∀ j : ℕ, b ^ j * a * (b ^ j)⁻¹ = a ^ (s ^ j) := by
    intro j
    have := pw 1 j
    rw [zpow_one, one_mul] at this
    rw [this, ← Nat.cast_pow, zpow_natCast]
  have hA : a = a ^ (s ^ p) := by
    have := hE p
    have hbp : b ^ p = 1 := hb ▸ pow_orderOf_eq_one b
    rwa [hbp, one_mul, inv_one, mul_one] at this
  have ord' := ord.mp na
  have notin : a * b * a⁻¹ ∉ zpowers b := by
    intro h
    have m1 : a * b * a⁻¹ * b⁻¹ ∈ zpowers b := mul_mem h (inv_mem (mem_zpowers b))
    have m2 : a * b * a⁻¹ * b⁻¹ ∈ zpowers a := by
      have e : a * b * a⁻¹ * b⁻¹ = a * (b * a * b⁻¹)⁻¹ := by group
      rw [e, hs]
      exact mul_mem (mem_zpowers a) (inv_mem (pow_mem (mem_zpowers a) _))
    have meet := OrderPQ.meet hp hq hpq (P := zpowers b) (Q := zpowers a)
      (by rw [Nat.card_zpowers, hb]) (by rw [Nat.card_zpowers, ha])
    have : a * b * a⁻¹ * b⁻¹ ∈ zpowers b ⊓ zpowers a := ⟨m1, m2⟩
    rw [meet, mem_bot] at this
    have c : a * b = b * a := by
      have := congrArg (fun z => z * b * a) this
      simpa [mul_assoc] using this
    exact na (OrderPQ.abelian_of_cyclic (OrderPQ.cyclic_of_commute hp hq hpq hG ha hb c))
  refine ⟨gen, ⟨s, hs, ?_, hE, hA, mod, ord'⟩, notin, fun hn => notin (hn.conj_mem b (mem_zpowers b) a), ?_⟩
  · intro i
    have := pw i 1
    rw [pow_one, pow_one] at this
    rw [this, mul_comm]
  · have : Fact q.Prime := ⟨hq⟩
    have h0 : (s : ZMod q) ≠ 0 := by
      intro h
      rw [h] at ord'
      have : orderOf (0 : ZMod q) = 0 := by
        rw [orderOf_eq_zero_iff']
        intro n hn
        rw [zero_pow hn.ne']
        exact zero_ne_one
      rw [this] at ord'
      exact hp.ne_zero ord'.symm
    rw [← ord']
    exact ZMod.orderOf_dvd_card_sub_one h0

/-! ## The presented groups `G(m, n, t)` -/

/-- The relators of `⟨a, b | a^m, b^n, b a b⁻¹ = a^t⟩`, with `a` = `false`, `b` = `true`. -/
def rels (m n : ℕ) (t : ℤ) : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ m, FreeGroup.of true ^ n,
    FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ t)⁻¹}

abbrev Gm (m n : ℕ) (t : ℤ) : Type := PresentedGroup (rels m n t)

def ga (m n : ℕ) (t : ℤ) : Gm m n t := PresentedGroup.of false
def gb (m n : ℕ) (t : ℤ) : Gm m n t := PresentedGroup.of true

section
variable {m n : ℕ} {t : ℤ}

lemma rel_one {r : FreeGroup Bool} (h : r ∈ rels m n t) :
    (QuotientGroup.mk r : Gm m n t) = 1 :=
  (QuotientGroup.eq_one_iff (N := normalClosure (rels m n t)) r).mpr (subset_normalClosure h)

lemma ga_pow : ga m n t ^ m = 1 :=
  rel_one (r := FreeGroup.of false ^ m) (by simp [rels])

lemma gb_pow : gb m n t ^ n = 1 :=
  rel_one (r := FreeGroup.of true ^ n) (by simp [rels])

lemma conj_rel : gb m n t * ga m n t * (gb m n t)⁻¹ = ga m n t ^ t :=
  mul_inv_eq_one.mp (rel_one (r := FreeGroup.of true * FreeGroup.of false *
    (FreeGroup.of true)⁻¹ * (FreeGroup.of false ^ t)⁻¹) (by simp [rels]))

lemma von_dyck {H : Type*} [Group H] {x y : H} (hx : x ^ m = 1) (hy : y ^ n = 1)
    (h : y * x * y⁻¹ = x ^ t) :
    ∃ f : Gm m n t →* H, f (ga m n t) = x ∧ f (gb m n t) = y := by
  have hr : ∀ r ∈ rels m n t, FreeGroup.lift (fun c : Bool => cond c y x) r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa using hx
    · simpa using hy
    · simp [h]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩

lemma closure_gens : closure {ga m n t, gb m n t} = ⊤ := by
  rw [← PresentedGroup.closure_range_of]
  congr 1
  ext x
  simp [ga, gb]

lemma a_pow_tn : ga m n t ^ (t ^ n - 1) = 1 := by
  have h := OrderPQ.conjugate_powers (conj_rel (m := m) (n := n) (t := t)) 1 n
  rw [gb_pow, one_mul, inv_one, mul_one, zpow_one, one_mul] at h
  rw [zpow_sub, zpow_one, ← h, mul_inv_cancel]

lemma a_pow_gcd : ga m n t ^ Int.gcd m (t ^ n - 1) = 1 := by
  have h1 : (orderOf (ga m n t) : ℤ) ∣ (m : ℤ) :=
    Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one ga_pow)
  have h2 : (orderOf (ga m n t) : ℤ) ∣ t ^ n - 1 := orderOf_dvd_iff_zpow_eq_one.mpr a_pow_tn
  have := Int.dvd_coe_gcd h1 h2
  exact orderOf_dvd_iff_pow_eq_one.mp (Int.natCast_dvd_natCast.mp this)

/-- The order of `G(m, n, t)`, the order of `a`, and the normal form. -/
theorem structure_Gm (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℤ) :
    Nat.card (Gm m n t) = n * Int.gcd m (t ^ n - 1) ∧
    orderOf (ga m n t) = Int.gcd m (t ^ n - 1) ∧
    Function.Bijective (fun z : Fin (Int.gcd m (t ^ n - 1)) × Fin n =>
      ga m n t ^ (z.1 : ℕ) * gb m n t ^ (z.2 : ℕ)) := by
  set d := Int.gcd m (t ^ n - 1) with hd
  have dpos : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have : NeZero d := ⟨dpos.ne'⟩
  have : NeZero n := ⟨by omega⟩
  have dm : d ∣ m := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have tn : (t : ZMod d) ^ n = 1 := by
    have : (((t ^ n - 1 : ℤ)) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.gcd_dvd_right _ _)
    push_cast at this
    exact sub_eq_zero.mp this
  have ad : ga m n t ^ d = 1 := a_pow_gcd
  let u : (ZMod d)ˣ := (IsUnit.of_pow_eq_one tn (NeZero.ne n)).unit
  have hu : (u : ZMod d) = t := IsUnit.unit_spec _
  let A : Equiv.Perm (ZMod d × ZMod n) := Equiv.addRight (1, 0)
  let B : Equiv.Perm (ZMod d × ZMod n) := Equiv.prodCongr (Units.mulLeft u) (Equiv.addRight 1)
  have Apow (k : ℕ) (x : ZMod d × ZMod n) : (A ^ k) x = (x.1 + k, x.2) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      ext
      · change x.1 + 1 + (k : ZMod d) = x.1 + ((k + 1 : ℕ) : ZMod d)
        push_cast; ring
      · change x.2 + 0 = x.2
        rw [add_zero]
  have Bpow (k : ℕ) (x : ZMod d × ZMod n) : (B ^ k) x = ((t : ZMod d) ^ k * x.1, x.2 + k) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      ext
      · change (t : ZMod d) ^ k * ((u : ZMod d) * x.1) = (t : ZMod d) ^ (k + 1) * x.1
        rw [hu, pow_succ, mul_assoc]
      · change x.2 + 1 + (k : ZMod n) = x.2 + ((k + 1 : ℕ) : ZMod n)
        push_cast; ring
  have hA : A ^ m = 1 := by
    refine Equiv.ext fun x => ?_
    rw [Apow, (ZMod.natCast_eq_zero_iff m d).mpr dm, add_zero]
    rfl
  have hB : B ^ n = 1 := by
    refine Equiv.ext fun x => ?_
    rw [Bpow, tn, one_mul, ZMod.natCast_self, add_zero]
    rfl
  have hAB : B * A * B⁻¹ = A ^ t := by
    have Ad : A ^ d = 1 := by
      refine Equiv.ext fun x => ?_
      rw [Apow, ZMod.natCast_self, add_zero]
      rfl
    have At : A ^ t = A ^ (t : ZMod d).val := by
      rw [zpow_eq_zpow_emod' t Ad, ← ZMod.val_intCast, zpow_natCast]
    rw [mul_inv_eq_iff_eq_mul, At]
    refine Equiv.ext fun x => ?_
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Apow, ZMod.natCast_zmod_val]
    ext
    · change (u : ZMod d) * (x.1 + 1) = (u : ZMod d) * x.1 + t
      rw [hu]; ring
    · change x.2 + 0 + 1 = x.2 + 1
      rw [add_zero]
  obtain ⟨f, fa, fb⟩ := von_dyck hA hB hAB
  let nf : Fin d × Fin n → Gm m n t := fun z => ga m n t ^ (z.1 : ℕ) * gb m n t ^ (z.2 : ℕ)
  have inj : Function.Injective nf := by
    have val (z : Fin d × Fin n) : f (nf z) (0, 0) = (((z.1 : ℕ) : ZMod d), ((z.2 : ℕ) : ZMod n)) := by
      simp only [nf, map_mul, map_pow, fa, fb, Equiv.Perm.mul_apply, Bpow, Apow]
      simp
    intro z w h
    have := (val z).symm.trans ((congrArg (fun g => f g (0, 0)) h).trans (val w))
    have h1 := congrArg (fun x : ZMod d × ZMod n => x.1.val) this
    have h2 := congrArg (fun x : ZMod d × ZMod n => x.2.val) this
    simp only [ZMod.val_natCast_of_lt z.1.2, ZMod.val_natCast_of_lt w.1.2] at h1
    simp only [ZMod.val_natCast_of_lt z.2.2, ZMod.val_natCast_of_lt w.2.2] at h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have surj : Function.Surjective nf := by
    have bn : gb m n t ^ n = 1 := gb_pow
    let M : Submonoid (Gm m n t) :=
      { carrier := {g | ∃ i j : ℕ, g = ga m n t ^ i * gb m n t ^ j}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
          have h := OrderPQ.conjugate_powers (conj_rel (m := m) (n := n) (t := t)) k j
          -- move the power of `b` past the power of `a`
          have am : ga m n t ^ ((k : ℤ) * t ^ j) = ga m n t ^ (((k : ℤ) * t ^ j) % d).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
            conv_lhs => rw [← Int.emod_add_mul_ediv ((k : ℤ) * t ^ j) d]
            rw [zpow_add, zpow_mul, zpow_natCast (ga m n t) d, ad, one_zpow, mul_one]
          rw [am, zpow_natCast, mul_inv_eq_iff_eq_mul] at h
          refine ⟨i + (((k : ℤ) * t ^ j) % d).toNat, j + l, ?_⟩
          rw [pow_add, pow_add, mul_assoc, ← mul_assoc (gb m n t ^ j), h]
          simp only [mul_assoc] }
    have ainv : (ga m n t)⁻¹ = ga m n t ^ (d - 1) :=
      inv_eq_of_mul_eq_one_right (by rw [mul_pow_sub_one dpos.ne', ad])
    have binv : (gb m n t)⁻¹ = gb m n t ^ (n - 1) :=
      inv_eq_of_mul_eq_one_right (by rw [mul_pow_sub_one (by omega), bn])
    have aM : ga m n t ∈ M := ⟨1, 0, by simp⟩
    have bM : gb m n t ∈ M := ⟨0, 1, by simp⟩
    have all (g : Gm m n t) : g ∈ M ∧ g⁻¹ ∈ M := by
      have hg : g ∈ closure {ga m n t, gb m n t} := closure_gens (m := m) (n := n) (t := t) ▸ mem_top g
      induction hg using closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨aM, ainv ▸ pow_mem aM _⟩
        · exact ⟨bM, binv ▸ pow_mem bM _⟩
      | one => exact ⟨one_mem _, by simp⟩
      | mul x y _ _ hx hy => exact ⟨mul_mem hx.1 hy.1, by rw [mul_inv_rev]; exact mul_mem hy.2 hx.2⟩
      | inv x _ hx => exact ⟨hx.2, by rw [inv_inv]; exact hx.1⟩
    intro g
    obtain ⟨i, j, rfl⟩ := (all g).1
    refine ⟨(⟨i % d, Nat.mod_lt _ dpos⟩, ⟨j % n, Nat.mod_lt _ hn⟩), ?_⟩
    change ga m n t ^ (i % d) * gb m n t ^ (j % n) = _
    rw [← pow_eq_pow_mod i ad, ← pow_eq_pow_mod j bn]
  have card : Nat.card (Gm m n t) = n * d := by
    rw [← Nat.card_congr (Equiv.ofBijective nf ⟨inj, surj⟩), Nat.card_prod, Nat.card_fin,
      Nat.card_fin, mul_comm]
  refine ⟨card, ?_, inj, surj⟩
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ad) ?_
  have : ((orderOf (ga m n t) : ℕ) : ZMod d) = 0 := by
    have h := congrArg f (pow_orderOf_eq_one (ga m n t))
    rw [map_pow, fa, map_one] at h
    have := congrArg (fun p : Equiv.Perm (ZMod d × ZMod n) => (p (0, 0)).1) h
    simpa [Apow] using this
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

end

/-- `x.grp.sylow.order-pq.14.solution` -/
theorem pq14 :
    (Nat.card (Gm 7 3 2) = 21 ∧ Nat.card (Gm 7 3 3) = 3 ∧ Nat.card (Gm 9 2 4) = 6 ∧
      Nat.card (Gm 15 2 4) = 30 ∧ Nat.card (Gm 12 2 5) = 24 ∧ Nat.card (Gm 10 4 3) = 40) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ t : ℤ,
      Nat.card (Gm m n t) = n * Int.gcd m (t ^ n - 1) ∧
      orderOf (ga m n t) = Int.gcd m (t ^ n - 1) ∧
      (Nat.card (Gm m n t) = m * n ↔ t ^ n ≡ 1 [ZMOD m])) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → ga m n 0 = 1 ∧ Nat.card (Gm m n 0) = n) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (t : ℤ) (k : ℕ), t ^ n ≡ 1 [ZMOD m] → Nat.Coprime k n →
      Nonempty (Gm m n (t ^ k) ≃* Gm m n t)) := by
  have C (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℤ) := (structure_Gm m n hm hn t).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [C _ _ (by norm_num) (by norm_num)] <;> decide
  · intro m n hm hn t
    refine ⟨C m n hm hn t, (structure_Gm m n hm hn t).2.1, ?_⟩
    rw [C m n hm hn t, Int.modEq_comm, Int.modEq_iff_dvd, mul_comm m n]
    constructor
    · intro h
      have e : Int.gcd m (t ^ n - 1) = m := Nat.eq_of_mul_eq_mul_left (by omega) h
      have := Int.gcd_dvd_right (m : ℤ) (t ^ n - 1)
      rwa [e] at this
    · intro h
      have e : Int.gcd m (t ^ n - 1) = m := by
        exact_mod_cast Int.gcd_eq_left (Int.natCast_nonneg m) h
      rw [e]
  · intro n hn m hm
    have g1 : Int.gcd m ((0 : ℤ) ^ n - 1) = 1 := by
      rw [zero_pow (by omega), zero_sub, Int.gcd_neg, Int.gcd_one_right]
    refine ⟨orderOf_eq_one_iff.mp ((structure_Gm m n hm hn 0).2.1.trans g1), ?_⟩
    rw [C m n hm hn, g1, mul_one]
  · intro m n hm hn t k ht hk
    have dv : (m : ℤ) ∣ t ^ n - 1 := Int.modEq_iff_dvd.mp ht.symm
    have dvk : (m : ℤ) ∣ (t ^ k) ^ n - 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact dv.trans (by simpa using sub_dvd_pow_sub_pow (t ^ n) 1 k)
    have gc (x : ℤ) (h : (m : ℤ) ∣ x) : Int.gcd m x = m :=
      by exact_mod_cast Int.gcd_eq_left (Int.natCast_nonneg m) h
    have h1 : Nat.card (Gm m n (t ^ k)) = n * m := by rw [C m n hm hn, gc _ dvk]
    have h2 : Nat.card (Gm m n t) = n * m := by rw [C m n hm hn, gc _ dv]
    have : Finite (Gm m n t) := Nat.finite_of_card_ne_zero (by
      rw [h2]; exact Nat.mul_ne_zero (by omega) (by omega))
    have : Finite (Gm m n (t ^ k)) := Nat.finite_of_card_ne_zero (by
      rw [h1]; exact Nat.mul_ne_zero (by omega) (by omega))
    have hb : (gb m n t ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, gb_pow, one_pow]
    have rel : gb m n t ^ k * ga m n t * (gb m n t ^ k)⁻¹ = ga m n t ^ (t ^ k) := by
      have := OrderPQ.conjugate_powers (conj_rel (m := m) (n := n) (t := t)) 1 k
      rwa [zpow_one, one_mul] at this
    obtain ⟨f, fa, fb⟩ := von_dyck (t := t ^ k) ga_pow hb rel
    have surj : Function.Surjective f := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gens, closure_le]
      rintro x (rfl | rfl)
      · exact ⟨_, fa⟩
      · have cop : Nat.Coprime k (orderOf (gb m n t)) :=
          hk.coprime_dvd_right (orderOf_dvd_of_pow_eq_one gb_pow)
        obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime cop
        exact ⟨gb m n (t ^ k) ^ j, by rw [map_pow, fb]; exact hj⟩
    exact ⟨MulEquiv.ofBijective f
      ((Nat.bijective_iff_surjective_and_card f).mpr ⟨surj, h1.trans h2.symm⟩)⟩

/-- `x.grp.sylow.order-pq.10.solution` -/
theorem pq10 :
    ga 7 3 3 ^ 26 = 1 ∧ ga 7 3 3 ^ 7 = 1 ∧
    ((3 : ℤ) * 26 - 11 * 7 = 1 ∧ (26 : ℤ) * (-4) + 7 * 15 = 1) ∧
    ga 7 3 3 = (ga 7 3 3 ^ 26) ^ 3 * (ga 7 3 3 ^ 7) ^ (-11 : ℤ) ∧
    (∀ u v : ℤ, 26 * u + 7 * v = 1 →
      ga 7 3 3 = (ga 7 3 3 ^ 26) ^ u * (ga 7 3 3 ^ 7) ^ v) ∧
    orderOf (ga 7 3 3) ∣ Nat.gcd 26 7 ∧ Nat.gcd 26 7 = 1 ∧
    ga 7 3 3 = 1 ∧ (∀ g : Gm 7 3 3, g ∈ zpowers (gb 7 3 3)) ∧ Nat.card (Gm 7 3 3) ≤ 3 := by
  have h26 : ga 7 3 3 ^ 26 = 1 := by
    have h := a_pow_tn (m := 7) (n := 3) (t := 3)
    rw [show ((3 : ℤ) ^ 3 - 1) = ((26 : ℕ) : ℤ) by norm_num, zpow_natCast] at h
    exact h
  have h7 : ga 7 3 3 ^ 7 = 1 := ga_pow
  have s := structure_Gm 7 3 (by norm_num) (by norm_num) 3
  have g1 : Int.gcd (7 : ℕ) ((3 : ℤ) ^ 3 - 1) = 1 := by decide
  have a1 : ga 7 3 3 = 1 := orderOf_eq_one_iff.mp (s.2.1.trans g1)
  refine ⟨h26, h7, by norm_num, ?_, ?_, ?_, by decide, a1, ?_, ?_⟩
  · rw [h26, h7, one_pow, one_zpow, mul_one, a1]
  · intro u v _
    rw [h26, h7, one_zpow, one_zpow, mul_one, a1]
  · rw [a1, orderOf_one]; exact one_dvd _
  · intro g
    have : closure {ga 7 3 3, gb 7 3 3} ≤ zpowers (gb 7 3 3) := by
      rw [closure_le]
      rintro x (rfl | rfl)
      · rw [a1]; exact one_mem _
      · exact mem_zpowers _
    exact this (closure_gens (m := 7) (n := 3) (t := 3) ▸ mem_top g)
  · rw [s.1, g1]

/-- `x.grp.sylow.order-pq.11.solution` -/
theorem pq11 :
    Nat.card (Gm 11 5 3) = 55 ∧ Nat.card (Gm 11 5 5) = 55 ∧
    (∀ k : ℕ, k ≤ 4 →
      ((∃ f : Gm 11 5 5 →* Gm 11 5 3, f (ga 11 5 5) = ga 11 5 3 ∧
        f (gb 11 5 5) = gb 11 5 3 ^ k) ↔ k = 3)) ∧
    (∀ f : Gm 11 5 5 →* Gm 11 5 3, f (ga 11 5 5) = ga 11 5 3 →
      f (gb 11 5 5) = gb 11 5 3 ^ 3 → Function.Bijective f) ∧
    Nonempty (Gm 11 5 5 ≃* Gm 11 5 3) := by
  have s3 := structure_Gm 11 5 (by norm_num) (by norm_num) 3
  have s5 := structure_Gm 11 5 (by norm_num) (by norm_num) 5
  have g3 : Int.gcd (11 : ℕ) ((3 : ℤ) ^ 5 - 1) = 11 := by decide
  have g5 : Int.gcd (11 : ℕ) ((5 : ℤ) ^ 5 - 1) = 11 := by decide
  have c3 : Nat.card (Gm 11 5 3) = 55 := by rw [s3.1, g3]
  have c5 : Nat.card (Gm 11 5 5) = 55 := by rw [s5.1, g5]
  have oa : orderOf (ga 11 5 3) = 11 := s3.2.1.trans g3
  have cj (k : ℕ) : gb 11 5 3 ^ k * ga 11 5 3 * (gb 11 5 3 ^ k)⁻¹ = ga 11 5 3 ^ (3 ^ k) := by
    have := OrderPQ.conjugate_powers (conj_rel (m := 11) (n := 5) (t := 3)) 1 k
    rw [zpow_one, one_mul] at this
    rw [this, ← zpow_natCast]
    norm_num
  have key (k : ℕ) (hk : k ≤ 4) : ga 11 5 3 ^ (3 ^ k) = ga 11 5 3 ^ 5 ↔ k = 3 := by
    rw [pow_eq_pow_iff_modEq, oa]
    interval_cases k <;> decide
  have hb (k : ℕ) : (gb 11 5 3 ^ k) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, gb_pow, one_pow]
  have ex : ∃ f : Gm 11 5 5 →* Gm 11 5 3, f (ga 11 5 5) = ga 11 5 3 ∧
      f (gb 11 5 5) = gb 11 5 3 ^ 3 := by
    refine von_dyck ga_pow (hb 3) ?_
    rw [cj 3, show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact (key 3 (by norm_num)).mpr rfl
  have bij : ∀ f : Gm 11 5 5 →* Gm 11 5 3, f (ga 11 5 5) = ga 11 5 3 →
      f (gb 11 5 5) = gb 11 5 3 ^ 3 → Function.Bijective f := by
    intro f fa fb
    have surj : Function.Surjective f := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_gens, closure_le]
      rintro x (rfl | rfl)
      · exact ⟨_, fa⟩
      · refine ⟨gb 11 5 5 ^ 2, ?_⟩
        rw [map_pow, fb, ← pow_mul, show 3 * 2 = 5 + 1 from rfl, pow_succ, gb_pow, one_mul]
    have : Finite (Gm 11 5 3) := Nat.finite_of_card_ne_zero (by rw [c3]; norm_num)
    have : Finite (Gm 11 5 5) := Nat.finite_of_card_ne_zero (by rw [c5]; norm_num)
    exact (Nat.bijective_iff_surjective_and_card f).mpr ⟨surj, c5.trans c3.symm⟩
  refine ⟨c3, c5, ?_, bij, ?_⟩
  · intro k hk
    constructor
    · rintro ⟨f, fa, fb⟩
      have h := congrArg f (conj_rel (m := 11) (n := 5) (t := 5))
      rw [map_mul, map_mul, map_inv, map_zpow, fa, fb, cj k,
        show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast] at h
      exact (key k hk).mp h
    · rintro rfl
      exact ex
  · obtain ⟨f, fa, fb⟩ := ex
    exact ⟨MulEquiv.ofBijective f (bij f fa fb)⟩

/-! ## Centre, classes and commutators -/

/-- In a set closed under conjugation in which every class has `k` elements, the number of elements
is `k` times the number of classes. -/
lemma card_classes {G : Type*} [Group G] [Fintype G] [DecidableEq G] [DecidableEq (ConjClasses G)]
    [∀ c : ConjClasses G, DecidablePred (· ∈ c.carrier)]
    (S : Finset G) (k : ℕ) (cls : ∀ x ∈ S, ∀ y : G, ConjClasses.mk y = ConjClasses.mk x → y ∈ S)
    (hk : ∀ x ∈ S, (ConjClasses.mk x).carrier.ncard = k) :
    S.card = (S.image ConjClasses.mk).card * k := by
  rw [Finset.card_eq_sum_card_image ConjClasses.mk S]
  refine Finset.sum_const_nat fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  rw [← hk x hx, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, ConjClasses.mem_carrier_iff_mk_eq]
  exact ⟨fun h => h.2, fun h => ⟨cls x hx y h, h⟩⟩

lemma centre_trivial (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hG : Nat.card G = p * q) (na : ¬ ∀ x y : G, x * y = y * x) : center G = ⊥ := by
  have := OrderPQ.finite_of_order hp hq hG
  have key : ∀ r s : ℕ, s.Prime → r * s = p * q → Nat.card (center G) ≠ r := by
    intro r s hs e h
    have hr : r ≠ 0 := by
      rintro rfl
      rw [zero_mul] at e
      exact mul_ne_zero hp.ne_zero hq.ne_zero e.symm
    have c : Nat.card (G ⧸ center G) = s := by
      have := card_eq_card_quotient_mul_card_subgroup (center G)
      rw [hG, h, ← e, mul_comm r] at this
      exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr) this).symm
    have : Fact s.Prime := ⟨hs⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card c
    have : IsMulCommutative G :=
      isMulCommutative_of_isCyclic_quotient_center_self G
    exact na fun x y => mul_comm' x y
  have dv : Nat.card (center G) ∣ p * q := hG ▸ (center G).card_subgroup_dvd_card
  obtain ⟨x, y, hx, hy, e⟩ := Nat.dvd_mul.mp dv
  rcases (Nat.dvd_prime hp).mp hx with h | h <;> rcases (Nat.dvd_prime hq).mp hy with h' | h' <;>
    subst h h'
  · exact eq_bot_of_card_eq _ (by rw [← e, one_mul])
  · exact absurd (by rw [← e, one_mul]) (key y p hp (mul_comm _ _))
  · exact absurd (by rw [← e, mul_one]) (key x q hq rfl)
  · refine absurd (fun a b => ?_) na
    have : center G = ⊤ := eq_top_of_card_eq _ (by rw [← e, hG])
    exact (mem_center_iff.mp (this ▸ mem_top b : b ∈ center G) a)

/-- `x.grp.sylow.order-pq.12.solution` -/
theorem pq12 (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) (na : ¬ ∀ x y : G, x * y = y * x)
    (Q : Subgroup G) (hQ : Nat.card Q = q) :
    center G = ⊥ ∧
    ((ConjClasses.mk (1 : G)).carrier = {1} ∧
      (∀ x ∈ Q, x ≠ 1 → (ConjClasses.mk x).carrier.ncard = p ∧ (ConjClasses.mk x).carrier ⊆ Q) ∧
      (∀ y ∉ Q, (ConjClasses.mk y).carrier.ncard = q ∧ (ConjClasses.mk y).carrier ⊆ (Q : Set G)ᶜ) ∧
      (ConjClasses.mk '' {x : G | x ∈ Q ∧ x ≠ 1}).ncard = (q - 1) / p ∧
      (ConjClasses.mk '' {y : G | y ∉ Q}).ncard = p - 1 ∧
      Nat.card (ConjClasses G) = p + (q - 1) / p) ∧
    commutator G = Q := by
  classical
  have := OrderPQ.finite_of_order hp hq hG
  have := Fintype.ofFinite G
  have S := OrderPQ.by_sylow_counts hp hq hpq hG
  have nQ := S.normal_q Q hQ
  have z := centre_trivial G p q hp hq hG na
  have ncyc : ¬ IsCyclic G := fun h => na (S.cyclic_iff_abelian.mp h)
  have nq : OrderPQ.number G p = q :=
    S.number_p.resolve_left fun h => ncyc (S.cyclic_iff_one.mpr h)
  -- the size of a class is the index of the centraliser
  have size (x : G) : (ConjClasses.mk x).carrier.ncard = (centralizer {x}).index := by
    rw [← ConjAct.orbit_eq_carrier_conjClasses, ← MulAction.index_stabilizer,
      ConjAct.stabilizer_eq_centralizer]
    rfl
  have notall (x : G) (hx : x ≠ 1) : Nat.card (centralizer {x}) ≠ p * q := by
    intro h
    have t : centralizer {x} = ⊤ := eq_top_of_card_eq _ (h.trans hG.symm)
    have : x ∈ center G := mem_center_iff.mpr fun g =>
      (mem_centralizer_singleton_iff.mp (t ▸ mem_top g : g ∈ centralizer {x}))
    rw [z, mem_bot] at this
    exact hx this
  have sizeQ (x : G) (hx : x ∈ Q) (h1 : x ≠ 1) : (ConjClasses.mk x).carrier.ncard = p := by
    have le : Q ≤ centralizer {x} := by
      intro g hg
      rw [mem_centralizer_singleton_iff]
      have : Fact q.Prime := ⟨hq⟩
      have : IsCyclic Q := isCyclic_of_prime_card hQ
      let _ := IsCyclic.commGroup (α := Q)
      exact congrArg Subtype.val (mul_comm (⟨g, hg⟩ : Q) ⟨x, hx⟩)
    have d1 : q ∣ Nat.card (centralizer {x}) := hQ ▸ card_dvd_of_le le
    have d2 : Nat.card (centralizer {x}) ∣ p * q := hG ▸ (centralizer {x}).card_subgroup_dvd_card
    obtain ⟨k, hk⟩ := d1
    rw [hk, mul_comm p] at d2
    have c : Nat.card (centralizer {x}) = q := by
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos d2) with rfl | rfl
      · rw [hk, mul_one]
      · exact absurd (hk.trans (mul_comm _ _)) (notall x h1)
    have := (centralizer {x}).card_mul_index
    rw [c, hG, mul_comm p] at this
    rw [size]; exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have sizeO (y : G) (hy : y ∉ Q) : (ConjClasses.mk y).carrier.ncard = q := by
    have y1 : y ≠ 1 := fun h => hy (h ▸ Q.one_mem)
    have oy : orderOf y = p := S.outside nq Q hQ y hy
    have le : zpowers y ≤ centralizer {y} := by
      rw [zpowers_le, mem_centralizer_singleton_iff]
    have d1 : p ∣ Nat.card (centralizer {y}) := by
      rw [← oy, ← Nat.card_zpowers]; exact card_dvd_of_le le
    have d2 : Nat.card (centralizer {y}) ∣ p * q := hG ▸ (centralizer {y}).card_subgroup_dvd_card
    obtain ⟨k, hk⟩ := d1
    rw [hk] at d2
    have c : Nat.card (centralizer {y}) = p := by
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mul_dvd_mul_left hp.pos d2) with rfl | rfl
      · rw [hk, mul_one]
      · exact absurd hk (notall y y1)
    have := (centralizer {y}).card_mul_index
    rw [c, hG] at this
    rw [size]; exact Nat.eq_of_mul_eq_mul_left hp.pos this
  have conjQ {x y : G} (h : ConjClasses.mk y = ConjClasses.mk x) : (y ∈ Q ↔ x ∈ Q) := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    constructor
    · intro hy; exact hc ▸ nQ.conj_mem y hy c
    · intro hx
      have := nQ.conj_mem x hx c⁻¹
      rw [← hc] at this
      simpa [mul_assoc] using this
  have one_class {x : G} (h : ConjClasses.mk x = ConjClasses.mk 1) : x = 1 :=
    isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  let T : Finset G := Finset.univ.filter fun x => x ∈ Q ∧ x ≠ 1
  let U : Finset G := Finset.univ.filter fun x => x ∉ Q
  have cT : T.card = q - 1 := by
    have : T = (Finset.univ.filter fun x => x ∈ Q).erase 1 := by
      ext x; simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem (by simp), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) hQ
  have cU : U.card = q * (p - 1) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (p := fun x => x ∈ Q)
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hG] at h
    change Nat.card Q + U.card = p * q at h
    rw [hQ] at h
    rw [Nat.mul_sub_one, mul_comm q p]; omega
  have nT : (T.image ConjClasses.mk).card * p = q - 1 := by
    rw [← cT]
    refine (card_classes T p (fun x hx y h => ?_) (fun x hx => ?_)).symm
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨(conjQ h).mpr hx.1, fun hy => ?_⟩
      exact hx.2 (one_class (h.symm.trans (congrArg _ hy)))
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact sizeQ x hx.1 hx.2
  have nU : (U.image ConjClasses.mk).card = p - 1 := by
    have h := card_classes U q (fun x hx y h => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact fun hy => hx ((conjQ h).mp hy))
      (fun x hx => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact sizeO x hx)
    rw [cU, mul_comm] at h
    exact (Nat.eq_of_mul_eq_mul_right hq.pos h).symm
  have nT' : (T.image ConjClasses.mk).card = (q - 1) / p := by
    rw [← nT, Nat.mul_div_cancel _ hp.pos]
  have total : Nat.card (ConjClasses G) = p + (q - 1) / p := by
    have e : (Finset.univ : Finset (ConjClasses G)) =
        insert (ConjClasses.mk 1) (T.image ConjClasses.mk ∪ U.image ConjClasses.mk) := by
      refine (Finset.eq_univ_iff_forall.mpr fun c => ?_).symm
      obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
      by_cases h1 : x = 1
      · exact h1 ▸ Finset.mem_insert_self _ _
      refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
      by_cases hx : x ∈ Q
      · exact Or.inl (Finset.mem_image_of_mem _ (by simp [T, hx, h1]))
      · exact Or.inr (Finset.mem_image_of_mem _ (by simp [U, hx]))
    have n1 : ConjClasses.mk 1 ∉ T.image ConjClasses.mk ∪ U.image ConjClasses.mk := by
      rw [Finset.mem_union, not_or, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, h⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2 (one_class h)
      · rintro ⟨x, hx, h⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx (one_class h ▸ Q.one_mem)
    have dj : Disjoint (T.image ConjClasses.mk) (U.image ConjClasses.mk) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨y, hy, h⟩ := Finset.mem_image.mp h2
      simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact hy ((conjQ h).mpr hx.1)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, e, Finset.card_insert_of_notMem n1,
      Finset.card_union_of_disjoint dj, nT', nU]
    have := hp.one_lt
    omega
  refine ⟨z, ⟨?_, fun x hx h1 => ⟨sizeQ x hx h1, ?_⟩, fun y hy => ⟨sizeO y hy, ?_⟩, ?_, ?_,
    total⟩, ?_⟩
  · ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    exact ⟨one_class, fun h => h ▸ rfl⟩
  · intro y hy
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hy
    exact (conjQ hy).mpr hx
  · intro x hx
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hx
    exact fun h => hy ((conjQ hx).mp h)
  · have : {x : G | x ∈ Q ∧ x ≠ 1} = (T : Set G) := by ext x; simp [T]
    rw [this, ← Finset.coe_image, Set.ncard_coe_finset, nT']
  · have : {x : G | x ∉ Q} = (U : Set G) := by ext x; simp [U]
    rw [this, ← Finset.coe_image, Set.ncard_coe_finset, nU]
  · have idx : Nat.card (G ⧸ Q) = p := by
      have := card_eq_card_quotient_mul_card_subgroup Q
      rw [hG, hQ] at this
      exact (Nat.eq_of_mul_eq_mul_right hq.pos this).symm
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic (G ⧸ Q) := isCyclic_of_prime_card idx
    have le : commutator G ≤ Q := by
      rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      rw [← QuotientGroup.eq_one_iff (N := Q)]
      change QuotientGroup.mk' Q ⁅x, y⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      let _ := IsCyclic.commGroup (α := G ⧸ Q)
      exact mul_comm _ _
    have ne : commutator G ≠ ⊥ := by
      intro h
      refine na fun x y => ?_
      have : ⁅x, y⁆ ∈ commutator G := by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top _) (mem_top _)
      rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    refine eq_of_le_of_card_ge le ?_
    rcases (Nat.dvd_prime hq).mp (hQ ▸ card_dvd_of_le le) with h | h
    · exact absurd (eq_bot_of_card_eq _ h) ne
    · rw [h, hQ]

/-! ## The affine group of `ℤ/q` -/

open AffineMapsOfOrderPQ (f f_mul f_one f_inv f_injective)

/-- All maps `x ↦ c x + d` with `c` a unit of `ℤ/q`. -/
def A (q : ℕ) : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {σ | ∃ c : (ZMod q)ˣ, ∃ d : ZMod q, σ = f c d}
  one_mem' := ⟨1, 0, (f_one q).symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, d, rfl⟩ ⟨c', d', rfl⟩
    exact ⟨_, _, f_mul c c' d d'⟩
  inv_mem' := by
    rintro _ ⟨c, d, rfl⟩
    exact ⟨_, _, f_inv c d⟩

lemma card_A (q : ℕ) (hq : q.Prime) : Nat.card (A q) = q * (q - 1) := by
  have := Fact.mk hq
  let e : (ZMod q)ˣ × ZMod q → A q := fun x => ⟨f x.1 x.2, x.1, x.2, rfl⟩
  have bij : Function.Bijective e := by
    constructor
    · rintro ⟨c, d⟩ ⟨c', d'⟩ h
      obtain ⟨rfl, rfl⟩ := f_injective (congrArg Subtype.val h)
      rfl
    · rintro ⟨_, c, d, rfl⟩
      exact ⟨(c, d), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e bij), Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card_units, Nat.card_zmod, mul_comm]

/-- The multiplier of an affine map. -/
noncomputable def mu (q : ℕ) : A q →* (ZMod q)ˣ where
  toFun g := g.2.choose
  map_one' := by
    obtain ⟨d, h⟩ := (1 : A q).2.choose_spec
    exact (f_injective (h.symm.trans (f_one q).symm)).1
  map_mul' g h := by
    obtain ⟨d, hd⟩ := (g * h).2.choose_spec
    obtain ⟨d1, h1⟩ := g.2.choose_spec
    obtain ⟨d2, h2⟩ := h.2.choose_spec
    have e : f (g * h).2.choose d = f g.2.choose d1 * f h.2.choose d2 := by
      rw [← hd, ← h1, ← h2]; rfl
    rw [f_mul] at e
    exact (f_injective e).1

lemma mu_f {q : ℕ} (g : A q) {c : (ZMod q)ˣ} {d : ZMod q} (h : (g : Equiv.Perm (ZMod q)) = f c d) :
    mu q g = c := by
  obtain ⟨d', h'⟩ := g.2.choose_spec
  exact (f_injective (h'.symm.trans h)).1

/-- `x.grp.sylow.order-pq.15.solution` -/
theorem pq15 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q - 1) :
    Nat.card (A q) = q * (q - 1) ∧
    (∃! H : Subgroup (A q), Nat.card H = p * q) ∧
    ∀ H : Subgroup (A q), Nat.card H = p * q → H.Normal := by
  have := Fact.mk hp
  have := Fact.mk hq
  have q1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hpq : p < q := by have := Nat.le_of_dvd q1 hd; omega
  have cA := card_A q hq
  have fin : Finite (A q) := Subtype.finite
  have le : AffineMapsOfOrderPQ.Aff p q ≤ A q := by
    rintro σ ⟨c, -, d, rfl⟩; exact ⟨c, d, rfl⟩
  let H0 : Subgroup (A q) := (AffineMapsOfOrderPQ.Aff p q).subgroupOf (A q)
  have c0 : Nat.card H0 = p * q := by
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
    exact (AffineMapsOfOrderPQ.certificate hp hq hpq hd).1.2.1
  have uniq : ∀ H : Subgroup (A q), Nat.card H = p * q → H = H0 := by
    intro H hH
    obtain ⟨h, oh⟩ := exists_prime_orderOf_dvd_card' (G := H) q (hH ▸ dvd_mul_left q p)
    have oh' : orderOf (h : A q) = q := (Subgroup.orderOf_coe h).trans oh
    have mu1 : mu q h = 1 := by
      have h1 : orderOf (mu q h) ∣ q := by
        have := orderOf_map_dvd (mu q) (h : A q)
        rwa [oh'] at this
      have h2 : orderOf (mu q h) ∣ q - 1 := ZMod.card_units q ▸ orderOf_dvd_card
      rcases (Nat.dvd_prime hq).mp h1 with e | e
      · exact orderOf_eq_one_iff.mp e
      · rw [e] at h2
        have := Nat.le_of_dvd q1 h2
        omega
    -- the translations lie in `H`
    have trans : ∀ x : ZMod q, ∃ t ∈ H, ((t : A q) : Equiv.Perm (ZMod q)) = f 1 x := by
      obtain ⟨c, d, e⟩ := (h : A q).2
      have c1 : c = 1 := (mu_f _ e).symm.trans mu1
      subst c1
      have d0 : d ≠ 0 := by
        rintro rfl
        rw [f_one] at e
        have : (h : A q) = 1 := Subtype.ext e
        rw [this, orderOf_one] at oh'
        exact hq.one_lt.ne oh'
      have pw : ∀ k : ℕ, f (1 : (ZMod q)ˣ) d ^ k = f 1 ((k : ZMod q) * d) := by
        intro k
        induction k with
        | zero => simp [f_one]
        | succ k ih =>
          rw [pow_succ, ih, f_mul, mul_one, Units.val_one, one_mul]
          congr 1; push_cast; ring
      intro x
      refine ⟨(h : A q) ^ (x / d).val, pow_mem h.2 _, ?_⟩
      rw [SubmonoidClass.coe_pow, e, pw, ZMod.natCast_zmod_val, div_mul_cancel₀ _ d0]
    let m : H →* (ZMod q)ˣ := (mu q).comp H.subtype
    have ker : Nat.card m.ker = q := by
      have mem : ∀ x : ZMod q, ∃ k : m.ker, (((k : H) : A q) : Equiv.Perm (ZMod q)) = f 1 x := by
        intro x
        obtain ⟨t, ht, e⟩ := trans x
        exact ⟨⟨⟨t, ht⟩, mu_f t e⟩, e⟩
      choose k hk using mem
      have bij : Function.Bijective k := by
        constructor
        · intro x y e
          exact (f_injective ((hk x).symm.trans (e ▸ hk y))).2
        · intro g
          obtain ⟨c, d, e⟩ := ((g : H) : A q).2
          have c1 : c = 1 := (mu_f _ e).symm.trans g.2
          subst c1
          exact ⟨d, Subtype.ext (Subtype.ext (Subtype.ext ((hk d).trans e.symm)))⟩
      rw [← Nat.card_congr (Equiv.ofBijective k bij), Nat.card_zmod]
    have rng : Nat.card m.range = p := by
      have := m.ker.card_mul_index
      rw [index_ker, ker, hH, mul_comm p] at this
      exact Nat.eq_of_mul_eq_mul_left hq.pos this
    refine eq_of_le_of_card_ge (fun g hg => ?_) (by rw [c0, hH])
    have cp : mu q g ^ p = 1 := by
      have : (⟨mu q g, ⟨⟨g, hg⟩, rfl⟩⟩ : m.range) ^ p = 1 := rng ▸ pow_card_eq_one'
      exact congrArg Subtype.val this
    obtain ⟨c, d, e⟩ := g.2
    rw [mu_f g e] at cp
    exact ⟨c, cp, d, e⟩
  refine ⟨cA, ⟨H0, c0, uniq⟩, fun H hH => ⟨fun x hx g => ?_⟩⟩
  rw [uniq H hH] at hx ⊢
  obtain ⟨c, hc, d, e⟩ := hx
  have m1 : mu q (g * x * g⁻¹) = c := by
    rw [map_mul, map_mul, map_inv, mu_f x e, mul_comm (mu q g), mul_inv_cancel_right]
  obtain ⟨c', d', e'⟩ := (g * x * g⁻¹).2
  rw [mu_f _ e'] at m1
  exact ⟨c', m1 ▸ hc, d', e'⟩

/-- `x.grp.sylow.order-pq.16.solution` -/
theorem pq16 (G : Type*) [Group G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hG : Nat.card G = p * q) (na : ¬ ∀ x y : G, x * y = y * x) :
    Nat.card (MulAut G) = q * (q - 1) ∧ Nonempty (A q ≃* MulAut G) ∧
    Nat.card (MulAut.conj : G →* MulAut G).range = p * q ∧
    (MulAut.conj : G →* MulAut G).range.index = (q - 1) / p ∧
    Nonempty (G ≃* AffineMapsOfOrderPQ.Aff p q) ∧
    ∀ τ : MulAut (AffineMapsOfOrderPQ.Aff p q), ∃ g ∈ A q,
      ∀ x : AffineMapsOfOrderPQ.Aff p q,
        ((τ x : AffineMapsOfOrderPQ.Aff p q) : Equiv.Perm (ZMod q)) = g * x * g⁻¹ := by
  have := Fact.mk hp
  have := Fact.mk hq
  have := OrderPQ.finite_of_order hp hq hG
  have S := OrderPQ.by_sylow_counts hp hq hpq hG
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := OrderPQ.cauchy hp hq hG
  have aff := NonabelianOrderPQIsAffine.affine hpq hG na a b ha hb
  obtain ⟨⟨s0, ⟨-, -, hs0⟩, -⟩, rest⟩ := aff
  obtain ⟨-, -, -, -, -, φ, -, -, -⟩ := rest s0 hs0
  have nq : OrderPQ.number G p = q :=
    S.number_p.resolve_left fun h => na (S.cyclic_iff_abelian.mp (S.cyclic_iff_one.mpr h))
  have hd : p ∣ q - 1 := S.divides nq
  set N := AffineMapsOfOrderPQ.Aff p q with hN
  have same : NonabelianOrderPQIsAffine.Aff p q = N := by
    ext σ
    constructor
    · rintro ⟨c, d, hc, h⟩
      have u := IsUnit.of_pow_eq_one hc hp.ne_zero
      refine ⟨u.unit, Units.ext (by simpa using hc), d, Equiv.ext fun x => ?_⟩
      simp [h x]
    · rintro ⟨c, hc, d, rfl⟩
      exact ⟨c, d, by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one], fun x => rfl⟩
  have ψ : G ≃* N := φ.trans (MulEquiv.subgroupCongr same)
  have le : N ≤ A q := by
    rintro σ ⟨c, -, d, rfl⟩; exact ⟨c, d, rfl⟩
  let M : Subgroup (A q) := N.subgroupOf (A q)
  have cM : Nat.card M = p * q := by
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv]
    exact (AffineMapsOfOrderPQ.certificate hp hq hpq hd).1.2.1
  have nM : M.Normal := (pq15 p q hp hq hd).2.2 M cM
  have ψ' : G ≃* M := ψ.trans (subgroupOfEquivOfLe le).symm
  obtain ⟨⟨u, hu, u1⟩, cert⟩ := (AffineMapsOfOrderPQ.certificate hp hq hpq hd).2.1
  obtain ⟨oa, ob, rel, -, gen⟩ := cert u hu u1
  have aN : f (1 : (ZMod q)ˣ) 1 ∈ N := ⟨1, one_pow p, 1, rfl⟩
  have bN : f u 0 ∈ N := ⟨u, hu, 0, rfl⟩
  let α : M := ⟨⟨f 1 1, le aN⟩, aN⟩
  let β : M := ⟨⟨f u 0, le bN⟩, bN⟩
  have gens : closure {α, β} = ⊤ := by
    let ι : M →* Equiv.Perm (ZMod q) := (A q).subtype.comp M.subtype
    have inj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
    rw [eq_top_iff]
    intro x _
    have hx : ι x ∈ (closure {α, β}).map ι := by
      rw [MonoidHom.map_closure, Set.image_pair]
      change ι x ∈ closure {f 1 1, f u 0}
      rw [gen]; exact x.2
    obtain ⟨y, hy, e⟩ := hx
    exact inj e ▸ hy
  let κ : A q →* MulAut M := MulAut.conjNormal
  have κinj : Function.Injective κ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have comm : ∀ x : M, g * (x : A q) * g⁻¹ = x := by
      intro x
      have := congrArg (fun k : MulAut M => ((k x : M) : A q)) hg
      simpa [κ, MulAut.conjNormal_apply] using this
    obtain ⟨c, d, e⟩ := g.2
    have C (σ : M) : f c d * ((σ : A q) : Equiv.Perm (ZMod q)) =
        ((σ : A q) : Equiv.Perm (ZMod q)) * f c d := by
      have := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp (comm σ))
      rwa [Subgroup.coe_mul, Subgroup.coe_mul, e] at this
    have h1 : f c d * f 1 1 = f 1 1 * f c d := C α
    have h2 : f c d * f u 0 = f u 0 * f c d := C β
    rw [f_mul, f_mul] at h1 h2
    have c1 : c = 1 := by
      have := (f_injective h1).2
      simp only [mul_one, Units.val_one, one_mul] at this
      exact Units.ext (by rw [Units.val_one]; linear_combination this)
    subst c1
    have d0 : d = 0 := by
      have := (f_injective h2).2
      simp only [mul_zero, zero_add, Units.val_one, add_zero] at this
      have h : ((u : ZMod q) - 1) * d = 0 := by linear_combination -this
      rcases mul_eq_zero.mp h with h | h
      · exact absurd (Units.ext (by simpa using sub_eq_zero.mp h)) u1
      · exact h
    subst d0
    exact Subtype.ext (e.trans (f_one q))
  have oα : orderOf α = q := by
    rw [← orderOf_injective M.subtype Subtype.val_injective, ← orderOf_injective (A q).subtype
      Subtype.val_injective]
    exact oa
  have conj1 (c : (ZMod q)ˣ) (d r : ZMod q) : f c d * f 1 r * (f c d)⁻¹ = f 1 ((c : ZMod q) * r) := by
    rw [mul_inv_eq_iff_eq_mul, f_mul, f_mul]
    congr 1
    · rw [mul_one, one_mul]
    · rw [Units.val_one]; ring
  have bound : Nat.card (MulAut M) ≤ (q - 1) * q := by
    have img : ∀ τ : MulAut M, ∃ z : {r : ZMod q // r ≠ 0} × ZMod q,
        (((τ α : M) : A q) : Equiv.Perm (ZMod q)) = f 1 z.1 ∧
        (((τ β : M) : A q) : Equiv.Perm (ZMod q)) = f u z.2 := by
      intro τ
      have o : orderOf (τ α) = q := (MulEquiv.orderOf_eq τ α).trans oα
      obtain ⟨c, hc, d, e⟩ := (τ α).2
      replace e : (((τ α : M) : A q) : Equiv.Perm (ZMod q)) = f c d := e
      have c1 : c = 1 := by
        have hm : mu q (τ α : A q) = c := mu_f _ e
        have h1 : orderOf c ∣ q := by
          have h3 := orderOf_map_dvd (mu q) (τ α : A q)
          have h4 : orderOf (τ α : A q) = q :=
            (orderOf_injective M.subtype Subtype.val_injective _).trans o
          exact hm ▸ h3.trans (dvd_of_eq h4)
        have h2 : orderOf c ∣ p := orderOf_dvd_of_pow_eq_one hc
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
          ((Nat.coprime_primes hq hp).mpr hpq.ne') h1 h2)
      subst c1
      have d0 : d ≠ 0 := by
        rintro rfl
        rw [f_one] at e
        have : τ α = 1 := Subtype.ext (Subtype.ext e)
        rw [this, orderOf_one] at o
        exact hq.one_lt.ne o
      obtain ⟨c', hc', d', e'⟩ := (τ β).2
      replace e' : (((τ β : M) : A q) : Equiv.Perm (ZMod q)) = f c' d' := e'
      have cu : c' = u := by
        have r : β * α * β⁻¹ = α ^ (u : ZMod q).val := by
          refine Subtype.ext (Subtype.ext ?_)
          have := rel ((u : ZMod q).val : ℤ) (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
          rw [zpow_natCast] at this
          exact this
        have h := congrArg (fun x : M => ((x : A q) : Equiv.Perm (ZMod q))) (congrArg τ r)
        simp only [map_mul, map_inv, map_pow, Subgroup.coe_mul, Subgroup.coe_inv,
          SubmonoidClass.coe_pow] at h
        rw [e, e', conj1] at h
        have pw : ∀ k : ℕ, f (1 : (ZMod q)ˣ) d ^ k = f 1 ((k : ZMod q) * d) := by
          intro k
          induction k with
          | zero => simp [f_one]
          | succ k ih =>
            rw [pow_succ, ih, f_mul, mul_one, Units.val_one, one_mul]
            congr 1; push_cast; ring
        rw [pw, ZMod.natCast_zmod_val] at h
        exact Units.ext (mul_right_cancel₀ d0 (f_injective h).2)
      exact ⟨(⟨d, d0⟩, d'), e, cu ▸ e'⟩
    choose z hz using img
    have inj : Function.Injective z := by
      intro τ τ' h
      have e1 : τ α = τ' α :=
        Subtype.ext (Subtype.ext ((hz τ).1.trans (h ▸ (hz τ').1.symm)))
      have e2 : τ β = τ' β :=
        Subtype.ext (Subtype.ext ((hz τ).2.trans (h ▸ (hz τ').2.symm)))
      have : (τ : M →* M) = τ' := by
        refine MonoidHom.eq_of_eqOn_dense gens ?_
        rintro x (rfl | rfl)
        · exact e1
        · exact e2
      exact MulEquiv.ext fun x => DFunLike.congr_fun this x
    refine (Nat.card_le_card_of_injective z inj).trans_eq ?_
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
  have cA := card_A q hq
  have fin : Finite (MulAut M) := Finite.of_injective (fun τ => (τ : M → M)) DFunLike.coe_injective
  have bij : Function.Bijective κ :=
    κinj.bijective_of_nat_card_le (by rw [cA, mul_comm]; exact bound)
  let e : MulAut M ≃* MulAut G := MulAut.congr ψ'.symm
  let total : A q ≃* MulAut G := (MulEquiv.ofBijective κ bij).trans e
  have cAut : Nat.card (MulAut G) = q * (q - 1) := (Nat.card_congr total.toEquiv).symm.trans cA
  have z := centre_trivial G p q hp hq hG na
  have cI : Nat.card (MulAut.conj : G →* MulAut G).range = p * q := by
    have inj : Function.Injective (MulAut.conj : G →* MulAut G) := by
      rw [injective_iff_map_eq_one]
      intro g hg
      have : g ∈ center G := by
        rw [mem_center_iff]
        intro x
        have := DFunLike.congr_fun hg x
        rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
        exact this.symm
      rwa [z, mem_bot] at this
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, hG]
  refine ⟨cAut, ⟨total⟩, cI, ?_, ⟨ψ⟩, fun τ => ?_⟩
  swap
  · let i : M ≃* N := subgroupOfEquivOfLe le
    obtain ⟨g, hg⟩ := bij.2 (MulAut.congr i.symm τ)
    refine ⟨g, g.2, fun x => ?_⟩
    have h := congrArg (fun k : MulAut M => (((k (i.symm x) : M) : A q) : Equiv.Perm (ZMod q))) hg
    simp only [κ, MulAut.conjNormal_apply] at h
    exact h.symm
  have h := (MulAut.conj : G →* MulAut G).range.card_mul_index
  rw [cI, cAut] at h
  obtain ⟨k, hk⟩ := hd
  rw [hk, Nat.mul_div_cancel_left _ hp.pos]
  rw [hk] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hq.pos) (h.trans (by ring))

/-- `x.grp.sylow.order-pq.17.solution` -/
theorem pq17 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (p ∣ q - 1 → Nat.card {t : (ZMod q)ˣ // t ^ p = 1} = p ∧
      ∀ u : (ZMod q)ˣ, u ^ p = 1 → u ≠ 1 →
        ∀ t : (ZMod q)ˣ, t ^ p = 1 ↔ t ∈ zpowers u) ∧
    (¬ p ∣ q - 1 → Nat.card {t : (ZMod q)ˣ // t ^ p = 1} = 1) := by
  have := Fact.mk hp
  have := Fact.mk hq
  constructor
  · intro hd
    obtain ⟨c, g⟩ := AffineMapsOfOrderPQ.roots hp hq hd
    refine ⟨c, fun u hu ne t => ⟨fun ht => ?_, ?_⟩⟩
    · obtain ⟨j, hj⟩ := (g u hu ne).2 t ht
      exact hj ▸ pow_mem (mem_zpowers u) j
    · rintro ⟨k, rfl⟩
      change (u ^ k) ^ p = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
  · intro hd
    have only : ∀ t : (ZMod q)ˣ, t ^ p = 1 → t = 1 := by
      intro t ht
      by_contra ne
      exact hd (orderOf_eq_prime ht ne ▸ ZMod.card_units q ▸ orderOf_dvd_card)
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((only a a.2).trans (only b b.2).symm)⟩, ⟨⟨1, one_pow p⟩⟩⟩

/-! ## Sylow subgroups of symmetric groups -/

open Equiv
open SharedS09Triangular (W)
open SharedS09Blocks (IsDigits Splitting copy exponent Blocks)

local instance factFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance factSeven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The Sylow subgroup built on a splitting by the digits of `n`. -/
lemma block_data (p : ℕ) [Fact p.Prime] {n r : ℕ} {a : ℕ → ℕ} (h : IsDigits p n r a) :
    ∃ e : Splitting p n r a, ∃ S : Sylow p (Perm (Fin n)),
      S.toSubgroup = (⨆ b, copy e b) ∧
      (∃ ψ : ((b : Blocks r a) → W p b.1) ≃* (⨆ b, copy e b : Subgroup (Perm (Fin n))),
        ∀ w b y, (ψ w : Perm (Fin n)) (e ⟨b, y⟩) =
          e ⟨b, (w b : Perm (Fin (p ^ (b.1 : ℕ)))) y⟩) ∧
      Nat.card (⨆ b, copy e b : Subgroup (Perm (Fin n))) = p ^ exponent p r a ∧
      ∀ T : Sylow p (Perm (Fin n)), Nat.card T = p ^ exponent p r a := by
  have C := SymmetricGroupsByLegendre.certificate p
  obtain ⟨e⟩ := C.splitting n r a h
  obtain ⟨S, hS⟩ := C.block_sylow n r a h e
  have c := C.block_order n r a h e
  refine ⟨e, S, hS, C.direct n r a e, c, fun T => ?_⟩
  rw [Nat.card_congr (Sylow.equiv T S).toEquiv, ← c, ← hS]

/-- `x.grp.sylow.sylow-in-concrete-groups.01.solution` -/
theorem sylow01 :
    (Nat.factorial 10 = 2 ^ 8 * 3 ^ 4 * 5 ^ 2 * 7) ∧
    ((∀ S : Sylow 2 (Perm (Fin 10)), Nat.card S = 2 ^ 8) ∧
      (∀ S : Sylow 3 (Perm (Fin 10)), Nat.card S = 3 ^ 4) ∧
      (∀ S : Sylow 5 (Perm (Fin 10)), Nat.card S = 5 ^ 2) ∧
      (∀ S : Sylow 7 (Perm (Fin 10)), Nat.card S = 7)) ∧
    (∃ S : Sylow 2 (Perm (Fin 10)), Nonempty (S ≃* W 2 3 × W 2 1) ∧
      Nat.card (W 2 3) = 2 ^ 7 ∧ Nat.card (W 2 1) = 2) ∧
    (∃ S : Sylow 3 (Perm (Fin 10)), Nonempty (S ≃* W 3 2) ∧ Nat.card (W 3 2) = 3 ^ 4 ∧
      ∃ x : Fin 10, ∀ g ∈ S, g x = x) ∧
    (∃ S : Sylow 5 (Perm (Fin 10)), Nonempty (S ≃* W 5 1 × W 5 1)) ∧
    (∃ S : Sylow 7 (Perm (Fin 10)), Nonempty (S ≃* W 7 1)) ∧
    (∀ p : ℕ, [Fact p.Prime] → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 →
      W p 1 = zpowers (SharedS09Triangular.shift 0) ∧
      (SharedS09Triangular.shift (p := p) 0).IsCycle) ∧
    ((Nat.factorial 100).factorization 2 = 97 ∧ (Nat.factorial 100).factorization 3 = 48 ∧
      (50 + 25 + 12 + 6 + 3 + 1 : ℕ) = 97 ∧ (33 + 11 + 3 + 1 : ℕ) = 48) := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  -- the digits of 10
  have d2 : IsDigits 2 10 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0) :=
    ⟨fun j _ => by split_ifs <;> omega, by decide⟩
  have d3 : IsDigits 3 10 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0) :=
    ⟨fun j _ => by split_ifs <;> omega, by decide⟩
  have d5 : IsDigits 5 10 1 (fun j => if j = 1 then 2 else 0) :=
    ⟨fun j _ => by split_ifs <;> omega, by decide⟩
  have d7 : IsDigits 7 10 1 (fun j => if j = 0 then 3 else if j = 1 then 1 else 0) :=
    ⟨fun j _ => by split_ifs <;> omega, by decide⟩
  obtain ⟨e2, S2, h2, ⟨ψ2, -⟩, c2, all2⟩ := block_data 2 d2
  obtain ⟨e3, S3, h3, ⟨ψ3, a3⟩, c3, all3⟩ := block_data 3 d3
  obtain ⟨e5, S5, h5, ⟨ψ5, -⟩, c5, all5⟩ := block_data 5 d5
  obtain ⟨e7, S7, h7, ⟨ψ7, -⟩, c7, all7⟩ := block_data 7 d7
  have x2 : exponent 2 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0) = 8 := by decide
  have x3 : exponent 3 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0) = 4 := by decide
  have x5 : exponent 5 1 (fun j => if j = 1 then 2 else 0) = 2 := by decide
  have x7 : exponent 7 1 (fun j => if j = 0 then 3 else if j = 1 then 1 else 0) = 1 := by decide
  have o (p : ℕ) [Fact p.Prime] (k : ℕ) : Nat.card (W p k) = p ^ ∑ i ∈ Finset.range k, p ^ i :=
    (SymmetricGroupsByLegendre.certificate p).order k
  have triv (p : ℕ) [Fact p.Prime] (w : W p 0) : w = 1 := by
    have h : (w : Perm (Fin (p ^ 0))) ∈ (⊥ : Subgroup (Perm (Fin (p ^ 0)))) :=
      le_of_eq (SymmetricGroupsByLegendre.certificate p).zero w.2
    exact Subtype.ext (mem_bot.mp h)
  have iso {p : ℕ} [Fact p.Prime] {S : Sylow p (Perm (Fin 10))} {H : Subgroup (Perm (Fin 10))}
      (h : S.toSubgroup = H) {B : Type} [Group B] (i : H ≃* B) : Nonempty (S ≃* B) :=
    ⟨(MulEquiv.subgroupCongr h).trans i⟩
  refine ⟨by decide, ⟨fun S => x2 ▸ all2 S, fun S => x3 ▸ all3 S, fun S => x5 ▸ all5 S,
    fun S => by rw [all7 S, x7, pow_one]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let b8 : Blocks 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0) := ⟨3, ⟨0, by decide⟩⟩
    let b2 : Blocks 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0) := ⟨1, ⟨0, by decide⟩⟩
    have two : ∀ b : Blocks 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0), b = b8 ∨ b = b2 := by
      decide
    let F : ((b : Blocks 3 (fun j => if j = 1 ∨ j = 3 then 1 else 0)) → W 2 b.1) →*
        W 2 3 × W 2 1 :=
      MonoidHom.prod (Pi.evalMonoidHom _ b8) (Pi.evalMonoidHom _ b2)
    have inj : Function.Injective F := by
      intro v w h
      funext b
      rcases two b with rfl | rfl
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have n8 : Nat.card (W 2 3) = 2 ^ 7 := by rw [o 2 3]; rfl
    have n2 : Nat.card (W 2 1) = 2 := by rw [o 2 1]; rfl
    have bij : Function.Bijective F := by
      have : Finite (W 2 3 × W 2 1) := inferInstance
      refine (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
      rw [Nat.card_congr ψ2.toEquiv, c2, x2, Nat.card_prod, n8, n2]
      norm_num
    exact ⟨S2, iso h2 (ψ2.symm.trans (MulEquiv.ofBijective F bij)), n8, n2⟩
  · let b9 : Blocks 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0) := ⟨2, ⟨0, by decide⟩⟩
    let b1 : Blocks 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0) := ⟨0, ⟨0, by decide⟩⟩
    have two : ∀ b : Blocks 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0), b = b9 ∨ b = b1 := by
      decide
    let F : ((b : Blocks 2 (fun j => if j = 0 ∨ j = 2 then 1 else 0)) → W 3 b.1) →* W 3 2 :=
      Pi.evalMonoidHom _ b9
    have inj : Function.Injective F := by
      intro v w h
      funext b
      rcases two b with rfl | rfl
      · exact h
      · exact (triv 3 (v b1)).trans (triv 3 (w b1)).symm
    have n9 : Nat.card (W 3 2) = 3 ^ 4 := by rw [o 3 2]; rfl
    have bij : Function.Bijective F := by
      refine (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
      rw [Nat.card_congr ψ3.toEquiv, c3, x3, n9]
    refine ⟨S3, iso h3 (ψ3.symm.trans (MulEquiv.ofBijective F bij)), n9,
      e3 ⟨b1, ⟨0, pow_pos (by norm_num) _⟩⟩, fun g hg => ?_⟩
    have hg' : g ∈ (⨆ b, copy e3 b : Subgroup (Perm (Fin 10))) := h3 ▸ hg
    have key := a3 (ψ3.symm ⟨g, hg'⟩) b1 ⟨0, pow_pos (by norm_num) _⟩
    rw [MulEquiv.apply_symm_apply] at key
    have t : ((ψ3.symm ⟨g, hg'⟩) b1) = 1 := triv 3 _
    rw [t] at key
    exact key
  · let c0 : Blocks 1 (fun j => if j = 1 then 2 else 0) := ⟨1, ⟨0, by decide⟩⟩
    let c1 : Blocks 1 (fun j => if j = 1 then 2 else 0) := ⟨1, ⟨1, by decide⟩⟩
    have two : ∀ b : Blocks 1 (fun j => if j = 1 then 2 else 0), b = c0 ∨ b = c1 := by
      decide
    let F : ((b : Blocks 1 (fun j => if j = 1 then 2 else 0)) → W 5 b.1) →* W 5 1 × W 5 1 :=
      MonoidHom.prod (Pi.evalMonoidHom _ c0) (Pi.evalMonoidHom _ c1)
    have inj : Function.Injective F := by
      intro v w h
      funext b
      rcases two b with rfl | rfl
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    have bij : Function.Bijective F := by
      refine (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
      rw [Nat.card_congr ψ5.toEquiv, c5, x5, Nat.card_prod, o 5 1]
      rfl
    exact ⟨S5, iso h5 (ψ5.symm.trans (MulEquiv.ofBijective F bij))⟩
  · let c7' : Blocks 1 (fun j => if j = 0 then 3 else if j = 1 then 1 else 0) :=
      ⟨1, ⟨0, by decide⟩⟩
    have two : ∀ b : Blocks 1 (fun j => if j = 0 then 3 else if j = 1 then 1 else 0),
        b = c7' ∨ (b.1 : ℕ) = 0 := by
      decide
    let F : ((b : Blocks 1 (fun j => if j = 0 then 3 else if j = 1 then 1 else 0)) → W 7 b.1) →*
        W 7 1 := Pi.evalMonoidHom _ c7'
    have inj : Function.Injective F := by
      intro v w h
      funext b
      rcases two b with rfl | hb
      · exact h
      · have : ∀ k, k = 0 → ∀ x y : W 7 k, x = y := by
          rintro k rfl x y
          exact (triv 7 x).trans (triv 7 y).symm
        exact this _ hb _ _
    have bij : Function.Bijective F := by
      refine (Nat.bijective_iff_injective_and_card F).mpr ⟨inj, ?_⟩
      rw [Nat.card_congr ψ7.toEquiv, c7, x7, o 7 1]
      rfl
    exact ⟨S7, iso h7 (ψ7.symm.trans (MulEquiv.ofBijective F bij))⟩
  · intro p _ _
    obtain ⟨h1, h2, -⟩ := (SymmetricGroupsByLegendre.certificate p).one
    exact ⟨h1, h2⟩
  · have fl (p : ℕ) (hp : p.Prime) (h : Nat.log p 100 < 7) :
        (Nat.factorial 100).factorization p = ∑ i ∈ Finset.Ico 1 7, 100 / p ^ i :=
      Nat.factorization_factorial hp h
    refine ⟨?_, ?_, by norm_num, by norm_num⟩
    · rw [fl 2 (by norm_num) (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]; decide
    · rw [fl 3 (by norm_num) (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))]; decide

/-- `x.grp.sylow.sylow-in-concrete-groups.03.solution` -/
theorem sylow03 :
    Nat.card {σ : Perm (ZMod 7) // orderOf σ = 7} = 720 ∧
    (∀ S : Sylow 7 (Perm (ZMod 7)), Nat.card {σ // σ ∈ S ∧ orderOf σ = 7} = 6) ∧
    (∀ S T : Sylow 7 (Perm (ZMod 7)), S ≠ T → S.toSubgroup ⊓ T.toSubgroup = ⊥) ∧
    Nat.card (Sylow 7 (Perm (ZMod 7))) = 120 ∧
    (∀ P : Sylow 7 (Perm (ZMod 7)),
      Nat.card (normalizer (P : Set (Perm (ZMod 7)))) = 42) ∧
    (∀ g : Perm (ZMod 7),
      g ∈ normalizer (zpowers (SymmetricGroupOfPrimeDegree.shift 7) : Set (Perm (ZMod 7))) ↔
        ∃ a b : ZMod 7, a ≠ 0 ∧ ∀ x, g x = a * x + b) ∧
    (∀ x : ZMod 7, SymmetricGroupOfPrimeDegree.shift 7 x = x + 1) ∧
    Nat.factorial 6 = 720 ∧ (720 : ℤ) = 7 * 103 - 1 ∧ (Nat.factorial 6 : ℤ) ≡ -1 [ZMOD 7] := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have D := SymmetricGroupOfPrimeDegree.by_counting_cycles 7
  have cnt : Nat.card (Sylow 7 (Perm (ZMod 7))) = 120 := by rw [D.count]; rfl
  have e (σ : Perm (ZMod 7)) := SymmetricGroupOfPrimeDegree.isPCycle_iff (p := 7) σ
  refine ⟨(Nat.card_congr (Equiv.subtypeEquivRight fun σ => (e σ).symm)).trans
      (D.count_cycles.trans (by decide)),
    fun S => (Nat.card_congr (Equiv.subtypeEquivRight fun σ =>
      and_congr_right fun _ => (e σ).symm)).trans (D.cycles S), D.meet, cnt, fun P => ?_, D.normaliser, fun x => rfl, by decide, by norm_num, by decide⟩
  have h := card_mul_index (normalizer (P : Set (Perm (ZMod 7))))
  rw [← P.card_eq_index_normalizer, cnt, Nat.card_perm, Nat.card_zmod,
    show Nat.factorial 7 = 42 * 120 by decide] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h

end Arche.Lessons.Sol.L5.C12
