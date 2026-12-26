import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A non-abelian group of order `p q` acts on the `q` cosets of a subgroup of order `p` as the
group of the affine maps `x ↦ c x + d` of `ℤ/q` with `c ^ p = 1`. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.NonabelianOrderPQIsAffine

open Subgroup

/-- `Aff_p(q)`: the permutations `x ↦ c x + d` of `ℤ/q` with `c ^ p = 1`. -/
def Aff (p q : ℕ) [Fact p.Prime] : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {f | ∃ c d : ZMod q, c ^ p = 1 ∧ ∀ x, f x = c * x + d}
  one_mem' := ⟨1, 0, one_pow p, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨c, d, hc, hf⟩ ⟨c', d', hc', hg⟩
    refine ⟨c * c', c * d' + d, by rw [mul_pow, hc, hc', one_mul], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]
    ring
  inv_mem' := by
    rintro f ⟨c, d, hc, hf⟩
    have pos : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have cc : c * c ^ (p - 1) = 1 := by rw [mul_pow_sub_one pos, hc]
    refine ⟨c ^ (p - 1), -(c ^ (p - 1) * d), by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow],
      fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    linear_combination (d - x) * cc

universe u
variable {G : Type u} [Group G] [Finite G]

/-- Atom: `grp.sylow.nonabelian-order-pq-is-affine.proof-cosets-in-coordinates`. The first
conclusion recalls from grp.sylow.order-pq-relation that the exponent `s` exists. -/
theorem affine {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (lt : p < q)
    (hG : Nat.card G = p * q) (nonabelian : ¬ ∀ x y : G, x * y = y * x)
    (a b : G) (ha : orderOf a = q) (hb : orderOf b = p) :
    (∃! s : ℕ, 1 ≤ s ∧ s ≤ q - 1 ∧ b * a * b⁻¹ = a ^ s) ∧
    ∀ s : ℕ, b * a * b⁻¹ = a ^ s →
      ∃ e : ZMod q ≃ G ⧸ zpowers b,
        (∀ i : ℤ, e i = ((a ^ i : G) : G ⧸ zpowers b)) ∧
        (∀ x, a • e x = e (x + 1)) ∧ (∀ x, b • e x = e (s * x)) ∧
        FaithfulSMul G (G ⧸ zpowers b) ∧
        ∃ φ : G ≃* Aff p q,
          (∀ g x, e ((φ g : Equiv.Perm (ZMod q)) x) = g • e x) ∧
          (∀ x, (φ a : Equiv.Perm (ZMod q)) x = x + 1) ∧
          (∀ x, (φ b : Equiv.Perm (ZMod q)) x = s * x) := by
  classical
  have cQ : Nat.card (zpowers a) = q := (Nat.card_zpowers a).trans ha
  have cP : Nat.card (zpowers b) = p := (Nat.card_zpowers b).trans hb
  have cop : Nat.Coprime (Nat.card (zpowers a)) (Nat.card (zpowers b)) := by
    rw [cQ, cP]; exact (Nat.coprime_primes hq.out hp.out).2 lt.ne'
  -- G = QP and Q ∩ P = 1
  have comp : IsComplement' (zpowers a) (zpowers b) :=
    isComplement'_of_coprime (by rw [cQ, cP, hG, mul_comm]) cop
  have disj : ∀ x, x ∈ zpowers a → x ∈ zpowers b → x = 1 := fun x h1 h2 =>
    disjoint_def.1 comp.disjoint h1 h2
  have gen : zpowers a ⊔ zpowers b = ⊤ := comp.sup_eq_top
  have indexQ : (zpowers a).index = p := by
    have := (zpowers a).card_mul_index
    rw [cQ, hG, mul_comm p q] at this
    exact Nat.eq_of_mul_eq_mul_left hq.out.pos this
  have nQ : (zpowers a).Normal := by
    apply normal_of_index_eq_minFac_card
    rw [indexQ, hG]
    apply le_antisymm
    · refine (Nat.le_minFac.2 fun r hr d => ?_).resolve_left
        fun h => hp.out.one_lt.ne' (Nat.dvd_one.1 (h ▸ dvd_mul_right p q))
      rcases (hr.dvd_mul).1 d with d | d
      · exact ((Nat.prime_dvd_prime_iff_eq hr hp.out).1 d).ge
      · exact ((Nat.prime_dvd_prime_iff_eq hr hq.out).1 d) ▸ lt.le
    · exact Nat.minFac_le_of_dvd hp.out.two_le (dvd_mul_right p q)
  have a1 : a ≠ 1 := fun h => hq.out.one_lt.ne (by rw [← ha, h, orderOf_one])
  refine ⟨?_, fun s hs => ?_⟩
  · -- the relation between the generators
    have mem : b * a * b⁻¹ ∈ zpowers a := nQ.conj_mem a (mem_zpowers a) b
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf, ha] at mem
    obtain ⟨s, hs, e⟩ := Finset.mem_image.1 mem
    have hs' := Finset.mem_range.1 hs
    have e' : a ^ s = b * a * b⁻¹ := e
    have s0 : s ≠ 0 := by
      rintro rfl
      rw [pow_zero, eq_comm, conj_eq_one_iff] at e'
      exact a1 e'
    refine ⟨s, ⟨by omega, by omega, e'.symm⟩, ?_⟩
    rintro t ⟨-, t2, ht⟩
    exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, ha]; omega) (by rw [Set.mem_Iio, ha]; omega)
      (ht.symm.trans e'.symm)
  · -- coordinates on the cosets
    have conj (i : ℤ) : b * a ^ i * b⁻¹ = a ^ ((s : ℤ) * i) := by
      rw [← conj_zpow, hs, zpow_mul, zpow_natCast]
    have zero (i : ℤ) : a ^ i = 1 ↔ (i : ZMod q) = 0 := by
      rw [← orderOf_dvd_iff_zpow_eq_one, ha, ZMod.intCast_zmod_eq_zero_iff_dvd]
    let f : ZMod q → G ⧸ zpowers b := fun x => ((a ^ (x.val : ℤ) : G) : G ⧸ zpowers b)
    have hf (i j : ℤ) : ((a ^ i : G) : G ⧸ zpowers b) = ((a ^ j : G) : G ⧸ zpowers b) ↔
        (i : ZMod q) = j := by
      rw [QuotientGroup.eq, ← zpow_neg, ← zpow_add]
      constructor
      · intro h
        have := (zero _).1 (disj _ (zpow_mem (mem_zpowers a) _) h)
        push_cast at this
        linear_combination -this
      · intro h
        rw [(zero _).2 (by push_cast; rw [h]; ring)]
        exact one_mem _
    have inj : Function.Injective f := fun x y h => by
      have := (hf _ _).1 h
      simpa using this
    have cards : Nat.card (ZMod q) = Nat.card (G ⧸ zpowers b) := by
      have := (zpowers b).card_mul_index
      rw [cP, hG] at this
      rw [Nat.card_zmod, ← index_eq_card]
      exact (Nat.eq_of_mul_eq_mul_left hp.out.pos this).symm
    let e : ZMod q ≃ G ⧸ zpowers b :=
      Equiv.ofBijective f (inj.bijective_of_nat_card_le cards.ge)
    have he (i : ℤ) : e i = ((a ^ i : G) : G ⧸ zpowers b) := (hf _ _).2 (by simp)
    have lift (x : ZMod q) : ∃ i : ℤ, (i : ZMod q) = x := ⟨x.val, by simp⟩
    -- the action of the two generators
    have actA (x) : a • e x = e (x + 1) := by
      obtain ⟨i, rfl⟩ := lift x
      rw [show (i : ZMod q) + 1 = ((i + 1 : ℤ) : ZMod q) by push_cast; rfl, he, he,
        add_comm, zpow_add, zpow_one]
      rfl
    have actB (x) : b • e x = e (s * x) := by
      obtain ⟨i, rfl⟩ := lift x
      rw [show (s : ZMod q) * i = (((s : ℤ) * i : ℤ) : ZMod q) by push_cast; rfl, he, he, ← conj]
      change ((b * a ^ i : G) : G ⧸ zpowers b) = _
      rw [QuotientGroup.eq]
      have : (b * a ^ i)⁻¹ * (b * a ^ i * b⁻¹) = b⁻¹ := by group
      rw [this]
      exact inv_mem (mem_zpowers b)
    -- the homomorphism to the permutations of ZMod q
    let lam : G →* Equiv.Perm (ZMod q) :=
      (e.symm.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ zpowers b))
    have hl (g : G) (x) : e (lam g x) = g • e x := by
      change e (e.symm (g • e.symm.symm x)) = _
      simp
    have la (x) : lam a x = x + 1 := e.injective ((hl a x).trans (actA x))
    have lb (x) : lam b x = s * x := e.injective ((hl b x).trans (actB x))
    have lapow (n : ℕ) (x) : (lam a ^ n) x = x + n := by
      induction n generalizing x with
      | zero => simp
      | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, la, ih]; push_cast; ring
    have lbpow (n : ℕ) (x) : (lam b ^ n) x = (s : ZMod q) ^ n * x := by
      induction n generalizing x with
      | zero => simp
      | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, lb, ih]; ring
    -- s has order p modulo q
    have sp : (s : ZMod q) ^ p = 1 := by
      have := lbpow p 1
      rw [← map_pow, ← hb, pow_orderOf_eq_one, map_one lam, hb, mul_one] at this
      exact this.symm
    have s1 : (s : ZMod q) ≠ 1 := by
      intro h
      apply nonabelian
      have ab : b * a = a * b := by
        have : a ^ ((s : ℤ) * 1) = a ^ (1 : ℤ) := by
          rw [← mul_inv_eq_one, ← zpow_neg, ← zpow_add, zero]
          push_cast
          rw [h]; ring
        have c := conj 1
        rw [this, zpow_one] at c
        exact mul_inv_eq_iff_eq_mul.1 c
      have hc : ∀ x y : G, x ∈ closure {a, b} → y ∈ closure {a, b} → x * y = y * x := by
        intro x y hx hy
        have ca : closure ({a, b} : Set G) ≤ centralizer {a, b} := by
          rw [closure_le]
          rintro z (rfl | rfl) w (rfl | rfl)
          · rfl
          · exact ab
          · exact ab.symm
          · rfl
        have cc : closure ({a, b} : Set G) ≤ centralizer (closure ({a, b} : Set G) : Set G) := by
          rw [closure_le]
          intro z hz w hw
          exact (ca hw z hz).symm
        exact (cc hx y hy).symm
      have top : closure ({a, b} : Set G) = ⊤ := by
        rw [eq_top_iff, ← gen, sup_le_iff, zpowers_le, zpowers_le]
        exact ⟨subset_closure (by simp), subset_closure (by simp)⟩
      exact fun x y => hc x y (top ▸ mem_top x) (top ▸ mem_top y)
    have prim : IsPrimitiveRoot (s : ZMod q) p :=
      IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime sp s1)
    -- the image of lam lies in Aff, and is all of it
    have into : ∀ g, lam g ∈ Aff p q := by
      have : (⊤ : Subgroup G) ≤ (Aff p q).comap lam := by
        rw [← gen, sup_le_iff, zpowers_le, zpowers_le]
        exact ⟨⟨1, 1, one_pow p, fun x => by rw [la, one_mul]⟩,
          ⟨s, 0, sp, fun x => by rw [lb, add_zero]⟩⟩
      exact fun g => this (mem_top g)
    let μ : G →* Aff p q := lam.codRestrict (Aff p q) into
    have onto : Function.Surjective μ := by
      rintro ⟨g, c, d, hc, hg⟩
      obtain ⟨j, -, rfl⟩ := prim.eq_pow_of_pow_eq_one hc
      refine ⟨a ^ d.val * b ^ j, Subtype.ext (Equiv.ext fun x => ?_)⟩
      change lam (a ^ d.val * b ^ j) x = g x
      rw [map_mul, map_pow, map_pow, Equiv.Perm.mul_apply, lbpow, lapow, hg]
      simp
    -- Aff has at least p q elements
    have size : Nat.card G ≤ Nat.card (Aff p q) := by
      let h : Fin p × ZMod q → Aff p q := fun y =>
        ⟨lam (a ^ y.2.val * b ^ (y.1 : ℕ)), into _⟩
      have hh (y : Fin p × ZMod q) (x) :
          (h y : Equiv.Perm (ZMod q)) x = (s : ZMod q) ^ (y.1 : ℕ) * x + y.2 := by
        change lam (a ^ y.2.val * b ^ (y.1 : ℕ)) x = _
        rw [map_mul, map_pow, map_pow, Equiv.Perm.mul_apply, lbpow, lapow]
        simp
      have hinj : Function.Injective h := by
        rintro ⟨i, d⟩ ⟨j, d'⟩ E
        have E' (x) := congrArg (fun k : Aff p q => (k : Equiv.Perm (ZMod q)) x) E
        simp only [hh] at E'
        have E0 := E' 0
        have E1 := E' 1
        simp only [mul_zero, zero_add, mul_one] at E0 E1
        subst E0
        have := prim.pow_inj i.2 j.2 (add_right_cancel E1)
        exact Prod.ext (Fin.ext this) rfl
      have := Nat.card_le_card_of_injective h hinj
      rwa [Nat.card_prod, Nat.card_fin, Nat.card_zmod, ← hG] at this
    have bij : Function.Bijective μ := onto.bijective_of_nat_card_le size
    refine ⟨e, he, actA, actB, ⟨fun {g g'} hgg => bij.1 (Subtype.ext (Equiv.ext fun x => ?_))⟩,
      MulEquiv.ofBijective μ bij, hl, la, lb⟩
    exact e.injective ((hl g x).trans ((hgg _).trans (hl g' x).symm))

end Arche.Lessons.Catalogue.Sylow.NonabelianOrderPQIsAffine
