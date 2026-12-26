import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic

/-!
# Groups whose centre has index `p ^ 2`

The group may be infinite. Two proofs: two generators modulo the centre, and centralisers first.
-/

namespace Arche.Lessons.PGroups.CentralQuotientPSquared

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

section Common

/-- The quotient by the centre is commutative and not cyclic. -/
theorem quotient_comm (h : (center G).index = p ^ 2) :
    IsMulCommutative (G ⧸ center G) ∧ ¬ IsCyclic (G ⧸ center G) := by
  refine ⟨IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) h, fun hc => ?_⟩
  have := isMulCommutative_of_isCyclic_quotient_center_self G
  have ht : center G = ⊤ := center_eq_top_iff.2 this
  rw [ht, index_top] at h
  exact (Nat.one_lt_pow two_ne_zero hp.out.one_lt).ne h

/-- `G' ≤ Z(G)`. -/
theorem derived_le (h : (center G).index = p ^ 2) : commutator G ≤ center G :=
  Normal.quotient_commutative_iff_commutator_le.1 (quotient_comm h).1

/-- The `p`-th power of every element is central. -/
theorem pow_mem (h : (center G).index = p ^ 2) (g : G) : g ^ p ∈ center G := by
  have : Finite (G ⧸ center G) := 
    Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero 2 hp.out.ne_zero))
  have hd : orderOf (g : G ⧸ center G) ∣ p ^ 2 := h ▸ orderOf_dvd_natCard (g : G ⧸ center G)
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).1 hd
  have h2 : k ≠ 2 := by
    rintro rfl
    exact (quotient_comm h).2 (isCyclic_of_orderOf_eq_card (g : G ⧸ center G) (by rw [e]; exact h.symm))
  refine (QuotientGroup.eq_one_iff (g ^ p)).1 ?_
  exact orderOf_dvd_iff_pow_eq_one.1 (e ▸ (pow_dvd_pow p (by omega : k ≤ 1)).trans (by rw [pow_one]))

/-- A commutative group of order `p ^ 2` in which every `p`-th power is trivial is a plane over the
field with `p` elements. -/
theorem plane {A : Type*} [CommGroup A] (hA : Nat.card A = p ^ 2) (h : ∀ a : A, a ^ p = 1) :
    Nonempty (A ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) h
  have : Finite (Additive A) :=
    Nat.finite_of_card_ne_zero (α := A) (by rw [hA]; exact pow_ne_zero 2 hp.out.ne_zero)
  have : Module.Finite (ZMod p) (Additive A) := Module.Finite.of_finite
  have hr : Module.finrank (ZMod p) (Additive A) = Module.finrank (ZMod p) (ZMod p × ZMod p) := by
    have c := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive A)
    rw [Nat.card_zmod] at c
    have := Nat.pow_right_injective hp.out.two_le (c.symm.trans hA)
    rw [this, Module.finrank_prod, Module.finrank_self]
  let e := (LinearEquiv.ofFinrankEq (Additive A) (ZMod p × ZMod p) hr).toAddEquiv
  exact ⟨(AddEquiv.toMultiplicativeRight e).trans (MulEquiv.prodMultiplicative _ _)⟩

/-- Part 1: the quotient by the centre is not cyclic, so it is `C_p × C_p`. -/
theorem quotient_iso (h : (center G).index = p ^ 2) :
    Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  let _ : CommGroup (G ⧸ center G) := { (inferInstance : Group (G ⧸ center G)) with
    mul_comm := (quotient_comm h).1.is_comm.comm }
  refine plane h fun v => ?_
  induction v using QuotientGroup.induction_on with | H g =>
  exact (QuotientGroup.eq_one_iff (g ^ p)).2 (pow_mem h g)

/-- A subgroup strictly between the centre and the group has index `p`. -/
theorem index_between (h : (center G).index = p ^ 2) {L : Subgroup G} (h1 : center G < L)
    (h2 : L ≠ ⊤) : L.index = p := by
  have e := relIndex_mul_index h1.le
  rw [h] at e
  obtain ⟨k, hk, hL⟩ := (Nat.dvd_prime_pow hp.out).1 (Dvd.intro_left _ e)
  have k0 : k ≠ 0 := by
    rintro rfl; exact h2 (index_eq_one.1 (by rw [hL, pow_zero]))
  have k2 : k ≠ 2 := by
    rintro rfl
    rw [hL] at e
    have := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) (e.trans (one_mul _).symm)
    exact not_le_of_gt h1 (relIndex_eq_one.1 this)
  rw [hL, show k = 1 by omega, pow_one]

omit hp in
theorem mem_centralizer {g h : G} : h ∈ centralizer ({g} : Set G) ↔ ⁅h, g⁆ = 1 := by
  rw [mem_centralizer_singleton_iff, commutatorElement_eq_one_iff_mul_comm]; exact Iff.rfl

/-- The centraliser of an element outside the centre has index `p`. -/
theorem index_centralizer (h : (center G).index = p ^ 2) {g : G} (hg : g ∉ center G) :
    (centralizer ({g} : Set G)).index = p := by
  refine index_between h (lt_of_le_of_ne (center_le_centralizer _) fun e => hg ?_) fun e => hg ?_
  · rw [e]; exact mem_centralizer_singleton_iff.2 rfl
  · exact mem_center_iff.2 fun x => mem_centralizer_singleton_iff.1 (e ▸ mem_top x)

/-- When commutators are central, `h ↦ [h, g]` is a homomorphism. -/
def commHom (hZ : commutator G ≤ center G) (g : G) : G →* G :=
  MonoidHom.mk' (fun h => ⁅h, g⁆) fun a b => by
    have hb : ⁅b, g⁆ ∈ center G := hZ (commutator_mem_commutator (mem_top b) (mem_top g))
    calc ⁅a * b, g⁆ = a * ⁅b, g⁆ * a⁻¹ * ⁅a, g⁆ := by simp only [commutatorElement_def]; group
      _ = ⁅b, g⁆ * ⁅a, g⁆ := by rw [mem_center_iff.1 hb a, mul_inv_cancel_right]
      _ = ⁅a, g⁆ * ⁅b, g⁆ := (mem_center_iff.1 hb _).symm

omit hp in
theorem commHom_apply (hZ : commutator G ≤ center G) (g h : G) : commHom hZ g h = ⁅h, g⁆ := rfl

omit hp in
theorem isConj_iff_commutator {g y : G} : IsConj g y ↔ ∃ h : G, ⁅h, g⁆ * g = y := by
  simp only [isConj_iff, commutatorElement_def, inv_mul_cancel_right]

theorem exists_noncommuting (h : (center G).index = p ^ 2) : ∃ x y : G, ⁅x, y⁆ ≠ 1 := by
  by_contra H; push Not at H
  have : center G = ⊤ := top_unique fun x _ => mem_center_iff.2 fun g =>
    commutatorElement_eq_one_iff_mul_comm.1 (H g x)
  rw [this, index_top] at h
  exact (Nat.one_lt_pow two_ne_zero hp.out.one_lt).ne h

end Common

section TwoGenerators

/-- Two elements whose cosets generate the quotient: every element is `x^a y^b u` with `u` central. -/
theorem exists_generators (h : (center G).index = p ^ 2) : ∃ x y : G, ∀ g : G,
    ∃ a b : ℤ, ∃ u ∈ center G, g = x ^ a * y ^ b * u := by
  obtain ⟨e⟩ := quotient_iso h
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (e.symm (Multiplicative.ofAdd 1, 1))
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (e.symm (1, Multiplicative.ofAdd 1))
  refine ⟨x, y, fun g => ?_⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (e g).1.toAdd
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective (e g).2.toAdd
  refine ⟨a, b, (x ^ a * y ^ b)⁻¹ * g, QuotientGroup.eq.1 (e.injective ?_),
    (mul_inv_cancel_left _ _).symm⟩
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, hx, hy, map_mul, map_zpow,
    map_zpow, e.apply_symm_apply, e.apply_symm_apply]
  refine Prod.ext ?_ ?_
  · change Multiplicative.ofAdd (1 : ZMod p) ^ a * 1 ^ b = _
    rw [one_zpow, mul_one, ← ofAdd_zsmul, zsmul_one, ha]; rfl
  · change 1 ^ a * Multiplicative.ofAdd (1 : ZMod p) ^ b = _
    rw [one_zpow, one_mul, ← ofAdd_zsmul, zsmul_one, hb]; rfl

/-- The commutator of `x^a y^b u` and `x^c y^d v` is `[x, y]^(ad - bc)`. -/
theorem commutator_formula (hZ : commutator G ≤ center G) (x y u v : G) (hu : u ∈ center G)
    (hv : v ∈ center G) (a b c d : ℤ) :
    ⁅x ^ a * y ^ b * u, x ^ c * y ^ d * v⁆ = ⁅x, y⁆ ^ (a * d - b * c) := by
  -- one variable at a time
  have left (s t w k : G) (i j : ℤ) (hw : w ∈ center G) :
      ⁅s ^ i * t ^ j * w, k⁆ = ⁅s, k⁆ ^ i * ⁅t, k⁆ ^ j := by
    have hw1 : ⁅w, k⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hw k).symm
    rw [← commHom_apply hZ, map_mul, map_mul, map_zpow, map_zpow, commHom_apply, commHom_apply,
      commHom_apply, hw1, mul_one]
  have hx : ⁅x, x ^ c * y ^ d * v⁆ = ⁅x, y⁆ ^ d := by
    rw [← commutatorElement_inv, left _ _ _ _ _ _ hv, commutatorElement_self, one_zpow, one_mul,
      ← inv_zpow, commutatorElement_inv]
  have hy : ⁅y, x ^ c * y ^ d * v⁆ = ⁅x, y⁆ ^ (-c) := by
    rw [← commutatorElement_inv, left _ _ _ _ _ _ hv, commutatorElement_self, one_zpow, mul_one,
      zpow_neg]
  rw [left _ _ _ _ _ _ hu, hx, hy, ← zpow_mul, ← zpow_mul, ← zpow_add]
  congr 1; ring

/-- `grp.pgroups.central-quotient-of-order-p-squared.proof-two-generators-modulo-the-centre`. -/
theorem by_two_generators (h : (center G).index = p ^ 2) :
    (Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
      commutator G ≤ center G) ∧
    (Nat.card (commutator G) = p ∧ ∀ c ∈ commutator G, ∃ a b : G, ⁅a, b⁆ = c) ∧
    ∀ g ∉ center G, {y | IsConj g y} = (fun c => g * c) '' (commutator G : Set G) ∧
      {y | IsConj g y}.ncard = p := by
  have hZ := derived_le h
  obtain ⟨x, y, hxy⟩ := exists_generators h
  -- every commutator is a power of `[x, y]`
  have hpow (g k : G) : ∃ n : ℤ, ⁅g, k⁆ = ⁅x, y⁆ ^ n := by
    obtain ⟨a, b, u, hu, rfl⟩ := hxy g
    obtain ⟨c, d, v, hv, rfl⟩ := hxy k
    exact ⟨_, commutator_formula hZ x y u v hu hv a b c d⟩
  have hG' : commutator G = zpowers ⁅x, y⁆ := by
    refine le_antisymm (Subgroup.commutator_le.2 fun g _ k _ => ?_) (zpowers_le.2
      (commutator_mem_commutator (mem_top x) (mem_top y)))
    obtain ⟨n, hn⟩ := hpow g k
    exact ⟨n, hn.symm⟩
  have h1 : ⁅x, y⁆ ^ p = 1 := by
    rw [← commHom_apply hZ, ← map_pow, commHom_apply]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (pow_mem h x) y).symm
  have h2 : ⁅x, y⁆ ≠ 1 := fun e => by
    obtain ⟨g, k, hgk⟩ := exists_noncommuting h
    obtain ⟨n, hn⟩ := hpow g k
    exact hgk (by rw [hn, e, one_zpow])
  have hcard : Nat.card (commutator G) = p := by
    rw [hG', Nat.card_zpowers, orderOf_eq_prime h1 h2]
  refine ⟨⟨quotient_iso h, hZ⟩, ⟨hcard, fun c hc => ?_⟩, fun g hg => ?_⟩
  · rw [hG'] at hc
    obtain ⟨n, rfl⟩ := hc
    exact ⟨x ^ n, y, by rw [← commHom_apply hZ, map_zpow, commHom_apply]⟩
  · have hsub : {y | IsConj g y} ⊆ (fun c => g * c) '' (commutator G : Set G) := by
      intro z hz
      obtain ⟨k, rfl⟩ := isConj_iff_commutator.1 hz
      have hc : ⁅k, g⁆ ∈ commutator G := commutator_mem_commutator (mem_top k) (mem_top g)
      exact ⟨_, hc, mem_center_iff.1 (hZ hc) g⟩
    -- the orbit-stabiliser theorem for conjugation
    have horb : {y | IsConj g y}.ncard = p := by
      have o := MulAction.index_stabilizer (ConjAct G) g
      have e1 : MulAction.orbit (ConjAct G) g = {y | IsConj g y} := by
        ext z; rw [ConjAct.mem_orbit_conjAct]; exact isConj_comm
      have e2 : MulAction.stabilizer (ConjAct G) g =
          (centralizer ({g} : Set G)).comap (ConjAct.ofConjAct : ConjAct G ≃* G).toMonoidHom := by
        ext k
        rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, mem_comap, mem_centralizer_singleton_iff,
          mul_inv_eq_iff_eq_mul]; rfl
      rw [e1, e2, index_comap_of_surjective _ (ConjAct.ofConjAct : ConjAct G ≃* G).surjective,
        index_centralizer h hg] at o
      exact o.symm
    have hc : ((fun c => g * c) '' (commutator G : Set G)).ncard = p :=
      ((mul_right_injective g).injOn.ncard_image).trans hcard
    exact ⟨Set.eq_of_subset_of_ncard_le hsub (by rw [hc, horb])
      (Set.finite_of_ncard_ne_zero (by rw [hc]; exact hp.out.ne_zero)), horb⟩

end TwoGenerators

section CentralisersFirst

/-- `T_g`, the set of the commutators `[h, g]`, is the image of a homomorphism. -/
def T (hZ : commutator G ≤ center G) (g : G) : Subgroup G := (commHom hZ g).range

/-- `T_g` has order `p` for `g` outside the centre: the kernel is the centraliser. -/
theorem card_T (h : (center G).index = p ^ 2) {g : G} (hg : g ∉ center G) :
    Nat.card (T (derived_le h) g) = p := by
  have : (commHom (derived_le h) g).ker = centralizer ({g} : Set G) := by
    ext k; rw [mem_centralizer]; rfl
  rw [T, ← index_ker, this, index_centralizer h hg]

omit hp in
theorem not_central {a b : G} (hab : ⁅a, b⁆ ≠ 1) : a ∉ center G ∧ b ∉ center G :=
  ⟨fun ha => hab (commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 ha b).symm),
    fun hb => hab (commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hb a))⟩

/-- Two elements that do not commute give the same subgroup, generated by their commutator. -/
theorem T_eq (h : (center G).index = p ^ 2) {a b : G} (hab : ⁅a, b⁆ ≠ 1) :
    T (derived_le h) a = T (derived_le h) b := by
  have gen {g c : G} (hg : g ∉ center G) (hc : c ∈ T (derived_le h) g) (h1 : c ≠ 1) :
      zpowers c = T (derived_le h) g := by
    have hT := card_T h hg
    have : Finite (T (derived_le h) g) :=
      Nat.finite_of_card_ne_zero (by rw [hT]; exact hp.out.ne_zero)
    refine eq_of_le_of_card_ge (zpowers_le.2 hc) ?_
    have hd := card_dvd_of_le (zpowers_le.2 hc)
    rw [hT] at hd ⊢
    exact (((Nat.dvd_prime hp.out).1 hd).resolve_left fun e =>
      h1 (zpowers_eq_bot.1 (card_eq_one.1 e))).ge
  have hba : ⁅b, a⁆ ≠ 1 := fun e => hab (by rw [← commutatorElement_inv, e, inv_one])
  rw [← gen (not_central hab).1 ⟨b, rfl⟩ hba, ← gen (not_central hab).2 ⟨a, rfl⟩ hab,
    commHom_apply, commHom_apply, ← commutatorElement_inv, zpowers_inv]

/-- `grp.pgroups.central-quotient-of-order-p-squared.proof-centralisers-first`. -/
theorem by_centralisers (h : (center G).index = p ^ 2) :
    (Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
      commutator G ≤ center G) ∧
    (Nat.card (commutator G) = p ∧ ∀ c ∈ commutator G, ∃ a b : G, ⁅a, b⁆ = c) ∧
    ∀ g ∉ center G, {y | IsConj g y} = (fun c => g * c) '' (commutator G : Set G) ∧
      {y | IsConj g y}.ncard = p := by
  have hZ := derived_le h
  obtain ⟨x, y, hxy⟩ := exists_noncommuting h
  have hx := (not_central hxy).1
  -- all the subgroups `T_g` coincide
  have same {g : G} (hg : g ∉ center G) : T hZ g = T hZ x := by
    by_cases hgx : ⁅g, x⁆ = 1
    · -- `C(x) = ⟨g⟩Z = C(g)`, which does not contain `y`
      have lt : center G < zpowers g ⊔ center G := lt_of_le_of_ne le_sup_right fun e =>
        hg (by rw [e]; exact mem_sup_left (mem_zpowers g))
      have le : zpowers g ⊔ center G ≤ centralizer ({x} : Set G) :=
        sup_le (zpowers_le.2 (mem_centralizer.2 hgx)) (center_le_centralizer _)
      have hCx := index_centralizer h hx
      have hL := index_between h lt fun e => by
        have ht : centralizer ({x} : Set G) = ⊤ := top_unique (e ▸ le)
        rw [ht, index_top] at hCx
        exact hp.out.one_lt.ne hCx
      have e := relIndex_mul_index le
      rw [hL, hCx] at e
      have ge : centralizer ({x} : Set G) ≤ zpowers g ⊔ center G := relIndex_eq_one.1
        (Nat.eq_of_mul_eq_mul_right hp.out.pos (e.trans (one_mul p).symm))
      have le' : zpowers g ⊔ center G ≤ centralizer ({g} : Set G) :=
        sup_le (zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl)) (center_le_centralizer _)
      have e' := relIndex_mul_index (ge.trans le')
      rw [index_centralizer h hg, hCx] at e'
      have ge' : centralizer ({g} : Set G) ≤ centralizer ({x} : Set G) := relIndex_eq_one.1
        (Nat.eq_of_mul_eq_mul_right hp.out.pos (e'.trans (one_mul p).symm))
      have hyg : ⁅y, g⁆ ≠ 1 := fun e => hxy (by
        rw [← commutatorElement_inv, mem_centralizer.1 (ge' (mem_centralizer.2 e)), inv_one])
      rw [← T_eq h hyg, T_eq h hxy]
    · exact T_eq h hgx
  have hG' : commutator G = T hZ x := by
    refine le_antisymm (Subgroup.commutator_le.2 fun k _ g _ => ?_) ?_
    · by_cases hg : g ∈ center G
      · rw [commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hg k)]; exact one_mem _
      · rw [← same hg]; exact ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact commutator_mem_commutator (mem_top k) (mem_top x)
  have hcard : Nat.card (commutator G) = p := by rw [hG', card_T h hx]
  refine ⟨⟨quotient_iso h, hZ⟩, ⟨hcard, fun c hc => ?_⟩, fun g hg => ?_⟩
  · rw [hG'] at hc
    obtain ⟨k, rfl⟩ := hc
    exact ⟨k, x, rfl⟩
  · -- the class of `g` is `T_g g`
    have e : {y | IsConj g y} = (fun c => g * c) '' (commutator G : Set G) := by
      ext z
      rw [hG', ← same hg]
      constructor
      · intro hz
        obtain ⟨k, rfl⟩ := isConj_iff_commutator.1 hz
        exact ⟨_, ⟨k, rfl⟩, mem_center_iff.1
          (hZ (commutator_mem_commutator (mem_top k) (mem_top g))) g⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact isConj_iff_commutator.2 ⟨k, (mem_center_iff.1
          (hZ (commutator_mem_commutator (mem_top k) (mem_top g))) g).symm⟩
    exact ⟨e, by rw [e]; exact ((mul_right_injective g).injOn.ncard_image).trans hcard⟩

end CentralisersFirst

end Arche.Lessons.PGroups.CentralQuotientPSquared
