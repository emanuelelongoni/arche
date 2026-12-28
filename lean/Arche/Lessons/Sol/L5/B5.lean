import Mathlib
import Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms
import Arche.Lessons.Astra.PgroupsOrderPCubed1.Classification

/-! Solutions of exercises on central extensions and on characters. -/

namespace Arche.Lessons.Sol.L5.B5

open Subgroup
open scoped commutatorElement

lemma plane (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (card : Nat.card V = p ^ 2) : Nonempty (V ≃+ (ZMod p × ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have h : Nat.card V = Nat.card (ZMod p) ^ Module.finrank (ZMod p) V :=
    Module.natCard_eq_pow_finrank
  rw [Nat.card_zmod, card] at h
  have fr : Module.finrank (ZMod p) V = 2 := (Nat.pow_right_injective hp.two_le h).symm
  exact ⟨((Module.finBasisOfFinrankEq (ZMod p) V fr).equivFun.trans
    (LinearEquiv.finTwoArrow (ZMod p) (ZMod p))).toAddEquiv⟩

lemma elementary' {H : Type*} [CommGroup H] (p : ℕ) [Fact p.Prime] (card : Nat.card H = p ^ 2)
    (ex : ∀ x : H, x ^ p = 1) : Nonempty (H ≃* Multiplicative (ZMod p × ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : Finite H := Nat.finite_of_card_ne_zero (card ▸ (pow_pos hp.pos 2).ne')
  let : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule fun x => ex x.toMul
  have : Finite (Additive H) := inferInstanceAs (Finite H)
  obtain ⟨f⟩ := plane p (Additive H) card
  exact ⟨AddEquiv.toMultiplicativeRight f⟩

/-- A commutative group of order `p²` and exponent `p` is `C_p × C_p`. -/
lemma elementary {H : Type*} [Group H] (p : ℕ) [Fact p.Prime] (card : Nat.card H = p ^ 2)
    (comm : ∀ x y : H, x * y = y * x) (ex : ∀ x : H, x ^ p = 1) :
    Nonempty (H ≃* Multiplicative (ZMod p × ZMod p)) :=
  @elementary' H { ‹Group H› with mul_comm := comm } p _ card ex

/-! ## central-extensions.10 -/

section Ten
open QuaternionGroup

lemma q8center (g : QuaternionGroup 2) : g ∈ center (QuaternionGroup 2) ↔ g = a 0 ∨ g = a 2 := by
  rw [mem_center_iff]
  revert g
  decide

/-- x.grp.extensions.central-extensions.10.solution -/
theorem central10 :
    (∀ (G : Type*) [Group G] (s : G ⧸ center G → G), (∀ x, (s x : G ⧸ center G) = x) →
      (∀ g : G, ∃ a ∈ center G, g = s g * a) ∧
      (∀ x y : G ⧸ center G, ∀ a ∈ center G, ∀ b ∈ center G,
        (s x * a) * (s y * b) = s x * s y * (a * b) ∧
        (s y * b) * (s x * a) = s y * s x * (a * b)) ∧
      (∀ x y : G ⧸ center G, ∃ z ∈ center G, s x * s y = s (x * y) * z) ∧
      (∀ x y : G ⧸ center G, x * y = y * x → ∀ z ∈ center G, ∀ z' ∈ center G,
        s x * s y = s (x * y) * z → s y * s x = s (x * y) * z' → z * z'⁻¹ = ⁅s x, s y⁆) ∧
      (∀ x y : G ⧸ center G, ∀ z : G, s x * s y = s (x * y) * z → s y * s x = s (y * x) * z →
        x * y = y * x → s x * s y = s y * s x) ∧
      ((∀ x y : G ⧸ center G, x * y = y * x) →
        ((∀ x y : G ⧸ center G, ∃ z ∈ center G,
          s x * s y = s (x * y) * z ∧ s y * s x = s (y * x) * z) ↔ ∀ g h : G, g * h = h * g))) ∧
    (∀ g, g ∈ center (QuaternionGroup 2) ↔ g = a 0 ∨ g = a 2) ∧
    Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃*
      Multiplicative (ZMod 2 × ZMod 2)) ∧
    ¬ (∀ g h : QuaternionGroup 2, g * h = h * g) := by
  have nc : ¬ (∀ g h : QuaternionGroup 2, g * h = h * g) := by decide
  refine ⟨?_, q8center, ?_, nc⟩
  · intro G _ s hs
    have lift : ∀ g : G, ∃ a ∈ center G, g = s g * a := by
      intro g
      refine ⟨(s g)⁻¹ * g, ?_, by group⟩
      exact QuotientGroup.eq.mp (hs g)
    have central : ∀ a ∈ center G, ∀ g : G, g * a = a * g := fun a ha g => mem_center_iff.mp ha g
    have prod : ∀ x y : G ⧸ center G, ∀ a ∈ center G, ∀ b ∈ center G,
        (s x * a) * (s y * b) = s x * s y * (a * b) := by
      intro x y a ha b _
      rw [mul_assoc, ← mul_assoc a, ← central a ha (s y)]
      simp only [mul_assoc]
    have step3 : ∀ x y : G ⧸ center G, ∃ z ∈ center G, s x * s y = s (x * y) * z := by
      intro x y
      obtain ⟨z, hz, h⟩ := lift (s x * s y)
      rw [QuotientGroup.mk_mul, hs, hs] at h
      exact ⟨z, hz, h⟩
    refine ⟨lift, ?_, step3, ?_, ?_, ?_⟩
    · intro x y a ha b hb
      refine ⟨prod x y a ha b hb, ?_⟩
      rw [prod y x b hb a ha, central a ha b]
    · intro x y _ z hz z' hz' h h'
      rw [commutatorElement_def, mul_assoc (s x * s y), ← mul_inv_rev, h, h', mul_inv_rev,
        mul_assoc, ← mul_assoc z, central _ (mul_mem hz (inv_mem hz')) (s (x * y))⁻¹ |>.symm]
      group
    · intro x y z h h' c
      rw [h, h', c]
    · intro ab
      constructor
      · intro four g h
        have comm : ∀ x y : G ⧸ center G, s x * s y = s y * s x := by
          intro x y
          obtain ⟨z, _, h1, h2⟩ := four x y
          rw [h1, h2, ab x y]
        obtain ⟨a, ha, eg⟩ := lift g
        obtain ⟨b, hb, eh⟩ := lift h
        rw [eg, eh, prod _ _ a ha b hb, prod _ _ b hb a ha, comm, central a ha b]
      · intro comm x y
        obtain ⟨z, hz, h⟩ := step3 x y
        exact ⟨z, hz, h, by rw [comm, h, ab x y]⟩
  · apply elementary 2
    · have h := (center (QuaternionGroup 2)).card_eq_card_quotient_mul_card_subgroup
      have c : Nat.card (center (QuaternionGroup 2)) = 2 := by
        have e : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {a 0, a 2} := by
          ext g
          exact q8center g
        rw [← SetLike.coe_sort_coe, e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
      rw [c, Nat.card_eq_fintype_card, QuaternionGroup.card] at h
      omega
    · intro x y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, q8center]
      revert g h
      decide
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, q8center]
      revert g
      decide

end Ten

/-! ## central-extensions.11 -/

open QuaternionGroup in
/-- x.grp.extensions.central-extensions.11.solution -/
theorem central11 (G : Type*) [Group G] :
    ¬ Nonempty (G ⧸ center G ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  let f : G →* QuaternionGroup 2 := e.toMonoidHom.comp (QuotientGroup.mk' (center G))
  have surj : Function.Surjective f := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have ker : ∀ g, f g = 1 → g ∈ center G := by
    intro g h
    have : (g : G ⧸ center G) = 1 := e.injective (h.trans (map_one e).symm)
    exact (QuotientGroup.eq_one_iff g).mp this
  have same : ∀ g h, f g = f h → h⁻¹ * g ∈ center G := by
    intro g h eq
    exact ker _ (by rw [map_mul, map_inv, eq, inv_mul_cancel])
  obtain ⟨x, hx⟩ := surj (a 1)
  obtain ⟨y, hy⟩ := surj (xa 0)
  have sq : f (x ^ 2) = f (y ^ 2) := by
    rw [map_pow, map_pow, hx, hy]; decide
  have hw := same _ _ sq
  have cy : Commute y (x ^ 2) := by
    have : x ^ 2 = y ^ 2 * ((y ^ 2)⁻¹ * x ^ 2) := by group
    rw [this]
    exact (Commute.self_pow y 2).mul_right (mem_center_iff.mp hw y)
  have cx : Commute x (x ^ 2) := Commute.self_pow x 2
  have words : ∀ q : QuaternionGroup 2, (∃ k : Fin 4, q = a 1 ^ k.val) ∨
      ∃ k : Fin 4, q = xa 0 * a 1 ^ k.val := by decide
  have central : x ^ 2 ∈ center G := by
    rw [mem_center_iff]
    intro g
    have key : ∀ w : G, f g = f w → Commute w (x ^ 2) → g * x ^ 2 = x ^ 2 * g := by
      intro w eq cw
      have hz := same g w eq
      have cz : Commute (w⁻¹ * g) (x ^ 2) := (mem_center_iff.mp hz (x ^ 2)).symm
      have := cw.mul_left cz
      rwa [mul_inv_cancel_left] at this
    rcases words (f g) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact key (x ^ k.val) (by rw [map_pow, hx, hk]) (cx.pow_left _)
    · exact key (y * x ^ k.val) (by rw [map_mul, map_pow, hx, hy, hk])
        (cy.mul_left (cx.pow_left _))
  have one : f (x ^ 2) = 1 := by
    have : (x ^ 2 : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff _).mpr central
    change e ((x ^ 2 : G) : G ⧸ center G) = 1
    rw [QuotientGroup.mk_pow, this, map_one]
  rw [map_pow, hx] at one
  exact absurd one (by decide)

/-! ## central-extensions.12 -/

/-- x.grp.extensions.central-extensions.12.solution -/
theorem central12 (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (card : Nat.card G = p ^ 3)
    (nab : ¬ ∀ g h : G, g * h = h * g) :
    Nat.card (center G) = p ∧
    Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p × ZMod p)) ∧
    commutator G = center G := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (card ▸ (pow_pos hp.pos 3).ne')
  have pg : IsPGroup p G := IsPGroup.of_card card
  have : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, card]
    exact Nat.one_lt_pow (by norm_num) hp.one_lt
  have nt := pg.center_nontrivial
  have mul := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [card] at mul
  obtain ⟨k, hk, ek⟩ := (Nat.dvd_prime_pow hp).mp (card ▸ (center G).card_subgroup_dvd_card)
  have k0 : k ≠ 0 := by
    rintro rfl
    have := Finite.one_lt_card_iff_nontrivial.mpr nt
    rw [ek] at this
    simp at this
  have notcyc : ¬ IsCyclic (G ⧸ center G) := by
    intro hc
    exact nab fun g h => (commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk'])).mul_comm g h
  have k3 : k ≠ 3 := by
    rintro rfl
    have top : center G = ⊤ := eq_top_of_card_eq _ (by rw [ek, card])
    exact nab fun g h => (mem_center_iff.mp (top ▸ mem_top h : h ∈ center G)) g
  have k2 : k ≠ 2 := by
    rintro rfl
    rw [ek, pow_succ' p 2] at mul
    have q : Nat.card (G ⧸ center G) = p :=
      (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) mul).symm
    exact notcyc (isCyclic_of_prime_card q)
  obtain rfl : k = 1 := by omega
  rw [pow_one] at ek
  have q : Nat.card (G ⧸ center G) = p ^ 2 := by
    rw [ek, pow_succ p 2] at mul
    exact (Nat.eq_of_mul_eq_mul_right hp.pos mul).symm
  have comm : ∀ x y : G ⧸ center G, x * y = y * x :=
    (IsPGroup.isMulCommutative_of_card_eq_prime_sq q).is_comm.comm
  have ex : ∀ x : G ⧸ center G, x ^ p = 1 := by
    intro x
    obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow hp).mp (q ▸ orderOf_dvd_natCard x)
    have j2 : j ≠ 2 := by
      rintro rfl
      exact notcyc (isCyclic_of_orderOf_eq_card x (by rw [ej, q]))
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ej]
    exact (pow_dvd_pow p (show j ≤ 1 by omega)).trans (by rw [pow_one])
  refine ⟨ek, elementary p q comm ex, ?_⟩
  have le : commutator G ≤ center G := by
    rw [_root_.commutator_def, commutator_le]
    intro g _ h _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (center G) ⁅g, h⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact comm _ _
  have ne : commutator G ≠ ⊥ := by
    intro h
    apply nab
    intro g k
    have : ⁅g, k⁆ ∈ commutator G := commutator_mem_commutator (mem_top g) (mem_top k)
    rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
    exact this
  apply eq_of_le_of_card_ge le
  rw [ek]
  rcases (Nat.dvd_prime hp).mp (ek ▸ card_dvd_of_le le) with h | h
  · exact absurd (eq_bot_of_card_eq _ h) ne
  · exact h.ge

/-! ## central-extensions.13 -/

/-- x.grp.extensions.central-extensions.13.solution -/
theorem central13 (p : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    (e : G ⧸ center G ≃* Multiplicative (ZMod p × ZMod p)) :
    Nat.card (commutator G) = p := by
  have hp : p.Prime := Fact.out
  have ab : ∀ x y : G ⧸ center G, x * y = y * x := fun x y =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  have ex : ∀ x : G ⧸ center G, x ^ p = 1 := fun x => e.injective (by
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    ext <;> simp)
  have cen : ∀ g h : G, ⁅g, h⁆ ∈ center G := by
    intro g h
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (center G) ⁅g, h⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact ab _ _
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e.symm (.ofAdd (1, 0)))
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (e.symm (.ofAdd (0, 1)))
  have gen : ∀ x : G, ∃ i j : ℕ, ∃ z ∈ center G, x = g ^ i * h ^ j * z := by
    intro x
    let v := (e x).toAdd
    have : (x : G ⧸ center G) = ((g ^ v.1.val * h ^ v.2.val : G) : G ⧸ center G) := by
      apply e.injective
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_pow, hg, hh, map_mul,
        map_pow, map_pow, e.apply_symm_apply, e.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, toAdd_pow]
      change v = _
      ext <;> simp
    exact ⟨_, _, _, QuotientGroup.eq.mp this.symm, (mul_inv_cancel_left _ _).symm⟩
  set w := ⁅g, h⁆ with hw
  have wc : w ∈ center G := cen g h
  have nz : (zpowers w).Normal := ⟨fun n hn k => by
    have : n ∈ center G := zpowers_le.mpr wc hn
    rw [mem_center_iff.mp this k, mul_inv_cancel_right]
    exact hn⟩
  have le : commutator G ≤ zpowers w := by
    rw [_root_.commutator_def, commutator_le]
    intro x _ y _
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (zpowers w) ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    set f := QuotientGroup.mk' (zpowers w)
    have gh : Commute (f g) (f h) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (mem_zpowers w)
    have zc : ∀ z ∈ center G, ∀ t : G, Commute (f z) (f t) := fun z hz t =>
      (show Commute z t from (mem_center_iff.mp hz t).symm).map f
    obtain ⟨i, j, z, hz, rfl⟩ := gen x
    obtain ⟨k, l, z', hz', rfl⟩ := gen y
    have gy : ∀ t : G, Commute (f g) (f t) → Commute (f h) (f t) →
        Commute (f (g ^ i * h ^ j * z)) (f t) := by
      intro t a b
      rw [map_mul, map_mul, map_pow, map_pow]
      exact ((a.pow_left i).mul_left (b.pow_left j)).mul_left (zc z hz t)
    apply Commute.symm
    have right : ∀ t : G, Commute (f t) (f g) → Commute (f t) (f h) →
        Commute (f t) (f (g ^ k * h ^ l * z')) := by
      intro t a b
      rw [map_mul, map_mul, map_pow, map_pow]
      exact ((a.pow_right k).mul_right (b.pow_right l)).mul_right (zc z' hz' t).symm
    exact (gy _ (right g (Commute.refl _) gh) (right h gh.symm (Commute.refl _))).symm
  have eq : commutator G = zpowers w :=
    le_antisymm le (zpowers_le.mpr (commutator_mem_commutator (mem_top g) (mem_top h)))
  have wp : w ^ p = 1 := by
    have gp : g ^ p ∈ center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact ex _
    have pw : ∀ n : ℕ, ⁅g ^ n, h⁆ = w ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', commutatorElement_mul_left_eq_conj_mul, ih,
          mem_center_iff.mp (pow_mem wc n) g, mul_inv_cancel_right, ← hw, ← pow_succ]
    rw [← pw, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp gp h).symm
  have w1 : w ≠ 1 := by
    intro h1
    have gh : Commute g h := commutatorElement_eq_one_iff_commute.mp h1
    have comm : ∀ x y : G, Commute x y := by
      intro x y
      obtain ⟨i, j, z, hz, rfl⟩ := gen x
      obtain ⟨k, l, z', hz', rfl⟩ := gen y
      have zc : ∀ z ∈ center G, ∀ t : G, Commute z t := fun z hz t => (mem_center_iff.mp hz t).symm
      have right : ∀ t : G, Commute t g → Commute t h → Commute t (g ^ k * h ^ l * z') :=
        fun t a b => ((a.pow_right k).mul_right (b.pow_right l)).mul_right (zc z' hz' t).symm
      exact (((right g (Commute.refl _) gh).pow_left i).mul_left
        ((right h gh.symm (Commute.refl _)).pow_left j)).mul_left (zc z hz _)
    have gz : g ∈ center G := mem_center_iff.mpr fun t => comm t g
    have : (g : G ⧸ center G) = 1 := (QuotientGroup.eq_one_iff _).mpr gz
    rw [hg, MulEquiv.map_eq_one_iff] at this
    have := congrArg (fun u : Multiplicative (ZMod p × ZMod p) => u.toAdd.1) this
    exact one_ne_zero this
  rw [eq, Nat.card_zpowers, orderOf_eq_prime wp w1]

/-! ## central-extensions.14 and 15 -/

section Cohomology

open Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.Next.N9Extensions SharedGroups

/-- The value of an alternating map on `C_n × C_m`. -/
lemma altValue {n m : ℕ} {A : Type*} [AddCommGroup A] (β : Alt (ZMod n × ZMod m) A)
    (x y : ZMod n × ZMod m) :
    β.1 x y = β.1 (x.1, 0) (0, y.2) - β.1 (y.1, 0) (0, x.2) := by
  have split : ∀ v : ZMod n × ZMod m, v = (v.1, 0) + (0, v.2) := fun v => by ext <;> simp
  have cyc : ∀ (e : ZMod n × ZMod m) (a b : ℤ), β.1 (a • e) (b • e) = 0 := by
    intro e a b
    rw [map_zsmul, map_zsmul β.1, AddMonoidHom.coe_smul, Pi.smul_apply, β.2, smul_zero, smul_zero]
  have left : ∀ a b : ZMod n, β.1 (a, 0) (b, 0) = 0 := by
    intro a b
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
    have h : ∀ k : ℤ, (((k : ZMod n), 0) : ZMod n × ZMod m) = k • (1, 0) := fun k => by
      ext <;> simp
    rw [h i, h j, cyc]
  have right : ∀ a b : ZMod m, β.1 (0, a) (0, b) = 0 := by
    intro a b
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
    have h : ∀ k : ℤ, ((0, (k : ZMod m)) : ZMod n × ZMod m) = k • (0, 1) := fun k => by
      ext <;> simp
    rw [h i, h j, cyc]
  conv_lhs => rw [split x, split y]
  rw [map_add β.1, AddMonoidHom.add_apply, map_add (β.1 (x.1, 0)), map_add (β.1 (0, x.2)), left,
    right, SharedGroups.Alt.swap β (y.1, 0) (0, x.2)]
  abel

/-- Part (c): the pairing map is onto for a product of two cyclic groups. -/
lemma skewOnto (n m : ℕ) (A : Type*) [AddCommGroup A] :
    Function.Surjective (skew (Q := ZMod n × ZMod m) (A := A)) := by
  intro β
  let b : ZMod n × ZMod m → ZMod n × ZMod m → A := fun x y => β.1 (x.1, 0) (0, y.2)
  let down : Up (ZMod n × ZMod m) → ZMod n × ZMod m := fun x => Multiplicative.toAdd x
  have addl : ∀ x y z, b (x + y) z = b x z + b y z := by
    intro x y z
    change β.1 ((x + y).1, 0) (0, z.2) = β.1 (x.1, 0) (0, z.2) + β.1 (y.1, 0) (0, z.2)
    rw [← AddMonoidHom.add_apply, ← map_add]
    simp
  have addr : ∀ x y z, b x (y + z) = b x y + b x z := by
    intro x y z
    change β.1 (x.1, 0) (0, (y + z).2) = β.1 (x.1, 0) (0, y.2) + β.1 (x.1, 0) (0, z.2)
    rw [← map_add]
    simp
  have z1 : ∀ y, b 0 y = 0 := by
    intro y
    change β.1 (0, 0) (0, y.2) = 0
    rw [show ((0, 0) : ZMod n × ZMod m) = 0 from rfl, map_zero, AddMonoidHom.zero_apply]
  have z2 : ∀ x, b x 0 = 0 := by
    intro x
    change β.1 (x.1, 0) (0, 0) = 0
    rw [show ((0, 0) : ZMod n × ZMod m) = 0 from rfl, map_zero]
  let f : Z2 (Up (ZMod n × ZMod m)) A := ⟨fun x y => b (down x) (down y),
    fun x => ⟨z1 _, z2 _⟩, fun x y z => by
      rw [triv]
      change b (down y) (down z) + b (down x) (down y + down z) =
        b (down x) (down y) + b (down x + down y) (down z)
      rw [addl, addr]
      abel⟩
  refine ⟨QuotientAddGroup.mk f, ?_⟩
  apply Subtype.ext
  ext x y : 2
  exact (skew_mk f x y).trans (altValue β x y).symm

/-- x.grp.extensions.central-extensions.14.solution -/
theorem central14.{u, v} :
    (∀ (Q : Type u) (A : Type v) [AddCommGroup Q] [AddCommGroup A],
      (∀ (G : Type*) [Group G] (T : GroupExtension (Multiplicative A) G (Up Q)) [Acts T],
        (cls T ∈ (skew (Q := Q) (A := A)).ker ↔ ∀ g h : G, g * h = h * g) ∧
        ∀ g h : G, ∀ x y : Q, T.rightHom g = up x → T.rightHom h = up y →
          g * h = inc T ((skew (cls T)).1 x y) * (h * g)) ∧
      ∀ c : H Q A, ∃ (G : Type max u v) (_ : Group G) (T : GroupExtension (Multiplicative A) G (Up Q))
        (_ : Acts T), cls T = c) ∧
    (Nat.card (skew (Q := ZMod 2 × ZMod 2) (A := ZMod 2)).ker = 4 ∧
      Nat.card (skew (Q := ZMod 2 × ZMod 2) (A := ZMod 2)).range = 2 ∧
      Function.Surjective (skew (Q := ZMod 2 × ZMod 2) (A := ZMod 2))) ∧
    (∀ (n m : ℕ) (A : Type*) [AddCommGroup A],
      Function.Surjective (skew (Q := ZMod n × ZMod m) (A := A))) := by
  refine ⟨?_, ?_, fun n m A _ => skewOnto n m A⟩
  · intro Q A _ _
    exact ⟨fun G _ T _ => ⟨skew_eq_zero_iff T, fun g h x y => commutator T g h x y⟩,
      fun c => realised c⟩
  · have onto := skewOnto 2 2 (ZMod 2)
    have h8 : Nat.card (H (ZMod 2 × ZMod 2) (ZMod 2)) = 8 := by
      obtain ⟨M, _, T, _, _⟩ := realised (Q := Up (ZMod 2 × ZMod 2)) (A := ZMod 2) 0
      obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ :=
        (Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms.bySquares.{0, 0} T).1
      exact h
    have alt : Nat.card (Alt (ZMod 2 × ZMod 2) (ZMod 2)) = 2 := by
      let ev : Alt (ZMod 2 × ZMod 2) (ZMod 2) → ZMod 2 := fun β => β.1 (1, 0) (0, 1)
      have inj : Function.Injective ev := by
        intro β γ h
        have key : ∀ (δ : Alt (ZMod 2 × ZMod 2) (ZMod 2)) (a b : ZMod 2),
            δ.1 (a, 0) (0, b) = (a * b) * ev δ := by
          intro δ a b
          have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
          have o : ((0, 0) : ZMod 2 × ZMod 2) = 0 := rfl
          rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> simp [o, ev]
        apply Subtype.ext
        ext x y : 2
        rw [altValue β, altValue γ, key β, key β, key γ, key γ, h]
      have surj : Function.Surjective ev := by
        let m : (ZMod 2 × ZMod 2) →+ (ZMod 2 × ZMod 2) →+ ZMod 2 :=
          AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => x.1 * y.2 - x.2 * y.1)
            (fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring))
            (fun x y => by
              ext z : 1
              change (x.1 + y.1) * z.2 - (x.2 + y.2) * z.1 =
                (x.1 * z.2 - x.2 * z.1) + (y.1 * z.2 - y.2 * z.1)
              ring)
        let M : Alt (ZMod 2 × ZMod 2) (ZMod 2) := ⟨m, fun x => by
          change x.1 * x.2 - x.2 * x.1 = 0
          rw [mul_comm, sub_self]⟩
        have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
        intro t
        rcases two t with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨M, by change (1 : ZMod 2) * 1 - 0 * 0 = 1; decide⟩
      rw [Nat.card_congr (Equiv.ofBijective ev ⟨inj, surj⟩), Nat.card_zmod]
    have range : Nat.card (skew (Q := ZMod 2 × ZMod 2) (A := ZMod 2)).range = 2 := by
      rw [AddMonoidHom.range_eq_top.mpr onto, AddSubgroup.card_top, alt]
    refine ⟨?_, range, onto⟩
    have h := (skew (Q := ZMod 2 × ZMod 2) (A := ZMod 2)).ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange _).toEquiv, range] at h
    omega

section Odd

variable (p : ℕ) [Fact p.Prime]

/-- The carry of an addition modulo `p`. -/
def carry (x y : ZMod p) : ℕ := if p ≤ x.val + y.val then 1 else 0

lemma carry_spec (x y : ZMod p) : x.val + y.val = (x + y).val + p * carry p x y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold carry
  split_ifs with h
  · rw [mul_one]; exact (ZMod.val_add_val_of_le h)
  · rw [mul_zero, add_zero, ZMod.val_add_of_lt (by omega)]

lemma carry_cocycle (x y z : ZMod p) :
    carry p y z + carry p x (y + z) = carry p x y + carry p (x + y) z := by
  apply Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos
  have a := carry_spec p y z
  have b := carry_spec p x (y + z)
  have c := carry_spec p x y
  have d := carry_spec p (x + y) z
  rw [add_assoc] at d
  rw [mul_add, mul_add]
  omega

lemma carry_zero (x : ZMod p) : carry p 0 x = 0 ∧ carry p x 0 = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := ZMod.val_lt x
  simp [carry, this]

abbrev W := ZMod p × ZMod p

/-- The factor set with pairing value `γ` and `p`-th powers `α`, `β` on the basis. -/
def table (γ α β : ZMod p) (x y : W p) : ZMod p :=
  -γ * (x.2 * y.1) + α * carry p x.1 y.1 + β * carry p x.2 y.2

def std (γ α β : ZMod p) : Z2 (Up (W p)) (ZMod p) :=
  ⟨fun x y => table p γ α β (Multiplicative.toAdd x) (Multiplicative.toAdd y), by
    refine ⟨fun x => ⟨?_, ?_⟩, fun x y z => ?_⟩
    · change table p γ α β 0 (Multiplicative.toAdd x) = 0
      simp [table, (carry_zero p _).1]
    · change table p γ α β (Multiplicative.toAdd x) 0 = 0
      simp [table, (carry_zero p _).2]
    · rw [triv]
      set a : W p := Multiplicative.toAdd x
      set b : W p := Multiplicative.toAdd y
      set c : W p := Multiplicative.toAdd z
      change table p γ α β b c + table p γ α β a (b + c) =
        table p γ α β a b + table p γ α β (a + b) c
      have h1 := congrArg (Nat.cast (R := ZMod p)) (carry_cocycle p a.1 b.1 c.1)
      have h2 := congrArg (Nat.cast (R := ZMod p)) (carry_cocycle p a.2 b.2 c.2)
      push_cast at h1 h2
      simp only [table, Prod.fst_add, Prod.snd_add]
      linear_combination α * h1 + β * h2⟩

lemma std_skew (γ α β : ZMod p) :
    (skew (QuotientAddGroup.mk (std p γ α β) : H (W p) (ZMod p))).1 (1, 0) (0, 1) = γ := by
  rw [skew_mk]
  change table p γ α β (1, 0) (0, 1) - table p γ α β (0, 1) (1, 0) = γ
  simp [table, (carry_zero p _).1, (carry_zero p _).2]

/-- The value of an alternating map is fixed by its value on the basis. -/
lemma altOne (β : Alt (W p) (ZMod p)) (x y : W p) :
    β.1 x y = (x.1 * y.2 - x.2 * y.1) * β.1 (1, 0) (0, 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have key : ∀ a b : ZMod p, β.1 (a, 0) (0, b) = (a * b) * β.1 (1, 0) (0, 1) := by
    intro a b
    have h1 : ((a, 0) : W p) = a.val • (1, 0) := by ext <;> simp
    have h2 : ((0, b) : W p) = b.val • (0, 1) := by ext <;> simp
    rw [h1, h2, map_nsmul, map_nsmul β.1, AddMonoidHom.coe_smul, Pi.smul_apply, nsmul_eq_mul,
      nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [altValue β x y, key x.1 y.2, key y.1 x.2]
  ring

variable {p}
variable {G : Type*} [Group G] (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p))) [Acts T]

/-- The `p`-th power map of a central extension. -/
def IsPower (P : W p →+ ZMod p) : Prop :=
  ∀ (g : G) (x : W p), T.rightHom g = up x → g ^ p = inc T (P x)

omit [Acts T] in
lemma inc_nsmul (n : ℕ) (a : ZMod p) : inc T (n • a) = inc T a ^ n := by
  induction n with
  | zero => rw [zero_nsmul, pow_zero, inc_zero]
  | succ n ih => rw [succ_nsmul, inc_add, ih, pow_succ]

lemma up_nsmul (n : ℕ) (x : W p) : up (n • x) = up x ^ n := rfl

lemma powers (odd : p ≠ 2) : ∃ P : W p →+ ZMod p, IsPower T P := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have kp : ∀ a : ZMod p, inc T a ^ p = 1 := by
    intro a
    rw [← inc_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, inc_zero]
  have ex : ∀ x : W p, p • x = 0 := by
    intro x
    ext <;> simp
  have inker : ∀ (g : G), ∃ a, g ^ p = inc T a := by
    intro g
    obtain ⟨a, ha⟩ := kernel T (e := g ^ p) (by
      rw [map_pow]
      change up (p • (Multiplicative.toAdd (T.rightHom g) : W p)) = 1
      rw [ex]
      rfl)
    exact ⟨a, ha.symm⟩
  have indep : ∀ g g' : G, T.rightHom g = T.rightHom g' → g ^ p = g' ^ p := by
    intro g g' h
    obtain ⟨a, ha⟩ := kernel T (e := g * g'⁻¹) (by rw [map_mul, map_inv, h, mul_inv_cancel])
    have e : g = inc T a * g' := by rw [ha, inv_mul_cancel_right]
    rw [e, Commute.mul_pow (central T a g').symm, kp, one_mul]
  choose s hs using fun x : W p => T.rightHom_surjective (up x)
  choose P hP using fun x : W p => inker (s x)
  have power : ∀ (g : G) (x : W p), T.rightHom g = up x → g ^ p = inc T (P x) := by
    intro g x h
    rw [← hP x]
    exact indep _ _ (h.trans (hs x).symm)
  have add : ∀ x y, P (x + y) = P x + P y := by
    intro x y
    apply inj (S := T)
    have xy : T.rightHom (s x * s y) = up (x + y) := by rw [map_mul, hs, hs, up_add]
    rw [inc_add, ← power _ _ xy, ← power _ _ (hs x), ← power _ _ (hs y)]
    set g := s x with hg
    set h := s y with hh
    set c := (skew (cls T)).1 y x with hc
    have move : ∀ n : ℕ, h ^ n * g = inc T (n • c) * (g * h ^ n) := by
      intro n
      have := commutator T (h ^ n) g (n • y) x
        (by rw [map_pow, hh, hs, up_nsmul]) (hs x)
      rwa [map_nsmul, AddMonoidHom.coe_smul, Pi.smul_apply] at this
    have comm : ∀ (a : ZMod p) (k : G), Commute (inc T a) k := fun a k => (central T a k).symm
    have prod : ∀ n : ℕ,
        (g * h) ^ n = g ^ n * h ^ n * inc T ((∑ k ∈ Finset.range n, k) • c) := by
      intro n
      induction n with
      | zero => simp [inc_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, add_nsmul, inc_add, pow_succ, ih, mul_assoc (g ^ n * h ^ n),
          (comm _ (g * h)).eq, ← mul_assoc (g ^ n * h ^ n), mul_assoc (g ^ n) (h ^ n),
          ← mul_assoc (h ^ n) g, move, pow_succ g, pow_succ h]
        simp only [mul_assoc]
        rw [(comm (n • c) (g * (h ^ n * (h * inc T ((∑ k ∈ Finset.range n, k) • c))))).eq]
        simp only [mul_assoc]
    have zero : (∑ k ∈ Finset.range p, k) • c = 0 := by
      have h2 := congrArg (Nat.cast (R := ZMod p)) (Finset.sum_range_id_mul_two p)
      rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul] at h2
      have two : ((2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro d
        exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
      rw [nsmul_eq_mul, (mul_eq_zero.mp h2).resolve_right two, zero_mul]
    rw [prod, zero, inc_zero, mul_one]
  exact ⟨AddMonoidHom.mk' P add, power⟩

/-- The class is read off from the pairing and the powers of two lifts. -/
lemma formula (u v : G) (hu : T.rightHom u = up (1, 0)) (hv : T.rightHom v = up (0, 1))
    (α β : ZMod p) (pu : u ^ p = inc T α) (pv : v ^ p = inc T β) :
    cls T = QuotientAddGroup.mk (std p ((skew (cls T)).1 (1, 0) (0, 1)) α β) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set γ := (skew (cls T)).1 (1, 0) (0, 1) with hγ
  have lift : ∀ x : W p, T.rightHom (u ^ x.1.val * v ^ x.2.val) = up x := by
    intro x
    rw [map_mul, map_pow, map_pow, hu, hv, ← up_nsmul, ← up_nsmul, ← up_add]
    congr 1
    ext <;> simp
  let s : T.Section := ⟨fun x => u ^ (Multiplicative.toAdd x : W p).1.val *
      v ^ (Multiplicative.toAdd x : W p).2.val, fun x => lift (Multiplicative.toAdd x)⟩
  have norm : s 1 = 1 := by
    change u ^ (0 : ZMod p).val * v ^ (0 : ZMod p).val = 1
    simp
  rw [anySection s norm]
  suffices key : ∀ x y : W p, factor s (up x) (up y) = table p γ α β x y by
    exact congrArg _ (Subtype.ext (funext fun a => funext fun b =>
      key (Multiplicative.toAdd a) (Multiplicative.toAdd b)))
  intro x y
  have comm : ∀ (a : ZMod p) (k : G), k * inc T a = inc T a * k := fun a k => central T a k
  have carryu : ∀ (w : G) (δ : ZMod p), w ^ p = inc T δ → ∀ i j : ZMod p,
      w ^ i.val * w ^ j.val = inc T (δ * carry p i j) * w ^ (i + j).val := by
    intro w δ hw i j
    rw [← pow_add, carry_spec p i j, pow_add, pow_mul, hw, ← inc_nsmul, nsmul_eq_mul, mul_comm δ]
    exact comm _ _
  have ex : v ^ x.2.val * u ^ y.1.val =
      inc T (-γ * (x.2 * y.1)) * (u ^ y.1.val * v ^ x.2.val) := by
    have h := commutator T (v ^ x.2.val) (u ^ y.1.val) (0, x.2) (y.1, 0)
      (by rw [map_pow, hv, ← up_nsmul]; congr 1; ext <;> simp)
      (by rw [map_pow, hu, ← up_nsmul]; congr 1; ext <;> simp)
    rw [altOne p, ← hγ] at h
    rw [h]
    congr 2
    change (0 * 0 - x.2 * y.1) * γ = _
    ring
  apply inj (S := T)
  apply mul_right_cancel (b := s (up x * up y))
  rw [← pair]
  change u ^ x.1.val * v ^ x.2.val * (u ^ y.1.val * v ^ y.2.val) =
    inc T (table p γ α β x y) * (u ^ (x.1 + y.1).val * v ^ (x.2 + y.2).val)
  unfold table
  rw [inc_add, inc_add, mul_assoc, ← mul_assoc (v ^ x.2.val), ex]
  simp only [mul_assoc]
  rw [← mul_assoc (u ^ x.1.val) (inc T _), comm _ (u ^ x.1.val), mul_assoc,
    ← mul_assoc (u ^ x.1.val) (u ^ y.1.val), carryu u α pu, carryu v β pv]
  simp only [mul_assoc]
  rw [← mul_assoc (u ^ _) (inc T _), comm _ (u ^ _), mul_assoc]

/-- The `p`-th powers on the basis can be read from any factor set in the class. -/
lemma recover (γ α β : ZMod p) (P : W p →+ ZMod p) (hP : IsPower T P)
    (h : cls T = QuotientAddGroup.mk (std p γ α β)) : P (1, 0) = α ∧ P (0, 1) = β := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨s, s1⟩ := normalised T
  rw [anySection s s1, QuotientAddGroup.eq] at h
  obtain ⟨c, c1, hc⟩ := h
  have val : ∀ x y : W p, factor s (up x) (up y) =
      table p γ α β x y - (c (up x) + c (up y) - c (up (x + y))) := by
    intro x y
    have := hc (up x) (up y)
    rw [triv, ← up_add] at this
    change -factor s (up x) (up y) + table p γ α β x y = c (up x) + c (up y) - c (up (x + y)) at this
    rw [← this]
    abel
  have ex : ∀ x : W p, p • x = 0 := by
    intro x
    ext <;> simp
  have sum : ∀ (e : W p) (n : ℕ), s (up e) ^ n =
      inc T (∑ k ∈ Finset.range n, factor s (up (k • e)) (up e)) * s (up (n • e)) := by
    intro e n
    induction n with
    | zero =>
      rw [pow_zero, Finset.sum_range_zero, inc_zero, one_mul, zero_nsmul, up_zero, s1]
    | succ n ih =>
      rw [pow_succ, ih, mul_assoc, pair, ← up_add, ← succ_nsmul, Finset.sum_range_succ, inc_add,
        mul_assoc]
  have value : ∀ e : W p, P e = ∑ k ∈ Finset.range p, table p γ α β (k • e) e := by
    intro e
    apply inj (S := T)
    rw [← hP (s (up e)) e (s.rightHom_section _), sum, ex, up_zero, s1, mul_one]
    congr 1
    simp only [val, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have tele : ∑ k ∈ Finset.range p, c (up (k • e + e)) =
        ∑ k ∈ Finset.range p, c (up (k • e)) := by
      have h := Finset.sum_range_sub (fun k => c (up (k • e))) p
      simp only [succ_nsmul] at h
      rw [Finset.sum_sub_distrib, ex, zero_nsmul, sub_self, sub_eq_zero] at h
      exact h
    have const : ∑ _k ∈ Finset.range p, c (up e) = 0 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [tele, const, add_zero, sub_self, sub_zero]
  have carries : ∑ k ∈ Finset.range p, (carry p (k : ZMod p) 1 : ZMod p) = 1 := by
    have h1 : (1 : ZMod p).val = 1 := by
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      exact ZMod.val_one p
    have hk : ∀ k ∈ Finset.range p,
        (carry p (k : ZMod p) 1 : ZMod p) = if k = p - 1 then 1 else 0 := by
      intro k hk
      rw [Finset.mem_range] at hk
      unfold carry
      rw [h1, ZMod.val_natCast_of_lt hk]
      by_cases e : k = p - 1
      · have := hp.one_lt
        rw [ite_eq_left e, ite_eq_left (by omega), Nat.cast_one]
      · rw [ite_eq_right e, ite_eq_right (by omega), Nat.cast_zero]
    rw [Finset.sum_congr rfl hk, Finset.sum_ite_eq' (Finset.range p) (p - 1),
      ite_eq_left (Finset.mem_range.mpr (by have := hp.one_lt; omega))]
  have e1 : ∀ k : ℕ, (k • ((1, 0) : W p)) = ((k : ZMod p), 0) := fun k => by ext <;> simp
  have e2 : ∀ k : ℕ, (k • ((0, 1) : W p)) = (0, (k : ZMod p)) := fun k => by ext <;> simp
  constructor
  · rw [value]
    simp only [e1, table, (carry_zero p _).1, mul_zero, zero_mul, add_zero, Nat.cast_zero,
      zero_add]
    rw [← Finset.mul_sum, carries, mul_one]
  · rw [value]
    simp only [e2, table, (carry_zero p _).1, mul_zero, zero_add, Nat.cast_zero]
    rw [← Finset.mul_sum, carries, mul_one]

end Odd

open Arche.Lessons.Astra.PgroupsOrderPCubed1 Shared Arche.Lessons.PGroups in
open Arche.Lessons.PGroups.HeisenbergRecognition Arche.Lessons.PGroups.PSquaredByPRecognition in
/-- x.grp.extensions.central-extensions.15.solution -/
theorem central15 :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∀ (G : Type*) [Group G] (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p))) [Acts T],
        ∃ P : W p →+ ZMod p, IsPower T P) ∧
      (∀ (G G' : Type) [Group G] [Group G']
        (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p)))
        (T' : GroupExtension (Multiplicative (ZMod p)) G' (Up (W p))) [Acts T] [Acts T']
        (P P' : W p →+ ZMod p), IsPower T P → IsPower T' P' →
        ((skew (cls T)).1 = (skew (cls T')).1 ∧ P = P' ↔ Nonempty (T.Equiv T'))) ∧
      (∀ γ α β : ZMod p, ∃ (G : Type) (_ : Group G)
        (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p))) (_ : Acts T)
        (P : W p →+ ZMod p), IsPower T P ∧ (skew (cls T)).1 (1, 0) (0, 1) = γ ∧
          P (1, 0) = α ∧ P (0, 1) = β) ∧
      Nat.card (H (W p) (ZMod p)) = p ^ 3 ∧
      (∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p))) [Acts T]
        (P : W p →+ ZMod p), IsPower T P →
        Nat.card G = p ^ 3 ∧
        ((∀ g h : G, g * h = h * g) ↔ (skew (cls T)).1 (1, 0) (0, 1) = 0) ∧
        ((∀ g : G, g ^ p = 1) ↔ P = 0) ∧ (∀ g : G, g ^ p ^ 2 = 1) ∧
        ((skew (cls T)).1 (1, 0) (0, 1) = 0 → P = 0 →
          Nonempty (G ≃* (Fin 3 → Multiplicative (ZMod p)))) ∧
        ((skew (cls T)).1 (1, 0) (0, 1) = 0 → P ≠ 0 →
          Nonempty (G ≃* Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p))) ∧
        ((skew (cls T)).1 (1, 0) (0, 1) ≠ 0 → P = 0 → Nonempty (G ≃* Heis p)) ∧
        ((skew (cls T)).1 (1, 0) (0, 1) ≠ 0 → P ≠ 0 → Nonempty (G ≃* Model p))) ∧
      (∃ e : ZMod p × ZMod p × ZMod p ≃ H (W p) (ZMod p),
        (∀ t, (skew (e t)).1 (1, 0) (0, 1) = t.1) ∧
        (∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p)))
          [Acts T] (P : W p →+ ZMod p), IsPower T P → ∀ t, cls T = e t →
            (P = 0 ↔ t.2 = 0))) ∧
      (Nat.card {t : ZMod p × ZMod p × ZMod p // t.1 = 0 ∧ t.2 = 0} = 1 ∧
        Nat.card {t : ZMod p × ZMod p × ZMod p // t.1 = 0 ∧ t.2 ≠ 0} = p ^ 2 - 1 ∧
        Nat.card {t : ZMod p × ZMod p × ZMod p // t.1 ≠ 0 ∧ t.2 = 0} = p - 1 ∧
        Nat.card {t : ZMod p × ZMod p × ZMod p // t.1 ≠ 0 ∧ t.2 ≠ 0} = (p - 1) * (p ^ 2 - 1))) ∧
    (∀ (G : Type*) [Group G] (T : GroupExtension (Multiplicative (ZMod 2)) G (Up (ZMod 2 × ZMod 2)))
      [Acts T], Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms.Results T) := by
  refine ⟨?_, fun G _ T _ =>
    (Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms.bySquares T).1⟩
  intro p _ odd
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  -- two extensions with the same invariants have the same class
  have basis : ∀ (P P' : W p →+ ZMod p), P (1, 0) = P' (1, 0) → P (0, 1) = P' (0, 1) → P = P' := by
    intro P P' h1 h2
    ext x
    have e : x = x.1.val • ((1, 0) : W p) + x.2.val • ((0, 1) : W p) := by ext <;> simp
    rw [e, map_add, map_add, map_nsmul, map_nsmul, map_nsmul, map_nsmul, h1, h2]
  have normal : ∀ (G : Type) [Group G] (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p)))
      [Acts T] (P : W p →+ ZMod p), IsPower T P →
      cls T = QuotientAddGroup.mk
        (std p ((skew (cls T)).1 (1, 0) (0, 1)) (P (1, 0)) (P (0, 1))) := by
    intro G _ T _ P hP
    obtain ⟨u, hu⟩ := T.rightHom_surjective (up (1, 0))
    obtain ⟨v, hv⟩ := T.rightHom_surjective (up (0, 1))
    exact formula T u v hu hv _ _ (hP u _ hu) (hP v _ hv)
  have same : ∀ (G G' : Type) [Group G] [Group G']
      (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p)))
      (T' : GroupExtension (Multiplicative (ZMod p)) G' (Up (W p))) [Acts T] [Acts T']
      (P P' : W p →+ ZMod p), IsPower T P → IsPower T' P' →
      ((skew (cls T)).1 = (skew (cls T')).1 ∧ P = P' ↔ Nonempty (T.Equiv T')) := by
    intro G G' _ _ T T' _ _ P P' hP hP'
    constructor
    · rintro ⟨h, rfl⟩
      apply equivalent
      rw [normal G T P hP, normal G' T' P hP', h]
    · rintro ⟨e⟩
      have c := invariant e
      refine ⟨by rw [c], ?_⟩
      have := recover T ((skew (cls T')).1 (1, 0) (0, 1)) (P' (1, 0)) (P' (0, 1)) P hP
        (c.trans (normal G' T' P' hP'))
      exact basis _ _ this.1 this.2
  have exist : ∀ γ α β : ZMod p, ∃ (G : Type) (_ : Group G)
      (T : GroupExtension (Multiplicative (ZMod p)) G (Up (W p))) (_ : Acts T)
      (P : W p →+ ZMod p), IsPower T P ∧ cls T = QuotientAddGroup.mk (std p γ α β) ∧
        (skew (cls T)).1 (1, 0) (0, 1) = γ ∧ P (1, 0) = α ∧ P (0, 1) = β := by
    intro γ α β
    obtain ⟨G, _, T, _, h⟩ := realised (Q := Up (W p)) (A := ZMod p)
      (QuotientAddGroup.mk (std p γ α β))
    obtain ⟨P, hP⟩ := powers T odd
    have r := recover T γ α β P hP h
    exact ⟨G, inferInstance, T, inferInstance, P, hP, h, by rw [h]; exact std_skew p γ α β, r⟩
  let F : ZMod p × ZMod p × ZMod p → H (W p) (ZMod p) := fun t =>
    QuotientAddGroup.mk (std p t.1 t.2.1 t.2.2)
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨γ, α, β⟩ ⟨γ', α', β'⟩ h
      have g : γ = γ' := by
        have := congrArg (fun c => (skew c).1 (1, 0) (0, 1)) h
        simpa only [F, std_skew] using this
      obtain ⟨G, _, T, _, P, hP, hc, _, a, b⟩ := exist γ α β
      have r := recover T γ' α' β' P hP (hc.trans h)
      rw [g, ← a, ← b, r.1, r.2]
    · intro c
      obtain ⟨G, _, T, _, h⟩ := realised (Q := Up (W p)) (A := ZMod p) c
      obtain ⟨P, hP⟩ := powers T odd
      exact ⟨(_, P (1, 0), P (0, 1)), (normal _ T P hP).symm.trans h⟩
  have count : Nat.card (H (W p) (ZMod p)) = p ^ 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  refine ⟨fun G _ T _ => powers T odd, same, ?_, count, ?_, ?_, ?_⟩
  · intro γ α β
    obtain ⟨G, _, T, _, P, hP, _, h⟩ := exist γ α β
    exact ⟨G, inferInstance, T, inferInstance, P, hP, h⟩
  · intro G _ T _ P hP
    have size : Nat.card G = p ^ 3 := by
      have hk : Nat.card T.inl.range = p := by
        rw [← Nat.card_congr (MonoidHom.ofInjective T.inl_injective).toEquiv]
        exact Nat.card_zmod p
      have hi : T.inl.range.index = p ^ 2 := by
        rw [Subgroup.index_eq_card, Nat.card_congr T.quotientRangeInlEquivRight.toEquiv]
        change Nat.card (Multiplicative (W p)) = p ^ 2
        change Nat.card (ZMod p × ZMod p) = p ^ 2
        rw [Nat.card_prod, Nat.card_zmod, pow_two]
      rw [← T.inl.range.card_mul_index, hk, hi, pow_succ' p 2]
    have ab : (∀ g h : G, g * h = h * g) ↔ (skew (cls T)).1 (1, 0) (0, 1) = 0 := by
      rw [← skew_eq_zero_iff T]
      constructor
      · intro h
        rw [h]
        rfl
      · intro h
        apply Subtype.ext
        ext x y : 2
        rw [altOne p, h, mul_zero]
        rfl
    have ex : (∀ g : G, g ^ p = 1) ↔ P = 0 := by
      constructor
      · intro h
        ext x
        obtain ⟨g, hg⟩ := T.rightHom_surjective (up x)
        apply inj (S := T)
        rw [← hP g x hg, h]
        exact (inc_zero (S := T)).symm
      · intro h g
        rw [hP g (Multiplicative.toAdd (T.rightHom g)) rfl, h]
        exact inc_zero (S := T)
    have sq : ∀ g : G, g ^ p ^ 2 = 1 := by
      intro g
      rw [pow_two, pow_mul, hP g (Multiplicative.toAdd (T.rightHom g)) rfl, ← inc_nsmul,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul, inc_zero]
    have five := ((Classification.certificate size).1 odd)
    obtain ⟨five, eh, em⟩ := five
    have low : P = 0 → Monoid.exponent G ∣ p := fun h =>
      Monoid.exponent_dvd_of_forall_pow_eq_one (ex.mpr h)
    have high : P ≠ 0 → ¬ Monoid.exponent G ∣ p := fun h d =>
      h (ex.mp fun g => orderOf_dvd_iff_pow_eq_one.mp ((Monoid.order_dvd_exponent g).trans d))
    have top : Monoid.exponent G ∣ p ^ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    have p2 : ¬ p ^ 2 ∣ p := fun d => by
      have := Nat.le_of_dvd hp.pos d
      have := hp.one_lt
      nlinarith
    have p3 : ¬ p ^ 3 ∣ p ^ 2 := fun d => by
      have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp d
      omega
    have cyc : ¬ Nonempty (G ≃* Multiplicative (ZMod (p ^ 3))) := by
      rintro ⟨f⟩
      apply p3
      rw [← five.exponents.1]
      exact (Monoid.exponent_eq_of_mulEquiv f) ▸ top
    have noncomm : ∀ (K : Type) [Group K], NC K → (∀ g h : G, g * h = h * g) →
        ¬ Nonempty (G ≃* K) := by
      rintro K _ nk h ⟨f⟩
      apply nk
      intro a b
      apply f.symm.injective
      rw [map_mul, map_mul, h]
    have comm : ∀ (K : Type) [CommGroup K], ¬ (∀ g h : G, g * h = h * g) →
        ¬ Nonempty (G ≃* K) := by
      rintro K _ n ⟨f⟩
      exact n fun a b => f.injective (by rw [map_mul, map_mul, mul_comm])
    refine ⟨size, ab, ex, sq, ?_, ?_, ?_, ?_⟩
    · intro g0 P0
      have c := ab.mpr g0
      rcases five.complete with h | h | h | h | h
      · exact absurd h cyc
      · apply absurd (low P0)
        intro d
        obtain ⟨f⟩ := h
        rw [Monoid.exponent_eq_of_mulEquiv f, five.exponents.2.1] at d
        exact p2 d
      · exact h
      · exact absurd h (noncomm _ five.noncomm.1 c)
      · exact absurd h (noncomm _ five.noncomm.2 c)
    · intro g0 P0
      have c := ab.mpr g0
      rcases five.complete with h | h | h | h | h
      · exact absurd h cyc
      · exact h
      · apply absurd (high P0)
        intro d
        obtain ⟨f⟩ := h
        apply d
        rw [Monoid.exponent_eq_of_mulEquiv f, five.exponents.2.2]
      · exact absurd h (noncomm _ five.noncomm.1 c)
      · exact absurd h (noncomm _ five.noncomm.2 c)
    · intro g0 P0
      have c : ¬ ∀ g h : G, g * h = h * g := fun h => g0 (ab.mp h)
      rcases five.complete with h | h | h | h | h
      · exact absurd h (comm _ c)
      · exact absurd h (comm _ c)
      · exact absurd h (comm _ c)
      · exact h
      · apply absurd (low P0)
        intro d
        obtain ⟨f⟩ := h
        rw [Monoid.exponent_eq_of_mulEquiv f, em] at d
        exact p2 d
    · intro g0 P0
      have c : ¬ ∀ g h : G, g * h = h * g := fun h => g0 (ab.mp h)
      rcases five.complete with h | h | h | h | h
      · exact absurd h (comm _ c)
      · exact absurd h (comm _ c)
      · exact absurd h (comm _ c)
      · apply absurd (high P0)
        intro d
        obtain ⟨f⟩ := h
        apply d
        rw [Monoid.exponent_eq_of_mulEquiv f, eh]
      · exact h
  · refine ⟨Equiv.ofBijective F bij, fun t => std_skew p _ _ _, ?_⟩
    intro G _ T _ P hP t h
    have r := recover T t.1 t.2.1 t.2.2 P hP h
    constructor
    · rintro rfl
      exact Prod.ext r.1.symm r.2.symm
    · intro z
      apply basis
      · rw [r.1, z]; rfl
      · rw [r.2, z]; rfl
  · have zero : Nat.card {x : ZMod p × ZMod p // x = 0} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    have nz2 : Nat.card {x : ZMod p × ZMod p // x ≠ 0} = p ^ 2 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
        Fintype.card_prod, ZMod.card, pow_two]
    have z1 : Nat.card {x : ZMod p // x = 0} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq]
    have nz1 : Nat.card {x : ZMod p // x ≠ 0} = p - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card]
    have split : ∀ (A : ZMod p → Prop) (B : ZMod p × ZMod p → Prop),
        Nat.card {t : ZMod p × ZMod p × ZMod p // A t.1 ∧ B t.2} =
          Nat.card {a // A a} * Nat.card {b // B b} := by
      intro A B
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.subtypeProdEquivProd (p := A) (q := B))
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [split (· = 0) (· = 0), z1, zero]
    · rw [split (· = 0) (· ≠ 0), z1, nz2, one_mul]
    · rw [split (· ≠ 0) (· = 0), nz1, zero, mul_one]
    · rw [split (· ≠ 0) (· ≠ 0), nz1, nz2]

end Cohomology

/-! ## characters.01 -/

section Characters

open Matrix Equiv

/-- The representation given by a homomorphism into matrices. -/
noncomputable def ofMatrices {G : Type*} [Monoid G] {n : ℕ}
    (M : G →* Matrix (Fin n) (Fin n) ℂ) : Representation ℂ G (Fin n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toAlgHom.toMonoidHom.comp M

lemma char_ofMatrices {G : Type*} [Group G] {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) ℂ) (g : G) :
    (ofMatrices M).character g = (M g).trace :=
  Matrix.trace_toLin'_eq (M g)

/-- The plane of vectors with coordinate sum `0`, in the basis `e₀ - e₂`, `e₁ - e₂`. -/
def planeZ (σ : Perm (Fin 3)) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => (if σ j.castSucc = i.castSucc then 1 else 0) -
    (if σ 2 = i.castSucc then 1 else 0)

def planeHom : Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := planeZ
  map_one' := by decide
  map_mul' := by decide

noncomputable def stdRep : Representation ℂ (Perm (Fin 3)) (Fin 2 → ℂ) :=
  ofMatrices ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp planeHom)

noncomputable def sgnRep : Representation ℂ (Perm (Fin 3)) (Fin 1 → ℂ) :=
  ofMatrices ((Matrix.scalar (Fin 1)).toMonoidHom.comp
    (((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Perm.sign))

noncomputable def trivRep : Representation ℂ (Perm (Fin 3)) (Fin 1 → ℂ) := ofMatrices 1

def sg (g : Perm (Fin 3)) : ℂ := ((Perm.sign g : ℤ) : ℂ)

def chiS (g : Perm (Fin 3)) : ℂ := ((planeZ g).trace : ℤ)

lemma std_char (g : Perm (Fin 3)) : stdRep.character g = chiS g := by
  rw [stdRep, char_ofMatrices]
  change ((planeZ g).map (Int.castRingHom ℂ)).trace = _
  exact (AddMonoidHom.map_trace (Int.castRingHom ℂ).toAddMonoidHom (planeZ g)).symm

lemma sgn_char (g : Perm (Fin 3)) : sgnRep.character g = sg g := by
  rw [sgnRep, char_ofMatrices, Matrix.trace_fin_one]
  rfl

lemma triv_char (g : Perm (Fin 3)) : trivRep.character g = 1 := by
  rw [trivRep, char_ofMatrices]
  simp

/-- A class function on `S₃` given by its values on the identity, the transpositions and the
`3`-cycles. -/
def classFn (x y z : ℂ) (g : Perm (Fin 3)) : ℂ :=
  if g = 1 then x else if Perm.sign g = -1 then y else z

def IsCharacter (f : Perm (Fin 3) → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ (Perm (Fin 3)) V), ρ.character = f

lemma prod_char {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G V)
    (σ : Representation ℂ G W) (g : G) :
    (ρ.prod σ).character g = ρ.character g + σ.character g :=
  LinearMap.trace_prodMap' (ρ g) (σ g)

lemma values (g : Perm (Fin 3)) :
    (g = 1 ∧ sg g = 1 ∧ chiS g = 2) ∨
    (g ≠ 1 ∧ Perm.sign g = -1 ∧ sg g = -1 ∧ chiS g = 0) ∨
    (g ≠ 1 ∧ Perm.sign g ≠ -1 ∧ sg g = 1 ∧ chiS g = -1) := by
  have h : ∀ g : Perm (Fin 3), (g = 1 ∧ Perm.sign g = 1 ∧ (planeZ g).trace = 2) ∨
      (g ≠ 1 ∧ Perm.sign g = -1 ∧ (planeZ g).trace = 0) ∨
      (g ≠ 1 ∧ Perm.sign g = 1 ∧ (planeZ g).trace = -1) := by decide
  rcases h g with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact .inl ⟨a, by simp [sg, b], by simp [chiS, c]⟩
  · exact .inr (.inl ⟨a, b, by simp [sg, b], by simp [chiS, c]⟩)
  · exact .inr (.inr ⟨a, by rw [b]; decide, by simp [sg, b], by simp [chiS, c]⟩)

/-- x.grp.extensions.characters.01.solution -/
theorem characters01 :
    (classFn 4 0 1 = (fun g => 1 + sg g + chiS g) ∧ IsCharacter (classFn 4 0 1)) ∧
    (classFn 5 (-1) (-1) = (fun g => sg g + 2 * chiS g) ∧ IsCharacter (classFn 5 (-1) (-1))) ∧
    ¬ IsCharacter (classFn 3 1 1) := by
  have a : classFn 4 0 1 = (fun g => 1 + sg g + chiS g) := by
    funext g
    rcases values g with ⟨h, s, c⟩ | ⟨h, t, s, c⟩ | ⟨h, t, s, c⟩
    · rw [s, c, classFn, ite_eq_left h]; norm_num
    · rw [s, c, classFn, ite_eq_right h, ite_eq_left t]; norm_num
    · rw [s, c, classFn, ite_eq_right h, ite_eq_right t]; norm_num
  have b : classFn 5 (-1) (-1) = (fun g => sg g + 2 * chiS g) := by
    funext g
    rcases values g with ⟨h, s, c⟩ | ⟨h, t, s, c⟩ | ⟨h, t, s, c⟩
    · rw [s, c, classFn, ite_eq_left h]; norm_num
    · rw [s, c, classFn, ite_eq_right h, ite_eq_left t]; norm_num
    · rw [s, c, classFn, ite_eq_right h, ite_eq_right t]; norm_num
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ?_⟩
  · refine ⟨_, inferInstance, inferInstance, inferInstance, (trivRep.prod sgnRep).prod stdRep, ?_⟩
    rw [a]
    funext g
    rw [prod_char, prod_char, triv_char, sgn_char, std_char]
  · refine ⟨_, inferInstance, inferInstance, inferInstance, (sgnRep.prod stdRep).prod stdRep, ?_⟩
    rw [b]
    funext g
    rw [prod_char, prod_char, sgn_char, std_char]
    ring
  · rintro ⟨V, _, _, _, ρ, h⟩
    have : Invertible (Nat.card (Perm (Fin 3)) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have av := ρ.card_inv_mul_sum_char_eq_finrank
    rw [h] at av
    have card : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have total : ∑ g : Perm (Fin 3), classFn 3 1 1 g = 8 := by
      have e : ∀ g, classFn 3 1 1 g = 1 + (if g = 1 then 2 else 0) := by
        intro g
        unfold classFn
        split_ifs <;> norm_num
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, card]
      norm_num
    rw [total, card] at av
    have : (6 * Module.finrank ℂ ρ.invariants : ℂ) = 8 := by
      rw [← av]; norm_num
    have : 6 * Module.finrank ℂ ρ.invariants = 8 := by exact_mod_cast this
    omega

/-! ## characters.02 -/

/-- A representation on a plane is irreducible if every invariant subspace that contains a
non-zero vector contains both basis vectors. -/
lemma irreducible_plane {G : Type*} [Group G] (ρ : Representation ℂ G (Fin 2 → ℂ))
    (h : ∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ v ∈ W, ρ g v ∈ W) → ∀ v ∈ W, v ≠ 0 →
      ![1, 0] ∈ W ∧ ![0, 1] ∈ W) : ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    have := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top (α := Submodule ℂ (Fin 2 → ℂ)) this
  refine ⟨fun W => ?_⟩
  by_cases hW : W.toSubmodule = ⊥
  · exact .inl (Subrepresentation.toSubmodule_injective hW)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    obtain ⟨a, b⟩ := h W.toSubmodule (fun g v hv => W.apply_mem_toSubmodule g hv) v hv v0
    change W.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    have e : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ a) (Submodule.smul_mem _ _ b)

lemma irreducible_line {G : Type*} [Group G] (ρ : Representation ℂ G (Fin 1 → ℂ)) :
    ρ.IsIrreducible := by
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun e => ?_⟩
    have := congrArg Subrepresentation.toSubmodule e
    exact bot_ne_top (α := Submodule ℂ (Fin 1 → ℂ)) this
  refine ⟨fun W => ?_⟩
  by_cases hW : W.toSubmodule = ⊥
  · exact .inl (Subrepresentation.toSubmodule_injective hW)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    change W.toSubmodule = ⊤
    rw [eq_top_iff]
    intro x _
    have v00 : v 0 ≠ 0 := fun h => v0 (by ext i; fin_cases i; exact h)
    have e : x = (x 0 / v 0) • v := by
      ext i; fin_cases i; simp [v00]
    rw [e]
    exact Submodule.smul_mem _ _ hv

/-- The irreducible characters of a group of order `8` with five classes, when five irreducible
representations with the rows of the table are given. -/
lemma complete {G : Type} [Group G] [Fintype G] (card : Nat.card G = 8) (x : Fin 5 → G)
    (cls : G → Fin 5) (conj : ∀ g, IsConj (x (cls g)) g) (x0 : x 0 = 1)
    (T : Fin 5 → Fin 5 → ℤ)
    (sums : ∀ (i : Fin 5) (F : Fin 5 → ℂ),
      ∑ g : G, F (cls g) * (T i (cls g⁻¹) : ℂ) = F 0 * T i 0 + F 1 * T i 1 +
        2 * F 2 * T i 2 + 2 * F 3 * T i 3 + 2 * F 4 * T i 4)
    (det : ∀ F : Fin 5 → ℂ, (∀ i, F 0 * T i 0 + F 1 * T i 1 +
        2 * F 2 * T i 2 + 2 * F 3 * T i 3 + 2 * F 4 * T i 4 = 0) → F 0 = 0)
    (rows : ∀ i, ∃ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), σ.IsIrreducible ∧
      ∀ g, σ.character g = T i (cls g))
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    [ρ.IsIrreducible] : ∃ i, ∀ g, ρ.character g = T i (cls g) := by
  by_contra none
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by rw [card]; norm_num)
  have cf : ∀ g, ρ.character g = ρ.character (x (cls g)) := by
    intro g
    obtain ⟨c, hc⟩ := isConj_iff.mp (conj g)
    conv_lhs => rw [← hc]
    rw [ρ.char_conj]
  have zero : ρ.character (x 0) = 0 := by
    apply det (fun k => ρ.character (x k))
    intro i
    obtain ⟨n, σ, irr, hσ⟩ := rows i
    have orth := Representation.char_orthonormal ρ σ
    rw [if_neg] at orth
    · have s := sums i (fun k => ρ.character (x k))
      rw [← s]
      have : (∑ g : G, ρ.character g * σ.character g⁻¹) =
          ∑ g : G, ρ.character (x (cls g)) * (T i (cls g⁻¹) : ℂ) :=
        Finset.sum_congr rfl fun g _ => by rw [← cf, hσ]
      rw [this] at orth
      exact (mul_eq_zero.mp orth).resolve_left (by rw [card]; norm_num)
    · rintro ⟨e⟩
      apply none
      exact ⟨i, fun g => by rw [← Representation.char_iso e, hσ]⟩
  rw [x0, ρ.char_one, Nat.cast_eq_zero] at zero
  have : Nontrivial (Subrepresentation ρ) := IsSimpleOrder.toNontrivial
  have : Subsingleton V := Module.finrank_zero_iff.mp zero
  have : Subsingleton (Subrepresentation ρ) :=
    ⟨fun a b => Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)⟩
  exact false_of_nontrivial_of_subsingleton (Subrepresentation ρ)

/-- The character table of `D₄` and of `Q₈`: classes in the order `e, r², r, s, rs`, respectively
`1, -1, i, j, k`. -/
def table8 : Fin 5 → Fin 5 → ℤ :=
  ![![1, 1, 1, 1, 1], ![1, 1, 1, -1, -1], ![1, 1, -1, 1, -1], ![1, 1, -1, -1, 1],
    ![2, -2, 0, 0, 0]]

lemma table8_det (F : Fin 5 → ℂ) (h : ∀ i, F 0 * table8 i 0 + F 1 * table8 i 1 +
    2 * F 2 * table8 i 2 + 2 * F 3 * table8 i 3 + 2 * F 4 * table8 i 4 = 0) : F 0 = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  simp [table8] at h0 h1 h2 h3 h4
  linear_combination (1 / 8 : ℂ) * h0 + (1 / 8 : ℂ) * h1 + (1 / 8 : ℂ) * h2 +
    (1 / 8 : ℂ) * h3 + (1 / 4 : ℂ) * h4

/-- What it means that `T` is the character table of `G`, with `cls` naming the class. -/
def IsTable (G : Type) [Group G] (cls : G → Fin 5) (T : Fin 5 → Fin 5 → ℤ) : Prop :=
  (∀ g h : G, IsConj g h ↔ cls g = cls h) ∧ Function.Surjective cls ∧ Function.Injective T ∧
  (∀ i, ∃ (n : ℕ) (σ : Representation ℂ G (Fin n → ℂ)), σ.IsIrreducible ∧
    n = (T i (cls 1)).toNat ∧ ∀ g, σ.character g = T i (cls g)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible], ∃ i, ∀ g, ρ.character g = T i (cls g)

open DihedralGroup in
def clsD : DihedralGroup 4 → Fin 5
  | r k => ![0, 2, 1, 2] k
  | sr k => ![3, 4, 3, 4] k

open DihedralGroup in
def repD : Fin 5 → DihedralGroup 4 := ![r 0, r 2, r 1, sr 0, sr 1]

open QuaternionGroup in
def clsQ : QuaternionGroup 2 → Fin 5
  | a k => ![0, 2, 1, 2] k
  | xa k => ![3, 4, 3, 4] k

open QuaternionGroup in
def repQ : Fin 5 → QuaternionGroup 2 := ![a 0, a 2, a 1, xa 0, xa 1]

/-- A linear representation from integer signs. -/
noncomputable def signRep {G : Type*} [Group G] (f : G →* ℤ) : Representation ℂ G (Fin 1 → ℂ) :=
  ofMatrices ((Matrix.scalar (Fin 1)).toMonoidHom.comp
    ((Int.castRingHom ℂ).toMonoidHom.comp f))

lemma signRep_char {G : Type*} [Group G] (f : G →* ℤ) (g : G) : (signRep f).character g = f g := by
  rw [signRep, char_ofMatrices, Matrix.trace_fin_one]
  rfl

open DihedralGroup in
def linD (α β : ℤ) : DihedralGroup 4 → ℤ
  | r k => α ^ k.val
  | sr k => β * α ^ k.val

open DihedralGroup in
def matD : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | r k => !![0, -1; 1, 0] ^ k.val
  | sr k => !![1, 0; 0, -1] * !![0, -1; 1, 0] ^ k.val

def matDHom : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := matD
  map_one' := by decide
  map_mul' := by decide

open DihedralGroup in
lemma tableD : IsTable (DihedralGroup 4) clsD table8 := by
  have conj : ∀ g h : DihedralGroup 4, IsConj g h ↔ clsD g = clsD h := by
    simp only [isConj_iff]
    decide
  have inj : Function.Injective table8 := by decide
  have line : ∀ (i : Fin 5) (α β : ℤ), (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
      (∀ g, linD α β g = table8 i (clsD g)) → table8 i (clsD 1) = 1 →
      ∃ (n : ℕ) (σ : Representation ℂ (DihedralGroup 4) (Fin n → ℂ)), σ.IsIrreducible ∧
        n = (table8 i (clsD 1)).toNat ∧ ∀ g, σ.character g = table8 i (clsD g) := by
    intro i α β hα hβ h h1
    have mul : ∀ g k : DihedralGroup 4, linD α β (g * k) = linD α β g * linD α β k := by
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> decide
    have one : linD α β 1 = 1 := by
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> decide
    let f : DihedralGroup 4 →* ℤ := ⟨⟨linD α β, one⟩, mul⟩
    refine ⟨1, signRep f, irreducible_line _, by rw [h1]; rfl, fun g => ?_⟩
    rw [signRep_char]
    exact congrArg _ (h g)
  have rows : ∀ i, ∃ (n : ℕ) (σ : Representation ℂ (DihedralGroup 4) (Fin n → ℂ)),
      σ.IsIrreducible ∧ n = (table8 i (clsD 1)).toNat ∧
        ∀ g, σ.character g = table8 i (clsD g) := by
    intro i
    fin_cases i
    · exact line 0 1 1 (.inl rfl) (.inl rfl) (by decide) (by decide)
    · exact line 1 1 (-1) (.inl rfl) (.inr rfl) (by decide) (by decide)
    · exact line 2 (-1) 1 (.inr rfl) (.inl rfl) (by decide) (by decide)
    · exact line 3 (-1) (-1) (.inr rfl) (.inr rfl) (by decide) (by decide)
    · let M : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℂ :=
        (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp matDHom
      have act : ∀ (g : DihedralGroup 4) (v : Fin 2 → ℂ),
          ofMatrices M g v = (M g).mulVec v := fun _ _ => rfl
      have mr : M (r 1) = !![0, -1; 1, 0] := by
        have e : matD (r 1) = !![0, -1; 1, 0] := by decide
        change (matD (r 1)).map (Int.castRingHom ℂ) = _
        rw [e]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have ms : M (sr 0) = !![1, 0; 0, -1] := by
        have e : matD (sr 0) = !![1, 0; 0, -1] := by decide
        change (matD (sr 0)).map (Int.castRingHom ℂ) = _
        rw [e]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      refine ⟨2, ofMatrices M, irreducible_plane _ ?_, by decide, fun g => ?_⟩
      · intro W inv v hv v0
        have rot : ∀ u ∈ W, ![-u 1, u 0] ∈ W := by
          intro u hu
          have h := inv (r 1) u hu
          rw [act, mr] at h
          convert h using 1
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have ref : ![v 0, -v 1] ∈ W := by
          have h := inv (sr 0) v hv
          rw [act, ms] at h
          convert h using 1
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := fun h1 => v0 (by ext i; fin_cases i <;> assumption)
          have e2 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
            have d : v - ![v 0, -v 1] = (2 * v 1) • ![0, 1] := by
              ext i; fin_cases i <;> simp [two_mul]
            exact (W.smul_mem_iff (mul_ne_zero two_ne_zero h1)).mp (d ▸ sub_mem hv ref)
          refine ⟨?_, e2⟩
          have := W.neg_mem (rot _ e2)
          convert this using 1
          ext i; fin_cases i <;> simp
        · have e1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
            have d : v + ![v 0, -v 1] = (2 * v 0) • ![1, 0] := by
              ext i; fin_cases i <;> simp [two_mul]
            exact (W.smul_mem_iff (mul_ne_zero two_ne_zero h0)).mp (d ▸ add_mem hv ref)
          refine ⟨e1, ?_⟩
          have := rot _ e1
          simpa using this
      · rw [char_ofMatrices]
        have e : ∀ g, (matD g).trace = table8 4 (clsD g) := by decide
        change ((matD g).map (Int.castRingHom ℂ)).trace = _
        exact (AddMonoidHom.map_trace (Int.castRingHom ℂ).toAddMonoidHom (matD g)).symm.trans
          (congrArg _ (e g))
  refine ⟨conj, ?_, inj, rows, ?_⟩
  · have : ∀ k, clsD (repD k) = k := by decide
    exact fun k => ⟨_, this k⟩
  · intro V _ _ _ ρ _
    refine complete (G := DihedralGroup 4) (by rw [Nat.card_eq_fintype_card, DihedralGroup.card])
      repD clsD (fun g => (conj _ _).mpr ?_) rfl table8 ?_ table8_det ?_ V ρ
    · have : ∀ g, clsD (repD (clsD g)) = clsD g := by decide
      exact this g
    · intro i F
      have u : (Finset.univ : Finset (DihedralGroup 4)) =
          {r 0, r 1, r 2, r 3, sr 0, sr 1, sr 2, sr 3} := by decide
      have inv : ∀ g : DihedralGroup 4, clsD g⁻¹ = clsD g := by decide
      simp only [inv]
      rw [u]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      change F 0 * _ + (F 2 * _ + (F 1 * _ + (F 2 * _ + (F 3 * _ + (F 4 * _ + (F 3 * _ +
        F 4 * _)))))) = _
      change F 0 * (table8 i 0 : ℂ) + (F 2 * (table8 i 2 : ℂ) + (F 1 * (table8 i 1 : ℂ) +
        (F 2 * (table8 i 2 : ℂ) + (F 3 * (table8 i 3 : ℂ) + (F 4 * (table8 i 4 : ℂ) +
        (F 3 * (table8 i 3 : ℂ) + F 4 * (table8 i 4 : ℂ))))))) = _
      ring
    · intro i
      obtain ⟨n, σ, a, _, b⟩ := rows i
      exact ⟨n, σ, a, b⟩

open QuaternionGroup in
def linQ (α β : ℤ) : QuaternionGroup 2 → ℤ
  | a k => α ^ k.val
  | xa k => β * α ^ k.val

/-- `i ↦ diag(i, -i)` and `j ↦ (0 -1; 1 0)` over the Gaussian integers. -/
def matI : Matrix (Fin 2) (Fin 2) GaussianInt := !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩]

def matJ : Matrix (Fin 2) (Fin 2) GaussianInt := !![0, -1; 1, 0]

open QuaternionGroup in
def matQ : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) GaussianInt
  | a k => matI ^ k.val
  | xa k => matJ * matI ^ k.val

def matQHom : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) GaussianInt where
  toFun := matQ
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

open QuaternionGroup in
lemma tableQ : IsTable (QuaternionGroup 2) clsQ table8 := by
  have conj : ∀ g h : QuaternionGroup 2, IsConj g h ↔ clsQ g = clsQ h := by
    simp only [isConj_iff]
    decide
  have inj : Function.Injective table8 := by decide
  have line : ∀ (i : Fin 5) (α β : ℤ), (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
      (∀ g, linQ α β g = table8 i (clsQ g)) → table8 i (clsQ 1) = 1 →
      ∃ (n : ℕ) (σ : Representation ℂ (QuaternionGroup 2) (Fin n → ℂ)), σ.IsIrreducible ∧
        n = (table8 i (clsQ 1)).toNat ∧ ∀ g, σ.character g = table8 i (clsQ g) := by
    intro i α β hα hβ h h1
    have mul : ∀ g k : QuaternionGroup 2, linQ α β (g * k) = linQ α β g * linQ α β k := by
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> decide
    have one : linQ α β 1 = 1 := by
      rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;> decide
    let f : QuaternionGroup 2 →* ℤ := ⟨⟨linQ α β, one⟩, mul⟩
    refine ⟨1, signRep f, irreducible_line _, by rw [h1]; rfl, fun g => ?_⟩
    rw [signRep_char]
    exact congrArg _ (h g)
  have rows : ∀ i, ∃ (n : ℕ) (σ : Representation ℂ (QuaternionGroup 2) (Fin n → ℂ)),
      σ.IsIrreducible ∧ n = (table8 i (clsQ 1)).toNat ∧
        ∀ g, σ.character g = table8 i (clsQ g) := by
    intro i
    fin_cases i
    · exact line 0 1 1 (.inl rfl) (.inl rfl) (by decide) (by decide)
    · exact line 1 1 (-1) (.inl rfl) (.inr rfl) (by decide) (by decide)
    · exact line 2 (-1) 1 (.inr rfl) (.inl rfl) (by decide) (by decide)
    · exact line 3 (-1) (-1) (.inr rfl) (.inr rfl) (by decide) (by decide)
    · let M : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ :=
        GaussianInt.toComplex.mapMatrix.toMonoidHom.comp matQHom
      have act : ∀ (g : QuaternionGroup 2) (v : Fin 2 → ℂ),
          ofMatrices M g v = (M g).mulVec v := fun _ _ => rfl
      have mi : M (a 1) = !![Complex.I, 0; 0, -Complex.I] := by
        have e : matQ (a 1) = matI := by decide
        change (matQ (a 1)).map GaussianInt.toComplex = _
        rw [e]
        ext i j; fin_cases i <;> fin_cases j <;> simp [matI, GaussianInt.toComplex_def']
      have mj : M (xa 0) = !![0, -1; 1, 0] := by
        have e : matQ (xa 0) = matJ := by decide
        change (matQ (xa 0)).map GaussianInt.toComplex = _
        rw [e]
        ext i j; fin_cases i <;> fin_cases j <;> simp [matJ]
      refine ⟨2, ofMatrices M, irreducible_plane _ ?_, by decide, fun g => ?_⟩
      · intro W inv v hv v0
        have rot : ∀ u ∈ W, ![-u 1, u 0] ∈ W := by
          intro u hu
          have h := inv (xa 0) u hu
          rw [act, mj] at h
          convert h using 1
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have ref : ![v 0, -v 1] ∈ W := by
          have h := W.smul_mem (-Complex.I) (inv (a 1) v hv)
          rw [act, mi] at h
          convert h using 1
          ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← mul_assoc]
        by_cases h0 : v 0 = 0
        · have h1 : v 1 ≠ 0 := fun h1 => v0 (by ext i; fin_cases i <;> assumption)
          have e2 : (![0, 1] : Fin 2 → ℂ) ∈ W := by
            have d : v - ![v 0, -v 1] = (2 * v 1) • ![0, 1] := by
              ext i; fin_cases i <;> simp [two_mul]
            exact (W.smul_mem_iff (mul_ne_zero two_ne_zero h1)).mp (d ▸ sub_mem hv ref)
          refine ⟨?_, e2⟩
          have := W.neg_mem (rot _ e2)
          convert this using 1
          ext i; fin_cases i <;> simp
        · have e1 : (![1, 0] : Fin 2 → ℂ) ∈ W := by
            have d : v + ![v 0, -v 1] = (2 * v 0) • ![1, 0] := by
              ext i; fin_cases i <;> simp [two_mul]
            exact (W.smul_mem_iff (mul_ne_zero two_ne_zero h0)).mp (d ▸ add_mem hv ref)
          refine ⟨e1, ?_⟩
          have := rot _ e1
          simpa using this
      · rw [char_ofMatrices]
        have e : ∀ g, (matQ g).trace = (table8 4 (clsQ g) : GaussianInt) := by decide
        change ((matQ g).map GaussianInt.toComplex).trace = _
        refine (AddMonoidHom.map_trace GaussianInt.toComplex.toAddMonoidHom (matQ g)).symm.trans ?_
        change GaussianInt.toComplex (matQ g).trace = _
        rw [e, map_intCast]
        rfl
  refine ⟨conj, ?_, inj, rows, ?_⟩
  · have : ∀ k, clsQ (repQ k) = k := by decide
    exact fun k => ⟨_, this k⟩
  · intro V _ _ _ ρ _
    refine complete (G := QuaternionGroup 2)
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
      repQ clsQ (fun g => (conj _ _).mpr ?_) rfl table8 ?_ table8_det ?_ V ρ
    · have : ∀ g, clsQ (repQ (clsQ g)) = clsQ g := by decide
      exact this g
    · intro i F
      have u : (Finset.univ : Finset (QuaternionGroup 2)) =
          {a 0, a 1, a 2, a 3, xa 0, xa 1, xa 2, xa 3} := by decide
      have inv : ∀ g : QuaternionGroup 2, clsQ g⁻¹ = clsQ g := by decide
      simp only [inv]
      rw [u]
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]
      change F 0 * (table8 i 0 : ℂ) + (F 2 * (table8 i 2 : ℂ) + (F 1 * (table8 i 1 : ℂ) +
        (F 2 * (table8 i 2 : ℂ) + (F 3 * (table8 i 3 : ℂ) + (F 4 * (table8 i 4 : ℂ) +
        (F 3 * (table8 i 3 : ℂ) + F 4 * (table8 i 4 : ℂ))))))) = _
      ring
    · intro i
      obtain ⟨n, σ, a, _, b⟩ := rows i
      exact ⟨n, σ, a, b⟩

/-- x.grp.extensions.characters.02.solution -/
theorem characters02 :
    IsTable (DihedralGroup 4) clsD table8 ∧ IsTable (QuaternionGroup 2) clsQ table8 ∧
    (∀ k, clsD (repD k) = k) ∧ (∀ k, clsQ (repQ k) = k) :=
  ⟨tableD, tableQ, by decide, by decide⟩

end Characters

end Arche.Lessons.Sol.L5.B5
