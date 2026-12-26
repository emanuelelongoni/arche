import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # The abelian groups of order `p³` -/

namespace Arche.Lessons.PGroups.AbelianOrderPCubed

open Subgroup

/-- The cyclic group of order `n`, written multiplicatively. -/
abbrev C (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The statement `grp.pgroups.abelian-order-p-cubed`: the group `A` is isomorphic to one of the three
groups, no two of the three are isomorphic (so `A` is isomorphic to exactly one of them), and their
exponents are `p³`, `p²` and `p`. -/
structure Claim (p : ℕ) (A : Type*) [CommGroup A] : Prop where
  one_of_three : Nonempty (A ≃* C (p ^ 3)) ∨ Nonempty (A ≃* C (p ^ 2) × C p) ∨
    Nonempty (A ≃* (Fin 3 → C p))
  not_first_second : ¬ Nonempty (C (p ^ 3) ≃* C (p ^ 2) × C p)
  not_first_third : ¬ Nonempty (C (p ^ 3) ≃* (Fin 3 → C p))
  not_second_third : ¬ Nonempty (C (p ^ 2) × C p ≃* (Fin 3 → C p))
  exponent_first : Monoid.exponent (C (p ^ 3)) = p ^ 3
  exponent_second : Monoid.exponent (C (p ^ 2) × C p) = p ^ 2
  exponent_third : Monoid.exponent (Fin 3 → C p) = p

section Exponents

theorem exponent_C (n : ℕ) : Monoid.exponent (C n) = n := by
  rw [Monoid.exponent_multiplicative, ZMod.exponent]

theorem exponent_two (p : ℕ) : Monoid.exponent (C (p ^ 2) × C p) = p ^ 2 := by
  rw [Monoid.exponent_prod, exponent_C, exponent_C]
  exact Nat.lcm_eq_left (dvd_pow_self p two_ne_zero)

theorem exponent_three (p : ℕ) : Monoid.exponent (Fin 3 → C p) = p := by
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => funext fun i => ?_
    have := Monoid.pow_exponent_eq_one (x i)
    rwa [exponent_C] at this
  · conv_lhs => rw [← exponent_C p]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
    exact congrFun (Monoid.pow_exponent_eq_one (fun _ : Fin 3 => x)) 0

end Exponents

section ByHand

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommGroup A] [Finite A]

theorem elementary (hA : Nat.card A = p ^ 3) (h : ∀ x : A, x ^ p = 1) :
    Nonempty (A ≃* (Fin 3 → C p)) := by
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (n := p) fun x => h x.toMul
  have : Module.Finite (ZMod p) (Additive A) := Module.Finite.of_finite
  have hd : Module.finrank (ZMod p) (Additive A) = 3 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive A)
    rw [Nat.card_zmod] at this
    exact Nat.pow_right_injective hp.out.two_le (this.symm.trans hA)
  let e : Additive A ≃+ (Fin 3 → ZMod p) :=
    (Module.finBasisOfFinrankEq (ZMod p) (Additive A) hd).equivFun.toAddEquiv
  exact ⟨(MulEquiv.toAdditive.symm (e.trans (MulEquiv.piMultiplicative _).toAdditiveRight))⟩

/-- The middle case: an element `a` of order `p²` and an element outside `⟨a⟩`, corrected by a power
of `a`, give a complement of order `p`. -/
theorem split (hA : Nat.card A = p ^ 3) (h : ∀ x : A, x ^ p ^ 2 = 1) {a : A}
    (ha : orderOf a = p ^ 2) : Nonempty (A ≃* C (p ^ 2) × C p) := by
  have cN : Nat.card (zpowers a) = p ^ 2 := by rw [Nat.card_zpowers, ha]
  have iN : (zpowers a).index = p := by
    have := (zpowers a).card_mul_index
    rw [cN, hA, pow_succ p 2] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) this
  obtain ⟨b, hb⟩ : ∃ b, b ∉ zpowers a := by
    by_contra! hc
    exact hp.out.one_lt.ne' (iN.symm.trans (index_eq_one.2 (eq_top_iff.2 fun x _ => hc x)))
  have hbp : b ^ p ∈ zpowers a := by
    have := (zpowers a).pow_index_mem b
    rwa [iN] at this
  have hbpp : (b ^ p) ^ p = 1 := by rw [← pow_mul, ← sq, h]
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 hbp
  obtain ⟨j, rfl⟩ : (p : ℤ) ∣ m := by
    rw [← hm, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ha] at hbpp
    push_cast at hbpp
    rw [sq] at hbpp
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hp.out.ne_zero) hbpp
  let c := b * (a ^ j)⁻¹
  have hcp : c ^ p = 1 := by
    rw [mul_pow, inv_pow, ← zpow_natCast (a ^ j), ← zpow_mul, mul_comm j, hm, mul_inv_cancel]
  have hcN : c ∉ zpowers a := fun hc => hb (by
    have := mul_mem hc (zpow_mem (mem_zpowers a) j)
    rwa [inv_mul_cancel_right] at this)
  have oc : orderOf c = p := orderOf_eq_prime hcp fun h1 => hcN (h1 ▸ one_mem _)
  have cc : Nat.card (zpowers c) = p := by rw [Nat.card_zpowers, oc]
  have hd : Disjoint (zpowers a) (zpowers c) := by
    rw [disjoint_iff]
    have : Fact (Nat.card (zpowers c)).Prime := ⟨cc ▸ hp.out⟩
    rcases ((zpowers a).subgroupOf (zpowers c)).eq_bot_or_eq_top_of_prime_card with h0 | h0
    · exact (subgroupOf_eq_bot.1 h0).eq_bot
    · exact absurd (subgroupOf_eq_top.1 h0 (mem_zpowers c)) hcN
  -- The product map `N × ⟨c⟩ → A` is injective, and both sides have `p³` elements.
  let f : zpowers a × zpowers c →* A := (zpowers a).subtype.coprod (zpowers c).subtype
  have fi : Function.Injective f := mul_injective_of_disjoint hd
  have fb : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).2
    ⟨fi, by rw [Nat.card_prod, cN, cc, hA, pow_succ p 2]⟩
  have ea : zpowers a ≃* C (p ^ 2) := mulEquivOfCyclicCardEq (by
    rw [cN, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  have ec : zpowers c ≃* C p := mulEquivOfCyclicCardEq (by
    rw [cc, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact ⟨(MulEquiv.ofBijective f fb).symm.trans (ea.prodCongr ec)⟩

end ByHand

/-- `grp.pgroups.abelian-order-p-cubed.proof-split-off-an-element-of-largest-order`. -/
theorem split_off_an_element_of_largest_order {p : ℕ} (hp : p.Prime) {A : Type*} [CommGroup A]
    (hA : Nat.card A = p ^ 3) : Claim p A := by
  have := Fact.mk hp
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero 3 hp.ne_zero)
  have inj := Nat.pow_right_injective hp.two_le
  refine ⟨?_, ?_, ?_, ?_, exponent_C _, exponent_two p, exponent_three p⟩
  · obtain ⟨a, ha⟩ := Monoid.exists_orderOf_eq_exponent (Monoid.ExponentExists.of_finite (G := A))
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).1 (hA ▸ orderOf_dvd_natCard a)
    have hx (x : A) : x ^ p ^ k = 1 := by rw [← he, ha, Monoid.pow_exponent_eq_one]
    interval_cases k
    · have : Subsingleton A := ⟨fun x y => by
        rw [← pow_one x, ← pow_one y]; exact (hx x).trans (hx y).symm⟩
      rw [Nat.card_unique] at hA
      exact absurd (inj (hA.symm.trans (pow_zero p).symm)) (by decide)
    · exact .inr (.inr (elementary hA fun x => by simpa using hx x))
    · exact .inr (.inl (split hA hx he))
    · have : IsCyclic A := isCyclic_of_orderOf_eq_card a (he.trans hA.symm)
      exact .inl ⟨mulEquivOfCyclicCardEq (by
        rw [hA, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_C, exponent_two] at this
    exact absurd (inj this) (by decide)
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_C, exponent_three] at this
    exact absurd (inj (this.trans (pow_one p).symm)) (by decide)
  · rintro ⟨e⟩
    have := Monoid.exponent_eq_of_mulEquiv e
    rw [exponent_two, exponent_three] at this
    exact absurd (inj (this.trans (pow_one p).symm)) (by decide)

section Structure

/-- The product of the cyclic groups of orders `p ^ a i`. -/
abbrev Prod' (p : ℕ) {k : ℕ} (a : Fin k → ℕ) : Type := (i : Fin k) → C (p ^ a i)

/-- The number of solutions of `x ^ p = 1`. -/
noncomputable def solutions (p : ℕ) (G : Type*) [Monoid G] : ℕ := Nat.card {x : G // x ^ p = 1}

theorem solutions_congr (p : ℕ) {G H : Type*} [Monoid G] [Monoid H] (e : G ≃* H) :
    solutions p G = solutions p H :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
    change _ ↔ e x ^ p = 1
    rw [← map_pow, map_eq_one_iff e e.injective])

/-- The uniqueness part of the structure theorem, for the exponent `p`: the number of cyclic factors
of orders `p ^ a i`, all `a i ≥ 1`, is read off from the number of solutions of `x ^ p = 1`. -/
theorem solutions_prod {p : ℕ} (hp : p.Prime) {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    solutions p (Prod' p a) = p ^ k := by
  have (i : Fin k) : Nat.card {x : C (p ^ a i) // x ^ p = 1} = p := by
    have : NeZero (p ^ a i) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have h := IsCyclic.card_powMonoidHom_ker (G := C (p ^ a i)) p
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Nat.gcd_eq_right (dvd_pow_self p (Nat.one_le_iff_ne_zero.1 (ha i)))] at h
    exact h
  let e : {x : Prod' p a // x ^ p = 1} ≃ ((i : Fin k) → {x : C (p ^ a i) // x ^ p = 1}) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [solutions, Nat.card_congr e, Nat.card_pi]
  simp [this]

/-- Equal orders give isomorphic cyclic groups. -/
def cEquiv {m n : ℕ} (h : m = n) : C m ≃* C n := h ▸ MulEquiv.refl _

/-- The partition `(3)`. -/
def e3 (p : ℕ) {a : Fin 1 → ℕ} (h : a 0 = 3) : Prod' p a ≃* C (p ^ 3) :=
  (MulEquiv.piUnique _).trans (cEquiv (congrArg (p ^ ·) h))

/-- A product of two groups, indexed by `0` and `1`. -/
def pair (G : Fin 2 → Type*) [∀ i, Group (G i)] : ((i : Fin 2) → G i) ≃* G 0 × G 1 :=
  { piFinTwoEquiv G with map_mul' := fun _ _ => rfl }

/-- The partition `(2, 1)`. -/
def e21 (p : ℕ) {a : Fin 2 → ℕ} (h : a 0 = 2) (h' : a 1 = 1) : Prod' p a ≃* C (p ^ 2) × C p :=
  (pair _).trans ((cEquiv (congrArg (p ^ ·) h)).prodCongr
    (cEquiv ((congrArg (p ^ ·) h').trans (pow_one p))))

/-- The partition `(1, 1, 1)`. -/
def e111 (p : ℕ) {a : Fin 3 → ℕ} (h : ∀ i, a i = 1) : Prod' p a ≃* (Fin 3 → C p) :=
  MulEquiv.piCongrRight fun i => cEquiv ((congrArg (p ^ ·) (h i)).trans (pow_one p))

/-- The existence part of the structure theorem for order `p ^ n`: the group is a product of cyclic
groups of orders `p ^ a i` with `a i ≥ 1`, and the exponents `a i` have the sum `n`. -/
theorem exists_exponents {p : ℕ} (hp : p.Prime) {A : Type*} [CommGroup A] {n : ℕ}
    (hA : Nat.card A = p ^ n) : ∃ (k : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) ∧ ∑ i, a i = n ∧
      Nonempty (A ≃* Prod' p a) := by
  have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero n hp.ne_zero)
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  have hc : ∏ i, m i = p ^ n := by
    rw [← hA, Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have (i : ι) : ∃ b, m i = p ^ b := by
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (hc ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    exact ⟨b, hb⟩
  choose b hb using this
  obtain rfl : m = fun i => p ^ b i := funext hb
  let s := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => b (s i), fun i => ?_, ?_, ⟨e.trans ?_⟩⟩
  · by_contra h0
    have := hm (s i)
    have h0 : b (s i) = 0 := Nat.lt_one_iff.1 (not_le.1 h0)
    simp [h0] at this
  · rw [Finset.prod_pow_eq_pow_sum] at hc
    rw [Equiv.sum_comp s b]
    exact Nat.pow_right_injective hp.two_le hc
  · exact { Equiv.piCongrLeft' (fun i => C (p ^ b i)) s.symm with map_mul' := fun _ _ => rfl }

end Structure

/-- `grp.pgroups.abelian-order-p-cubed.proof-partitions-of-three`. -/
theorem partitions_of_three {p : ℕ} (hp : p.Prime) {A : Type*} [CommGroup A]
    (hA : Nat.card A = p ^ 3) : Claim p A := by
  have s1 : solutions p (C (p ^ 3)) = p ^ 1 := by
    rw [← solutions_congr p (e3 p (a := ![3]) rfl)]
    exact solutions_prod hp _ (by decide)
  have s2 : solutions p (C (p ^ 2) × C p) = p ^ 2 := by
    rw [← solutions_congr p (e21 p (a := ![2, 1]) rfl rfl)]
    exact solutions_prod hp _ (by decide)
  have s3 : solutions p (Fin 3 → C p) = p ^ 3 := by
    rw [← solutions_congr p (e111 p (a := fun _ => 1) fun _ => rfl)]
    exact solutions_prod hp _ (by decide)
  have inj := Nat.pow_right_injective hp.two_le
  refine ⟨?_, ?_, ?_, ?_, exponent_C _, exponent_two p, exponent_three p⟩
  · obtain ⟨k, a, h1, hs, ⟨e⟩⟩ := exists_exponents hp hA
    have hk : k ≤ 3 := by
      have := Finset.card_nsmul_le_sum Finset.univ a 1 fun i _ => h1 i
      simpa [hs] using this
    interval_cases k
    · simp at hs
    · exact .inl ⟨e.trans (e3 p (by simpa using hs))⟩
    · rw [Fin.sum_univ_two] at hs
      have h0 := h1 0
      have h1 := h1 1
      by_cases h : a 0 = 2
      · exact .inr (.inl ⟨e.trans (e21 p h (by omega))⟩)
      · refine .inr (.inl ⟨e.trans (((pair _).trans MulEquiv.prodComm).trans
          ((cEquiv (congrArg (p ^ ·) (?_ : a 1 = 2))).prodCongr
            (cEquiv ((congrArg (p ^ ·) (?_ : a 0 = 1)).trans (pow_one p)))))⟩) <;> omega
    · rw [Fin.sum_univ_three] at hs
      have h0 := h1 0
      have h1' := h1 1
      have h2 := h1 2
      exact .inr (.inr ⟨e.trans (e111 p fun i => by fin_cases i <;> simp <;> omega)⟩)
  · rintro ⟨e⟩
    have := solutions_congr p e
    rw [s1, s2] at this
    exact absurd (inj this) (by decide)
  · rintro ⟨e⟩
    have := solutions_congr p e
    rw [s1, s3] at this
    exact absurd (inj this) (by decide)
  · rintro ⟨e⟩
    have := solutions_congr p e
    rw [s2, s3] at this
    exact absurd (inj this) (by decide)

end Arche.Lessons.PGroups.AbelianOrderPCubed
