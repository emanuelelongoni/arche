import Mathlib
import Arche.Lessons.CertFour.PermSmall.A4NoSix
import Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square

/-! Witnesses for ten false claims about finite `p`-groups. `D_n` of the atoms (order `2n`) is
`DihedralGroup n`. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L5.C18

open scoped commutatorElement
open Equiv Subgroup

/-! ### Helpers -/

/-- A subgroup from a predicate closed under the operations. -/
def sub {G : Type*} [Group G] (P : G → Prop) (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    (hi : ∀ a, P a → P a⁻¹) : Subgroup G where
  carrier := {x | P x}
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ _ ha hb
  inv_mem' := fun ha => hi _ ha

lemma coatom_pow_mem {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {M : Subgroup G} (hM : IsCoatom M) (x : G) : x ^ p ∈ M := by
  have := hG.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
    Group.normalizerCondition_of_isNilpotent hM
  have h := (IsPGroup.isCoatom_iff_index_eq_prime hG).mp hM
  exact h ▸ M.pow_index_mem x

lemma pow_mem_frattini {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (x : G) : x ^ p ∈ frattini G := by
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro M hM
  exact coatom_pow_mem hG hM x

lemma coatom_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G) (p : ℕ) (hp : p.Prime)
    (h : Nat.card H * p = Nat.card G) : IsCoatom H := by
  apply Subgroup.isCoatom_of_index_prime
  have h2 := H.card_mul_index
  rw [← h] at h2
  rwa [Nat.eq_of_mul_eq_mul_left Nat.card_pos h2]

lemma comm_of_card {p k : ℕ} [Fact p.Prime] {G : Type*} [Group G] (hk : k ≤ 2)
    (h : Nat.card G = p ^ k) (a b : G) : a * b = b * a := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [h]; exact pow_ne_zero _ hp.ne_zero)
  interval_cases k
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using h)).1
    exact Subsingleton.elim _ _
  · have : IsCyclic G := isCyclic_of_prime_card (p := p) (by simpa using h)
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  · exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm a b

lemma card_orderOf_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    Nat.card {g : G // orderOf g = n} = Nat.card {g : H // orderOf g = n} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by simp [MulEquiv.orderOf_eq])

/-! ### 1. The commutator is not multiplicative -/

open DihedralGroup in
/-- `grp.pgroups.false-commutator-multiplicative.witness`. -/
theorem commutatorNotMultiplicative :
    IsPGroup 2 (DihedralGroup 8) ∧
    (let x : DihedralGroup 8 := sr 0
     let z : DihedralGroup 8 := r 1
     x * x = 1 ∧ ⁅x * x, z⁆ = 1 ∧ ⁅x, z⁆ = r 6 ∧ ⁅x, z⁆ * ⁅x, z⁆ = r 4 ∧ (r 4 : DihedralGroup 8) ≠ 1 ∧
     x⁻¹ * z⁻¹ * x * z = r 2 ∧ (r 2 : DihedralGroup 8) ^ 2 = r 4 ∧
     ⁅x, z⁆ ∉ center (DihedralGroup 8) ∧ x * ⁅x, z⁆ * x⁻¹ = r 2 ∧ (r 2 : DihedralGroup 8) * r 6 = 1 ∧
     (r 6 : DihedralGroup 8) * r 6 = r 4) ∧
    (∀ (G : Type) [Group G] (a b c : G), ⁅a * b, c⁆ = a * ⁅b, c⁆ * a⁻¹ * ⁅a, c⁆) ∧
    (let s : Perm (Fin 3) := swap 0 1
     let t : Perm (Fin 3) := finRotate 3
     ⁅s * s, t⁆ ≠ ⁅s, t⁆ * ⁅s, t⁆) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
        ∀ x y z : G, ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ := by
  have h2 : IsPGroup 2 (DihedralGroup 8) :=
    IsPGroup.of_card (n := 4) (by rw [DihedralGroup.nat_card]; rfl)
  refine ⟨h2, ?_, ?_, ?_, ?_⟩
  · intro x z
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_,
      by decide, by decide, by decide⟩
    rw [Subgroup.mem_center_iff]; decide
  · intro G _ a b c
    simp only [commutatorElement_def]; group
  · intro s t; decide
  · intro h
    have := @h 2 ⟨Nat.prime_two⟩ (DihedralGroup 8) _ _ h2 (sr 0) (sr 0) (r 1)
    revert this; decide

/-! ### 2. The converse of Lagrange -/

open Arche.Lessons.CertFour.PermSmall

/-- The Klein four-group inside `A₄`: the elements of square `1`. -/
def V4A : Subgroup (Shared.A 4) :=
  sub (fun g => g * g = 1) (by decide) (by decide) (by decide)

instance : DecidablePred (· ∈ V4A) := fun g => inferInstanceAs (Decidable (g * g = 1))

/-- `grp.pgroups.false-converse-of-lagrange.witness`. -/
theorem converseOfLagrange :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    (∀ c : alternatingGroup (Fin 4), c ^ 3 = 1 → c = (c ^ 2) ^ 2) ∧
    Nat.card {c : alternatingGroup (Fin 4) // orderOf c = 3} = 8 ∧
    center (alternatingGroup (Fin 4)) = ⊥ ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), H.Normal →
      Nat.card H = 1 ∨ Nat.card H = 4 ∨ Nat.card H = 12) ∧
    (∃ L : List (Subgroup (alternatingGroup (Fin 4))), L = [⊥, V4A, ⊤] ∧
      (∀ H ∈ L, H.Normal) ∧ L.map (fun H : Subgroup (alternatingGroup (Fin 4)) => Nat.card H) = [1, 4, 12]) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G] (d : ℕ), d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := by
  have C := A4NoSix.bySquares
  have h12 : Nat.card (alternatingGroup (Fin 4)) = 12 := C.1
  have hcentral : ∀ g : alternatingGroup (Fin 4), (∀ h, h * g * h⁻¹ = g) → g = 1 := by decide
  have h3 : ∀ g : alternatingGroup (Fin 4), g ^ 3 = 1 → g ≠ 1 →
      ∃ h, h * g * h⁻¹ ≠ 1 ∧ h * g * h⁻¹ ≠ g ∧ h * g * h⁻¹ ≠ g ^ 2 := by decide
  have hg3 : ∀ g : alternatingGroup (Fin 4), g ^ 3 = 1 → g ≠ 1 → g ^ 2 ≠ 1 ∧ g ^ 2 ≠ g := by decide
  refine ⟨h12, C.2.1, by decide, ?_, ?_, ?_, ?_, C.2.2.2.2⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun c : alternatingGroup (Fin 4) => c ^ 3 = 1 ∧ c ≠ 1)
      (fun c => orderOf_eq_prime_iff (hp := ⟨Nat.prime_three⟩))), Nat.card_eq_fintype_card]
    decide
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine hcentral g fun h => ?_
    rw [Subgroup.mem_center_iff.mp hg h, mul_inv_cancel_right]
  · intro H hH
    have hd : Nat.card H ∣ 12 := h12 ▸ H.card_subgroup_dvd_card
    have hne : ∀ n, Nat.card H = n → 1 < n → ∃ g ∈ H, g ≠ 1 := by
      intro n hn h1
      have : H ≠ ⊥ := by
        intro hb; rw [hb, Subgroup.card_bot] at hn; omega
      exact (Subgroup.ne_bot_iff_exists_ne_one.mp this).elim fun g hg =>
        ⟨g.1, g.2, fun h => hg (Subtype.ext h)⟩
    have no2 : Nat.card H ≠ 2 := by
      intro h2
      obtain ⟨g, hg, g1⟩ := hne 2 h2 (by norm_num)
      refine g1 (hcentral g fun h => ?_)
      by_contra hc
      have hc' := hH.conj_mem g hg h
      have c1 : h * g * h⁻¹ ≠ 1 := fun e => g1 (conj_eq_one_iff.mp e)
      have : ({1, g, h * g * h⁻¹} : Set (alternatingGroup (Fin 4))).ncard ≤ (SetLike.coe H).ncard :=
        Set.ncard_le_ncard (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl
          exacts [H.one_mem, hg, hc'])
      rw [← Nat.card_coe_set_eq (SetLike.coe H)] at this
      change _ ≤ Nat.card H at this
      rw [Set.ncard_insert_of_notMem (by simp [g1.symm, c1.symm]),
        Set.ncard_pair (Ne.symm hc), h2] at this
      omega
    have no3 : Nat.card H ≠ 3 := by
      intro h3c
      obtain ⟨g, hg, g1⟩ := hne 3 h3c (by norm_num)
      have g3 : g ^ 3 = 1 := by
        have : (⟨g, hg⟩ : H) ^ 3 = 1 := by rw [← h3c]; exact pow_card_eq_one'
        exact congrArg Subtype.val this
      obtain ⟨h, a, b, c⟩ := h3 g g3 g1
      obtain ⟨d, e⟩ := hg3 g g3 g1
      have : ({1, g, g ^ 2, h * g * h⁻¹} : Set (alternatingGroup (Fin 4))).ncard ≤ (SetLike.coe H).ncard :=
        Set.ncard_le_ncard (by
          intro x hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl | rfl
          exacts [H.one_mem, hg, H.pow_mem hg 2, hH.conj_mem g hg h])
      rw [← Nat.card_coe_set_eq (SetLike.coe H)] at this
      change _ ≤ Nat.card H at this
      rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨g1.symm, d.symm, a.symm⟩),
        Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨e.symm, b.symm⟩),
        Set.ncard_pair c.symm, h3c] at this
      omega
    have no6 := C.2.1 H
    change Nat.card H ≠ 6 at no6
    have hle := Nat.le_of_dvd (by norm_num) hd
    interval_cases h : Nat.card H <;> omega
  · refine ⟨_, rfl, ?_, ?_⟩
    · intro H hH
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      rcases hH with rfl | rfl | rfl
      · infer_instance
      · have : ∀ g h : alternatingGroup (Fin 4), g * g = 1 → (h * g * h⁻¹) * (h * g * h⁻¹) = 1 := by decide
        exact ⟨fun g hg h => this g h hg⟩
      · infer_instance
    · have : Nat.card V4A = 4 := by
        rw [Nat.card_eq_fintype_card]; decide
      simp only [List.map_cons, List.map_nil, Subgroup.card_bot, Subgroup.card_top, this, h12]

/-! ### 3. Coprime automorphisms and the Frattini subgroup -/

open QuaternionGroup in
def kfun : QuaternionGroup 2 → QuaternionGroup 2
  | a n => (xa 0) ^ (ZMod.val (n : ZMod 4))
  | xa n => xa 3 * (xa 0) ^ (ZMod.val (n : ZMod 4))

/-- The automorphism `i ↦ j ↦ k ↦ i` of `Q₈`. -/
def kappa : MulAut (QuaternionGroup 2) :=
  MulEquiv.mk' ⟨kfun, fun x => kfun (kfun x), by decide, by decide⟩ (by decide)

abbrev V : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The automorphism `(a, b) ↦ (b, a + b)` of `V₄`. -/
def rho : MulAut V :=
  MulEquiv.mk' ⟨fun v => .ofAdd (v.toAdd.2, v.toAdd.1 + v.toAdd.2),
    fun v => .ofAdd (v.toAdd.1 + v.toAdd.2, v.toAdd.1), by decide, by decide⟩ (by decide)

def nonOne (α : MulAut V) : Perm {v : V // v ≠ 1} :=
  α.toEquiv.subtypeEquiv fun v => by simp

def autHom : MulAut V →* Perm {v : V // v ≠ 1} where
  toFun := nonOne
  map_one' := rfl
  map_mul' _ _ := rfl

def ext1 (σ : Perm {v : V // v ≠ 1}) (v : V) : V := if h : v = 1 then 1 else (σ ⟨v, h⟩).1

lemma autHom_bij : Function.Bijective autHom := by
  constructor
  · intro α β h
    apply MulEquiv.ext
    intro v
    by_cases hv : v = 1
    · simp [hv]
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨v, hv⟩)
  · intro σ
    have hm : ∀ σ : Perm {v : V // v ≠ 1}, ∀ a b : V, ext1 σ (a * b) = ext1 σ a * ext1 σ b := by
      decide
    have hi : ∀ σ : Perm {v : V // v ≠ 1}, ∀ a : V, ext1 σ⁻¹ (ext1 σ a) = a := by decide
    refine ⟨MulEquiv.mk' ⟨ext1 σ, ext1 σ⁻¹, hi σ, fun a => by simpa using hi σ⁻¹ a⟩ (hm σ), ?_⟩
    apply Equiv.ext
    rintro ⟨v, hv⟩
    apply Subtype.ext
    exact dif_neg hv

noncomputable def autV4 : MulAut V ≃* Perm (Fin 3) :=
  (MulEquiv.ofBijective autHom autHom_bij).trans
    (Fintype.equivFinOfCardEq (α := {v : V // v ≠ 1}) (by decide)).permCongrHom

lemma coatom_zpowers {G : Type*} [Group G] [Finite G] (g : G) (p n : ℕ) (hp : p.Prime)
    (hg : orderOf g = n) (h : n * p = Nat.card G) : IsCoatom (zpowers g) :=
  coatom_of_card _ p hp (by rw [Nat.card_zpowers, hg, h])

open QuaternionGroup in
lemma frattini_Q8 (x : QuaternionGroup 2) : x ∈ frattini (QuaternionGroup 2) ↔ x = 1 ∨ x = a 2 := by
  have hG : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl)
  constructor
  · intro hx
    have c : ∀ g : QuaternionGroup 2, g ^ 4 = 1 → g ^ 2 ≠ 1 → IsCoatom (zpowers g) := by
      intro g h4 h2
      refine coatom_zpowers g 2 4 Nat.prime_two ?_ (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card])
      exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    have h1 := frattini_le_coatom (c (a 1) (by decide) (by decide)) hx
    have h2 := frattini_le_coatom (c (xa 0) (by decide) (by decide)) hx
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, Finset.mem_image] at h1 h2
    obtain ⟨i, hi, rfl⟩ := h1
    obtain ⟨j, hj, e⟩ := h2
    rw [Finset.mem_range] at hi hj
    have o1 : orderOf (a 1 : QuaternionGroup 2) = 4 := orderOf_a_one
    have o2 : orderOf (xa 0 : QuaternionGroup 2) = 4 := orderOf_xa 0
    rw [o1] at hi; rw [o2] at hj
    have : ∀ i j : Fin 4, (xa 0 : QuaternionGroup 2) ^ (j : ℕ) = a 1 ^ (i : ℕ) →
        (a 1 : QuaternionGroup 2) ^ (i : ℕ) = 1 ∨ (a 1 : QuaternionGroup 2) ^ (i : ℕ) = a 2 := by
      decide
    exact this ⟨i, hi⟩ ⟨j, hj⟩ e
  · rintro (rfl | rfl)
    · exact one_mem _
    · have : (a 2 : QuaternionGroup 2) = a 1 ^ 2 := by decide
      rw [this]; exact pow_mem_frattini hG _

lemma frattini_V4 : frattini V = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have c : ∀ g : V, g ^ 2 = 1 → g ≠ 1 → IsCoatom (zpowers g) := by
    intro g h2 h1
    exact coatom_zpowers g 2 2 Nat.prime_two (orderOf_eq_prime h2 h1)
      (by rw [Nat.card_eq_fintype_card]; rfl)
  have key : ∀ g : V, g ^ 2 = 1 → g ≠ 1 → x = 1 ∨ x = g := by
    intro g h2 h1
    have h := frattini_le_coatom (c g h2 h1) hx
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, Finset.mem_image,
      orderOf_eq_prime h2 h1] at h
    obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.mem_range] at hi
    interval_cases i
    · left; simp
    · right; simp
  rw [Subgroup.mem_bot]
  rcases key (.ofAdd (1, 0)) (by decide) (by decide) with h | h
  · exact h
  rcases key (.ofAdd (0, 1)) (by decide) (by decide) with h' | h'
  · exact h'
  exact absurd (h.symm.trans h') (by decide)

open QuaternionGroup in
/-- `grp.pgroups.false-coprime-automorphism-trivial-on-frattini-subgroup.witness`. -/
theorem coprimeAutomorphism :
    (kappa (a 1) = xa 0 ∧ kappa (xa 0) = a 1 * xa 0 ∧ kappa (a 1 * xa 0) = a 1 ∧
      orderOf kappa = 3 ∧
      (∀ x, x ∈ frattini (QuaternionGroup 2) ↔ x = 1 ∨ x = a 2) ∧
      (∀ x ∈ frattini (QuaternionGroup 2), kappa x = x) ∧ kappa ≠ 1) ∧
    (frattini V = ⊥ ∧ (∀ α : MulAut V, ∀ x ∈ frattini V, α x = x) ∧
      Nonempty (MulAut V ≃* Perm (Fin 3)) ∧ orderOf rho = 3) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
        ∀ α : MulAut G, (orderOf α).Coprime p → (∀ x ∈ frattini G, α x = x) → α = 1 := by
  have o3 : orderOf kappa = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime (MulEquiv.ext (by decide)) fun h => ?_
    exact absurd (DFunLike.congr_fun h (a 1)) (by decide)
  have fix : ∀ x ∈ frattini (QuaternionGroup 2), kappa x = x := by
    intro x hx
    rcases (frattini_Q8 x).mp hx with rfl | rfl
    · exact map_one kappa
    · decide
  have ne : kappa ≠ 1 := fun h => absurd (DFunLike.congr_fun h (a 1)) (by decide)
  refine ⟨⟨by decide, by decide, by decide, o3, frattini_Q8, fix, ne⟩,
    ⟨frattini_V4, ?_, ⟨autV4⟩, ?_⟩, ?_⟩
  · intro α x hx
    rw [frattini_V4, Subgroup.mem_bot] at hx
    rw [hx, map_one]
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime (MulEquiv.ext (by decide)) fun h => ?_
    exact absurd (DFunLike.congr_fun h (.ofAdd (1, 0))) (by decide)
  · intro h
    have hG : IsPGroup 2 (QuaternionGroup 2) :=
      IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl)
    exact ne (@h 2 ⟨Nat.prime_two⟩ (QuaternionGroup 2) _ _ hG kappa (by rw [o3]; decide) fix)

/-! ### 4. Counting modulo `p²` -/

lemma count_order_p (G : Type*) [Group G] [Finite G] (p : ℕ) [hp : Fact p.Prime]
    (h : ∀ x : G, x ^ p = 1) :
    Nat.card {H : Subgroup G // Nat.card H = p} * (p - 1) + 1 = Nat.card G := by
  have o : ∀ x : G, x ≠ 1 → orderOf x = p := fun x hx => orderOf_eq_prime (h x) hx
  let f : {x : G // x ≠ 1} → {H : Subgroup G // Nat.card H = p} :=
    fun x => ⟨zpowers x.1, by rw [Nat.card_zpowers, o _ x.2]⟩
  have fib : ∀ H, Nat.card {x // f x = H} = p - 1 := by
    rintro ⟨H, hH⟩
    have e : {x // f x = ⟨H, hH⟩} ≃ {y : H // y ≠ 1} :=
      { toFun := fun x => ⟨⟨x.1.1, by
          have := congrArg Subtype.val x.2
          change zpowers x.1.1 = H at this
          exact this.le (mem_zpowers _)⟩, fun c => x.1.2 (congrArg Subtype.val c)⟩
        invFun := fun y => ⟨⟨y.1.1, fun c => y.2 (Subtype.ext c)⟩, by
          apply Subtype.ext
          change zpowers y.1.1 = H
          refine Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr y.1.2) ?_
          rw [Nat.card_zpowers, o _ (fun c => y.2 (Subtype.ext c)), hH]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    classical
    have := Fintype.ofFinite H
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hH]
  have := Fintype.ofFinite {H : Subgroup G // Nat.card H = p}
  have s := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun H _ => fib H), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card] at s
  rw [s]
  classical
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  have := Fintype.card_pos (α := G)
  omega

lemma lines (p a : ℕ) [hp : Fact p.Prime] :
    Nat.card {H : Subgroup (Multiplicative (Fin a → ZMod p)) // Nat.card H = p}
      = ∑ i ∈ Finset.range a, p ^ i := by
  have hp2 := hp.out.two_le
  have h := count_order_p (Multiplicative (Fin a → ZMod p)) p (fun x => by
    apply Multiplicative.toAdd.injective
    ext i
    simp)
  have c : Nat.card (Multiplicative (Fin a → ZMod p)) = p ^ a := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have g := geom_sum_mul_add (p - 1) a
  rw [show p - 1 + 1 = p by omega] at g
  rw [c, ← g] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) (by omega)

/-- `grp.pgroups.false-count-mod-p-squared.witness`. -/
theorem countModPSquared :
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 ∧
      Nat.card {H : Subgroup (Multiplicative (ZMod p × ZMod p)) // Nat.card H = p} = p + 1 ∧
      ¬ p + 1 ≡ 1 [MOD p ^ 2]) ∧
    Nat.card {H : Subgroup V // Nat.card H = 2} = 3 ∧ ¬ 3 ≡ 1 [MOD 4] ∧
    (∀ (p a : ℕ) [Fact p.Prime],
      Nat.card {H : Subgroup (Multiplicative (Fin a → ZMod p)) // Nat.card H = p}
        = ∑ i ∈ Finset.range a, p ^ i ∧
      (2 ≤ a → ∑ i ∈ Finset.range a, p ^ i ≡ 1 + p [MOD p ^ 2])) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (n k : ℕ), Nat.card G = p ^ n →
        k ≤ n → Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡ 1 [MOD p ^ 2] := by
  have main : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 ∧
      Nat.card {H : Subgroup (Multiplicative (ZMod p × ZMod p)) // Nat.card H = p} = p + 1 ∧
      ¬ p + 1 ≡ 1 [MOD p ^ 2] := by
    intro p hp
    have hp2 := hp.out.two_le
    have c : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
    refine ⟨c, ?_, ?_⟩
    · have h := count_order_p (Multiplicative (ZMod p × ZMod p)) p (fun x => by
        apply Multiplicative.toAdd.injective
        ext <;> simp)
      rw [c] at h
      refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) ?_
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h ⊢
      nlinarith
    · intro h
      have h1 : 1 < p ^ 2 := by nlinarith
      have h2 : p + 1 < p ^ 2 := by
        rcases eq_or_lt_of_le hp2 with e | e
        · subst e; norm_num
        · nlinarith
      rw [Nat.ModEq, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1] at h
      omega
  have v : Nat.card {H : Subgroup V // Nat.card H = 2} = 3 := (@main 2 ⟨Nat.prime_two⟩).2.1
  refine ⟨main, v, by decide, fun p a _ => ⟨lines p a, fun ha => ?_⟩, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
    have : p ^ 2 ∣ ∑ x ∈ Finset.range b, p ^ (2 + x) :=
      Finset.dvd_sum fun x _ => pow_dvd_pow p (by omega)
    simpa using Nat.ModEq.add_left (1 + p) (Nat.modEq_zero_iff_dvd.mpr this)
  · have := @h 2 ⟨Nat.prime_two⟩ V _ _ 2 1 (@main 2 ⟨Nat.prime_two⟩).1 (by omega)
    rw [pow_one, v] at this
    exact absurd this (by decide)

/-! ### 5. One maximal subgroup, in general -/

abbrev C6 : Type := Multiplicative (ZMod 6)

/-- `{0, 2, 4}`. -/
def A3' : Subgroup C6 := (powMonoidHom 3 : C6 →* C6).ker
/-- `{0, 3}`. -/
def B2' : Subgroup C6 := (powMonoidHom 2 : C6 →* C6).ker

instance : DecidablePred (· ∈ A3') := fun x => inferInstanceAs (Decidable (x ^ 3 = 1))
instance : DecidablePred (· ∈ B2') := fun x => inferInstanceAs (Decidable (x ^ 2 = 1))

/-- `grp.pgroups.false-cyclic-iff-one-maximal-in-general.witness`. -/
theorem cyclicIffOneMaximal :
    (IsCyclic C6 ∧ (∀ x : C6, x ∈ A3' ↔ x = .ofAdd 0 ∨ x = .ofAdd 2 ∨ x = .ofAdd 4) ∧
      (∀ x : C6, x ∈ B2' ↔ x = .ofAdd 0 ∨ x = .ofAdd 3) ∧ A3' ≠ B2' ∧
      (∀ M : Subgroup C6, IsCoatom M ↔ M = A3' ∨ M = B2') ∧ A3'.index = 2 ∧ B2'.index = 3) ∧
    (commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      Nat.card (Group.Abelianization (Perm (Fin 3))) = 2 ∧ IsCyclic (Group.Abelianization (Perm (Fin 3))) ∧
      ¬ IsCyclic (Perm (Fin 3)) ∧ frattini (Perm (Fin 3)) = ⊥ ∧ commutator (Perm (Fin 3)) ≠ ⊥) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], IsCyclic G ↔ {M : Subgroup G | IsCoatom M}.Subsingleton) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], IsCyclic G ↔ IsCyclic (Group.Abelianization G)) := by
  have c6 : Nat.card C6 = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have cA : Nat.card A3' = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have cB : Nat.card B2' = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have coA : IsCoatom A3' := coatom_of_card _ 2 Nat.prime_two (by rw [cA, c6])
  have coB : IsCoatom B2' := coatom_of_card _ 3 Nat.prime_three (by rw [cB, c6])
  have AB : A3' ≠ B2' := fun h => by rw [h, cB] at cA; omega
  have only : ∀ M : Subgroup C6, IsCoatom M → M = A3' ∨ M = B2' := by
    intro M hM
    have hd := M.card_subgroup_dvd_card
    rw [c6] at hd
    have le : ∀ n, Nat.card M = n → M ≤ (powMonoidHom n : C6 →* C6).ker := by
      intro n hn x hx
      have : (⟨x, hx⟩ : M) ^ n = 1 := by rw [← hn]; exact pow_card_eq_one'
      exact congrArg Subtype.val this
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hpos : 0 < Nat.card M := Nat.card_pos
    interval_cases h : Nat.card M
    · have : M = ⊥ := Subgroup.card_eq_one.mp h
      subst this
      exact absurd (hM.2 A3' (bot_lt_iff_ne_bot.mpr fun e => by
        rw [e, Subgroup.card_bot] at cA; omega)) coA.1
    · exact Or.inr (Subgroup.eq_of_le_of_card_ge (le 2 rfl) (by change Nat.card B2' ≤ _; omega))
    · exact Or.inl (Subgroup.eq_of_le_of_card_ge (le 3 rfl) (by change Nat.card A3' ≤ _; omega))
    · omega
    · omega
    · exact absurd (Subgroup.eq_top_of_card_eq M (h.trans c6.symm)) hM.1
  have S3c : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
    refine le_antisymm alternatingGroup.commutator_perm_le fun σ hσ => ?_
    have : ∀ σ : Perm (Fin 3), Perm.sign σ = 1 → ∃ a b : Perm (Fin 3), ⁅a, b⁆ = σ := by decide
    obtain ⟨a, b, rfl⟩ := this σ (Perm.mem_alternatingGroup.mp hσ)
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have s3 : Nat.card (Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; rfl
  have a3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have ab : Nat.card (Group.Abelianization (Perm (Fin 3))) = 2 := by
    have := (commutator (Perm (Fin 3))).card_mul_index
    rw [s3] at this
    have e : Nat.card (commutator (Perm (Fin 3))) = 3 := by rw [S3c, a3]
    rw [e] at this
    change (commutator (Perm (Fin 3))).index = 2
    omega
  have abc : IsCyclic (Group.Abelianization (Perm (Fin 3))) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card ab
  have nc : ¬ IsCyclic (Perm (Fin 3)) := by
    intro h
    let _ := IsCyclic.commGroup (α := Perm (Fin 3))
    have key : swap (0 : Fin 3) 1 * swap 1 2 ≠ swap 1 2 * swap 0 1 := by decide
    exact key (mul_comm _ _)
  have fr : frattini (Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 : IsCoatom (alternatingGroup (Fin 3)) :=
      coatom_of_card _ 2 Nat.prime_two (by rw [a3, s3])
    have h2 : IsCoatom (zpowers (swap (0 : Fin 3) 1)) :=
      coatom_zpowers _ 3 2 Nat.prime_three
        (orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (by decide) (by decide)) (by rw [s3])
    have m1 := Perm.mem_alternatingGroup.mp (frattini_le_coatom h1 hx)
    have m2 := frattini_le_coatom h2 hx
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, Finset.mem_image,
      orderOf_eq_prime (hp := ⟨Nat.prime_two⟩) (x := swap (0 : Fin 3) 1) (by decide) (by decide)] at m2
    obtain ⟨i, hi, rfl⟩ := m2
    rw [Finset.mem_range] at hi
    rw [Subgroup.mem_bot]
    interval_cases i
    · simp
    · exact absurd m1 (by decide)
  refine ⟨⟨inferInstance, by decide, by decide, AB, fun M => ⟨only M, ?_⟩, ?_, ?_⟩,
    ⟨S3c, ab, abc, nc, fr, ?_⟩, ?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [coA, coB]
  · have := A3'.card_mul_index; rw [cA, c6] at this; omega
  · have := B2'.card_mul_index; rw [cB, c6] at this; omega
  · rw [S3c]; intro h; rw [h, Subgroup.card_bot] at a3; omega
  · intro h
    exact AB ((h C6).mp inferInstance coA coB)
  · intro h
    exact nc ((h (Perm (Fin 3))).mpr abc)

/-! ### 6. A cyclic subgroup of index `p` need not split -/

open QuaternionGroup in
lemma quat (m k : ℕ) (hm' : m = 2 ^ (k + 1)) :
      let G := QuaternionGroup m
      let x : G := a 1
      let z : G := a (m : ℕ)
      Nat.card G = 2 ^ (k + 3) ∧ IsPGroup 2 G ∧ (¬ ∀ g h : G, g * h = h * g) ∧
      IsCyclic (zpowers x) ∧ (zpowers x).index = 2 ∧
      z ∈ zpowers x ∧ orderOf z = 2 ∧ (∀ g : G, orderOf g = 2 → g = z) ∧
      (∀ i, (xa i : G) ^ 2 = z) ∧ (∀ i, (xa i : G) ∉ zpowers x) ∧
      ¬ ∃ H : Subgroup G, (zpowers x).IsComplement' H := by
  intro G x z
  have m2 : 2 ≤ m := by rw [hm', pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have : NeZero m := ⟨by omega⟩
  have cG : Nat.card G = 2 ^ (k + 3) := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card, hm']; ring
  have hG : IsPGroup 2 G := IsPGroup.of_card cG
  have ox : orderOf x = 2 * m := orderOf_a_one
  have cA : Nat.card (zpowers x) = 2 * m := by rw [Nat.card_zpowers, ox]
  have idx : (zpowers x).index = 2 := by
    have := (zpowers x).card_mul_index
    have c4 : Nat.card G = 4 * m := by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    rw [cA, c4] at this
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * m) (by omega)
  have cast0 : ∀ t : ℕ, 0 < t → t < 2 * m → (t : ZMod (2 * m)) ≠ 0 := by
    intro t h0 h1 h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have z1 : z ≠ 1 := by
    intro h
    rw [QuaternionGroup.one_def] at h
    exact cast0 m (by omega) (by omega) (a.inj h)
  have zx : z = x ^ m := (a_one_pow m).symm
  have z2 : z ^ 2 = 1 := by
    rw [zx, ← pow_mul, mul_comm, ← ox, pow_orderOf_eq_one]
  have oz : orderOf z = 2 := orderOf_eq_prime z2 z1
  have sq : ∀ i, (xa i : G) ^ 2 = z := fun i => by
    rw [pow_two, xa_mul_xa, add_sub_cancel_right]
  have notA : ∀ i, (xa i : G) ∉ zpowers x := by
    intro i h
    rw [← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers] at h
    obtain ⟨t, ht⟩ := h
    change x ^ t = xa i at ht
    rw [a_one_pow] at ht
    exact absurd ht (by simp [QuaternionGroup.a, QuaternionGroup.xa])
  have invol : ∀ g : G, orderOf g = 2 → g = z := by
    intro g hg
    have g2 : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
    have g1 : g ≠ 1 := fun h => by rw [h, orderOf_one] at hg; omega
    cases g with
    | a i =>
      have h0 : (i + i : ZMod (2 * m)) = 0 := by
        rw [pow_two, a_mul_a, QuaternionGroup.one_def] at g2; exact a.inj g2
      have i0 : i ≠ 0 := fun h => g1 (by rw [h]; rfl)
      have v : ((i.val + i.val : ℕ) : ZMod (2 * m)) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; exact h0
      rw [ZMod.natCast_eq_zero_iff] at v
      have vlt := ZMod.val_lt i
      have v0 : i.val ≠ 0 := fun h => i0 ((ZMod.val_eq_zero i).mp h)
      have : i.val = m := by
        obtain ⟨c, hc⟩ := v
        have : c < 2 := by
          by_contra hh
          have := Nat.mul_le_mul_left (2 * m) (Nat.le_of_not_lt hh)
          omega
        interval_cases c <;> omega
      exact congrArg QuaternionGroup.a ((ZMod.natCast_zmod_val i).symm.trans
        (congrArg (Nat.cast : ℕ → ZMod (2 * m)) this))
    | xa i => exact absurd ((sq i).symm.trans g2) z1
  refine ⟨cG, hG, ?_, inferInstance, idx, zx ▸ pow_mem (mem_zpowers x) m, oz, invol, sq, notA, ?_⟩
  · intro h
    have h' := h x (xa 0)
    rw [a_mul_xa, xa_mul_a, zero_sub, zero_add] at h'
    have e := xa.inj h'
    have : ((2 : ℕ) : ZMod (2 * m)) = 0 := by
      rw [Nat.cast_two]
      linear_combination -e
    have m4 : 2 < 2 * m := by omega
    exact cast0 2 (by omega) m4 this
  · rintro ⟨H, hH⟩
    have cH : Nat.card H = 2 := by
      have := hH.symm.index_eq_card
      rw [← this, idx]
    obtain ⟨h, hh, h1⟩ : ∃ h ∈ H, h ≠ 1 := by
      have : H ≠ ⊥ := fun e => by rw [e, Subgroup.card_bot] at cH; omega
      obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp this
      exact ⟨g.1, g.2, fun c => hg (Subtype.ext c)⟩
    have h2 : h ^ 2 = 1 := by
      have : (⟨h, hh⟩ : H) ^ 2 = 1 := by rw [← cH]; exact pow_card_eq_one'
      exact congrArg Subtype.val this
    have hz : h = z := invol h (orderOf_eq_prime h2 h1)
    have : h ∈ zpowers x := hz ▸ zx ▸ pow_mem (mem_zpowers x) m
    exact h1 (Subgroup.disjoint_def.mp hH.disjoint this hh)

open QuaternionGroup in
/-- `grp.pgroups.false-cyclic-index-p-always-splits.witness`. -/
theorem cyclicIndexPSplits :
    (∀ n : ℕ, 3 ≤ n →
      let G := QuaternionGroup (2 ^ (n - 2))
      let x : G := a 1
      let z : G := a (2 ^ (n - 2) : ℕ)
      Nat.card G = 2 ^ n ∧ IsPGroup 2 G ∧ (¬ ∀ g h : G, g * h = h * g) ∧
      IsCyclic (zpowers x) ∧ (zpowers x).index = 2 ∧
      z ∈ zpowers x ∧ orderOf z = 2 ∧ (∀ g : G, orderOf g = 2 → g = z) ∧
      (∀ i, (xa i : G) ^ 2 = z) ∧ (∀ i, (xa i : G) ∉ zpowers x) ∧
      ¬ ∃ H : Subgroup G, (zpowers x).IsComplement' H) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
        (¬ ∀ g h : G, g * h = h * g) → ∀ A : Subgroup G, IsCyclic A → A.index = p →
        ∃ H : Subgroup G, Nat.card H = p ∧ A.IsComplement' H := by
  have main : ∀ n : ℕ, 3 ≤ n →
      let G := QuaternionGroup (2 ^ (n - 2))
      let x : G := a 1
      let z : G := a (2 ^ (n - 2) : ℕ)
      Nat.card G = 2 ^ n ∧ IsPGroup 2 G ∧ (¬ ∀ g h : G, g * h = h * g) ∧
      IsCyclic (zpowers x) ∧ (zpowers x).index = 2 ∧
      z ∈ zpowers x ∧ orderOf z = 2 ∧ (∀ g : G, orderOf g = 2 → g = z) ∧
      (∀ i, (xa i : G) ^ 2 = z) ∧ (∀ i, (xa i : G) ∉ zpowers x) ∧
      ¬ ∃ H : Subgroup G, (zpowers x).IsComplement' H := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    exact quat (2 ^ (k + 3 - 2)) k (by congr 1)
  refine ⟨main, fun h => ?_⟩
  obtain ⟨_, hG, nc, cyc, idx, _, _, _, _, _, no⟩ := main 3 le_rfl
  obtain ⟨H, _, hH⟩ := @h 2 ⟨Nat.prime_two⟩ (QuaternionGroup (2 ^ (3 - 2))) _ _ hG nc _ cyc idx
  exact no ⟨H, hH⟩

/-! ### 7. Cyclic subgroups of order `p^k` -/

abbrev C42 : Type := Multiplicative (ZMod 4 × ZMod 2)
def M1 : Subgroup C42 := zpowers (.ofAdd (1, 0))
def M2 : Subgroup C42 := zpowers (.ofAdd (1, 1))
def M3 : Subgroup C42 := (powMonoidHom 2 : C42 →* C42).ker
instance : DecidablePred (· ∈ M3) := fun x => inferInstanceAs (Decidable (x ^ 2 = 1))

noncomputable def m3iso : V ≃* M3 :=
  MulEquiv.mk' (Equiv.ofBijective
    (fun v : V => (⟨.ofAdd (2 * (v.toAdd.1.val : ZMod 4), v.toAdd.2), by
      revert v; decide⟩ : M3)) (by
      rw [Fintype.bijective_iff_injective_and_card]; decide)) (by decide)

/-- `grp.pgroups.false-cyclic-subgroup-count.witness`. -/
theorem cyclicSubgroupCount :
    IsPGroup 2 C42 ∧
    (∀ x : C42, orderOf x = 4 ↔ x = .ofAdd (1, 0) ∨ x = .ofAdd (3, 0) ∨ x = .ofAdd (1, 1) ∨ x = .ofAdd (3, 1)) ∧
    M1 ≠ M2 ∧
    (∀ H : Subgroup C42, (IsCyclic H ∧ Nat.card H = 4) ↔ H = M1 ∨ H = M2) ∧
    Nat.card {H : Subgroup C42 // IsCyclic H ∧ Nat.card H = 4} = 2 ∧
    (∀ H : Subgroup C42, H.Normal) ∧
    (∀ x : C42, x ∈ M3 ↔ x = .ofAdd (0, 0) ∨ x = .ofAdd (2, 0) ∨ x = .ofAdd (0, 1) ∨ x = .ofAdd (2, 1)) ∧
    Nonempty (V ≃* M3) ∧
    (∀ M : Subgroup C42, IsCoatom M ↔ M = M1 ∨ M = M2 ∨ M = M3) ∧ M1 ≠ M3 ∧ M2 ≠ M3 ∧
    Nat.card {H : Subgroup C42 // H ≤ M1 ∧ IsCyclic H ∧ Nat.card H = 4} = 1 ∧
    Nat.card {H : Subgroup C42 // H ≤ M2 ∧ IsCyclic H ∧ Nat.card H = 4} = 1 ∧
    Nat.card {H : Subgroup C42 // H ≤ M3 ∧ IsCyclic H ∧ Nat.card H = 4} = 0 ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (n k : ℕ), Nat.card G = p ^ n →
        k ≤ n → Nat.card {H : Subgroup G // IsCyclic H ∧ Nat.card H = p ^ k} ≡ 1 [MOD p] := by
  have c8 : Nat.card C42 = 2 ^ 3 := by rw [Nat.card_eq_fintype_card]; rfl
  have o4 : ∀ x : C42, x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := fun x h4 h2 =>
    orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  have p4 : ∀ x : C42, x ^ 4 = 1 := by decide
  have ox : ∀ x : C42, orderOf x = 4 ↔ x ^ 2 ≠ 1 := by
    refine fun x => ⟨fun h c => ?_, o4 x (p4 x)⟩
    have := orderOf_dvd_of_pow_eq_one c
    rw [h] at this; omega
  have el : ∀ x : C42, x ^ 2 ≠ 1 ↔
      x = .ofAdd (1, 0) ∨ x = .ofAdd (3, 0) ∨ x = .ofAdd (1, 1) ∨ x = .ofAdd (3, 1) := by decide
  have cM1 : Nat.card M1 = 4 := by
    rw [M1, Nat.card_zpowers]; exact o4 _ (p4 _) (by decide)
  have cM2 : Nat.card M2 = 4 := by
    rw [M2, Nat.card_zpowers]; exact o4 _ (p4 _) (by decide)
  have cM3 : Nat.card M3 = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have gen : ∀ H : Subgroup C42, Nat.card H = 4 → ∀ g ∈ H, g ^ 2 ≠ 1 → H = M1 ∨ H = M2 := by
    intro H hH g hg g2
    have e : zpowers g = H := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hg)
      (by rw [hH, Nat.card_zpowers, o4 g (p4 g) g2])
    have eq : ∀ y : C42, g ∈ zpowers y → orderOf y = 4 → H = zpowers y := by
      intro y hy oy
      rw [← e]
      exact Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hy)
        (by rw [Nat.card_zpowers, Nat.card_zpowers, oy, o4 g (p4 g) g2])
    have h3 : ∀ y : C42, y ^ 3 ∈ zpowers y := fun y => pow_mem (mem_zpowers y) 3
    rcases (el g).mp g2 with rfl | rfl | rfl | rfl
    · exact Or.inl (eq _ (mem_zpowers _) (o4 _ (p4 _) (by decide)))
    · refine Or.inl (eq _ ?_ (o4 _ (p4 _) (by decide)))
      have : (Multiplicative.ofAdd (3, 0) : C42) = (.ofAdd (1, 0)) ^ 3 := by decide
      rw [this]; exact h3 _
    · exact Or.inr (eq _ (mem_zpowers _) (o4 _ (p4 _) (by decide)))
    · refine Or.inr (eq _ ?_ (o4 _ (p4 _) (by decide)))
      have : (Multiplicative.ofAdd (3, 1) : C42) = (.ofAdd (1, 1)) ^ 3 := by decide
      rw [this]; exact h3 _
  have cyc : ∀ H : Subgroup C42, (IsCyclic H ∧ Nat.card H = 4) ↔ H = M1 ∨ H = M2 := by
    intro H
    constructor
    · rintro ⟨hc, h4⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      rw [h4, ← Subgroup.orderOf_coe] at hg
      exact gen H h4 g.1 g.2 ((ox _).mp hg)
    · rintro (rfl | rfl)
      · exact ⟨by unfold M1; infer_instance, cM1⟩
      · exact ⟨by unfold M2; infer_instance, cM2⟩
  have M12 : M1 ≠ M2 := by
    intro h
    have : (Multiplicative.ofAdd (1, 1) : C42) ∈ M1 := h ▸ mem_zpowers _
    rw [M1, ← (isOfFinOrder_of_finite _).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite _).mem_powers_iff_mem_range_orderOf, Finset.mem_image,
      o4 _ (p4 _) (by decide)] at this
    obtain ⟨i, hi, e⟩ := this
    have key : ∀ i : Fin 4, (Multiplicative.ofAdd (1, 0) : C42) ^ (i : ℕ) ≠ .ofAdd (1, 1) := by decide
    exact key ⟨i, Finset.mem_range.mp hi⟩ e
  have M13 : M1 ≠ M3 := by
    intro h
    have : (Multiplicative.ofAdd (1, 0) : C42) ∈ M3 := h ▸ mem_zpowers _
    revert this; decide
  have M23 : M2 ≠ M3 := by
    intro h
    have : (Multiplicative.ofAdd (1, 1) : C42) ∈ M3 := h ▸ mem_zpowers _
    revert this; decide
  have co : ∀ M : Subgroup C42, Nat.card M = 4 → IsCoatom M := fun M h =>
    coatom_of_card M 2 Nat.prime_two (by rw [h, c8]; rfl)
  have only : ∀ M : Subgroup C42, IsCoatom M → M = M1 ∨ M = M2 ∨ M = M3 := by
    intro M hM
    by_cases h : ∀ g ∈ M, g ^ 2 = 1
    · have le : M ≤ M3 := fun g hg => h g hg
      rcases le.eq_or_lt with e | lt
      · exact Or.inr (Or.inr e)
      · exact absurd (hM.2 _ lt) (co M3 cM3).1
    · push Not at h
      obtain ⟨g, hg, g2⟩ := h
      have le : zpowers g ≤ M := zpowers_le.mpr hg
      have c4 : Nat.card (zpowers g) = 4 := by rw [Nat.card_zpowers, o4 g (p4 g) g2]
      rcases le.eq_or_lt with e | lt
      · rcases gen M (e ▸ c4) g hg g2 with h | h
        exacts [Or.inl h, Or.inr (Or.inl h)]
      · exact absurd ((co _ c4).2 _ lt) hM.1
  have inM : ∀ (M H : Subgroup C42), (M = M1 ∨ M = M2) → Nat.card M = 4 →
      (H ≤ M ∧ IsCyclic H ∧ Nat.card H = 4 ↔ H = M) := by
    intro M H hM h4
    constructor
    · rintro ⟨le, _, h⟩
      exact Subgroup.eq_of_le_of_card_ge le (by rw [h, h4])
    · rintro rfl
      exact ⟨le_rfl, (cyc _).mpr hM⟩
  have one : ∀ M : Subgroup C42, (M = M1 ∨ M = M2) → Nat.card M = 4 →
      Nat.card {H : Subgroup C42 // H ≤ M ∧ IsCyclic H ∧ Nat.card H = 4} = 1 := by
    intro M hM h4
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun H => inM M H hM h4)]
    exact Nat.card_unique
  have two : Nat.card {H : Subgroup C42 // IsCyclic H ∧ Nat.card H = 4} = 2 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight cyc)]
    change Nat.card ({M1, M2} : Set (Subgroup C42)) = 2
    rw [Nat.card_coe_set_eq, Set.ncard_pair M12]
  have hG : IsPGroup 2 C42 := IsPGroup.of_card c8
  refine ⟨hG, fun x => (ox x).trans (el x), M12, cyc, two, fun H => inferInstance, by decide,
    ⟨m3iso⟩, fun M => ⟨only M, ?_⟩, M13, M23, one M1 (Or.inl rfl) cM1, one M2 (Or.inr rfl) cM2,
    ?_, fun h => ?_⟩
  · rintro (rfl | rfl | rfl)
    exacts [co _ cM1, co _ cM2, co _ cM3]
  · have : IsEmpty {H : Subgroup C42 // H ≤ M3 ∧ IsCyclic H ∧ Nat.card H = 4} := by
      refine ⟨fun ⟨H, le, c, h4⟩ => ?_⟩
      rcases (cyc H).mp ⟨c, h4⟩ with rfl | rfl
      · exact M13 (Subgroup.eq_of_le_of_card_ge le (by rw [cM1, cM3]))
      · exact M23 (Subgroup.eq_of_le_of_card_ge le (by rw [cM2, cM3]))
    exact Nat.card_of_isEmpty
  · have := @h 2 ⟨Nat.prime_two⟩ C42 _ _ 3 2 c8 (by omega)
    rw [show (2 : ℕ) ^ 2 = 4 from rfl, two] at this
    exact absurd this (by decide)

/-! ### 8. Derived subgroup of order `p` is not enough for extraspecial -/

open DihedralGroup

/-- `{0} × ⟨r²⟩` in `C × D₄`. -/
def D (C : Type) [CommGroup C] : Subgroup (C × DihedralGroup 4) :=
  Subgroup.prod ⊥ (sub (fun g => g = 1 ∨ g = r 2) (Or.inl rfl) (by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide) (by
    rintro a (rfl | rfl) <;> decide))

lemma mem_D {C : Type} [CommGroup C] (g : C × DihedralGroup 4) :
    g ∈ D C ↔ g.1 = 1 ∧ (g.2 = 1 ∨ g.2 = r 2) := Iff.rfl

lemma comm_D (C : Type) [CommGroup C] : commutator (C × DihedralGroup 4) = D C := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [mem_D]
    refine ⟨?_, ?_⟩
    · change ⁅a.1, b.1⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
    · change ⁅a.2, b.2⁆ = 1 ∨ ⁅a.2, b.2⁆ = r 2
      have : ∀ x y : DihedralGroup 4, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = r 2 := by decide
      exact this _ _
  · rintro ⟨c, g⟩ h
    rw [mem_D] at h
    obtain ⟨rfl, h | h⟩ := h
    · dsimp only at h ⊢; subst h; exact one_mem _
    · dsimp only at h ⊢
      subst h
      have e : ((1 : C), (r 2 : DihedralGroup 4)) = ⁅((1 : C), (r 1 : DihedralGroup 4)), ((1 : C), sr 0)⁆ := by
        refine Prod.ext ?_ ?_
        · change (1 : C) = ⁅(1 : C), 1⁆
          rw [commutatorElement_one_right]
        · change r 2 = ⁅(r 1 : DihedralGroup 4), sr 0⁆
          decide
      rw [e]
      exact commutator_mem_commutator (mem_top _) (mem_top _)

lemma card_D (C : Type) [CommGroup C] : Nat.card (D C) = 2 := by
  have e : D C ≃ ({1, r 2} : Set (DihedralGroup 4)) :=
    { toFun := fun g => ⟨g.1.2, g.2.2⟩
      invFun := fun g => ⟨(1, g.1), rfl, g.2⟩
      left_inv := fun g => Subtype.ext (Prod.ext g.2.1.symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]

abbrev C2D : Type := Multiplicative (ZMod 2) × DihedralGroup 4

/-- `C₂ × ⟨r²⟩`. -/
def Zc : Subgroup C2D :=
  Subgroup.prod ⊤ (sub (fun g => g = 1 ∨ g = r 2) (Or.inl rfl) (by
    rintro a b (rfl | rfl) (rfl | rfl) <;> decide) (by
    rintro a (rfl | rfl) <;> decide))

lemma mem_Zc (g : C2D) : g ∈ Zc ↔ g.2 = 1 ∨ g.2 = r 2 :=
  ⟨fun h => h.2, fun h => ⟨mem_top _, h⟩⟩

def parity : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun g => match g with
    | .r i => .ofAdd ((i.val : ℕ) : ZMod 2)
    | .sr i => .ofAdd ((i.val : ℕ) : ZMod 2)) (by decide)

def refl' : DihedralGroup 4 →* Multiplicative (ZMod 2) :=
  MonoidHom.mk' (fun g => match g with
    | .r _ => 1
    | .sr _ => .ofAdd 1) (by decide)

/-- `grp.pgroups.false-derived-of-order-p-extraspecial.witness`. -/
theorem derivedOfOrderP :
    Nat.card C2D = 16 ∧ IsPGroup 2 C2D ∧
    (∀ g : C2D, g ∈ commutator C2D ↔ g.1 = 1 ∧ (g.2 = 1 ∨ g.2 = r 2)) ∧
    Nat.card (commutator C2D) = 2 ∧ (∀ g : C2D, g ^ 2 = (1, g.2 ^ 2) ∧ g ^ 2 ∈ commutator C2D) ∧
    frattini C2D = commutator C2D ∧
    (∀ g : C2D, g ∈ center C2D ↔ g.2 = 1 ∨ g.2 = r 2) ∧ Nat.card (center C2D) = 4 ∧
    commutator C2D ≤ center C2D ∧ (center C2D).index = 2 ^ 2 ∧
    ((∀ x y c d : C2D, c ∈ commutator C2D → d ∈ commutator C2D → ⁅x * c, y * d⁆ = ⁅x, y⁆) ∧
      (∀ x y z : C2D, ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ ∧ ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆) ∧
      (∀ x : C2D, (∀ y : C2D, ⁅x, y⁆ = 1) ↔ x ∈ center C2D)) ∧
    (let W := Multiplicative (ZMod 4) × DihedralGroup 4
     IsPGroup 2 W ∧ Nat.card (commutator W) = 2 ∧ ∃ g : W, g = (.ofAdd 1, 1) ∧ g ^ 2 ∉ commutator W) ∧
    ¬ (center C2D = commutator C2D ∧ commutator C2D = frattini C2D ∧ Nat.card (commutator C2D) = 2) ∧
    (¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
        Nat.card (commutator G) = p →
        center G = commutator G ∧ commutator G = frattini G ∧ Nat.card (commutator G) = p) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
        commutator G = frattini G → Nat.card (commutator G) = p →
        center G = commutator G ∧ commutator G = frattini G ∧ Nat.card (commutator G) = p := by
  have c16 : Nat.card C2D = 16 := by
    rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card]; rfl
  have hG : IsPGroup 2 C2D := IsPGroup.of_card (n := 4) c16
  have dc : commutator C2D = D _ := comm_D _
  have cc : Nat.card (commutator C2D) = 2 := by rw [dc, card_D]
  have sq : ∀ g : C2D, g ^ 2 = (1, g.2 ^ 2) := by
    intro g
    have : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
    exact Prod.ext (this _) rfl
  have sqm : ∀ g : C2D, g ^ 2 ∈ commutator C2D := by
    intro g
    rw [dc, mem_D, sq]
    refine ⟨rfl, ?_⟩
    have : ∀ x : DihedralGroup 4, x ^ 2 = 1 ∨ x ^ 2 = r 2 := by decide
    exact this _
  have fr : frattini C2D = commutator C2D := by
    apply le_antisymm
    · intro g hg
      have key : ∀ f : C2D →* Multiplicative (ZMod 2), Function.Surjective f → f g = 1 := by
        intro f hf
        have : IsCoatom f.ker := by
          apply Subgroup.isCoatom_of_index_prime
          rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf, Subgroup.card_top,
            Nat.card_eq_fintype_card]
          exact Nat.prime_two
        exact frattini_le_coatom this hg
      have h1 := key (MonoidHom.fst _ _) Prod.fst_surjective
      have h2 := key (parity.comp (MonoidHom.snd _ _)) (by
        intro y
        have : ∀ y : Multiplicative (ZMod 2), ∃ x : DihedralGroup 4, parity x = y := by decide
        obtain ⟨x, hx⟩ := this y
        exact ⟨(1, x), hx⟩)
      have h3 := key (refl'.comp (MonoidHom.snd _ _)) (by
        intro y
        have : ∀ y : Multiplicative (ZMod 2), ∃ x : DihedralGroup 4, refl' x = y := by decide
        obtain ⟨x, hx⟩ := this y
        exact ⟨(1, x), hx⟩)
      rw [dc, mem_D]
      refine ⟨h1, ?_⟩
      have : ∀ x : DihedralGroup 4, parity x = 1 → refl' x = 1 → x = 1 ∨ x = r 2 := by decide
      exact this _ h2 h3
    · rw [dc]
      rintro ⟨c, x⟩ h
      rw [mem_D] at h
      obtain ⟨rfl, h | h⟩ := h
      · dsimp only at h ⊢; subst h; exact one_mem _
      · dsimp only at h ⊢
        subst h
        have e : ((1 : Multiplicative (ZMod 2)), (r 2 : DihedralGroup 4)) = ((1, r 1) : C2D) ^ 2 := by
          rw [sq]; rfl
        rw [e]; exact pow_mem_frattini hG _
  have zc : ∀ g : C2D, g ∈ center C2D ↔ g.2 = 1 ∨ g.2 = r 2 := by
    intro g
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      have : ∀ x : DihedralGroup 4, (∀ y, y * x = x * y) → x = 1 ∨ x = r 2 := by decide
      exact this _ fun y => congrArg Prod.snd (h (1, y))
    · intro h k
      have : ∀ x : DihedralGroup 4, x = 1 ∨ x = r 2 → ∀ y, y * x = x * y := by decide
      exact Prod.ext (mul_comm _ _) (this _ h _)
  have cz : Nat.card (center C2D) = 4 := by
    have e : center C2D ≃ Multiplicative (ZMod 2) × ({1, r 2} : Set (DihedralGroup 4)) :=
      { toFun := fun g => (g.1.1, ⟨g.1.2, (zc _).mp g.2⟩)
        invFun := fun g => ⟨(g.1, g.2.1), (zc _).mpr g.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq, Set.ncard_pair (by decide),
      Nat.card_eq_fintype_card]
    rfl
  have le : commutator C2D ≤ center C2D := by
    intro g hg
    rw [dc, mem_D] at hg
    exact (zc g).mpr hg.2
  have idx : (center C2D).index = 2 ^ 2 := by
    have := (center C2D).card_mul_index
    rw [cz, c16] at this
    omega
  have notX : ¬ (center C2D = commutator C2D ∧ commutator C2D = frattini C2D ∧
      Nat.card (commutator C2D) = 2) := by
    rintro ⟨h, _, _⟩
    rw [h, cc] at cz; omega
  have bil : ∀ x y z : C2D, ⁅x * y, z⁆ = ⁅x, z⁆ * ⁅y, z⁆ ∧ ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
    intro x y z
    have cen : ∀ a b k : C2D, k * ⁅a, b⁆ = ⁅a, b⁆ * k := by
      intro a b k
      exact Subgroup.mem_center_iff.mp (le (commutator_mem_commutator (mem_top a) (mem_top b))) k
    constructor
    · have e : ⁅x * y, z⁆ = x * ⁅y, z⁆ * x⁻¹ * ⁅x, z⁆ := by
        simp only [commutatorElement_def]; group
      rw [e, cen y z x, mul_inv_cancel_right]
      exact cen x z ⁅y, z⁆
    · have e : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [e, cen x z y, mul_inv_cancel_right]
  refine ⟨c16, hG, fun g => by rw [dc, mem_D], cc, fun g => ⟨sq g, sqm g⟩, fr, zc, cz, le, idx,
    ⟨?_, bil, ?_⟩, ?_, notX, ?_, ?_⟩
  · intro x y c d hc hd
    have one1 : ∀ a b : C2D, b ∈ center C2D → ⁅a, b⁆ = 1 := fun a b hb =>
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hb a)
    have one2 : ∀ a b : C2D, a ∈ center C2D → ⁅a, b⁆ = 1 := fun a b ha =>
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha b).symm
    rw [(bil x c (y * d)).1, one2 c _ (le hc), mul_one, (bil x y d).2, one1 x d (le hd), mul_one]
  · intro x
    rw [Subgroup.mem_center_iff]
    exact forall_congr' fun y => commutatorElement_eq_one_iff_mul_comm.trans eq_comm
  · intro W
    have cW : Nat.card W = 2 ^ 5 := by
      rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card]; rfl
    have dW : commutator W = D _ := comm_D _
    refine ⟨IsPGroup.of_card cW, by rw [dW, card_D], _, rfl, ?_⟩
    rw [dW, mem_D]
    rintro ⟨h, _⟩
    exact absurd h (by decide)
  · intro h
    exact notX (@h 2 ⟨Nat.prime_two⟩ C2D _ _ hG cc)
  · intro h
    exact notX (@h 2 ⟨Nat.prime_two⟩ C2D _ _ hG fr.symm cc)

/-! ### 9. More than dihedral and quaternion -/

/-- `⟨x, y | x⁸ = y² = 1, y x y⁻¹ = x^u⟩` with `u² = 1`; the element `⟨a, b⟩` is `x^a y^b`. -/
@[ext] structure T (u : ZMod 8) where
  a : ZMod 8
  b : ZMod 2
deriving DecidableEq

instance (u : ZMod 8) : Fintype (T u) :=
  Fintype.ofEquiv (ZMod 8 × ZMod 2)
    ⟨fun p => ⟨p.1, p.2⟩, fun t => (t.a, t.b), fun _ => rfl, fun _ => rfl⟩

def act (u : ZMod 8) (b : ZMod 2) (c : ZMod 8) : ZMod 8 := if b = 0 then c else u * c

instance (u : ZMod 8) [h : Fact (u * u = 1)] : Group (T u) :=
  have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have aadd : ∀ b c e, act u b (c + e) = act u b c + act u b e := fun b c e => by
    unfold act; split <;> ring
  have acomp : ∀ b d c, act u (b + d) c = act u b (act u d c) := fun b d c => by
    rcases hb b with rfl | rfl <;> rcases hb d with rfl | rfl <;>
      simp [act, h11, ← mul_assoc, h.out]
  have neg : ∀ b : ZMod 2, -b = b := by decide
  { mul := fun s t => ⟨s.a + act u s.b t.a, s.b + t.b⟩
    one := ⟨0, 0⟩
    inv := fun s => ⟨-(act u s.b s.a), s.b⟩
    mul_assoc := fun s t w => by
      refine T.ext ?_ (add_assoc _ _ _)
      change s.a + act u s.b t.a + act u (s.b + t.b) w.a = s.a + act u s.b (t.a + act u t.b w.a)
      rw [aadd, acomp, add_assoc]
    one_mul := fun s => by
      refine T.ext ?_ (zero_add _)
      change 0 + act u 0 s.a = s.a
      simp [act]
    mul_one := fun s => by
      refine T.ext ?_ (add_zero _)
      change s.a + act u s.b 0 = s.a
      simp [act]
    inv_mul_cancel := fun s => by
      refine T.ext ?_ ?_
      · change -(act u s.b s.a) + act u s.b s.a = 0
        exact neg_add_cancel _
      · change s.b + s.b = 0
        calc s.b + s.b = -s.b + s.b := by rw [neg]
          _ = 0 := neg_add_cancel _ }

instance : Fact ((3 : ZMod 8) * 3 = 1) := ⟨by decide⟩
instance : Fact ((5 : ZMod 8) * 5 = 1) := ⟨by decide⟩

/-- The automorphism `t ↦ k t` of the cyclic group, for `k² = 1`. -/
def aut {n : ℕ} (k : ZMod n) (h : k * k = 1) : MulAut (Multiplicative (ZMod n)) :=
  MulEquiv.mk' ⟨fun t => .ofAdd (k * t.toAdd), fun t => .ofAdd (k * t.toAdd),
    fun t => by simp [← mul_assoc, h], fun t => by simp [← mul_assoc, h]⟩
    (fun a b => by
      change Multiplicative.ofAdd (k * (a.toAdd + b.toAdd)) = _
      rw [mul_add]; rfl)

lemma aut_apply {n : ℕ} (α : MulAut (Multiplicative (ZMod n))) (t : ZMod n) :
    α (.ofAdd t) = .ofAdd ((α (.ofAdd 1)).toAdd * t) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective t
  have e : (Multiplicative.ofAdd (z : ZMod n)) = (Multiplicative.ofAdd (1 : ZMod n)) ^ z := by
    rw [← ofAdd_zsmul, zsmul_one]
  rw [e, map_zpow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, zsmul_eq_mul, mul_comm, toAdd_ofAdd]

lemma aut_order {n : ℕ} (α : MulAut (Multiplicative (ZMod n))) :
    orderOf α = 2 ↔ (α (.ofAdd 1)).toAdd * (α (.ofAdd 1)).toAdd = 1 ∧ (α (.ofAdd 1)).toAdd ≠ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  set k := (α (.ofAdd 1)).toAdd with hk
  have two : (α ^ 2) (.ofAdd 1) = .ofAdd (k * k) := by
    rw [pow_two, MulAut.mul_apply]
    have : α (.ofAdd 1) = .ofAdd k := rfl
    rw [this, aut_apply α k]
  have triv : α = 1 ↔ k = 1 := by
    constructor
    · intro h; rw [hk, h]; rfl
    · intro h
      apply MulEquiv.ext
      intro x
      have := aut_apply α x.toAdd
      rw [← hk, h, one_mul] at this
      exact this
  refine and_congr ?_ (not_congr triv)
  constructor
  · intro h
    rw [h] at two
    exact (congrArg Multiplicative.toAdd two).symm
  · intro h
    apply MulEquiv.ext
    intro x
    change (α ^ 2) x = x
    rw [pow_two, MulAut.mul_apply]
    have h1 := aut_apply α x.toAdd
    rw [← hk] at h1
    change α x = .ofAdd (k * x.toAdd) at h1
    rw [h1, aut_apply α, ← hk, ← mul_assoc, h, one_mul]
    rfl

lemma three_auts (m : ℕ) (hm : 3 ≤ m) :
    (∀ α : MulAut (Multiplicative (ZMod (2 ^ m))), orderOf α = 2 ↔
      (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd (-t)) ∨
      (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd ((1 + 2 ^ (m - 1)) * t)) ∨
      (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd ((-1 + 2 ^ (m - 1)) * t))) ∧
    Nat.card {α : MulAut (Multiplicative (ZMod (2 ^ m))) // orderOf α = 2} = 3 := by
  obtain ⟨sq, _, nd, c3, _⟩ :=
    Arche.Lessons.Astra.PgroupsCyclicMaximalSubgroup1.Square.certificate m hm
  have key : ∀ (α : MulAut (Multiplicative (ZMod (2 ^ m)))) (k : ZMod (2 ^ m)),
      (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd (k * t)) ↔ (α (.ofAdd 1)).toAdd = k := by
    intro α k
    constructor
    · intro h; rw [h 1, mul_one]; rfl
    · intro h t; rw [aut_apply α t, h]
  have neg : ∀ α : MulAut (Multiplicative (ZMod (2 ^ m))),
      (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd (-t)) ↔ (α (.ofAdd 1)).toAdd = -1 := by
    intro α
    rw [← key α (-1)]
    simp only [neg_one_mul]
  have iff : ∀ α : MulAut (Multiplicative (ZMod (2 ^ m))), orderOf α = 2 ↔
      (α (.ofAdd 1)).toAdd = -1 ∨ (α (.ofAdd 1)).toAdd = 1 + 2 ^ (m - 1) ∨
      (α (.ofAdd 1)).toAdd = -1 + 2 ^ (m - 1) := by
    intro α
    rw [aut_order, ← pow_two, sq]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨n1, n2, n3⟩, _⟩ := nd
    constructor
    · rintro ⟨h | h, h'⟩
      exacts [absurd h h', h]
    · intro h
      refine ⟨Or.inr h, fun c => ?_⟩
      rw [c] at h
      rcases h with h | h | h
      exacts [n1 h, n2 h, n3 h]
  refine ⟨fun α => by rw [iff, neg, key, key], ?_⟩
  rw [← c3]
  have units : ∀ u : (ZMod (2 ^ m))ˣ, orderOf u = 2 ↔ (u : ZMod (2 ^ m)) * u = 1 ∧ (u : ZMod (2 ^ m)) ≠ 1 := by
    intro u
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff, pow_two, Units.ext_iff, Ne, Units.ext_iff]
    rfl
  refine Nat.card_congr (Equiv.ofBijective (fun α => ⟨⟨(α.1 (.ofAdd 1)).toAdd, (α.1 (.ofAdd 1)).toAdd,
    ((aut_order _).mp α.2).1, ((aut_order _).mp α.2).1⟩, (units _).mpr ((aut_order _).mp α.2)⟩) ⟨?_, ?_⟩)
  · rintro ⟨α, hα⟩ ⟨β, hβ⟩ h
    have h' : (α (.ofAdd 1)).toAdd = (β (.ofAdd 1)).toAdd :=
      congrArg (fun u : {u : (ZMod (2 ^ m))ˣ // orderOf u = 2} => (u.1 : ZMod (2 ^ m))) h
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    change α (.ofAdd x.toAdd) = β (.ofAdd x.toAdd)
    rw [aut_apply α, aut_apply β, h']
  · rintro ⟨u, hu⟩
    obtain ⟨h1, h2⟩ := (units u).mp hu
    have e : ((aut (u : ZMod (2 ^ m)) h1) (.ofAdd 1)).toAdd = u := mul_one _
    refine ⟨⟨aut _ h1, (aut_order _).mpr (by rw [e]; exact ⟨h1, h2⟩)⟩, ?_⟩
    exact Subtype.ext (Units.ext e)

lemma T_facts :
    ((⟨1, 0⟩ : T 3) * ⟨0, 1⟩ ≠ ⟨0, 1⟩ * ⟨1, 0⟩) ∧ ((⟨1, 0⟩ : T 5) * ⟨0, 1⟩ ≠ ⟨0, 1⟩ * ⟨1, 0⟩) ∧
    ((⟨1, 0⟩ : T 3) ^ 2 ^ 2 ≠ 1) ∧ ((⟨1, 0⟩ : T 3) ^ 2 ^ (2 + 1) = 1) ∧
    ((⟨1, 0⟩ : T 5) ^ 2 ^ 2 ≠ 1) ∧ ((⟨1, 0⟩ : T 5) ^ 2 ^ (2 + 1) = 1) := by decide

/-- `grp.pgroups.false-dihedral-or-quaternion-only.witness`. -/
theorem dihedralOrQuaternionOnly :
    (let x3 : T 3 := ⟨1, 0⟩
     let y3 : T 3 := ⟨0, 1⟩
     let x5 : T 5 := ⟨1, 0⟩
     let y5 : T 5 := ⟨0, 1⟩
     Nat.card (T 3) = 16 ∧ Nat.card (T 5) = 16 ∧
     orderOf x3 = 8 ∧ y3 ^ 2 = 1 ∧ y3 * x3 * y3⁻¹ = x3 ^ 3 ∧
     orderOf x5 = 8 ∧ y5 ^ 2 = 1 ∧ y5 * x5 * y5⁻¹ = x5 ^ 5 ∧
     (¬ ∀ g h : T 3, g * h = h * g) ∧ (¬ ∀ g h : T 5, g * h = h * g)) ∧
    Nat.card {g : T 3 // orderOf g = 2} = 5 ∧ Nat.card {g : T 5 // orderOf g = 2} = 3 ∧
    Nat.card {g : DihedralGroup 8 // orderOf g = 2} = 9 ∧
    Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1 ∧
    (∀ n, IsEmpty (T 3 ≃* DihedralGroup n) ∧ IsEmpty (T 3 ≃* QuaternionGroup n) ∧
      IsEmpty (T 5 ≃* DihedralGroup n) ∧ IsEmpty (T 5 ≃* QuaternionGroup n)) ∧
    Nat.card {α : MulAut (Multiplicative (ZMod 4)) // orderOf α = 2} = 1 ∧
    (∀ α : MulAut (Multiplicative (ZMod 4)), orderOf α = 2 ↔ ∀ t, α t = t⁻¹) ∧
    (∀ m : ℕ, 3 ≤ m →
      (∀ α : MulAut (Multiplicative (ZMod (2 ^ m))), orderOf α = 2 ↔
        (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd (-t)) ∨
        (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd ((1 + 2 ^ (m - 1)) * t)) ∨
        (∀ t : ZMod (2 ^ m), α (.ofAdd t) = .ofAdd ((-1 + 2 ^ (m - 1)) * t))) ∧
      Nat.card {α : MulAut (Multiplicative (ZMod (2 ^ m))) // orderOf α = 2} = 3) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], IsPGroup 2 G → (¬ ∀ g h : G, g * h = h * g) →
        (∃ A : Subgroup G, IsCyclic A ∧ A.index = 2) →
        ∃ n, Nonempty (G ≃* DihedralGroup n) ∨ Nonempty (G ≃* QuaternionGroup n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have inv : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ),
      Fintype.card {g : G // g ^ 2 = 1 ∧ g ≠ 1} = k → Nat.card {g : G // orderOf g = 2} = k := by
    intro G _ _ _ k h
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun g : G => g ^ 2 = 1 ∧ g ≠ 1)
      (fun _ => orderOf_eq_prime_iff)), Nat.card_eq_fintype_card, h]
  have c3 : Nat.card (T 3) = 16 := by rw [Nat.card_eq_fintype_card]; rfl
  have c5 : Nat.card (T 5) = 16 := by rw [Nat.card_eq_fintype_card]; rfl
  have i3 : Nat.card {g : T 3 // orderOf g = 2} = 5 := inv _ _ (by decide)
  have i5 : Nat.card {g : T 5 // orderOf g = 2} = 3 := inv _ _ (by decide)
  have iD : Nat.card {g : DihedralGroup 8 // orderOf g = 2} = 9 := inv _ _ (by decide)
  have iQ : Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1 := inv _ _ (by decide)
  have noD : ∀ (G : Type) [Group G], Nat.card G = 16 → Nat.card {g : G // orderOf g = 2} ≠ 9 →
      ∀ n, IsEmpty (G ≃* DihedralGroup n) := by
    intro G _ c i n
    refine ⟨fun e => ?_⟩
    have h := Nat.card_congr e.toEquiv
    rw [c, DihedralGroup.nat_card] at h
    obtain rfl : n = 8 := by omega
    exact i ((card_orderOf_congr e 2).trans iD)
  have noQ : ∀ (G : Type) [Group G], Nat.card G = 16 → Nat.card {g : G // orderOf g = 2} ≠ 1 →
      ∀ n, IsEmpty (G ≃* QuaternionGroup n) := by
    intro G _ c i n
    refine ⟨fun e => ?_⟩
    have h := Nat.card_congr e.toEquiv
    rw [c] at h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Infinite (QuaternionGroup 0) :=
        Infinite.of_injective (fun z : ℤ => (QuaternionGroup.a (n := 0) z)) fun _ _ h =>
          QuaternionGroup.a.inj h
      rw [Nat.card_eq_zero_of_infinite] at h; omega
    · have : NeZero n := ⟨hn.ne'⟩
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card] at h
      obtain rfl : n = 4 := by omega
      exact i ((card_orderOf_congr e 2).trans iQ)
  have nc3 : ¬ ∀ g h : T 3, g * h = h * g := fun h => T_facts.1 (h _ _)
  have nc5 : ¬ ∀ g h : T 5, g * h = h * g := fun h => T_facts.2.1 (h _ _)
  have o3 : orderOf (⟨1, 0⟩ : T 3) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) T_facts.2.2.1 T_facts.2.2.2.1
  have o5 : orderOf (⟨1, 0⟩ : T 5) = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) T_facts.2.2.2.2.1 T_facts.2.2.2.2.2
  have four : ∀ α : MulAut (Multiplicative (ZMod 4)), orderOf α = 2 ↔ ∀ t, α t = t⁻¹ := by
    intro α
    rw [aut_order]
    have h4 : ∀ k : ZMod 4, (k * k = 1 ∧ k ≠ 1) ↔ k = -1 := by decide
    rw [h4]
    constructor
    · intro h t
      have := aut_apply α t.toAdd
      rw [h, neg_one_mul] at this
      exact this
    · intro h; rw [h]; rfl
  refine ⟨⟨c3, c5, o3, by decide, by decide, o5, by decide, by decide, nc3, nc5⟩, i3, i5, iD, iQ,
    fun n => ⟨noD _ c3 (by omega) n, noQ _ c3 (by omega) n, noD _ c5 (by omega) n,
      noQ _ c5 (by omega) n⟩, ?_, four, three_auts, fun h => ?_⟩
  · have h1 : ∀ t : Multiplicative (ZMod 4), (aut (-1 : ZMod 4) (by decide)) t = t⁻¹ := by decide
    have : Unique {α : MulAut (Multiplicative (ZMod 4)) // orderOf α = 2} :=
      { default := ⟨aut (-1 : ZMod 4) (by decide), (four _).mpr h1⟩
        uniq := fun α => Subtype.ext (MulEquiv.ext fun t => by
          rw [(four _).mp α.2 t]; exact (h1 t).symm) }
    exact Nat.card_unique
  · have hG : IsPGroup 2 (T 5) := IsPGroup.of_card (n := 4) c5
    have A : (zpowers (⟨1, 0⟩ : T 5)).index = 2 := by
      have := (zpowers (⟨1, 0⟩ : T 5)).card_mul_index
      rw [Nat.card_zpowers, o5, c5] at this
      omega
    obtain ⟨n, h | h⟩ := h (T 5) hG nc5 ⟨_, inferInstance, A⟩
    · exact h.elim fun e => (noD _ c5 (by omega) n).false e
    · exact h.elim fun e => (noQ _ c5 (by omega) n).false e

/-! ### 10. Elements of order `p` need not form a subgroup -/

lemma pow_mul_central {G : Type*} [Group G] (x y : G) (hc : ∀ g : G, g * ⁅y, x⁆ = ⁅y, x⁆ * g) :
    (∀ n : ℕ, y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n) ∧
    ∀ n : ℕ, (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  set c := ⁅y, x⁆ with hcd
  have cm : ∀ (g : G) (k : ℕ), Commute g (c ^ k) := fun g k => Commute.pow_right (hc g) k
  have base : y * x = c * x * y := by rw [hcd, commutatorElement_def]; group
  have s : ∀ n : ℕ, y ^ n * x = c ^ n * x * y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
        _ = (y * c ^ n) * x * y ^ n := by rw [ih]; simp only [mul_assoc]
        _ = c ^ n * (y * x) * y ^ n := by rw [(cm y n).eq]; simp only [mul_assoc]
        _ = c ^ (n + 1) * x * y ^ (n + 1) := by
          rw [base, pow_succ c, pow_succ' y]; simp only [mul_assoc]
  refine ⟨s, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    calc (x * y) ^ (n + 1) = x ^ n * y ^ n * c ^ n.choose 2 * (x * y) := by rw [pow_succ, ih]
      _ = x ^ n * (y ^ n * x) * y * c ^ n.choose 2 := by
        rw [mul_assoc (x ^ n * y ^ n), ← (cm (x * y) _).eq]; simp only [mul_assoc]
      _ = x ^ n * (c ^ n * x) * y ^ n * y * c ^ n.choose 2 := by rw [s]; simp only [mul_assoc]
      _ = x ^ (n + 1) * y ^ (n + 1) * c ^ (n + 1).choose 2 := by
        rw [← (cm x n).eq, e, pow_add c, pow_succ x, pow_succ y,
          show x ^ n * (x * c ^ n) * y ^ n * y * c ^ n.choose 2
            = x ^ n * x * (c ^ n * (y ^ n * y)) * c ^ n.choose 2 by simp only [mul_assoc],
          ← (cm (y ^ n * y) n).eq]
        simp only [mul_assoc]

lemma odd_p3 (p : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) (G : Type*) [Group G]
    (hG : Nat.card G = p ^ 3) (x y : G) (hx : x ^ p = 1) (hy : y ^ p = 1) : (x * y) ^ p = 1 := by
  have pp := hp.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ pp.ne_zero)
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hG]; exact Nat.one_lt_pow (by norm_num) pp.one_lt)
  have zn := hP.center_nontrivial
  have zc : 1 < Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.mpr zn
  have mi := (center G).card_mul_index
  rw [hG] at mi
  obtain ⟨k, hk, ek⟩ := (Nat.dvd_prime_pow pp).mp (show (center G).index ∣ p ^ 3 from
    Dvd.intro_left _ mi)
  have k2 : k ≤ 2 := by
    by_contra c
    have : k = 3 := by omega
    rw [ek, this] at mi
    have := Nat.mul_right_cancel (pow_pos pp.pos 3) (mi.trans (one_mul _).symm)
    omega
  have qc := comm_of_card (p := p) (G := G ⧸ center G) k2 ek
  have cen : ⁅y, x⁆ ∈ center G := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' (center G) ⁅y, x⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact qc _ _
  obtain ⟨s, e⟩ := pow_mul_central x y (fun g => Subgroup.mem_center_iff.mp cen g)
  have cp : ⁅y, x⁆ ^ p = 1 := by
    have := s p
    rw [hy, one_mul, mul_one] at this
    exact right_eq_mul.mp this
  have : p ∣ p.choose 2 := pp.dvd_choose_self two_ne_zero (lt_of_le_of_ne pp.two_le (Ne.symm odd))
  obtain ⟨m, hm⟩ := this
  rw [e, hx, hy, hm, pow_mul, cp, one_pow, one_mul, one_mul]

/-- A non-closed set of solutions of `x² = 1` in a group of order `8` forces `D₄`. -/
lemma order8 (G : Type*) [Group G] (hG : Nat.card G = 8) (x y : G) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : (x * y) ^ 2 ≠ 1) : Nonempty (DihedralGroup 4 ≃* G) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; norm_num)
  set t := x * y with ht
  have xi : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by rw [← pow_two, hx])
  have yi : y⁻¹ = y := inv_eq_of_mul_eq_one_left (by rw [← pow_two, hy])
  have od : orderOf t ∣ 2 ^ 3 := by
    have := orderOf_dvd_natCard t
    rwa [hG] at this
  have o4 : orderOf t = 4 := by
    obtain ⟨k, hk, ek⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp od
    have n1 : ¬ orderOf t ∣ 2 := fun c => h (orderOf_dvd_iff_pow_eq_one.mp c)
    have n3 : k ≠ 3 := by
      rintro rfl
      have : IsCyclic G := isCyclic_of_orderOf_eq_card t (by rw [ek, hG]; rfl)
      let _ := IsCyclic.commGroup (α := G)
      exact h (by rw [ht, mul_pow, hx, hy, one_mul])
    interval_cases k
    · exact absurd (ek ▸ one_dvd 2) n1
    · exact absurd (ek ▸ dvd_rfl) n1
    · exact ek
    · exact absurd rfl n3
  have t4 : t ^ 4 = 1 := o4 ▸ pow_orderOf_eq_one t
  let ρ : ZMod 4 → G := fun i => t ^ i.val
  have radd : ∀ i j, ρ (i + j) = ρ i * ρ j := by
    intro i j
    change t ^ (i + j).val = t ^ i.val * t ^ j.val
    rw [← pow_add, ZMod.val_add]
    exact (pow_eq_pow_mod _ t4).symm
  have r0 : ρ 0 = 1 := by change t ^ 0 = 1; rw [pow_zero]
  have rneg : ∀ i, ρ (-i) = (ρ i)⁻¹ := by
    intro i
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← radd, neg_add_cancel, r0]
  have conj : x * t * x⁻¹ = t⁻¹ := by
    rw [ht, mul_inv_rev, yi, ← mul_assoc x x, ← pow_two, hx, one_mul, xi]
  have sw : ∀ i, ρ i * x = x * ρ (-i) := by
    intro i
    have : x * ρ i * x⁻¹ = ρ (-i) := by
      rw [rneg]
      change x * t ^ i.val * x⁻¹ = (t ^ i.val)⁻¹
      rw [← conj_pow, conj, inv_pow]
    rw [← this, xi]
    simp only [← mul_assoc]
    rw [← pow_two, hx, one_mul]
  have xn : ∀ i, x ≠ ρ i := by
    intro i hxi
    have c : x * t * x⁻¹ = t := by
      have : Commute x t := hxi ▸ Commute.pow_self t i.val
      rw [this.eq, mul_inv_cancel_right]
    rw [conj] at c
    apply h
    rw [pow_two]
    nth_rewrite 1 [← c]
    exact inv_mul_cancel t
  let f : DihedralGroup 4 → G := fun g => match g with
    | .r i => ρ i
    | .sr i => x * ρ i
  have fm : ∀ a b, f (a * b) = f a * f b := by
    rintro (i | i) (j | j)
    · exact radd i j
    · change x * ρ (j - i) = ρ i * (x * ρ j)
      rw [← mul_assoc, sw, mul_assoc, ← radd, neg_add_eq_sub]
    · change x * ρ (i + j) = x * ρ i * ρ j
      rw [radd, mul_assoc]
    · change ρ (j - i) = x * ρ i * (x * ρ j)
      rw [mul_assoc x, ← mul_assoc (ρ i), sw, mul_assoc x, ← mul_assoc x x, ← pow_two, hx, one_mul,
        ← radd, neg_add_eq_sub]
  have inj : Function.Injective (MonoidHom.mk' f fm) := by
    rw [injective_iff_map_eq_one]
    rintro (i | i) hi
    · change t ^ i.val = 1 at hi
      have d := orderOf_dvd_of_pow_eq_one hi
      rw [o4] at d
      have : i.val = 0 := Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt i)
      rw [(ZMod.val_eq_zero i).mp this]; rfl
    · change x * ρ i = 1 at hi
      exact absurd (eq_inv_of_mul_eq_one_left hi) (by rw [← rneg]; exact xn _)
  have bij := (Nat.bijective_iff_injective_and_card (MonoidHom.mk' f fm)).mpr
    ⟨inj, by rw [hG, DihedralGroup.nat_card]⟩
  exact ⟨MulEquiv.ofBijective _ bij⟩

/-- The solutions of `x^p = 1` form a subgroup. -/
def Closed (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ p = 1

lemma closed_of {p : ℕ} {G : Type*} [Group G]
    (h : ∀ x y : G, x ^ p = 1 → y ^ p = 1 → (x * y) ^ p = 1) : Closed p G :=
  ⟨sub (fun x => x ^ p = 1) (one_pow p) (fun a b => h a b) (fun a ha => by rw [inv_pow, ha, inv_one]),
    fun _ => Iff.rfl⟩

abbrev W3 : Type := Multiplicative (ZMod 3) ≀ᵣ Multiplicative (ZMod 3)

instance : DecidableEq W3 := fun a b =>
  decidable_of_iff (a.left = b.left ∧ a.right = b.right)
    ⟨fun h => RegularWreathProduct.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩

lemma W3_facts :
    ((⟨1, .ofAdd 1⟩ : W3) ^ 3 = 1) ∧ ((⟨1, .ofAdd 1⟩ : W3) ≠ 1) ∧
    ((⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩ : W3) ^ 3 = 1) ∧ ((⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩ : W3) ≠ 1) ∧
    (((⟨1, .ofAdd 1⟩ : W3) * ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩) ^ 3 ≠ 1) ∧
    (((⟨1, .ofAdd 1⟩ : W3) * ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩) ^ 3 ^ 1 ≠ 1) ∧
    (((⟨1, .ofAdd 1⟩ : W3) * ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩) ^ 3 ^ (1 + 1) = 1) := by decide

/-- `grp.pgroups.false-elements-of-order-p-form-subgroup.witness`. -/
theorem elementsOfOrderP :
    (IsPGroup 2 (DihedralGroup 4) ∧
      (∀ x : DihedralGroup 4, x ^ 2 = 1 ↔ x = 1 ∨ x = r 2 ∨ ∃ i, x = sr i) ∧
      Nat.card {x : DihedralGroup 4 // x ^ 2 = 1} = 6 ∧
      (sr 0 : DihedralGroup 4) * (r 1 * sr 0) = r 3 ∧ (r 1 : DihedralGroup 4)⁻¹ = r 3 ∧
      orderOf (r 3 : DihedralGroup 4) = 4 ∧ ¬ 6 ∣ 8 ∧ ¬ Closed 2 (DihedralGroup 4)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G →
      Nat.card G < 8 → Closed p G) ∧
    (∀ (G : Type) [Group G], Nat.card G = 8 → IsEmpty (G ≃* DihedralGroup 4) → Closed 2 G) ∧
    (∀ x : QuaternionGroup 2, x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2) ∧
    (∀ (G : Type) [Group G], (Nat.card G = 3 ∨ Nat.card G = 9) → ∀ a b : G, a * b = b * a) ∧
    (∀ (G : Type) [Group G], (Nat.card G = 3 ∨ Nat.card G = 9 ∨ Nat.card G = 27) → Closed 3 G) ∧
    (let t : W3 := ⟨1, .ofAdd 1⟩
     let e1 : W3 := ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩
     Nat.card W3 = 81 ∧ IsPGroup 3 W3 ∧ orderOf t = 3 ∧ orderOf e1 = 3 ∧ orderOf (t * e1) = 9 ∧
       ¬ Closed 3 W3) ∧
    (∀ (G : Type) [Group G], (∀ x y : G, (x * y) ^ 2 = x ^ 2 * y ^ 2) → ∀ a b : G, a * b = b * a) ∧
    ¬ ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G], IsPGroup p G → Closed p G := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have d8 : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; rfl)
  have nc : ¬ Closed 2 (DihedralGroup 4) := by
    rintro ⟨H, hH⟩
    have a : (sr 0 : DihedralGroup 4) ∈ H := (hH _).mpr (by decide)
    have b : (r 1 * sr 0 : DihedralGroup 4) ∈ H := (hH _).mpr (by decide)
    exact absurd ((hH _).mp (H.mul_mem a b)) (by decide)
  have abel : ∀ (p : ℕ) (G : Type) [Group G], (∀ a b : G, a * b = b * a) → Closed p G := by
    intro p G _ c
    refine closed_of fun x y hx hy => ?_
    rw [Commute.mul_pow (c x y), hx, hy, one_mul]
  have o4 : orderOf (r 3 : DihedralGroup 4) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have c39 : ∀ (G : Type) [Group G], (Nat.card G = 3 ∨ Nat.card G = 9) → ∀ a b : G, a * b = b * a := by
    intro G _ h a b
    rcases h with h | h
    · exact comm_of_card (p := 3) (k := 1) (by norm_num) (by rw [h]; rfl) a b
    · exact comm_of_card (p := 3) (k := 2) le_rfl (by rw [h]; rfl) a b
  have wc : Nat.card W3 = 81 := by
    rw [RegularWreathProduct.card, Nat.card_eq_fintype_card]; rfl
  have wp : IsPGroup 3 W3 := IsPGroup.of_card (n := 4) wc
  have wn : ¬ Closed 3 W3 := by
    rintro ⟨H, hH⟩
    have a : (⟨1, .ofAdd 1⟩ : W3) ∈ H := (hH _).mpr W3_facts.1
    have b : (⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩ : W3) ∈ H := (hH _).mpr W3_facts.2.2.1
    exact W3_facts.2.2.2.2.1 ((hH _).mp (H.mul_mem a b))
  refine ⟨⟨d8, by decide, ?_, by decide, by decide, o4, by decide, nc⟩, ?_, ?_, by decide, c39, ?_,
    ⟨wc, wp, orderOf_eq_prime W3_facts.1 W3_facts.2.1, orderOf_eq_prime W3_facts.2.2.1 W3_facts.2.2.2.1,
      orderOf_eq_prime_pow (p := 3) (n := 1) W3_facts.2.2.2.2.2.1 W3_facts.2.2.2.2.2.2, wn⟩, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · intro p hp G _ _ hG hlt
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    have k2 : k ≤ 2 := by
      by_contra c
      have h1 : 2 ^ 3 ≤ p ^ k :=
        le_trans (Nat.pow_le_pow_left hp.out.two_le 3) (Nat.pow_le_pow_right hp.out.pos (by omega))
      omega
    exact abel p G (comm_of_card k2 hk)
  · intro G _ hG he
    refine closed_of fun x y hx hy => ?_
    by_contra c
    obtain ⟨e⟩ := order8 G hG x y hx hy c
    exact he.false e.symm
  · intro G _ h
    rcases h with h | h | h
    · exact abel 3 G (c39 G (Or.inl h))
    · exact abel 3 G (c39 G (Or.inr h))
    · exact closed_of fun x y hx hy => odd_p3 3 (by norm_num) G (by rw [h]; rfl) x y hx hy
  · intro G _ h a b
    have := h a b
    rw [pow_two, pow_two, pow_two] at this
    simp only [mul_assoc] at this
    have := mul_left_cancel this
    simp only [← mul_assoc] at this
    exact (mul_right_cancel this).symm
  · intro h
    exact nc (@h 2 h2 (DihedralGroup 4) _ _ d8)

end Arche.Lessons.Sol.L5.C18
