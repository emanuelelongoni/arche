import Mathlib
import Arche.Lessons.GroupProofs.ProductsDirect1.Power
import Arche.Lessons.PGroups.CentralProducts
import Arche.Lessons.Products.CentralProductD4C4
import Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses

/-! Witnesses against false claims about direct products, central products, complements and
semidirect products. -/

namespace Arche.Lessons.Sol.L4.B41

open Subgroup

local notation "C2" => Multiplicative (ZMod 2)
local notation "C4" => Multiplicative (ZMod 4)
local notation "V" => (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
local notation "g2" => (Multiplicative.ofAdd (1 : ZMod 2))
local notation "c4" => (Multiplicative.ofAdd (1 : ZMod 4))
local notation "S3" => Equiv.Perm (Fin 3)

/-! ## Small helpers -/

lemma mem_zpowers_two {G : Type*} [Group G] {a x : G} (ha : a ^ 2 = 1) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd k
    · left
      change a ^ (m + m) = 1
      rw [← two_mul, zpow_mul, h2, one_zpow]
    · right
      change a ^ (2 * m + 1) = a
      rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _

lemma card_zpowers_two {G : Type*} [Group G] {a : G} (ha : a ^ 2 = 1) (ne : a ≠ 1) :
    Nat.card (zpowers a) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_zpowers, orderOf_eq_prime ha ne]

/-! ## Automorphisms of a product -/

instance : IsKleinFour V where
  card_four := by rw [Nat.card_eq_fintype_card]; rfl
  exponent_two := by
    rw [Monoid.exponent_prod, Monoid.exponent_multiplicative, ZMod.exponent]
    rfl

lemma aut_C2 (α : MulAut C2) : α = 1 := by
  apply MulEquiv.ext
  intro x
  have h : ∀ y : C2, y = 1 ∨ y = g2 := by decide
  change α x = x
  rcases h x with rfl | rfl
  · exact map_one α
  · rcases h (α g2) with e | e
    · exact absurd (α.injective (e.trans (map_one α).symm)) (by decide)
    · exact e

/-- The three non-identity elements of the four-group. -/
abbrev NE := {x : V // x ≠ 1}

def restrictNE : MulAut V →* Equiv.Perm NE where
  toFun φ := φ.toEquiv.subtypeEquiv fun x => by
    exact (φ.map_eq_one_iff.not).symm
  map_one' := Equiv.ext fun _ => rfl
  map_mul' _ _ := Equiv.ext fun _ => rfl

lemma restrictNE_bij : Function.Bijective restrictNE := by
  constructor
  · intro φ ψ h
    apply MulEquiv.ext
    intro x
    by_cases hx : x = 1
    · rw [hx, map_one, map_one]
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨x, hx⟩)
  · intro σ
    let e : V ≃ V := Equiv.Perm.ofSubtype σ
    have h1 : e 1 = 1 := Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simp)
    refine ⟨IsKleinFour.mulEquiv' e h1 IsKleinFour.exponent_two, Equiv.ext fun x => Subtype.ext ?_⟩
    change e x.val = (σ x).val
    exact Equiv.Perm.ofSubtype_apply_coe σ x

lemma card_NE : Nat.card NE = 3 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- The map `(s, t) ↦ sx + ty`, written multiplicatively. -/
def fxy (x y : V) (p : V) : V := (if p.1 = 1 then 1 else x) * (if p.2 = 1 then 1 else y)

set_option synthInstance.maxSize 2000 in
/-- grp.products.false-aut-of-product.witness -/
theorem aut_of_product :
    Nat.card (MulAut C2) = 1 ∧
    Nat.card (MulAut C2 × MulAut C2) = 1 ∧
    Nat.card (MulAut V) = 6 ∧
    (∀ x y : V, x ≠ 1 → y ≠ 1 → x ≠ y →
      ∃! φ : MulAut V, φ (g2, 1) = x ∧ φ (1, g2) = y) ∧
    Nat.card {p : V × V // p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 ≠ p.2} = 6 ∧
    Nonempty (MulAut V ≃* S3) ∧
    (¬ ∃ α β : MulAut C2, (MulEquiv.prodComm : V ≃* V) = MulEquiv.prodCongr α β) ∧
    (∀ x : V, x ^ 2 = 1) ∧
    (MonoidHom.inl C2 C2).range.map (MulEquiv.prodComm : V ≃* V).toMonoidHom
      = (MonoidHom.inr C2 C2).range ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      Nonempty (MulAut (G × H) ≃* MulAut G × MulAut H)) := by
  have one : Subsingleton (MulAut C2) := ⟨fun a b => (aut_C2 a).trans (aut_C2 b).symm⟩
  have c1 : Nat.card (MulAut C2) = 1 := Nat.card_unique
  have c11 : Nat.card (MulAut C2 × MulAut C2) = 1 := by rw [Nat.card_prod, c1]
  have iso : MulAut V ≃* Equiv.Perm NE := MulEquiv.ofBijective restrictNE restrictNE_bij
  have c6 : Nat.card (MulAut V) = 6 := by
    rw [Nat.card_congr iso.toEquiv, Nat.card_perm, card_NE]; rfl
  refine ⟨c1, c11, c6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have gen : ∀ z : V, z = 1 ∨ z = (g2, 1) ∨ z = (1, g2) ∨ z = (g2, 1) * (1, g2) := by decide
    have key : ∃ φ : MulAut V, φ (g2, 1) = x ∧ φ (1, g2) = y := by
      have all : ∀ x y : V, x ≠ 1 → y ≠ 1 → x ≠ y →
          (∀ a b, fxy x y a = fxy x y b → a = b) ∧ (∀ b, ∃ a, fxy x y a = b) ∧
            fxy x y 1 = 1 ∧ fxy x y (g2, 1) = x ∧ fxy x y (1, g2) = y := by
        decide
      obtain ⟨hi, hs, h1, hx', hy'⟩ := all x y hx hy hxy
      have hb : Function.Bijective (fxy x y) := ⟨fun a b => hi a b, hs⟩
      exact ⟨IsKleinFour.mulEquiv' (Equiv.ofBijective (fxy x y) hb) h1 IsKleinFour.exponent_two, hx', hy'⟩
    obtain ⟨φ, p, q⟩ := key
    refine ⟨φ, ⟨p, q⟩, fun ψ ⟨p', q'⟩ => MulEquiv.ext fun z => ?_⟩
    rcases gen z with rfl | rfl | rfl | rfl
    · rw [map_one, map_one]
    · rw [p, p']
    · rw [q, q']
    · rw [map_mul, map_mul, p, p', q, q']
  · rw [Nat.card_eq_fintype_card]; decide
  · have e3 : NE ≃ Fin 3 := (Finite.equivFinOfCardEq card_NE)
    exact ⟨iso.trans e3.permCongrHom⟩
  · rintro ⟨α, β, h⟩
    rw [aut_C2 α, aut_C2 β] at h
    have := congrArg (fun e : V ≃* V => e (g2, 1)) h
    exact absurd this (by decide)
  · decide
  · ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, rfl⟩
  · intro h
    obtain ⟨e⟩ := h C2 C2
    have := Nat.card_congr e.toEquiv
    rw [c6, c11] at this
    omega

/-- The automorphism `(g, c) ↦ (g, c · sign g)` of `S₃ × C₂`, with `C₂ = {±1}`. -/
def psi : MulAut (S3 × ℤˣ) where
  toFun p := (p.1, p.2 * Equiv.Perm.sign p.1)
  invFun p := (p.1, p.2 * Equiv.Perm.sign p.1)
  left_inv p := Prod.ext rfl (by dsimp; rw [mul_assoc, Int.units_mul_self, mul_one])
  right_inv p := Prod.ext rfl (by dsimp; rw [mul_assoc, Int.units_mul_self, mul_one])
  map_mul' p q := Prod.ext rfl (by
    dsimp
    rw [map_mul, mul_mul_mul_comm])

/-- grp.products.false-automorphisms-preserve-factors.witness -/
theorem automorphisms_preserve_factors :
    (MonoidHom.inl C2 C2).range.map (MulEquiv.prodComm : V ≃* V).toMonoidHom
      = (MonoidHom.inr C2 C2).range ∧
    Nat.card ℤˣ = 2 ∧
    (∀ (g : S3) (c : ℤˣ), psi (g, c) = (g, c * Equiv.Perm.sign g)) ∧
    (MonoidHom.inl S3 ℤˣ).range.map psi.toMonoidHom
      = ((MonoidHom.id S3).prod Equiv.Perm.sign).range ∧
    ((MonoidHom.id S3).prod Equiv.Perm.sign).range ≠ (MonoidHom.inl S3 ℤˣ).range ∧
    Nonempty (((MonoidHom.id S3).prod Equiv.Perm.sign).range ≃* S3) ∧
    (∀ (G H : Type) [Group G] [Group H] (p : G × H),
      (MonoidHom.inl G H).range.map (MulAut.conj p).toMonoidHom = (MonoidHom.inl G H).range) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H] (φ : MulAut (G × H)),
      (MonoidHom.inl G H).range.map φ.toMonoidHom = (MonoidHom.inl G H).range) := by
  have swap : (MonoidHom.inl C2 C2).range.map (MulEquiv.prodComm : V ≃* V).toMonoidHom
      = (MonoidHom.inr C2 C2).range := aut_of_product.2.2.2.2.2.2.2.2.1
  refine ⟨swap, by rw [Nat.card_eq_fintype_card]; rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, Prod.ext rfl (one_mul _).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, Prod.ext rfl (one_mul _)⟩
  · intro h
    have m : ((Equiv.swap 0 1 : S3), Equiv.Perm.sign (Equiv.swap 0 1 : S3))
        ∈ ((MonoidHom.id S3).prod Equiv.Perm.sign).range := ⟨Equiv.swap 0 1, rfl⟩
    rw [h] at m
    obtain ⟨a, ha⟩ := m
    have := congrArg Prod.snd ha
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at this
    change (1 : ℤˣ) = -1 at this
    exact absurd this (by decide)
  · refine ⟨(MonoidHom.ofInjective (f := (MonoidHom.id S3).prod Equiv.Perm.sign) ?_).symm⟩
    intro a b h
    exact congrArg Prod.fst h
  · intro G H _ _ p
    ext x
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨p.1 * a * p.1⁻¹, Prod.ext rfl (by simp)⟩
    · rintro ⟨a, rfl⟩
      refine ⟨_, ⟨p.1⁻¹ * a * p.1, rfl⟩, Prod.ext ?_ ?_⟩
      · simp [mul_assoc]
      · simp
  · intro h
    have e := h C2 C2 MulEquiv.prodComm
    rw [swap] at e
    have m : ((g2, 1) : V) ∈ (MonoidHom.inl C2 C2).range := ⟨g2, rfl⟩
    rw [← e] at m
    obtain ⟨a, ha⟩ := m
    have : (1 : C2) = g2 := congrArg Prod.fst ha
    exact absurd this (by decide)

/-! ## Cancellation for infinite groups -/

abbrev K := ℕ →₀ ℤ

noncomputable def shift : ℤ × K ≃+ K where
  toFun p := Finsupp.single 0 p.1 + p.2.mapDomain Nat.succ
  invFun f := (f 0, f.comapDomain Nat.succ Nat.succ_injective.injOn)
  left_inv p := by
    have h0 : p.2.mapDomain Nat.succ 0 = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    refine Prod.ext ?_ (Finsupp.ext fun n => ?_)
    · simp [h0]
    · simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
  right_inv f := by
    ext n
    cases n with
    | zero =>
      have h0 : (f.comapDomain Nat.succ Nat.succ_injective.injOn).mapDomain Nat.succ 0 = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      simp [h0]
    | succ n => simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Finsupp.single_add, Finsupp.mapDomain_add]
    abel

/-- The sequences whose first `m` entries are zero. -/
def Kof (m : ℕ) : Subgroup (Multiplicative K) where
  carrier := {f | ∀ i < m, Multiplicative.toAdd f i = 0}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hx hy i hi => by
    rw [toAdd_mul, add_apply, hx i hi, hy i hi, add_zero]
  inv_mem' := fun hx i hi => by
    rw [toAdd_inv, neg_apply, hx i hi, neg_zero]

lemma trivial_hom {L A : Type*} [Group L] [Finite L] [Group A]
    (h : ∀ a : A, IsOfFinOrder a → a = 1) : Nat.card (L →* A) = 1 := by
  have u : ∀ f : L →* A, f = 1 := fun f =>
    MonoidHom.ext fun x => h _ (f.isOfFinOrder (isOfFinOrder_of_finite x))
  have : Subsingleton (L →* A) := ⟨fun a b => (u a).trans (u b).symm⟩
  exact Nat.card_unique

/-- grp.products.false-cancellation-for-infinite-groups.witness -/
theorem cancellation_infinite :
    (∃ e : ℤ × K ≃+ K, ∀ (m : ℤ) (k : K), e (m, k) 0 = m ∧ ∀ n, e (m, k) (n + 1) = k n) ∧
    Nonempty (Multiplicative ℤ × Multiplicative K ≃* PUnit.{1} × Multiplicative K) ∧
    (¬ Nonempty (Multiplicative ℤ ≃* PUnit.{1})) ∧
    (∀ x : Multiplicative K, x ≠ 1 → ¬ IsOfFinOrder x) ∧
    (∀ (L : Type) [Group L] [Finite L],
      Nat.card (L →* Multiplicative K) = 1 ∧ Nat.card (L →* Multiplicative ℤ) = 1 ∧
        Nat.card (L →* PUnit.{1}) = 1) ∧
    (Kof 0 = ⊤ ∧ ∀ m, Kof (m + 1) < Kof m ∧ (Kof m).Normal) ∧
    (¬ ∀ (A B G H : Type) [Group A] [Group B] [Group G] [Group H],
      Nonempty (A × G ≃* B × H) → Nonempty (G ≃* H) → Nonempty (A ≃* B)) := by
  have iso : Nonempty (Multiplicative ℤ × Multiplicative K ≃* PUnit.{1} × Multiplicative K) :=
    ⟨(MulEquiv.prodMultiplicative ℤ K).symm.trans
      ((AddEquiv.toMultiplicative shift).trans MulEquiv.uniqueProd.symm)⟩
  have ne : ¬ Nonempty (Multiplicative ℤ ≃* PUnit.{1}) := by
    rintro ⟨e⟩
    have : (Multiplicative.ofAdd (1 : ℤ)) = 1 := e.injective (Subsingleton.elim _ _)
    exact one_ne_zero (α := ℤ) (ofAdd_eq_one.mp this)
  have tf : ∀ x : Multiplicative K, x ≠ 1 → ¬ IsOfFinOrder x := by
    intro x hx h
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have e' : n • Multiplicative.toAdd x = 0 := congrArg Multiplicative.toAdd e
    rcases smul_eq_zero.mp e' with h0 | h0
    · omega
    · exact hx h0
  refine ⟨⟨shift, fun m k => ?_⟩, iso, ne, tf, ?_, ⟨?_, fun m => ⟨?_, inferInstance⟩⟩, ?_⟩
  · have h0 : k.mapDomain Nat.succ 0 = 0 := Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    constructor
    · change (Finsupp.single 0 m + k.mapDomain Nat.succ : K) 0 = m
      simp [h0]
    · intro n
      change (Finsupp.single 0 m + k.mapDomain Nat.succ : K) (n + 1) = k n
      simp [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
  · intro L _ _
    refine ⟨trivial_hom fun a ha => by_contra fun h => tf a h ha, trivial_hom fun a ha => ?_,
      trivial_hom fun a _ => Subsingleton.elim _ _⟩
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    have e' : n • Multiplicative.toAdd a = 0 := congrArg Multiplicative.toAdd e
    rcases smul_eq_zero.mp e' with h0 | h0
    · omega
    · exact h0
  · exact eq_top_iff.mpr fun x _ i hi => absurd hi (Nat.not_lt_zero i)
  · refine lt_of_le_of_ne (fun x hx i hi => hx i (by omega)) fun h => ?_
    have m1 : Multiplicative.ofAdd (Finsupp.single m (1 : ℤ)) ∈ Kof m := by
      intro i hi
      exact Finsupp.single_eq_of_ne (by omega)
    rw [← h] at m1
    have := m1 m (Nat.lt_succ_self m)
    simp at this
  · intro h
    exact ne (h (Multiplicative ℤ) PUnit (Multiplicative K) (Multiplicative K) iso
      ⟨MulEquiv.refl _⟩)

/-! ## Central products -/

open Arche.Lessons.PGroups.CentralProducts Arche.Lessons.Products.CentralProduct

/-- Identify the two subgroups of order two. -/
noncomputable def amal {G H : Type} [Group G] [Group H] (u : Mark G) (v : Mark H) :
    Amalgam G H where
  A := u.sub
  B := v.sub
  hA := by
    rintro x (rfl | rfl)
    · exact one_mem _
    · exact mem_center_iff.mpr fun g => (u.comm g).eq
  hB := by
    rintro x (rfl | rfl)
    · exact one_mem _
    · exact mem_center_iff.mpr fun g => (v.comm g).eq
  θ :=
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    mulEquivOfPrimeCardEq (p := 2) u.two v.two

lemma amal_theta {G H : Type} [Group G] [Group H] (u : Mark G) (v : Mark H)
    (h : u.z ∈ (amal u v).A) : ((amal u v).θ ⟨u.z, h⟩ : H) = v.z := by
  have m : ((amal u v).θ ⟨u.z, h⟩ : H) ∈ v.sub := ((amal u v).θ ⟨u.z, h⟩).2
  rcases m with e | e
  · exfalso
    have : (amal u v).θ ⟨u.z, h⟩ = 1 := Subtype.ext e
    have := (amal u v).θ.injective (this.trans (map_one _).symm)
    exact u.ne (congrArg Subtype.val this)
  · exact e

lemma amal_D {G H : Type} [Group G] [Group H] (u : Mark G) (v : Mark H) :
    (amal u v).D = (diag u v).sub := by
  have inv : v.z⁻¹ = v.z := inv_eq_of_mul_eq_one_right ((pow_two v.z).symm.trans v.sq)
  have one : ∀ h : (1 : G) ∈ (amal u v).A, (amal u v).θ ⟨1, h⟩ = 1 := fun _ => map_one _
  ext x
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    have ha' : a = 1 ∨ a = u.z := ha
    rcases ha' with rfl | rfl
    · left
      rw [one]
      exact Prod.ext rfl inv_one
    · right
      rw [amal_theta, inv]
      rfl
  · rintro (rfl | rfl)
    · exact one_mem _
    · have hu : u.z ∈ (amal u v).A := Or.inr rfl
      refine ⟨⟨u.z, hu⟩, Prod.ext rfl ?_⟩
      rw [amal_theta, inv]
      rfl

noncomputable def toShared {G H : Type} [Group G] [Group H] (u : Mark G) (v : Mark H) :
    (amal u v).Product ≃* P u v :=
  QuotientGroup.quotientMulEquivOfEq (amal_D u v)

lemma toShared_mk {G H : Type} [Group G] [Group H] (u : Mark G) (v : Mark H) (x : G × H) :
    toShared u v (QuotientGroup.mk' (amal u v).D x) = proj u v x := rfl

/-- The refuted claim: over one and the same central subgroup of `K`, isomorphic central products
have isomorphic factors. -/
def CentralClaim : Prop :=
  ∀ (K H H' : Type) [Group K] [Group H] [Group H'] (m : Amalgam H K) (m' : Amalgam H' K),
    m.B = m'.B → Nonempty (m.Product ≃* m'.Product) → Nonempty (H ≃* H')

open DihedralGroup QuaternionGroup Arche.Lessons.Products.CentralProductD4C4

local notation "D4" => DihedralGroup 4
local notation "Q8" => QuaternionGroup 2

lemma qSq : num (fun x : Q8 => x ^ 2 = 1) = 2 := by
  unfold num
  rw [Nat.card_eq_fintype_card]
  decide

/-- grp.products.false-central-product-determines-factors.witness -/
theorem central_d4_q8 :
    center D4 = d.sub ∧ center Q8 = j.sub ∧ d.z = r 2 ∧ j.z = a 2 ∧ half.z = c4 ^ 2 ∧
    (∃ (m : Amalgam D4 C4) (m' : Amalgam Q8 C4),
      m.A = d.sub ∧ m'.A = j.sub ∧ m.B = half.sub ∧ m'.B = half.sub ∧
      (∀ h : d.z ∈ m.A, (m.θ ⟨d.z, h⟩ : C4) = half.z) ∧
      (∀ h : j.z ∈ m'.A, (m'.θ ⟨j.z, h⟩ : C4) = half.z) ∧
      (m.D : Set (D4 × C4)) = {(1, 1), (r 2, c4 ^ 2)} ∧
      (m'.D : Set (Q8 × C4)) = {(1, 1), (a 2, c4 ^ 2)} ∧
      Nat.card m.Product = 16 ∧ Nat.card m'.Product = 16 ∧
      Function.Injective m.left ∧ Function.Injective m.right ∧
      (∃ e : m'.Product ≃* m.Product,
        e (m'.left (a 1)) = m.left (r 1) ∧ e (m'.left (xa 0)) = m.left (sr 0) * m.right c4 ∧
        e (m'.right c4) = m.right c4 ∧
        orderOf (m.right c4) = 4 ∧ zpowers (m.right c4) = m.right.range ∧
        m.right.range ≤ center m.Product ∧
        closure {m.left (r 1), m.left (sr 0)} = m.left.range ∧
        closure {m.left (r 1), m.left (sr 0) * m.right c4}
          = (e.toMonoidHom.comp m'.left).range ∧
        Function.Injective (e.toMonoidHom.comp m'.left) ∧
        (∀ x : m.Product, ∃ h ∈ m.left.range, ∃ k ∈ m.right.range, x = h * k) ∧
        (∀ x : m.Product, ∃ h ∈ (e.toMonoidHom.comp m'.left).range,
          ∃ k ∈ m.right.range, x = h * k) ∧
        (∀ h ∈ (e.toMonoidHom.comp m'.left).range, ∀ k ∈ m.right.range, h * k = k * h) ∧
        (∀ h ∈ m.left.range, ∀ k ∈ m.right.range, h * k = k * h) ∧
        ((m.left.range ⊓ m.right.range : Subgroup m.Product) : Set m.Product)
          = {1, m.right c4 ^ 2} ∧
        (((e.toMonoidHom.comp m'.left).range ⊓ m.right.range : Subgroup m.Product) :
          Set m.Product) = {1, m.right c4 ^ 2})) ∧
    Nat.card {x : D4 // orderOf x = 2} = 5 ∧ Nat.card {x : Q8 // orderOf x = 2} = 1 ∧
    (¬ Nonempty (D4 ≃* Q8)) ∧ ¬ CentralClaim := by
  have cD : center D4 = d.sub := by
    ext x
    rw [mem_center_iff]
    change _ ↔ x = 1 ∨ x = r 2
    revert x; decide
  have cQ : center Q8 = j.sub := by
    ext x
    rw [mem_center_iff]
    change _ ↔ x = 1 ∨ x = a 2
    revert x; decide
  have five : num (fun x : D4 => orderOf x = 2) = 5 := removeOne dTable.trivialSq
  have one : num (fun x : Q8 => orderOf x = 2) = 1 := removeOne qSq
  have niso : ¬ Nonempty (D4 ≃* Q8) := by
    rintro ⟨e⟩
    have := transport e.toEquiv (fun x => orderOf x = 2) (fun x => orderOf x = 2)
      (fun x => by change _ ↔ orderOf (e x) = 2; rw [e.orderOf_eq])
    rw [five, one] at this
    omega
  obtain ⟨cardL, cardR, ⟨f, f1, f2, f3⟩, _, _⟩ := centralProductIso
  let m := amal d half
  let m' := amal j half
  let e : m'.Product ≃* m.Product := (toShared j half).trans (f.trans (toShared d half).symm)
  have push : ∀ (x : Q8 × C4) (y : D4 × C4), f (proj j half x) = proj d half y →
      e (QuotientGroup.mk' m'.D x) = QuotientGroup.mk' m.D y := by
    intro x y h
    apply (toShared d half).injective
    change (toShared d half) ((toShared d half).symm (f (proj j half x))) = proj d half y
    rw [MulEquiv.apply_symm_apply, h]
  have e1 : e (m'.left (a 1)) = m.left (r 1) := push _ _ f1
  have e2 : e (m'.left (xa 0)) = m.left (sr 0) * m.right c4 := by
    refine (push (xa 0, 1) (sr 0, c4) f2).trans ?_
    change _ = QuotientGroup.mk' m.D ((sr 0, 1) * (1, c4))
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  have e3 : e (m'.right c4) = m.right c4 := push _ _ f3
  have size : ∀ (G : Type) [Group G] (u : Mark G),
      Nat.card (amal u half).Product = Nat.card (P u half) :=
    fun G _ u => Nat.card_congr (toShared u half).toEquiv
  have genC : ∀ y : C4, y ∈ zpowers c4 := by
    intro y
    refine ⟨(Multiplicative.toAdd y).val, ?_⟩
    change c4 ^ ((Multiplicative.toAdd y).val : ℤ) = y
    rw [zpow_natCast]
    revert y; decide
  have zr : zpowers (m.right c4) = m.right.range := by
    rw [← MonoidHom.map_zpowers, MonoidHom.range_eq_map]
    congr 1
    exact eq_top_iff.mpr fun y _ => genC y
  have ord : orderOf (m.right c4) = 4 := by
    rw [orderOf_injective m.right m.right_injective, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one]
  have central : m.right.range ≤ center m.Product := by
    rintro _ ⟨k, rfl⟩
    rw [mem_center_iff]
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective m.D x
    change QuotientGroup.mk' m.D (y * (1, k)) = QuotientGroup.mk' m.D ((1, k) * y)
    congr 1
    exact Prod.ext (by simp) (mul_comm _ _)
  have decomp : ∀ (G : Type) [Group G] (n : Amalgam G C4) (x : n.Product),
      ∃ g k, x = n.left g * n.right k := by
    intro G _ n x
    exact (factor_properties.1 G C4 n).2.2.2.2.1 x
  have inter : ((m.left.range ⊓ m.right.range : Subgroup m.Product) : Set m.Product)
      = {1, m.right c4 ^ 2} := by
    have h := (factor_properties.1 D4 C4 m).2.2.2.2.2.1
    rw [h]
    have hz : d.z ∈ m.A := Or.inr rfl
    have key : m.left d.z = m.right c4 ^ 2 := by
      have := (factor_properties.1 D4 C4 m).2.2.2.2.2.2.2.1 ⟨d.z, hz⟩
      rw [this, ← map_pow]
      exact congrArg m.right (amal_theta d half hz)
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y = 1 ∨ y = d.z := hy
      rcases hy' with rfl | rfl
      · left; exact map_one _
      · right; exact key
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨d.z, hz, key⟩
  have W : m.right.range.map e.symm.toMonoidHom = m'.right.range := by
    rw [← zr, MonoidHom.map_zpowers]
    have : e.symm.toMonoidHom (m.right c4) = m'.right c4 := by
      change e.symm (m.right c4) = _
      rw [← e3, e.symm_apply_apply]
    rw [this, ← MonoidHom.map_zpowers, MonoidHom.range_eq_map]
    congr 1
    exact eq_top_iff.mpr fun y _ => genC y
  have genD : closure {(r 1 : D4), sr 0} = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hr : (r 1 : D4) ∈ closure {(r 1 : D4), sr 0} := subset_closure (Or.inl rfl)
    have hs : (sr 0 : D4) ∈ closure {(r 1 : D4), sr 0} := subset_closure (Or.inr rfl)
    have rot : ∀ i : ZMod 4, (r i : D4) ∈ closure {(r 1 : D4), sr 0} := by
      intro i
      have h := pow_mem hr i.val
      rwa [r_one_pow, ZMod.natCast_zmod_val] at h
    cases x with
    | r i => exact rot i
    | sr i =>
      have h := mul_mem hs (rot i)
      rwa [sr_mul_r, zero_add] at h
  have genQ : closure {(a 1 : Q8), xa 0} = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have hr : (a 1 : Q8) ∈ closure {(a 1 : Q8), xa 0} := subset_closure (Or.inl rfl)
    have hs : (xa 0 : Q8) ∈ closure {(a 1 : Q8), xa 0} := subset_closure (Or.inr rfl)
    have rot : ∀ i : ZMod (2 * 2), (a i : Q8) ∈ closure {(a 1 : Q8), xa 0} := by
      intro i
      have h := pow_mem hr i.val
      rwa [a_one_pow, ZMod.natCast_zmod_val] at h
    cases x with
    | a i => exact rot i
    | xa i =>
      have h := mul_mem hs (rot i)
      rwa [xa_mul_a, zero_add] at h
  have clD : closure {m.left (r 1), m.left (sr 0)} = m.left.range := by
    rw [MonoidHom.range_eq_map, ← genD, MonoidHom.map_closure, Set.image_pair]
  have clQ : closure {m.left (r 1), m.left (sr 0) * m.right c4}
      = (e.toMonoidHom.comp m'.left).range := by
    rw [MonoidHom.range_eq_map, ← genQ, MonoidHom.map_closure, Set.image_pair]
    change _ = closure {e (m'.left (a 1)), e (m'.left (xa 0))}
    rw [e1, e2]
  have dec2 : ∀ x : m.Product, ∃ h ∈ (e.toMonoidHom.comp m'.left).range,
      ∃ k ∈ m.right.range, x = h * k := by
    intro x
    obtain ⟨g, k, h⟩ := decomp Q8 m' (e.symm x)
    refine ⟨e (m'.left g), ⟨g, rfl⟩, e (m'.right k), ?_, ?_⟩
    · have : m'.right k ∈ m.right.range.map e.symm.toMonoidHom := W ▸ ⟨k, rfl⟩
      obtain ⟨y, hy, ey⟩ := this
      rw [← ey]
      change e (e.symm y) ∈ _
      rwa [e.apply_symm_apply]
    · rw [← map_mul, ← h, e.apply_symm_apply]
  have inter2 : (((e.toMonoidHom.comp m'.left).range ⊓ m.right.range : Subgroup m.Product) :
      Set m.Product) = {1, m.right c4 ^ 2} := by
    have h := (factor_properties.1 Q8 C4 m').2.2.2.2.2.1
    have hz : j.z ∈ m'.A := Or.inr rfl
    have key : m'.left j.z = m'.right c4 ^ 2 := by
      have := (factor_properties.1 Q8 C4 m').2.2.2.2.2.2.2.1 ⟨j.z, hz⟩
      rw [this, ← map_pow]
      exact congrArg m'.right (amal_theta j half hz)
    have ek : e (m'.left j.z) = m.right c4 ^ 2 := by rw [key, map_pow, e3]
    ext x
    constructor
    · rintro ⟨⟨g, rfl⟩, hx⟩
      have : m'.left g ∈ m'.left.range ⊓ m'.right.range := by
        refine ⟨⟨g, rfl⟩, ?_⟩
        rw [← W]
        exact ⟨_, hx, e.symm_apply_apply _⟩
      rw [h] at this
      obtain ⟨y, hy, ey⟩ := this
      have hg : y = g := m'.left_injective ey
      subst hg
      have hy' : y = 1 ∨ y = j.z := hy
      rcases hy' with rfl | rfl
      · left
        change e (m'.left 1) = 1
        rw [map_one, map_one]
      · right; exact ek
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨⟨j.z, ek⟩, pow_mem (MonoidHom.mem_range.mpr ⟨c4, rfl⟩) 2⟩
  refine ⟨cD, cQ, rfl, rfl, rfl, ⟨m, m', rfl, rfl, rfl, rfl, fun h => amal_theta d half h,
    fun h => amal_theta j half h, ?_, ?_, (size D4 d).trans cardL, (size Q8 j).trans cardR,
    m.left_injective, m.right_injective, e, e1, e2, e3, ord, zr, central, clD, clQ,
    e.injective.comp m'.left_injective, ?_, dec2, ?_, ?_, inter, inter2⟩,
    five, one, niso, ?_⟩
  · change ((amal d half).D : Set (D4 × C4)) = _
    rw [amal_D]; rfl
  · change ((amal j half).D : Set (Q8 × C4)) = _
    rw [amal_D]; rfl
  · intro x
    obtain ⟨g, k, h⟩ := decomp D4 m x
    exact ⟨_, ⟨g, rfl⟩, _, ⟨k, rfl⟩, h⟩
  · intro h _ k hk
    exact mem_center_iff.mp (central hk) h
  · intro h _ k hk
    exact mem_center_iff.mp (central hk) h
  · intro claim
    exact niso (claim C4 D4 Q8 m m' rfl ⟨e.symm⟩)

/-! ### The abelian witness of order eight -/

noncomputable def productIso {G H T : Type} [Group G] [Group H] [Group T] (m : Amalgam G H)
    (f : G × H →* T) (onto : Function.Surjective f) (ker : f.ker = m.D) : m.Product ≃* T :=
  (QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)

def markV : Mark V where
  z := (g2, 1)
  ne := by decide
  sq := by decide
  comm x := mul_comm x _

def f1 : C4 × C4 →* C4 × C2 where
  toFun p := (p.1 * p.2, Multiplicative.ofAdd
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd p.2)))
  map_one' := by decide
  map_mul' := by decide

def f2 : V × C4 →* C4 × C2 where
  toFun p := (Multiplicative.ofAdd (2 * ((Multiplicative.toAdd p.1.1).val : ZMod 4)
    + Multiplicative.toAdd p.2), p.1.2)
  map_one' := by decide
  map_mul' := by decide

/-- grp.products.false-central-product-determines-factors.witness-abelian-order-8 -/
theorem central_abelian :
    half.z = c4 ^ 2 ∧ markV.z = (g2, 1) ∧
    (∃ (m : Amalgam C4 C4) (m' : Amalgam V C4),
      m.A = half.sub ∧ m'.A = markV.sub ∧ m.B = half.sub ∧ m'.B = half.sub ∧
      (∀ h : half.z ∈ m.A, (m.θ ⟨half.z, h⟩ : C4) = half.z) ∧
      (∀ h : markV.z ∈ m'.A, (m'.θ ⟨markV.z, h⟩ : C4) = half.z) ∧
      Nonempty (m.Product ≃* C4 × C2) ∧ Nonempty (m'.Product ≃* C4 × C2) ∧
      Nat.card m.Product = 8 ∧ Nat.card m'.Product = 8) ∧
    IsCyclic C4 ∧ ¬ IsCyclic V ∧ (¬ Nonempty (C4 ≃* V)) ∧ (¬ CentralClaim) ∧
    (∀ (K H H' : Type) [Group K] [Group H] [Group H'] [Finite K] [Finite H] [Finite H']
      (m : Amalgam H K) (m' : Amalgam H' K), m.B = m'.B →
      Nonempty (m.Product ≃* m'.Product) → ¬ Nonempty (H ≃* H') → 8 ≤ Nat.card m.Product) := by
  have i1 : Nonempty ((amal half half).Product ≃* C4 × C2) := by
    refine ⟨productIso _ f1 (by unfold Function.Surjective; decide) ?_⟩
    rw [amal_D]
    ext x
    change f1 x = 1 ↔ x = 1 ∨ x = (c4 ^ 2, c4 ^ 2)
    revert x; decide
  have i2 : Nonempty ((amal markV half).Product ≃* C4 × C2) := by
    refine ⟨productIso _ f2 (by unfold Function.Surjective; decide) ?_⟩
    rw [amal_D]
    ext x
    change f2 x = 1 ↔ x = 1 ∨ x = ((g2, 1), c4 ^ 2)
    revert x; decide
  have c8 : Nat.card (C4 × C2) = 8 := by rw [Nat.card_eq_fintype_card]; rfl
  have nc : ¬ IsCyclic V := IsKleinFour.not_isCyclic
  have cyc : IsCyclic C4 := inferInstance
  have niso : ¬ Nonempty (C4 ≃* V) := by
    rintro ⟨e⟩
    exact nc (isCyclic_of_surjective e e.surjective)
  have notClaim : ¬ CentralClaim := by
    intro claim
    exact niso (claim C4 C4 V (amal half half) (amal markV half) rfl
      ⟨i1.some.trans i2.some.symm⟩)
  refine ⟨rfl, rfl, ⟨amal half half, amal markV half, rfl, rfl, rfl, rfl,
    fun h => amal_theta half half h, fun h => amal_theta markV half h, i1, i2,
    (Nat.card_congr i1.some.toEquiv).trans c8, (Nat.card_congr i2.some.toEquiv).trans c8⟩,
    cyc, nc, niso, notClaim, ?_⟩
  intro K H H' _ _ _ _ _ _ m m' hB ⟨e⟩ hne
  have card : ∀ (G : Type) [Group G] [Finite G] (n : Amalgam G K),
      Nat.card n.Product * Nat.card n.B = Nat.card G * Nat.card K := by
    intro G _ _ n
    have dA : Nat.card n.D = Nat.card n.A := by
      symm
      refine Nat.card_congr (Equiv.ofBijective
        (fun a : n.A => (⟨((a : G), ((n.θ a : K))⁻¹), a, rfl⟩ : n.D)) ⟨?_, ?_⟩)
      · intro x y h
        exact Subtype.ext (congrArg (fun z : n.D => (z : G × K).1) h)
      · rintro ⟨x, a, rfl⟩
        exact ⟨a, rfl⟩
    rw [← Nat.card_congr n.θ.toEquiv, ← dA, ← Nat.card_prod G K,
      Subgroup.card_eq_card_quotient_mul_card_subgroup n.D]
  have same : Nat.card H = Nat.card H' := by
    have h1 := card H m
    have h2 := card H' m'
    rw [Nat.card_congr e.toEquiv, hB, h2] at h1
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm
  have four : 4 ≤ Nat.card H := by
    by_contra h
    push Not at h
    have pos : 0 < Nat.card H := Nat.card_pos
    apply hne
    interval_cases hc : Nat.card H
    · have : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hc).1
      have : Subsingleton H' := (Nat.card_eq_one_iff_unique.mp same.symm).1
      have : Nonempty H' := ⟨1⟩
      exact ⟨{ toFun := fun _ => 1, invFun := fun _ => 1,
               left_inv := fun _ => Subsingleton.elim _ _,
               right_inv := fun _ => Subsingleton.elim _ _,
               map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact ⟨mulEquivOfPrimeCardEq (p := 2) hc same.symm⟩
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact ⟨mulEquivOfPrimeCardEq (p := 3) hc same.symm⟩
  have proper : m.B ≠ ⊤ := by
    intro top
    have whole : ∀ (G : Type) [Group G] (n : Amalgam G K), n.B = ⊤ →
        Nonempty (G ≃* n.Product) := by
      intro G _ n hn
      refine ⟨MulEquiv.ofBijective n.left ⟨n.left_injective, fun x => ?_⟩⟩
      obtain ⟨g, k, rfl⟩ := (factor_properties.1 G K n).2.2.2.2.1 x
      have hk : k ∈ n.B := hn ▸ mem_top k
      have glue := (factor_properties.1 G K n).2.2.2.2.2.2.2.1 (n.θ.symm ⟨k, hk⟩)
      rw [n.θ.apply_symm_apply] at glue
      refine ⟨g * (n.θ.symm ⟨k, hk⟩ : G), ?_⟩
      rw [map_mul, glue]
    obtain ⟨u⟩ := whole H m top
    obtain ⟨u'⟩ := whole H' m' (hB ▸ top)
    exact hne ⟨u.trans (e.trans u'.symm)⟩
  have two : 2 ≤ m.B.index := by
    have h0 : m.B.index ≠ 0 := index_ne_zero_of_finite
    have h1 : m.B.index ≠ 1 := fun h => proper (index_eq_one.mp h)
    omega
  have h1 := card H m
  rw [← m.B.card_mul_index, mul_comm (Nat.card m.B), ← mul_assoc, mul_right_comm] at h1
  have h2 : Nat.card m.Product = Nat.card H * m.B.index :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans (by ring))
  rw [h2]
  exact Nat.mul_le_mul four two

/-! ## The centre need not have a complement -/

lemma no_complement_center {G : Type*} [Group G] (z : G) (z2 : z ^ 2 = 1) (z1 : z ≠ 1)
    (uniq : ∀ x : G, x ^ 2 = 1 → x ≠ 1 → x = z) (fin : (center G).index ≠ 0)
    (ev : Even (center G).index) : ¬ ∃ H : Subgroup G, IsComplement' (center G) H := by
  rintro ⟨H, hc⟩
  have cen : z ∈ center G := by
    rw [mem_center_iff]
    intro g
    have h : g * z * g⁻¹ = z := by
      apply uniq
      · change (MulAut.conj g z) ^ 2 = 1
        rw [← map_pow, z2, map_one]
      · change MulAut.conj g z ≠ 1
        exact (MulAut.conj g).map_eq_one_iff.not.mpr z1
    exact mul_inv_eq_iff_eq_mul.mp h
  have card : Nat.card H = (center G).index := hc.symm.index_eq_card.symm
  have : Finite H := Nat.finite_of_card_ne_zero (card ▸ fin)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (card ▸ ev.two_dvd)
  have k2 : (k : G) ^ 2 = 1 := by
    have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
    exact_mod_cast congrArg Subtype.val h
  have k1 : (k : G) ≠ 1 := by
    intro h
    have : k = 1 := Subtype.ext h
    rw [this, orderOf_one] at hk
    omega
  have e := uniq _ k2 k1
  have : (k : G) ∈ center G ⊓ H := ⟨e ▸ cen, k.2⟩
  rw [hc.disjoint.eq_bot, mem_bot] at this
  exact k1 this

lemma in_every {G : Type*} [Group G] [Finite G] (z : G)
    (uniq : ∀ x : G, x ^ 2 = 1 → x ≠ 1 → x = z) (H : Subgroup G) (ev : 2 ∣ Nat.card H) : z ∈ H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 ev
  have k2 : (k : G) ^ 2 = 1 := by
    have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
    exact_mod_cast congrArg Subtype.val h
  have k1 : (k : G) ≠ 1 := by
    intro h
    have : k = 1 := Subtype.ext h
    rw [this, orderOf_one] at hk
    omega
  exact uniq _ k2 k1 ▸ k.2

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

lemma sl_card : Nat.card SL = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma sl_uniq : ∀ x : SL, x ^ 2 = 1 → x ≠ 1 → x = -1 := by decide +kernel

lemma sl_center : ∀ x : SL, (∀ g : SL, g * x = x * g) ↔ x = 1 ∨ x = -1 := by decide +kernel

/-- grp.products.false-centre-has-complement.witness -/
theorem centre_no_complement :
    (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, a 2} ∧
    (∀ x : QuaternionGroup 2, orderOf x = 2 ↔ x = a 2) ∧
    (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → a 2 ∈ H) ∧
    (∀ H : Subgroup (QuaternionGroup 2), IsComplement' (center (QuaternionGroup 2)) H →
      Nat.card H = 4) ∧
    (¬ ∃ H, IsComplement' (center (QuaternionGroup 2)) H) ∧
    (center SL : Set SL) = {1, -1} ∧
    (∀ x : SL, orderOf x = 2 ↔ x = -1) ∧
    (∀ H : Subgroup SL, IsComplement' (center SL) H → Nat.card H = 12) ∧
    (¬ ∃ H, IsComplement' (center SL) H) ∧
    (∀ (G : Type) [Group G] (z : G), orderOf z = 2 → (∀ x : G, orderOf x = 2 → x = z) →
      z ∈ center G ∧
      ((center G).index ≠ 0 → Even (center G).index →
        ¬ ∃ H : Subgroup G, IsComplement' (center G) H)) ∧
    (¬ ∀ (G : Type) [Group G], ∃ H : Subgroup G, IsComplement' (center G) H) := by
  have two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have general : ∀ (G : Type) [Group G] (z : G), orderOf z = 2 → (∀ x : G, orderOf x = 2 → x = z) →
      z ∈ center G ∧
      ((center G).index ≠ 0 → Even (center G).index →
        ¬ ∃ H : Subgroup G, IsComplement' (center G) H) := by
    intro G _ z hz hu
    have z2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
    have z1 : z ≠ 1 := by
      intro h; rw [h, orderOf_one] at hz; omega
    have uniq : ∀ x : G, x ^ 2 = 1 → x ≠ 1 → x = z := fun x h2 h1 => hu x (orderOf_eq_prime h2 h1)
    refine ⟨?_, fun f e => no_complement_center z z2 z1 uniq f e⟩
    rw [mem_center_iff]
    intro g
    have h : g * z * g⁻¹ = z := by
      apply hu
      change orderOf (MulAut.conj g z) = 2
      rw [MulEquiv.orderOf_eq, hz]
    exact mul_inv_eq_iff_eq_mul.mp h
  have qu : ∀ x : QuaternionGroup 2, x ^ 2 = 1 → x ≠ 1 → x = a 2 := by decide
  have qc : ∀ x : QuaternionGroup 2, (∀ g, g * x = x * g) ↔ x = 1 ∨ x = a 2 := by decide
  have qC : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, a 2} := by
    ext x
    rw [SetLike.mem_coe, mem_center_iff]
    exact qc x
  have sC : (center SL : Set SL) = {1, -1} := by
    ext x
    rw [SetLike.mem_coe, mem_center_iff]
    exact sl_center x
  have qcard : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have qZ : Nat.card (center (QuaternionGroup 2)) = 2 := by
    change Nat.card ↥(center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = 2
    rw [qC, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have sZ : Nat.card (center SL) = 2 := by
    change Nat.card ↥(center SL : Set SL) = 2
    rw [sC, Nat.card_coe_set_eq, Set.ncard_pair (by decide +kernel)]
  have qI : (center (QuaternionGroup 2)).index = 4 := by
    have := (center (QuaternionGroup 2)).card_mul_index
    rw [qZ, qcard] at this
    omega
  have sI : (center SL).index = 12 := by
    have := (center SL).card_mul_index
    rw [sZ, sl_card] at this
    omega
  have qz2 : (a 2 : QuaternionGroup 2) ^ 2 = 1 := by decide
  have qz1 : (a 2 : QuaternionGroup 2) ≠ 1 := by decide
  have sz2 : (-1 : SL) ^ 2 = 1 := by decide +kernel
  have sz1 : (-1 : SL) ≠ 1 := by decide +kernel
  have nq : ¬ ∃ H, IsComplement' (center (QuaternionGroup 2)) H :=
    no_complement_center _ qz2 qz1 qu (by rw [qI]; omega) (by rw [qI]; decide)
  refine ⟨qC, fun x => ⟨fun h => ?_, fun h => ?_⟩, fun H hH => ?_,
    fun H hc => hc.symm.index_eq_card.symm.trans qI, nq, sC,
    fun x => ⟨fun h => ?_, fun h => ?_⟩, fun H hc => hc.symm.index_eq_card.symm.trans sI,
    no_complement_center _ sz2 sz1 sl_uniq (by rw [sI]; omega) (by rw [sI]; decide),
    general, fun h => nq (h _)⟩
  · exact qu x (by have p := pow_orderOf_eq_one x; rwa [h] at p)
      (fun e => by rw [e, orderOf_one] at h; omega)
  · exact h ▸ orderOf_eq_prime qz2 qz1
  · have q2 : IsPGroup 2 (QuaternionGroup 2) :=
      IsPGroup.of_card (n := 3) (by rw [qcard]; rfl)
    have : Nontrivial H := (nontrivial_iff_ne_bot H).mpr hH
    obtain ⟨k, hk, e⟩ := (q2.to_subgroup H).nontrivial_iff_card.mp this
    exact in_every _ qu H (e ▸ dvd_pow_self 2 (by omega))
  · exact sl_uniq x (by have p := pow_orderOf_eq_one x; rwa [h] at p)
      (fun e => by rw [e, orderOf_one] at h; omega)
  · exact h ▸ orderOf_eq_prime sz2 sz1

/-! ## Automorphisms of a product of centreless groups -/

open Arche.Lessons.GroupProofs.ProductsDirect1 in
/-- grp.products.false-centreless-product-aut.witness -/
theorem centreless :
    center S3 = ⊥ ∧
    Nat.card (MulAut S3 × MulAut S3) = 36 ∧
    Nat.card (MulAut (S3 × S3)) = 72 ∧
    (¬ ∃ α β : MulAut S3, (MulEquiv.prodComm : S3 × S3 ≃* S3 × S3) = MulEquiv.prodCongr α β) ∧
    (¬ ∀ (G H : Type) [Group G] [Group H], center G = ⊥ → center H = ⊥ →
      Nonempty (MulAut (G × H) ≃* MulAut G × MulAut H)) := by
  have z : center S3 = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx => ?_
    have h : ∀ x : S3, (∀ g, g * x = x * g) → x = 1 := by decide
    exact h x (mem_center_iff.mp hx)
  have a6 : Nat.card (MulAut S3) = 6 := by
    obtain ⟨e, _⟩ := Arche.Lessons.GroupProofs.Homomorphisms.AutomorphismsAndClasses.aut_S₃_by_transpositions.2.1
    rw [← Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]; rfl
  have c36 : Nat.card (MulAut S3 × MulAut S3) = 36 := by rw [Nat.card_prod, a6]
  have split : ∀ A B : Subgroup S3, Shared.Internal A B → A = ⊥ ∨ B = ⊥ := by
    intro A B h
    have has : ∀ N : Subgroup S3, N.Normal → N ≠ ⊥ →
        (Equiv.swap 0 1 * Equiv.swap 1 2 : S3) ∈ N := by
      intro N hN ne
      obtain ⟨⟨x, hx⟩, x1⟩ := N.ne_bot_iff_exists_ne_one.mp ne
      have x1' : x ≠ 1 := fun e => x1 (Subtype.ext e)
      have key : ∀ x : S3, x ≠ 1 → x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
          x * x = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
          ∃ g : S3, x * (g * x⁻¹ * g⁻¹) = Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
      rcases key x x1' with e | e | ⟨g, e⟩
      · exact e ▸ hx
      · exact e ▸ mul_mem hx hx
      · exact e ▸ mul_mem hx (hN.conj_mem _ (inv_mem hx) g)
    by_contra c
    push Not at c
    have m : (Equiv.swap 0 1 * Equiv.swap 1 2 : S3) ∈ A ⊓ B :=
      ⟨has A h.left c.1, has B h.right c.2⟩
    rw [h.meet, mem_bot] at m
    exact absurd m (by decide)
  have c72 : Nat.card (MulAut (S3 × S3)) = 72 := by
    have p := Power.automorphisms_of_power S3 2
    obtain ⟨S, mem, card⟩ := p.1.2.2.2.1
    have all : S = ⊤ := by
      refine eq_top_iff.mpr fun φ _ => (mem φ).mpr ?_
      exact p.2.2 z split φ
    have h := card inferInstance inferInstance
    rw [all, card_top, a6] at h
    have e : (Fin 2 → S3) ≃* S3 × S3 := { finTwoArrowEquiv S3 with map_mul' := fun _ _ => rfl }
    rw [← Nat.card_congr (MulAut.congr e).toEquiv, h]
    rfl
  refine ⟨z, c36, c72, ?_, ?_⟩
  · rintro ⟨α, β, h⟩
    have := congrArg (fun e : S3 × S3 ≃* S3 × S3 => (e (Equiv.swap 0 1, 1)).1) h
    change (1 : S3) = α (Equiv.swap 0 1) at this
    exact absurd (α.injective (this.symm.trans (map_one α).symm)) (by decide)
  · intro h
    obtain ⟨e⟩ := h S3 S3 z z
    have := Nat.card_congr e.toEquiv
    rw [c72, c36] at this
    omega

/-! ## Complements -/

local notation "D" => DihedralGroup 4

lemma d4_three : ∀ s ∈ (Finset.univ : Finset D).powerset, s.card = 4 → 1 ∈ s →
    (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) →
    s = {r 0, r 1, r 2, r 3} ∨ s = {r 0, r 2, sr 0, sr 2} ∨ s = {r 0, r 2, sr 1, sr 3} := by
  decide +kernel

lemma d4_order_four (H : Subgroup D) (h : Nat.card H = 4) :
    (H : Set D) = {r 0, r 1, r 2, r 3} ∨ (H : Set D) = {r 0, r 2, sr 0, sr 2} ∨
      (H : Set D) = {r 0, r 2, sr 1, sr 3} := by
  classical
  let s := (H : Set D).toFinset
  have hs : (s : Set D) = H := Set.coe_toFinset _
  have mem : ∀ x, x ∈ s ↔ x ∈ H := fun x => by simp [s]
  have c : s.card = 4 := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact h
  rcases d4_three s (Finset.mem_powerset.mpr (Finset.subset_univ _)) c ((mem 1).mpr H.one_mem)
    (fun x hx y hy => (mem _).mpr (H.mul_mem ((mem _).mp hx) ((mem _).mp hy))) with e | e | e
  · left; rw [← hs, e]; simp
  · right; left; rw [← hs, e]; simp
  · right; right; rw [← hs, e]; simp

lemma comp_of {G : Type*} [Group G] [Finite G] {N H : Subgroup G}
    (c : Nat.card N * Nat.card H = Nat.card G) (d : ∀ x ∈ N, x ∈ H → x = 1) :
    IsComplement' N H :=
  isComplement'_of_card_mul_and_disjoint c
    (disjoint_def.mpr fun {x} a b => d x a b)

lemma rot_mem (x : D) (h : x ∈ zpowers (r 1 : D)) : ∃ i, x = r i := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k, r_one_zpow k⟩

lemma d4_card : Nat.card D = 8 := DihedralGroup.nat_card

lemma card_rot : Nat.card (zpowers (r 1 : D)) = 4 := by
  rw [Nat.card_zpowers, orderOf_r_one]

lemma refl_comp (i : ZMod 4) : IsComplement' (zpowers (r 1 : D)) (zpowers (sr i)) := by
  have s2 : (sr i : D) ^ 2 = 1 := by rw [pow_two, sr_mul_self]
  have s1 : (sr i : D) ≠ 1 := by revert i; decide
  refine comp_of (by rw [card_rot, card_zpowers_two s2 s1, d4_card]) fun x hx hy => ?_
  rcases (mem_zpowers_two s2).mp hy with rfl | rfl
  · rfl
  · obtain ⟨k, hk⟩ := rot_mem _ hx
    cases hk

/-- grp.products.false-complement-passes-to-smaller-normal.witness -/
theorem complement_passes :
    let N : Subgroup D := zpowers (r 1)
    let M : Subgroup D := zpowers (r 2)
    N.Normal ∧ M.Normal ∧ M = center D ∧ M ≤ N ∧ IsComplement' N (zpowers (sr 0)) ∧
    (∀ H : Subgroup D, IsComplement' M H → Nat.card H = 4) ∧
    (∀ H : Subgroup D, Nat.card H = 4 →
      ((H : Set D) = {r 0, r 1, r 2, r 3} ∨ (H : Set D) = {r 0, r 2, sr 0, sr 2} ∨
        (H : Set D) = {r 0, r 2, sr 1, sr 3}) ∧ r 2 ∈ H) ∧
    (¬ ∃ H, IsComplement' M H) ∧
    (∀ x : D, (QuotientGroup.mk' (center D) x = QuotientGroup.mk' (center D) (r 1) ↔
      x = r 1 ∨ x = r 3)) ∧
    orderOf (QuotientGroup.mk' (center D) (r 1)) = 2 ∧
    orderOf (r 1 : D) = 4 ∧ orderOf (r 3 : D) = 4 ∧
    (¬ ∃ L : Subgroup N, IsComplement' (M.subgroupOf N) L) ∧
    (let N' : Subgroup (C4 × C2) := (MonoidHom.inl C4 C2).range
     let M' : Subgroup (C4 × C2) := zpowers (c4 ^ 2, 1)
     Nat.card (C4 × C2) = 8 ∧ Nat.card M' = 2 ∧ M' ≤ N' ∧ M'.Normal ∧
       (∃ H, IsComplement' N' H) ∧ ¬ ∃ H, IsComplement' M' H) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → ∀ N M : Subgroup G, N.Normal → N ≠ ⊤ →
      (∃ H, IsComplement' N H) → M.Normal → M ≤ N → ∃ H, IsComplement' M H) ∧
    (Nat.card C4 = 4 ∧ (∃ H : Subgroup C4, IsComplement' ⊤ H) ∧
      ¬ ∃ H, IsComplement' (zpowers (c4 ^ 2)) H) ∧
    (¬ ∀ (G : Type) [Group G] (N M : Subgroup G), N.Normal → (∃ H, IsComplement' N H) →
      M.Normal → M ≤ N → ∃ H, IsComplement' M H) := by
  intro N M
  have r22 : (r 2 : D) ^ 2 = 1 := by decide
  have r21 : (r 2 : D) ≠ 1 := by decide
  have Mc : M = center D := by
    ext x
    rw [mem_zpowers_two r22, mem_center_iff]
    revert x; decide
  have Mn : M.Normal := Mc ▸ inferInstance
  have MN : M ≤ N := by
    refine zpowers_le.mpr ?_
    have : (r 2 : D) = r 1 ^ 2 := by decide
    exact this ▸ pow_mem (mem_zpowers _) 2
  have Mcard : Nat.card M = 2 := card_zpowers_two r22 r21
  have Ncard : Nat.card N = 4 := card_rot
  have Nn : N.Normal := by
    have : N.index = 2 := by
      have := N.card_mul_index
      rw [Ncard, d4_card] at this
      omega
    exact normal_of_index_eq_two this
  have size : ∀ H : Subgroup D, IsComplement' M H → Nat.card H = 4 := by
    intro H hc
    have := hc.card_mul_card
    rw [Mcard, d4_card] at this
    omega
  have three : ∀ H : Subgroup D, Nat.card H = 4 →
      ((H : Set D) = {r 0, r 1, r 2, r 3} ∨ (H : Set D) = {r 0, r 2, sr 0, sr 2} ∨
        (H : Set D) = {r 0, r 2, sr 1, sr 3}) ∧ r 2 ∈ H := by
    intro H h
    have t := d4_order_four H h
    refine ⟨t, ?_⟩
    change r 2 ∈ (H : Set D)
    rcases t with e | e | e <;> rw [e] <;> simp
  have noM : ¬ ∃ H, IsComplement' M H := by
    rintro ⟨H, hc⟩
    have m : (r 2 : D) ∈ M ⊓ H := ⟨mem_zpowers _, (three H (size H hc)).2⟩
    rw [hc.disjoint.eq_bot, mem_bot] at m
    exact r21 m
  have coset : ∀ x : D, (QuotientGroup.mk' (center D) x = QuotientGroup.mk' (center D) (r 1) ↔
      x = r 1 ∨ x = r 3) := by
    intro x
    change (x : D ⧸ center D) = (r 1 : D) ↔ _
    rw [QuotientGroup.eq, ← Mc, mem_zpowers_two r22]
    revert x; decide
  have o2 : orderOf (QuotientGroup.mk' (center D) (r 1)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime
    · rw [← map_pow]
      change ((r 1 ^ 2 : D) : D ⧸ center D) = 1
      rw [QuotientGroup.eq_one_iff, ← Mc, mem_zpowers_two r22]
      decide
    · change ((r 1 : D) : D ⧸ center D) ≠ 1
      rw [Ne, QuotientGroup.eq_one_iff, ← Mc, mem_zpowers_two r22]
      decide
  have o3 : orderOf (r 3 : D) = 4 := by
    have : (r 3 : D) = (r 1)⁻¹ := by decide
    rw [this, orderOf_inv, orderOf_r_one]
  have noL : ¬ ∃ L : Subgroup N, IsComplement' (M.subgroupOf N) L := by
    rintro ⟨L, hc⟩
    have mc : Nat.card (M.subgroupOf N) = 2 :=
      (Nat.card_congr (subgroupOfEquivOfLe MN).toEquiv).trans Mcard
    have lc : Nat.card L = 2 := by
      have := hc.card_mul_card
      rw [mc, Ncard] at this
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := L) 2 (by rw [lc])
    have k2 : ((k : N) : D) ^ 2 = 1 := by
      have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
      exact_mod_cast congrArg (fun y : L => ((y : N) : D)) h
    have k1 : (k : N) ≠ 1 := by
      intro h
      have : k = 1 := Subtype.ext h
      rw [this, orderOf_one] at hk
      omega
    have km : (k : N) ∈ M.subgroupOf N := by
      rw [mem_subgroupOf, mem_zpowers_two r22]
      obtain ⟨i, hi⟩ := rot_mem _ (k : N).2
      have all : ∀ i : ZMod 4, (r i : D) ^ 2 = 1 → (r i : D) = 1 ∨ (r i : D) = r 2 := by decide
      rw [hi] at k2 ⊢
      exact all i k2
    have : (k : N) ∈ M.subgroupOf N ⊓ L := ⟨km, k.2⟩
    rw [hc.disjoint.eq_bot, mem_bot] at this
    exact k1 this
  have abel : (let N' : Subgroup (C4 × C2) := (MonoidHom.inl C4 C2).range
     let M' : Subgroup (C4 × C2) := zpowers (c4 ^ 2, 1)
     Nat.card (C4 × C2) = 8 ∧ Nat.card M' = 2 ∧ M' ≤ N' ∧ M'.Normal ∧
       (∃ H, IsComplement' N' H) ∧ ¬ ∃ H, IsComplement' M' H) := by
    intro N' M'
    have t2 : ((c4 ^ 2, 1) : C4 × C2) ^ 2 = 1 := by decide
    have t1 : ((c4 ^ 2, 1) : C4 × C2) ≠ 1 := by decide
    have c8 : Nat.card (C4 × C2) = 8 := by rw [Nat.card_eq_fintype_card]; rfl
    have m2 : Nat.card M' = 2 := card_zpowers_two t2 t1
    have le : M' ≤ N' := zpowers_le.mpr ⟨c4 ^ 2, rfl⟩
    have n4 : Nat.card N' = 4 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inl C4 C2)
        (fun a b h => congrArg Prod.fst h)).toEquiv, Nat.card_eq_fintype_card]; rfl
    refine ⟨c8, m2, le, inferInstance, ⟨(MonoidHom.inr C4 C2).range, ?_⟩, ?_⟩
    · have h2 : Nat.card (MonoidHom.inr C4 C2).range = 2 := by
        rw [← Nat.card_congr (MonoidHom.ofInjective (f := MonoidHom.inr C4 C2)
          (fun a b h => congrArg Prod.snd h)).toEquiv, Nat.card_eq_fintype_card]; rfl
      refine comp_of (by rw [n4, h2, c8]) ?_
      rintro _ ⟨a, rfl⟩ ⟨b, h⟩
      have : (1 : C4) = a := congrArg Prod.fst h
      rw [← this, map_one]
    · rintro ⟨H, hc⟩
      have h4 : Nat.card H = 4 := by
        have := hc.card_mul_card
        rw [m2, c8] at this
        omega
      have sq : ∀ x : C4 × C2, x ^ 2 = 1 ∨ x ^ 2 = (c4 ^ 2, 1) := by decide
      have inH : ∀ x ∈ H, x ^ 2 = 1 := by
        intro x hx
        rcases sq x with h | h
        · exact h
        · have : x ^ 2 ∈ M' ⊓ H := ⟨h ▸ mem_zpowers _, pow_mem hx 2⟩
          rwa [hc.disjoint.eq_bot, mem_bot] at this
      have om : {x : C4 × C2 | x ^ 2 = 1}.ncard = 4 := by
        rw [Set.ncard_eq_toFinset_card']; decide
      have eq : (H : Set (C4 × C2)) = {x | x ^ 2 = 1} := by
        refine Set.eq_of_subset_of_ncard_le (fun x hx => inH x hx) ?_
        rw [om, ← Nat.card_coe_set_eq]
        exact h4.ge
      have m : ((c4 ^ 2, 1) : C4 × C2) ∈ (H : Set (C4 × C2)) := eq ▸ t2
      have : ((c4 ^ 2, 1) : C4 × C2) ∈ M' ⊓ H := ⟨mem_zpowers _, m⟩
      rw [hc.disjoint.eq_bot, mem_bot] at this
      exact t1 this
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → ∀ N M : Subgroup G,
      N.Normal → N ≠ ⊤ → (∃ H, IsComplement' N H) → M.Normal → M ≤ N →
      ∃ H, IsComplement' M H := by
    intro G _ _ h8 N M _ ne hN _ le
    have i2 : 2 ≤ N.index := by
      have h0 : N.index ≠ 0 := index_ne_zero_of_finite
      have h1 : N.index ≠ 1 := fun h => ne (index_eq_one.mp h)
      omega
    have h3 : Nat.card N < 4 := by
      have := N.card_mul_index
      have := Nat.mul_le_mul_left (Nat.card N) i2
      omega
    have pos : 0 < Nat.card N := Nat.card_pos
    have dv := card_dvd_of_le le
    have cases : Nat.card M = 1 ∨ Nat.card M = Nat.card N := by
      have pm : 0 < Nat.card M := Nat.card_pos
      have l := Nat.le_of_dvd pos dv
      interval_cases hn : Nat.card N
      · omega
      · omega
      · interval_cases hm : Nat.card M <;> omega
    rcases cases with h | h
    · rw [card_eq_one.mp h]
      exact ⟨⊤, isComplement'_bot_top⟩
    · rw [eq_of_le_of_card_ge le h.ge]
      exact hN
  have c4part : Nat.card C4 = 4 ∧ (∃ H : Subgroup C4, IsComplement' ⊤ H) ∧
      ¬ ∃ H, IsComplement' (zpowers (c4 ^ 2)) H := by
    have c4c : Nat.card C4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
    have t2 : (c4 ^ 2) ^ 2 = 1 := by decide
    have t1 : c4 ^ 2 ≠ 1 := by decide
    refine ⟨c4c, ⟨⊥, isComplement'_top_bot⟩, ?_⟩
    rintro ⟨H, hc⟩
    have h2 : Nat.card H = 2 := by
      have := hc.card_mul_card
      rw [card_zpowers_two t2 t1, c4c] at this
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h2])
    have k2 : (k : C4) ^ 2 = 1 := by
      have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
      exact_mod_cast congrArg Subtype.val h
    have k1 : (k : C4) ≠ 1 := by
      intro h
      have : k = 1 := Subtype.ext h
      rw [this, orderOf_one] at hk
      omega
    have u : ∀ x : C4, x ^ 2 = 1 → x ≠ 1 → x = c4 ^ 2 := by decide
    have m : (k : C4) ∈ zpowers (c4 ^ 2) ⊓ H := ⟨(u _ k2 k1) ▸ mem_zpowers _, k.2⟩
    rw [hc.disjoint.eq_bot, mem_bot] at m
    exact k1 m
  refine ⟨Nn, Mn, Mc, MN, refl_comp 0, size, three, noM, coset, o2, orderOf_r_one, o3, noL, abel,
    small, c4part, fun h => noM (h D N M Nn ⟨_, refl_comp 0⟩ Mn MN)⟩

lemma swaps : ∀ x : S3, x ^ 2 = 1 → x ≠ 1 →
    x = Equiv.swap 0 1 ∨ x = Equiv.swap 0 2 ∨ x = Equiv.swap 1 2 := by decide

/-- grp.products.false-complemented-is-direct-factor.witness -/
theorem complemented_not_factor :
    let A : Subgroup S3 := alternatingGroup (Fin 3)
    A.Normal ∧ IsComplement' A (zpowers (Equiv.swap 0 1)) ∧
    (¬ ∃ B : Subgroup S3, B.Normal ∧ IsComplement' A B) ∧
    (∀ B : Subgroup S3, IsComplement' A B ↔
      B = zpowers (Equiv.swap 0 1) ∨ B = zpowers (Equiv.swap 0 2) ∨
        B = zpowers (Equiv.swap 1 2)) ∧
    [zpowers (Equiv.swap 0 1 : S3), zpowers (Equiv.swap 0 2), zpowers (Equiv.swap 1 2)].Nodup ∧
    (∀ B C : Subgroup S3, IsComplement' A B → IsComplement' A C →
      ∃ g : S3, B.map (MulAut.conj g).toMonoidHom = C) ∧
    (¬ ∃ f : S3 →* A, ∀ n : A, f n = n) ∧
    (∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], IsComplement' N H →
      ((∃ f : G →* N, ∀ (n : N) (h : H), f (n * h) = n) ↔
        ∀ n ∈ N, ∀ h ∈ H, h * n = n * h)) ∧
    (¬ ∀ (G : Type) [Group G] (N : Subgroup G), N.Normal → (∃ H, IsComplement' N H) →
      ∃ B : Subgroup G, B.Normal ∧ IsComplement' N B) := by
  intro A
  have An : A.Normal := inferInstanceAs (alternatingGroup (Fin 3)).Normal
  have c6 : Nat.card S3 = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have c3 : Nat.card A = 3 := by
    change Nat.card (alternatingGroup (Fin 3)) = 3
    rw [Nat.card_eq_fintype_card]; decide
  have inv : ∀ x : S3, x ^ 2 = 1 → x ≠ 1 → IsComplement' A (zpowers x) := by
    intro x x2 x1
    refine comp_of (by rw [c3, card_zpowers_two x2 x1, c6]) fun y hy hz => ?_
    rcases (mem_zpowers_two x2).mp hz with rfl | rfl
    · rfl
    · have h : ∀ y : S3, y ^ 2 = 1 → Equiv.Perm.sign y = 1 → y = 1 := by decide
      exact h y x2 (Equiv.Perm.mem_alternatingGroup.mp hy)
  have w01 : (Equiv.swap 0 1 : S3) ^ 2 = 1 ∧ (Equiv.swap 0 1 : S3) ≠ 1 := by decide
  have w02 : (Equiv.swap 0 2 : S3) ^ 2 = 1 ∧ (Equiv.swap 0 2 : S3) ≠ 1 := by decide
  have w12 : (Equiv.swap 1 2 : S3) ^ 2 = 1 ∧ (Equiv.swap 1 2 : S3) ≠ 1 := by decide
  have shape : ∀ B : Subgroup S3, IsComplement' A B →
      ∃ x : S3, x ^ 2 = 1 ∧ x ≠ 1 ∧ B = zpowers x := by
    intro B hc
    have b2 : Nat.card B = 2 := by
      have := hc.card_mul_card
      rw [c3, c6] at this
      omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := B) 2 (by rw [b2])
    have k2 : (k : S3) ^ 2 = 1 := by
      have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
      exact_mod_cast congrArg Subtype.val h
    have k1 : (k : S3) ≠ 1 := by
      intro h
      have : k = 1 := Subtype.ext h
      rw [this, orderOf_one] at hk
      omega
    refine ⟨k, k2, k1, (eq_of_le_of_card_ge (zpowers_le.mpr k.2) ?_).symm⟩
    rw [b2, card_zpowers_two k2 k1]
  have three : ∀ B : Subgroup S3, IsComplement' A B ↔
      B = zpowers (Equiv.swap 0 1) ∨ B = zpowers (Equiv.swap 0 2) ∨
        B = zpowers (Equiv.swap 1 2) := by
    intro B
    constructor
    · intro hc
      obtain ⟨x, x2, x1, rfl⟩ := shape B hc
      rcases swaps x x2 x1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact inv _ w01.1 w01.2
      · exact inv _ w02.1 w02.2
      · exact inv _ w12.1 w12.2
  have noN : ¬ ∃ B : Subgroup S3, B.Normal ∧ IsComplement' A B := by
    rintro ⟨B, hn, hc⟩
    obtain ⟨x, x2, x1, rfl⟩ := shape B hc
    have key : ∀ x : S3, x ^ 2 = 1 → x ≠ 1 → ∃ g : S3, g * x * g⁻¹ ≠ 1 ∧ g * x * g⁻¹ ≠ x := by
      decide
    obtain ⟨g, g1, gx⟩ := key x x2 x1
    rcases (mem_zpowers_two x2).mp (hn.conj_mem x (mem_zpowers x) g) with h | h
    · exact g1 h
    · exact gx h
  have ne : ∀ x y : S3, x ^ 2 = 1 → y ^ 2 = 1 → x ≠ 1 → x ≠ y → zpowers x ≠ zpowers y := by
    intro x y _ y2 x1 xy h
    have m : x ∈ zpowers y := h ▸ mem_zpowers x
    rcases (mem_zpowers_two y2).mp m with e | e
    · exact x1 e
    · exact xy e
  refine ⟨An, inv _ w01.1 w01.2, noN, three, ?_, ?_, ?_, ?_, fun h => noN (h S3 A An ⟨_, inv _ w01.1 w01.2⟩)⟩
  · have a := ne _ _ w01.1 w02.1 w01.2 (by decide : (Equiv.swap 0 1 : S3) ≠ Equiv.swap 0 2)
    have b := ne _ _ w01.1 w12.1 w01.2 (by decide : (Equiv.swap 0 1 : S3) ≠ Equiv.swap 1 2)
    have c := ne _ _ w02.1 w12.1 w02.2 (by decide : (Equiv.swap 0 2 : S3) ≠ Equiv.swap 1 2)
    simp [a, b, c]
  · intro B C hB hC
    obtain ⟨x, x2, x1, rfl⟩ := shape B hB
    obtain ⟨y, y2, y1, rfl⟩ := shape C hC
    have key : ∀ x y : S3, x ^ 2 = 1 → x ≠ 1 → y ^ 2 = 1 → y ≠ 1 → ∃ g : S3, g * x * g⁻¹ = y := by
      decide
    obtain ⟨g, hg⟩ := key x y x2 x1 y2 y1
    refine ⟨g, ?_⟩
    rw [MonoidHom.map_zpowers]
    exact congrArg zpowers hg
  · rintro ⟨f, hf⟩
    have triv : ∀ x : S3, x ^ 2 = 1 → f x = 1 := by
      intro x x2
      have a : f x ^ 2 = 1 := by rw [← map_pow, x2, map_one]
      have b : f x ^ 3 = 1 := by
        have p := pow_card_eq_one' (x := f x)
        rwa [c3] at p
      rw [pow_succ, a, one_mul] at b
      exact b
    have m : (Equiv.swap 0 1 * Equiv.swap 1 2 : S3) ∈ A := by
      change _ ∈ alternatingGroup (Fin 3)
      rw [Equiv.Perm.mem_alternatingGroup]; decide
    have h := hf ⟨_, m⟩
    rw [map_mul, triv _ w01.1, triv _ w12.1, mul_one] at h
    exact absurd (congrArg Subtype.val h) (by decide : ¬ ((1 : S3) = Equiv.swap 0 1 * Equiv.swap 1 2))
  · intro G _ N H _ hc
    constructor
    · rintro ⟨f, hf⟩ n hn h hh
      have fh : f h = 1 := by
        have := hf 1 ⟨h, hh⟩
        rwa [OneMemClass.coe_one, one_mul] at this
      have fn : f n = ⟨n, hn⟩ := by
        have := hf ⟨n, hn⟩ 1
        rwa [OneMemClass.coe_one, mul_one] at this
      have c : h * n * h⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn h
      have fc : f (h * n * h⁻¹) = ⟨_, c⟩ := by
        have := hf ⟨_, c⟩ 1
        rwa [OneMemClass.coe_one, mul_one] at this
      rw [map_mul, map_mul, map_inv, fh, one_mul, inv_one, mul_one, fn] at fc
      exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val fc).symm
    · intro comm
      let e : N × H ≃ G := Equiv.ofBijective (fun p => (p.1 : G) * p.2) hc
      have es : ∀ p : N × H, e.symm ((p.1 : G) * p.2) = p := fun p => e.symm_apply_apply p
      refine ⟨MonoidHom.mk' (fun g => (e.symm g).1) fun x y => ?_, fun n h => ?_⟩
      · obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
        obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective y
        have prod : e (a, b) * e (c, d) = ((a * c : N) : G) * (b * d : H) := by
          change ((a : G) * b) * ((c : G) * d) = (a * c) * (b * d)
          rw [mul_assoc, ← mul_assoc (b : G), comm c c.2 b b.2]
          simp only [mul_assoc]
        rw [prod, es (a * c, b * d), e.symm_apply_apply, e.symm_apply_apply]
      · change (e.symm ((n : G) * h)).1 = n
        rw [es (n, h)]

lemma v_normal (N : Subgroup V) : N.Normal := inferInstance

/-- grp.products.false-complements-conjugate.witness -/
theorem complements_conjugate :
    let a : V := (g2, 1)
    let b : V := (1, g2)
    (zpowers a).Normal ∧ IsComplement' (zpowers a) (zpowers b) ∧
    IsComplement' (zpowers a) (zpowers (a * b)) ∧ zpowers b ≠ zpowers (a * b) ∧
    (¬ ∃ g : V, (zpowers b).map (MulAut.conj g).toMonoidHom = zpowers (a * b)) ∧
    (¬ ∀ (G : Type) [Group G] [Finite G] (N H K : Subgroup G), N.Normal → IsComplement' N H →
      IsComplement' N K → ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ N : Subgroup G, N.Normal →
      (N = ⊥ ∨ N = ⊤) ∧ ∀ H K : Subgroup G, IsComplement' N H → IsComplement' N K → H = K) ∧
    (∀ H : Subgroup D, IsComplement' (zpowers (r 1 : D)) H ↔ ∃ i : ZMod 4, H = zpowers (sr i)) ∧
    Function.Injective (fun i : ZMod 4 => zpowers (sr i : D)) ∧
    (∀ i k : ZMod 4, ((∃ g : D, (zpowers (sr i : D)).map (MulAut.conj g).toMonoidHom
      = zpowers (sr k)) ↔ ∃ t : ZMod 4, k = i + 2 * t)) ∧
    Nat.card {d : zpowers b → zpowers a // ∀ h k, (d (h * k) : V)
      = d h * ((h : V) * d k * (h : V)⁻¹)} = 2 ∧
    (∀ n ∈ zpowers a, ∀ h ∈ zpowers b, n * h * n⁻¹ * h⁻¹ = 1) ∧
    (∃ d : zpowers b → zpowers a, (∀ h k, (d (h * k) : V) = d h * ((h : V) * d k * (h : V)⁻¹)) ∧
      (d ⟨b, mem_zpowers b⟩ : V) = a ∧
      (zpowers (a * b) : Set V) = Set.range fun h => (d h : V) * h) ∧
    (∀ (G : Type) [Group G] (n h dh : G), dh * h = n * h * n⁻¹ → dh = n * h * n⁻¹ * h⁻¹) := by
  intro a b
  have a2 : a ^ 2 = 1 := by decide
  have b2 : b ^ 2 = 1 := by decide
  have ab2 : (a * b) ^ 2 = 1 := by decide
  have a1 : a ≠ 1 := by decide
  have b1 : b ≠ 1 := by decide
  have ab1 : a * b ≠ 1 := by decide
  have v4 : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have comp : ∀ x : V, x ^ 2 = 1 → x ≠ 1 → x ≠ a → IsComplement' (zpowers a) (zpowers x) := by
    intro x x2 x1 xa
    refine comp_of (by rw [card_zpowers_two a2 a1, card_zpowers_two x2 x1, v4]) fun y hy hz => ?_
    rcases (mem_zpowers_two a2).mp hy with rfl | rfl
    · rfl
    · rcases (mem_zpowers_two x2).mp hz with h | h
      · exact h
      · exact absurd h.symm xa
  have diff : zpowers b ≠ zpowers (a * b) := by
    intro h
    have m : b ∈ zpowers (a * b) := h ▸ mem_zpowers b
    rcases (mem_zpowers_two ab2).mp m with e | e
    · exact b1 e
    · exact absurd e (by decide)
  have conj : ∀ (g : V) (H : Subgroup V), H.map (MulAut.conj g).toMonoidHom = H := by
    intro g H
    have h : (MulAut.conj g).toMonoidHom = MonoidHom.id V :=
      MonoidHom.ext fun x => by
        change g * x * g⁻¹ = x
        rw [mul_comm g, mul_inv_cancel_right]
    rw [h, map_id]
  have nc : ¬ ∃ g : V, (zpowers b).map (MulAut.conj g).toMonoidHom = zpowers (a * b) := by
    rintro ⟨g, h⟩
    rw [conj] at h
    exact diff h
  have cb := comp b b2 b1 (by decide)
  have cab := comp (a * b) ab2 ab1 (by decide)
  have d4c : ∀ H : Subgroup D, IsComplement' (zpowers (r 1 : D)) H ↔
      ∃ i : ZMod 4, H = zpowers (sr i) := by
    intro H
    constructor
    · intro hc
      have h2 : Nat.card H = 2 := by
        have := hc.card_mul_card
        rw [card_rot, d4_card] at this
        omega
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [h2])
      have k2 : (k : D) ^ 2 = 1 := by
        have h : k ^ 2 = 1 := by rw [← hk]; exact pow_orderOf_eq_one k
        exact_mod_cast congrArg Subtype.val h
      have k1 : (k : D) ≠ 1 := by
        intro h
        have : k = 1 := Subtype.ext h
        rw [this, orderOf_one] at hk
        omega
      have eq : zpowers (k : D) = H := by
        refine eq_of_le_of_card_ge (zpowers_le.mpr k.2) ?_
        rw [h2, card_zpowers_two k2 k1]
      cases hx : (k : D) with
      | r i =>
        have m : (r i : D) ∈ zpowers (r 1 : D) ⊓ H := by
          refine ⟨?_, hx ▸ k.2⟩
          have h := pow_mem (mem_zpowers (r 1 : D)) i.val
          rwa [r_one_pow, ZMod.natCast_zmod_val] at h
        rw [hc.disjoint.eq_bot, mem_bot] at m
        exact absurd (hx.trans m) k1
      | sr i => exact ⟨i, by rw [← eq, hx]⟩
    · rintro ⟨i, rfl⟩
      exact refl_comp i
  have classes : ∀ i k : ZMod 4, ((∃ g : D, (zpowers (sr i : D)).map (MulAut.conj g).toMonoidHom
      = zpowers (sr k)) ↔ ∃ t : ZMod 4, k = i + 2 * t) := by
    intro i k
    have key : ∀ i k : ZMod 4, (∃ g : D, g * sr i * g⁻¹ = sr k) ↔ ∃ t : ZMod 4, k = i + 2 * t := by
      decide
    have s2 : ∀ k : ZMod 4, (sr k : D) ^ 2 = 1 := fun k => by rw [pow_two, sr_mul_self]
    have ne : ∀ (g : D) (i : ZMod 4), g * sr i * g⁻¹ ≠ 1 := by decide
    rw [← key]
    refine exists_congr fun g => ?_
    rw [MonoidHom.map_zpowers]
    change zpowers (g * sr i * g⁻¹) = _ ↔ _
    constructor
    · intro h
      have m : g * sr i * g⁻¹ ∈ zpowers (sr k : D) := h ▸ mem_zpowers _
      exact ((mem_zpowers_two (s2 k)).mp m).resolve_left (ne g i)
    · exact fun h => congrArg zpowers h
  have small : ∀ (G : Type) [Group G] [Finite G], Nat.card G ≤ 3 → ∀ N : Subgroup G, N.Normal →
      (N = ⊥ ∨ N = ⊤) ∧ ∀ H K : Subgroup G, IsComplement' N H → IsComplement' N K → H = K := by
    intro G _ _ h3 N _
    have ends : N = ⊥ ∨ N = ⊤ := by
      have pos : 0 < Nat.card G := Nat.card_pos
      have dv := N.card_subgroup_dvd_card
      have npos : 0 < Nat.card N := Nat.card_pos
      have l := Nat.le_of_dvd pos dv
      have : Nat.card N = 1 ∨ Nat.card N = Nat.card G := by
        interval_cases hg : Nat.card G
        · omega
        · omega
        · interval_cases hn : Nat.card N <;> omega
      rcases this with h | h
      · exact Or.inl (card_eq_one.mp h)
      · exact Or.inr (N.card_eq_iff_eq_top.mp h)
    refine ⟨ends, fun H K hH hK => ?_⟩
    rcases ends with rfl | rfl
    · rw [isComplement'_bot_left.mp hH, isComplement'_bot_left.mp hK]
    · rw [isComplement'_top_left.mp hH, isComplement'_top_left.mp hK]
  have crossed : ∀ d : zpowers b → zpowers a,
      (∀ h k, (d (h * k) : V) = d h * ((h : V) * d k * (h : V)⁻¹)) ↔
      ∀ h k, (d (h * k) : V) = d h * d k := by
    intro d
    have e : ∀ x y : V, x * y * x⁻¹ = y := fun x y => by rw [mul_comm x, mul_inv_cancel_right]
    simp only [e]
  have bm : ∀ h : zpowers b, h = 1 ∨ h = ⟨b, mem_zpowers b⟩ := by
    intro h
    rcases (mem_zpowers_two b2).mp h.2 with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  have bb : (⟨b, mem_zpowers b⟩ : zpowers b) * ⟨b, mem_zpowers b⟩ = 1 :=
    Subtype.ext ((pow_two b).symm.trans b2)
  have bne : (⟨b, mem_zpowers b⟩ : zpowers b) ≠ 1 := fun h => b1 (congrArg Subtype.val h)
  classical
  have mk : ∀ y : zpowers a, ∃ d : zpowers b → zpowers a,
      (∀ h k, (d (h * k) : V) = d h * ((h : V) * d k * (h : V)⁻¹)) ∧
      d 1 = 1 ∧ d ⟨b, mem_zpowers b⟩ = y := by
    intro y
    have y2 : (y : V) * y = 1 := by
      rcases (mem_zpowers_two a2).mp y.2 with e | e <;> rw [e]
      · exact one_mul 1
      · rw [← pow_two, a2]
    let d : zpowers b → zpowers a := fun h => if h = 1 then 1 else y
    refine ⟨d, (crossed d).mpr fun h k => ?_, if_pos rfl, if_neg bne⟩
    simp only [d]
    rcases bm h with rfl | rfl <;> rcases bm k with rfl | rfl <;>
      simp only [bb, one_mul, mul_one, if_true, if_neg bne, OneMemClass.coe_one, y2]
  have count : Nat.card {d : zpowers b → zpowers a // ∀ h k, (d (h * k) : V)
      = d h * ((h : V) * d k * (h : V)⁻¹)} = 2 := by
    refine (Nat.card_congr (Equiv.ofBijective (fun d => d.1 ⟨b, mem_zpowers b⟩) ⟨?_, ?_⟩)).trans
      (card_zpowers_two a2 a1)
    · rintro ⟨d, hd⟩ ⟨e, he⟩ h
      have one : ∀ f : zpowers b → zpowers a,
          (∀ h k, (f (h * k) : V) = f h * ((h : V) * f k * (h : V)⁻¹)) → f 1 = 1 := by
        intro f hf
        have := (crossed f).mp hf 1 1
        rw [one_mul] at this
        exact Subtype.ext (left_eq_mul.mp this)
      refine Subtype.ext (funext fun x => ?_)
      rcases bm x with rfl | rfl
      · exact (one d hd).trans (one e he).symm
      · exact h
    · intro y
      obtain ⟨d, hd, _, h⟩ := mk y
      exact ⟨⟨d, hd⟩, h⟩
  have four : Function.Injective (fun i : ZMod 4 => zpowers (sr i : D)) := by
    intro i k h
    have m : (sr i : D) ∈ zpowers (sr k : D) := by
      change zpowers (sr i : D) = zpowers (sr k) at h
      exact h ▸ mem_zpowers _
    rcases (mem_zpowers_two (by rw [pow_two, sr_mul_self])).mp m with e | e
    · have ne1 : ∀ i : ZMod 4, (sr i : D) ≠ 1 := by decide
      exact absurd e (ne1 i)
    · exact sr.inj e
  refine ⟨v_normal _, cb, cab, diff, nc, ?_, small, d4c, four, classes, count, ?_, ?_, ?_⟩
  · intro h
    exact nc (h V _ _ _ (v_normal _) cb cab)
  · intro n _ h _
    rw [mul_comm n, mul_inv_cancel_right, mul_inv_cancel]
  · obtain ⟨d, hd, d1, db⟩ := mk ⟨a, mem_zpowers a⟩
    refine ⟨d, hd, congrArg Subtype.val db, ?_⟩
    ext x
    rw [SetLike.mem_coe, mem_zpowers_two ab2]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by simp [d1]⟩
      · exact ⟨⟨b, mem_zpowers b⟩, by simp [db]⟩
    · rintro ⟨h, rfl⟩
      rcases bm h with rfl | rfl
      · left; simp [d1]
      · right; simp [db]
  · intro G _ n h dh e
    rw [← e, mul_inv_cancel_right]

/-! ## Semidirect products with an infinite cyclic acting group -/

/-- Multiplication by a unit, as an automorphism of the cyclic group of order `n`. -/
def mu (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
      invFun := fun x => Multiplicative.ofAdd (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun x => by simp [← mul_assoc]
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd (((1 : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x) = x
    simp
  map_mul' u v := MulEquiv.ext fun x => by
    change Multiplicative.ofAdd (((u * v : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x)
      = Multiplicative.ofAdd ((u : ZMod n) * ((v : ZMod n) * Multiplicative.toAdd x))
    rw [Units.val_mul, mul_assoc]

lemma mu_apply (n : ℕ) (u : (ZMod n)ˣ) (x : ZMod n) :
    mu n u (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((u : ZMod n) * x) := rfl

lemma mu_injective (n : ℕ) : Function.Injective (mu n) := by
  intro u v h
  have := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod n))
  rw [mu_apply, mu_apply, mul_one, mul_one] at this
  exact Units.ext (Multiplicative.ofAdd.injective this)

/-- The action of `ℤ` whose generator multiplies by `u`. -/
def act (n : ℕ) (u : (ZMod n)ˣ) : Multiplicative ℤ →* MulAut (Multiplicative (ZMod n)) :=
  zpowersHom _ (mu n u)

lemma act_apply (n : ℕ) (u : (ZMod n)ˣ) (k : Multiplicative ℤ) :
    act n u k = mu n (u ^ Multiplicative.toAdd k) := by
  rw [act, zpowersHom_apply, map_zpow]

lemma act_range (n : ℕ) (u : (ZMod n)ˣ) : (act n u).range = (zpowers u).map (mu n) := by
  rw [MonoidHom.map_zpowers]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨Multiplicative.toAdd k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, rfl⟩

lemma finite_order_iff {n : ℕ} [NeZero n] (u : (ZMod n)ˣ)
    (x : Multiplicative (ZMod n) ⋊[act n u] Multiplicative ℤ) : IsOfFinOrder x ↔ x.right = 1 := by
  constructor
  · intro h
    have h' := SemidirectProduct.rightHom.isOfFinOrder h
    change IsOfFinOrder x.right at h'
    obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.mp h'
    have e' : m • Multiplicative.toAdd x.right = 0 := congrArg Multiplicative.toAdd e
    rcases smul_eq_zero.mp e' with h0 | h0
    · omega
    · exact h0
  · intro h
    have : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl h
    rw [this]
    exact SemidirectProduct.inl.isOfFinOrder (isOfFinOrder_of_finite _)

lemma not_iso (n : ℕ) [NeZero n] (a b : (ZMod n)ˣ) (ab : a ≠ b) (ab' : a ≠ b⁻¹) :
    ¬ Nonempty (Multiplicative (ZMod n) ⋊[act n a] Multiplicative ℤ ≃*
      Multiplicative (ZMod n) ⋊[act n b] Multiplicative ℤ) := by
  rintro ⟨θ⟩
  have fin : ∀ x, x.right = 1 → (θ x).right = 1 := fun x hx =>
    (finite_order_iff b _).mp
      (θ.toMonoidHom.isOfFinOrder ((finite_order_iff a x).mpr hx))
  have fin' : ∀ y, y.right = 1 → (θ.symm y).right = 1 := fun y hy =>
    (finite_order_iff a _).mp
      (θ.symm.toMonoidHom.isOfFinOrder ((finite_order_iff b y).mpr hy))
  let α : Multiplicative (ZMod n) → Multiplicative (ZMod n) :=
    fun m => (θ (SemidirectProduct.inl m)).left
  have hα : ∀ m, θ (SemidirectProduct.inl m) = SemidirectProduct.inl (α m) :=
    fun m => SemidirectProduct.ext rfl (fin _ rfl)
  have αmul : ∀ x y, α (x * y) = α x * α y := by
    intro x y
    apply SemidirectProduct.inl_injective (φ := act n b)
    rw [map_mul, ← hα, ← hα, ← hα, map_mul, map_mul]
  have αinj : Function.Injective α := by
    intro x y h
    apply SemidirectProduct.inl_injective (φ := act n a)
    apply θ.injective
    rw [hα, hα, h]
  set g : Multiplicative ℤ := Multiplicative.ofAdd 1 with hg
  set y := θ (SemidirectProduct.inr g) with hy
  have right : ∀ x, (θ x).right = y.right ^ Multiplicative.toAdd x.right := by
    intro x
    have zg : g ^ Multiplicative.toAdd x.right = x.right := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_zpow, hg, toAdd_ofAdd, smul_eq_mul, mul_one]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
    rw [map_mul, SemidirectProduct.mul_right, fin (SemidirectProduct.inl x.left) rfl, one_mul]
    conv_lhs => rw [← zg]
    rw [map_zpow, map_zpow]
    exact map_zpow (SemidirectProduct.rightHom (φ := act n b)) _ _
  have unit : Multiplicative.toAdd y.right = 1 ∨ Multiplicative.toAdd y.right = -1 := by
    obtain ⟨x, hx⟩ := θ.surjective (SemidirectProduct.inr g)
    have h := right x
    rw [hx, SemidirectProduct.right_inr] at h
    have h' := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow, hg, toAdd_ofAdd, smul_eq_mul] at h'
    exact Int.eq_one_or_neg_one_of_mul_eq_one' h'.symm |>.imp And.right And.right
  have conj : ∀ m, act n b y.right (α m) = α (act n a g m) := by
    intro m
    apply SemidirectProduct.inl_injective (φ := act n b)
    have h1 : θ (SemidirectProduct.inl (act n a g m))
        = y * SemidirectProduct.inl (α m) * y⁻¹ := by
      rw [SemidirectProduct.inl_aut, map_mul, map_mul, map_inv, map_inv, ← hy, hα]
    rw [← hα, h1]
    refine SemidirectProduct.ext ?_ (by simp)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one, ← MulAut.mul_apply,
      ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
    rw [mul_comm y.left, mul_inv_cancel_right]
  set t : ZMod n := Multiplicative.toAdd (α (Multiplicative.ofAdd 1)) with ht
  have linear : ∀ x : ZMod n, α (Multiplicative.ofAdd x) = Multiplicative.ofAdd (x * t) := by
    intro x
    let f : Multiplicative (ZMod n) →* Multiplicative (ZMod n) := MonoidHom.mk' α αmul
    have h : Multiplicative.ofAdd x = Multiplicative.ofAdd (1 : ZMod n) ^ x.val := by
      apply Multiplicative.toAdd.injective
      simp
    change f _ = _
    rw [h, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_zmod_val]
    rfl
  have key : b ^ Multiplicative.toAdd y.right = a := by
    have h := conj (Multiplicative.ofAdd 1)
    have ga : act n a g = mu n a := by rw [act_apply, hg, toAdd_ofAdd, zpow_one]
    rw [ga, act_apply, mu_apply, mul_one, linear, linear, mu_apply, one_mul] at h
    have h' := Multiplicative.ofAdd.injective h
    set c : (ZMod n)ˣ := b ^ Multiplicative.toAdd y.right
    have z : ((c : ZMod n) - a) * t = 0 := by rw [sub_mul, h', sub_self]
    have : α (Multiplicative.ofAdd ((c : ZMod n) - a)) = α 1 := by
      rw [linear, z]
      exact (map_one (MonoidHom.mk' α αmul)).symm
    have := αinj this
    exact Units.ext (sub_eq_zero.mp (ofAdd_eq_one.mp this))
  rcases unit with h | h
  · rw [h, zpow_one] at key
    exact ab key.symm
  · rw [h, zpow_neg_one] at key
    exact ab' key.symm

lemma gen_pairs {G : Type*} [Group G] (a : G) (pos : 0 < orderOf a) :
    (∃ b c : G, zpowers b = zpowers a ∧ zpowers c = zpowers a ∧ c ≠ b ∧ c ≠ b⁻¹) ↔
      orderOf a = 5 ∨ 7 ≤ orderOf a := by
  classical
  have fa : IsOfFinOrder a := orderOf_pos_iff.mp pos
  constructor
  · rintro ⟨b, c, hb, hc, h1, h2⟩
    by_contra h
    have get : ∀ x : G, zpowers x = zpowers a →
        ∃ i, i < orderOf a ∧ Nat.Coprime i (orderOf a) ∧ a ^ i = x := by
      intro x hx
      have m : x ∈ zpowers a := hx ▸ mem_zpowers x
      obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (fa.mem_zpowers_iff_mem_range_orderOf.mp m)
      refine ⟨i, Finset.mem_range.mp hi, ?_, e⟩
      have o : orderOf x = orderOf a := by rw [← Nat.card_zpowers, hx, Nat.card_zpowers]
      rw [← e, fa.orderOf_pow] at o
      have g := Nat.div_eq_self.mp o
      rcases g with g | g
      · omega
      · rw [Nat.coprime_comm]; exact g
    obtain ⟨i, il, ic, rfl⟩ := get b hb
    obtain ⟨k, kl, kc, rfl⟩ := get c hc
    have small : k = i ∨ k + i = orderOf a := by
      have : orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 4 ∨ orderOf a = 6 := by
        omega
      rcases this with d | d | d | d | d <;> rw [d] at il kl ic kc ⊢ <;>
        interval_cases i <;> interval_cases k <;> revert ic kc <;> decide
    rcases small with e | e
    · exact h1 (by rw [e])
    · apply h2
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, e, pow_orderOf_eq_one]
  · intro h
    set d := orderOf a with hd
    have : ∃ m, 1 < m ∧ m < d - 1 ∧ Nat.Coprime m d := by
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | odd
      · rcases Nat.even_or_odd k with ⟨l, hl⟩ | ⟨l, hl⟩
        · refine ⟨k - 1, by omega, by omega, ?_⟩
          have e : d = (k - 1) * 2 + 2 := by omega
          rw [e, Nat.coprime_mul_left_add_right, Nat.coprime_two_right]
          exact ⟨l - 1, by omega⟩
        · refine ⟨k - 2, by omega, by omega, ?_⟩
          have e : d = (k - 2) * 2 + 4 := by omega
          rw [e, Nat.coprime_mul_left_add_right, show 4 = 2 ^ 2 by rfl,
            Nat.coprime_pow_right_iff (by omega), Nat.coprime_two_right]
          exact ⟨l - 1, by omega⟩
      · exact ⟨2, by omega, by omega, Nat.coprime_two_left.mpr odd⟩
    obtain ⟨m, m1, m2, mc⟩ := this
    have zp : zpowers (a ^ m) = zpowers a := by
      refine le_antisymm (zpowers_le.mpr (pow_mem (mem_zpowers a) m)) (zpowers_le.mpr ?_)
      obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := a) (n := m) mc
      have p := pow_mem (mem_zpowers (a ^ m)) j
      rwa [hj] at p
    refine ⟨a, a ^ m, rfl, zp, fun e => ?_, fun e => ?_⟩
    · have : a ^ m = a ^ 1 := by rw [pow_one, e]
      have := pow_injOn_Iio_orderOf (x := a) (by rw [Set.mem_Iio, ← hd]; omega)
        (by rw [Set.mem_Iio, ← hd]; omega) this
      omega
    · have : a ^ (m + 1) = 1 := by rw [pow_succ, e, inv_mul_cancel]
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)
      omega

local notation "N11" => Multiplicative (ZMod 11)

/-- grp.products.false-conjugate-images-infinite-cyclic.witness -/
theorem conjugate_images :
    let u4 : (ZMod 11)ˣ := ⟨4, 3, by decide, by decide⟩
    let u5 : (ZMod 11)ˣ := ⟨5, 9, by decide, by decide⟩
    ((4 : ZMod 11) ^ 1 = 4 ∧ (4 : ZMod 11) ^ 2 = 5 ∧ (4 : ZMod 11) ^ 3 = 9 ∧
      (4 : ZMod 11) ^ 4 = 3 ∧ (4 : ZMod 11) ^ 5 = 1) ∧
    orderOf u4 = 5 ∧ u5 = u4 ^ 2 ∧ zpowers u4 = zpowers u5 ∧
    (zpowers u4 : Set (ZMod 11)ˣ) = {x : (ZMod 11)ˣ | (x : ZMod 11) ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11))} ∧
    (∀ x : ZMod 11, act 11 u4 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x)
      = Multiplicative.ofAdd (4 * x)) ∧
    (∀ x : ZMod 11, act 11 u5 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x)
      = Multiplicative.ofAdd (5 * x)) ∧
    (act 11 u4).range = (act 11 u5).range ∧
    (¬ Nonempty (N11 ⋊[act 11 u4] Multiplicative ℤ ≃* N11 ⋊[act 11 u5] Multiplicative ℤ)) ∧
    (∀ k : ℤ, u5 ^ k = u4 ↔ (5 : ℤ) ∣ k - 3) ∧
    (∀ e : Multiplicative ℤ ≃* Multiplicative ℤ,
      Multiplicative.toAdd (e (Multiplicative.ofAdd 1)) = 1 ∨
        Multiplicative.toAdd (e (Multiplicative.ofAdd 1)) = -1) ∧
    (¬ (5 : ℤ) ∣ 1 - 3) ∧ (¬ (5 : ℤ) ∣ -1 - 3) ∧
    (∀ (n : ℕ) [NeZero n] (a b : (ZMod n)ˣ), zpowers a = zpowers b → a ≠ b → a ≠ b⁻¹ →
      (act n a).range = (act n b).range ∧
      ¬ Nonempty (Multiplicative (ZMod n) ⋊[act n a] Multiplicative ℤ ≃*
        Multiplicative (ZMod n) ⋊[act n b] Multiplicative ℤ)) ∧
    (∀ (G : Type) [Group G] (a : G), 0 < orderOf a →
      ((∃ b c : G, zpowers b = zpowers a ∧ zpowers c = zpowers a ∧ c ≠ b ∧ c ≠ b⁻¹) ↔
        orderOf a = 5 ∨ 7 ≤ orderOf a)) ∧
    (¬ ∀ (N H : Type) [Group N] [Group H] [Finite N] [IsCyclic H] (φ ψ : H →* MulAut N),
      φ.range = ψ.range → Nonempty (N ⋊[φ] H ≃* N ⋊[ψ] H)) := by
  intro u4 u5
  have pows : (4 : ZMod 11) ^ 1 = 4 ∧ (4 : ZMod 11) ^ 2 = 5 ∧ (4 : ZMod 11) ^ 3 = 9 ∧
      (4 : ZMod 11) ^ 4 = 3 ∧ (4 : ZMod 11) ^ 5 = 1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have o4 : orderOf u4 = 5 := orderOf_eq_prime (Units.ext (by decide)) (fun h => by
    exact absurd (congrArg Units.val h) (by decide))
  have o5 : orderOf u5 = 5 := orderOf_eq_prime (Units.ext (by decide)) (fun h => by
    exact absurd (congrArg Units.val h) (by decide))
  have e54 : u5 = u4 ^ 2 := Units.ext (by decide)
  have e45 : u5 ^ 3 = u4 := Units.ext (by decide)
  have zp : zpowers u4 = zpowers u5 := by
    refine le_antisymm (zpowers_le.mpr ?_) (zpowers_le.mpr ?_)
    · exact e45 ▸ pow_mem (mem_zpowers _) 3
    · exact e54 ▸ pow_mem (mem_zpowers _) 2
  have set4 : (zpowers u4 : Set (ZMod 11)ˣ)
      = {x : (ZMod 11)ˣ | (x : ZMod 11) ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11))} := by
    ext x
    have fa : IsOfFinOrder u4 := orderOf_pos_iff.mp (by omega)
    rw [SetLike.mem_coe, fa.mem_zpowers_iff_mem_range_orderOf, o4, Finset.mem_image]
    have h : ∀ y : ZMod 11, y ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)) ↔
        ∃ i ∈ Finset.range 5, (4 : ZMod 11) ^ i = y := by decide
    change _ ↔ (x : ZMod 11) ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11))
    rw [h]
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [Units.ext_iff, Units.val_pow_eq_pow_val]
  have range : (act 11 u4).range = (act 11 u5).range := by rw [act_range, act_range, zp]
  have ne : u4 ≠ u5 := fun h => absurd (congrArg Units.val h) (by decide)
  have ne' : u4 ≠ u5⁻¹ := fun h => absurd (congrArg Units.val h) (by decide)
  have niso := not_iso 11 u4 u5 ne ne'
  have gen : ∀ (n : ℕ) (u : (ZMod n)ˣ) (x : ZMod n),
      act n u (Multiplicative.ofAdd 1) (Multiplicative.ofAdd x)
        = Multiplicative.ofAdd ((u : ZMod n) * x) := by
    intro n u x
    rw [act_apply, toAdd_ofAdd, zpow_one, mu_apply]
  refine ⟨pows, o4, e54, zp, set4, gen 11 u4, gen 11 u5, range, niso, ?_, ?_, by omega, by omega,
    ?_, fun G _ a h => gen_pairs a h, ?_⟩
  · intro k
    have : u5 ^ k = u4 ↔ u5 ^ k = u5 ^ (3 : ℤ) := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, e45]
    rw [this, zpow_eq_zpow_iff_modEq, o5, Int.modEq_comm, Int.modEq_iff_dvd]
    rfl
  · intro e
    rcases Int.addEquiv_eq_refl_or_neg (MulEquiv.toAdditive e) with h | h
    · left
      exact DFunLike.congr_fun h (1 : ℤ)
    · right
      exact DFunLike.congr_fun h (1 : ℤ)
  · intro n _ a b h ab ab'
    exact ⟨by rw [act_range, act_range, h], not_iso n a b ab ab'⟩
  · intro claim
    exact niso (claim N11 (Multiplicative ℤ) (act 11 u4) (act 11 u5) range)

/-! ## The Chinese remainder theorem without coprimality -/

/-- grp.products.false-crt-without-coprime.witness -/
theorem crt :
    (∀ x : ZMod 2 × ZMod 2, x + x = 0) ∧ (∀ x : ZMod 2 × ZMod 2, addOrderOf x ≠ 4) ∧
    addOrderOf (1 : ZMod 4) = 4 ∧ (¬ Nonempty (ZMod 2 × ZMod 2 ≃+ ZMod 4)) ∧
    (¬ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → Nonempty (ZMod m × ZMod n ≃+ ZMod (m * n))) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ¬ Nonempty (ZMod m × ZMod n ≃+ ZMod (m * n)) →
      1 < Nat.gcd m n ∧ 2 ≤ m ∧ 2 ≤ n ∧ 4 ≤ m * n) ∧
    (∀ m n : ℕ, m * n = 4 → 1 < Nat.gcd m n → m = 2 ∧ n = 2) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      let θ := (ZMod.castHom (dvd_mul_right m n) (ZMod m)).prod
        (ZMod.castHom (dvd_mul_left n m) (ZMod n))
      Nat.card (ZMod (m * n)) = Nat.card (ZMod m × ZMod n) ∧
      θ.toAddMonoidHom.ker = AddSubgroup.zmultiples (Nat.lcm m n : ZMod (m * n)) ∧
      Nat.card θ.toAddMonoidHom.ker = Nat.gcd m n ∧ m * n / Nat.lcm m n = Nat.gcd m n) ∧
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).prod (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)) 2
      = (0, 0) ∧
    addOrderOf ((1, 1) : ZMod 2 × ZMod 2) = 2 ∧ Nat.lcm 2 2 = 2 := by
  have dbl : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
  have no4 : ∀ x : ZMod 2 × ZMod 2, addOrderOf x ≠ 4 := by
    intro x h
    have d : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul, dbl])
    rw [h] at d
    omega
  have one : addOrderOf (1 : ZMod 4) = 4 := ZMod.addOrderOf_one 4
  have niso : ¬ Nonempty (ZMod 2 × ZMod 2 ≃+ ZMod 4) := by
    rintro ⟨e⟩
    apply no4 (e.symm 1)
    rw [AddEquiv.addOrderOf_eq, one]
  refine ⟨dbl, no4, one, niso, fun h => niso (h 2 2 (by omega) (by omega)), ?_, ?_, ?_, by decide,
    ?_, by decide⟩
  · intro m n hm hn h
    have g0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
    have g1 : Nat.gcd m n ≠ 1 := fun g => h ⟨(ZMod.chineseRemainder g).symm.toAddEquiv⟩
    have g : 1 < Nat.gcd m n := by omega
    have lm := Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)
    have ln := Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)
    have m2 : 2 ≤ m := by omega
    have n2 : 2 ≤ n := by omega
    exact ⟨g, m2, n2, Nat.mul_le_mul m2 n2⟩
  · intro m n h g
    have d : m ∣ 4 := ⟨n, h.symm⟩
    have le := Nat.le_of_dvd (by omega) d
    interval_cases m
    · omega
    · rw [Nat.gcd_one_left] at g; omega
    · omega
    · omega
    · have : n = 1 := by omega
      subst this
      rw [Nat.gcd_one_right] at g; omega
  · intro m n hm hn θ
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m * n) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
    have card : Nat.card (ZMod (m * n)) = Nat.card (ZMod m × ZMod n) := by
      rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_zmod]
    have ker : θ.toAddMonoidHom.ker = AddSubgroup.zmultiples (Nat.lcm m n : ZMod (m * n)) := by
      ext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have h1 : θ.toAddMonoidHom (k : ZMod (m * n)) = ((k : ZMod m), (k : ZMod n)) := by
        change θ (k : ZMod (m * n)) = _
        rw [map_intCast]
        rfl
      rw [AddMonoidHom.mem_ker, h1, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      have l : ((Nat.lcm m n : ℕ) : ℤ) ∣ ((m * n : ℕ) : ℤ) := by
        exact_mod_cast Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m)
      constructor
      · rintro ⟨a, b⟩
        have : ((Nat.lcm m n : ℕ) : ℤ) ∣ k := by
          rw [← Int.lcm_natCast_natCast]
          exact Int.coe_lcm_dvd a b
        obtain ⟨c, rfl⟩ := this
        refine AddSubgroup.mem_zmultiples_iff.mpr ⟨c, ?_⟩
        push_cast
        rw [zsmul_eq_mul]
        exact mul_comm _ _
      · intro h
        obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp h
        have e : ((c * (Nat.lcm m n : ℕ) : ℤ) : ZMod (m * n)) = (k : ZMod (m * n)) := by
          rw [← hc, zsmul_eq_mul]
          push_cast
          rfl
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
        have d : ((Nat.lcm m n : ℕ) : ℤ) ∣ k := by
          have := dvd_add (l.trans e) (dvd_mul_left ((Nat.lcm m n : ℕ) : ℤ) c)
          rwa [sub_add_cancel] at this
        exact ⟨(Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left m n)).trans d,
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right m n)).trans d⟩
    have l0 : Nat.lcm m n ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
    have quot : m * n / Nat.lcm m n = Nat.gcd m n := by
      rw [← Nat.gcd_mul_lcm m n, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero l0)]
    refine ⟨card, ker, ?_, quot⟩
    rw [ker, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _),
      Nat.gcd_eq_right (Nat.lcm_dvd (dvd_mul_right m n) (dvd_mul_left n m)), quot]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact addOrderOf_eq_prime (by rw [two_nsmul, dbl]) (by decide)

end Arche.Lessons.Sol.L4.B41
