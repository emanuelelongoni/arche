import Mathlib

namespace Trial

open Multiplicative SemidirectProduct Subgroup

/-! Semidirect products \(G(5,4,r)=C_5\rtimes_r C_4\), acting by multiplication by the unit \(r\). -/

abbrev C5 := Multiplicative (ZMod 5)
abbrev C4 := Multiplicative (ZMod 4)

def r2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
def r4 : (ZMod 5)ˣ := ZMod.unitOfCoprime 4 (by decide)

lemma unit_pow_four (u : (ZMod 5)ˣ) : u ^ 4 = 1 := by
  have hcard : Fintype.card (ZMod 5)ˣ = 4 := by
    rw [ZMod.card_units_eq_totient]
    decide
  simpa [hcard] using pow_card_eq_one (x := u)

lemma pow_val_add (u : (ZMod 5)ˣ) (x y : ZMod 4) :
    u ^ (x + y).val = u ^ x.val * u ^ y.val := by
  have h4 := unit_pow_four u
  rw [ZMod.val_add, ← pow_eq_pow_mod (x.val + y.val) h4, pow_add]

def powHom (u : (ZMod 5)ˣ) : C4 →* (ZMod 5)ˣ where
  toFun g := u ^ (toAdd g).val
  map_one' := by simp
  map_mul' x y := by
    simp [toAdd_mul, pow_val_add]

/-- Units of \(\mathbb{Z}/5\mathbb{Z}\) as multiplicative automorphisms of \(C_5\). -/
def unitsMulAut : (ZMod 5)ˣ →* MulAut C5 :=
  (MulAutMultiplicative (ZMod 5)).symm.toMonoidHom.comp AddAut.mulLeft

def φ (u : (ZMod 5)ˣ) : C4 →* MulAut C5 :=
  unitsMulAut.comp (powHom u)

abbrev Gmn (u : (ZMod 5)ˣ) := C5 ⋊[φ u] C4

instance (u : (ZMod 5)ˣ) : Fintype (Gmn u) :=
  Fintype.ofEquiv (C5 × C4) (equivProd (φ := φ u)).symm

instance (u : (ZMod 5)ˣ) : Finite (Gmn u) := inferInstance

def aGen (u : (ZMod 5)ˣ) : Gmn u := inl (ofAdd (1 : ZMod 5))
def bGen (u : (ZMod 5)ˣ) : Gmn u := inr (ofAdd (1 : ZMod 4))

/-- The false claim: a Z-group is determined up to isomorphism by \((|G'|,|G/G'|)\). -/
def falseClaim : Prop :=
  ∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
    IsZGroup G → IsZGroup H →
    Nat.card (commutator G) = Nat.card (commutator H) →
    Nat.card (G ⧸ commutator G) = Nat.card (H ⧸ commutator H) →
    Nonempty (G ≃* H)

lemma unitsMulAut_apply (u : (ZMod 5)ˣ) (x : C5) :
    unitsMulAut u x = ofAdd ((u : ZMod 5) * toAdd x) := by
  unfold unitsMulAut
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  change ofAdd ((AddAut.mulLeft u).toAdd (toAdd x)) = ofAdd ((u : ZMod 5) * toAdd x)
  congr 1

lemma φ_apply (u : (ZMod 5)ˣ) (g : C4) (x : C5) :
    φ u g x = ofAdd (((u ^ (toAdd g).val : (ZMod 5)ˣ) : ZMod 5) * toAdd x) := by
  change unitsMulAut (u ^ (toAdd g).val) x = _
  exact unitsMulAut_apply _ _

lemma card_C5 : Nat.card C5 = 5 := Nat.card_zmod 5
lemma card_C4 : Nat.card C4 = 4 := Nat.card_zmod 4

lemma card_Gmn (u : (ZMod 5)ˣ) : Nat.card (Gmn u) = 20 := by
  rw [SemidirectProduct.card, card_C5, card_C4]

lemma isZGroup_Gmn (u : (ZMod 5)ˣ) : IsZGroup (Gmn u) :=
  isZGroup_of_coprime (f := (inl : C5 →* Gmn u)) (f' := rightHom)
    range_inl_eq_ker_rightHom.ge (by rw [card_C5, card_C4]; decide)

lemma aGen_pow (u : (ZMod 5)ˣ) (k : ℕ) :
    aGen u ^ k = inl (ofAdd (k : ZMod 5)) := by
  simp [aGen, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]

lemma orderOf_a (u : (ZMod 5)ˣ) : orderOf (aGen u) = 5 := by
  rw [aGen, orderOf_injective _ inl_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma orderOf_b (u : (ZMod 5)ˣ) : orderOf (bGen u) = 4 := by
  rw [bGen, orderOf_injective _ inr_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

lemma b_conj_a (u : (ZMod 5)ˣ) :
    bGen u * aGen u * (bGen u)⁻¹ = aGen u ^ (u : ZMod 5).val := by
  rw [aGen_pow]
  simp only [aGen, bGen]
  rw [← map_inv (inr : C4 →* Gmn u), ← inl_aut, φ_apply]
  simp [toAdd_ofAdd, ZMod.val_one, pow_one, mul_one, ZMod.natCast_zmod_val]

lemma b_inverts_a : bGen r4 * aGen r4 * (bGen r4)⁻¹ = (aGen r4)⁻¹ := by
  have hval : ((r4 : ZMod 5).val : ℕ) = 4 := rfl
  rw [b_conj_a, hval, aGen_pow]
  simp [aGen, ← map_inv]
  rw [← ofAdd_neg]
  decide

lemma r4_pow_two : r4 ^ 2 = 1 := by
  ext
  decide

lemma r2_ne_one : r2 ≠ 1 := by decide
lemma r4_ne_one : r4 ≠ 1 := by decide

lemma orderOf_r2 : orderOf r2 = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨unit_pow_four r2, ?_⟩
  intro m hm h
  interval_cases m <;> decide

lemma orderOf_r4 : orderOf r4 = 2 :=
  orderOf_eq_prime r4_pow_two r4_ne_one

lemma mem_center_iff_fix (u : (ZMod 5)ˣ) (g : Gmn u) :
    g ∈ center (Gmn u) ↔
      (∀ x : C5, φ u g.right x = x) ∧ (∀ y : C4, φ u y g.left = g.left) := by
  sorry

lemma b2_mem_center : bGen r4 ^ 2 ∈ center (Gmn r4) := by
  sorry

lemma card_center_r4 : Nat.card (center (Gmn r4)) = 2 := by
  sorry

lemma center_r2 : center (Gmn r2) = ⊥ := by
  sorry

lemma card_center_r2 : Nat.card (center (Gmn r2)) = 1 := by
  sorry

lemma commutator_eq_range_inl (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    commutator (Gmn u) = (inl : C5 →* Gmn u).range := by
  sorry

lemma card_commutator (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    Nat.card (commutator (Gmn u)) = 5 := by
  sorry

lemma index_commutator (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    (commutator (Gmn u)).index = 4 := by
  sorry

lemma card_quotient (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    Nat.card (Gmn u ⧸ commutator (Gmn u)) = 4 := by
  sorry

lemma isCyclic_commutator_Gmn (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    IsCyclic (commutator (Gmn u)) := by
  sorry

lemma isCyclic_quotient (u : (ZMod 5)ˣ) (hu : u ≠ 1) :
    IsCyclic (Gmn u ⧸ commutator (Gmn u)) := by
  sorry

lemma not_iso : ¬ Nonempty (Gmn r4 ≃* Gmn r2) := by
  sorry

lemma zpowers_r4_eq :
    (zpowers r4 : Set (ZMod 5)ˣ) = {1, r4} := by
  sorry

lemma zpowers_r2_eq_top : zpowers r2 = ⊤ := by
  sorry

lemma gcd_presentation_r4 : Nat.gcd 5 (4 * (4 - 1)) = 1 := by decide
lemma gcd_presentation_r2 : Nat.gcd 5 (4 * (2 - 1)) = 1 := by decide

lemma gcd_r4 : Nat.gcd 5 ((r4 : ZMod 5) - 1).val = 1 := by decide
lemma gcd_r2 : Nat.gcd 5 ((r2 : ZMod 5) - 1).val = 1 := by decide

lemma card_zpowers_r4_dvd : Nat.card (zpowers r4 : Subgroup (ZMod 5)ˣ) ∣ 4 := by
  sorry

lemma card_zpowers_r2_dvd : Nat.card (zpowers r2 : Subgroup (ZMod 5)ˣ) ∣ 4 := by
  sorry

lemma zpowers_r4_ne_r2 : zpowers r4 ≠ zpowers r2 := by
  sorry

lemma qualifying_subgroups (H : Subgroup (ZMod 5)ˣ)
    (hgen : ∀ r : (ZMod 5)ˣ, zpowers r = H → Nat.gcd 5 ((r : ZMod 5) - 1).val = 1) :
    H = zpowers r4 ∨ H = zpowers r2 := by
  sorry

lemma unique_below_20 (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hN : m * n < 20)
    (hcop : m.Coprime n) (r s : (ZMod m)ˣ)
    (hr : orderOf r ∣ n) (hs : orderOf s ∣ n)
    (hrg : Nat.gcd m ((r : ZMod m) - 1).val = 1)
    (hsg : Nat.gcd m ((s : ZMod m) - 1).val = 1) :
    zpowers r = zpowers s := by
  sorry

lemma falseClaim_fails : ¬ falseClaim := by
  sorry

theorem main :
    Nat.gcd 5 (4 * (4 - 1)) = 1 ∧
    Nat.gcd 5 (4 * (2 - 1)) = 1 ∧
    IsZGroup (Gmn r4) ∧
    IsZGroup (Gmn r2) ∧
    Nat.card (Gmn r4) = 20 ∧
    Nat.card (Gmn r2) = 20 ∧
    orderOf (aGen r4) = 5 ∧
    orderOf (bGen r4) = 4 ∧
    bGen r4 * aGen r4 * (bGen r4)⁻¹ = aGen r4 ^ 4 ∧
    bGen r4 * aGen r4 * (bGen r4)⁻¹ = (aGen r4)⁻¹ ∧
    bGen r4 ^ 2 ∈ center (Gmn r4) ∧
    Nat.card (center (Gmn r4)) = 2 ∧
    orderOf (aGen r2) = 5 ∧
    orderOf (bGen r2) = 4 ∧
    bGen r2 * aGen r2 * (bGen r2)⁻¹ = aGen r2 ^ 2 ∧
    center (Gmn r2) = ⊥ ∧
    Nat.card (center (Gmn r2)) = 1 ∧
    Nat.card (commutator (Gmn r4)) = 5 ∧
    IsCyclic (commutator (Gmn r4)) ∧
    (commutator (Gmn r4)).index = 4 ∧
    Nat.card (Gmn r4 ⧸ commutator (Gmn r4)) = 4 ∧
    IsCyclic (Gmn r4 ⧸ commutator (Gmn r4)) ∧
    Nat.card (commutator (Gmn r2)) = 5 ∧
    IsCyclic (commutator (Gmn r2)) ∧
    (commutator (Gmn r2)).index = 4 ∧
    Nat.card (Gmn r2 ⧸ commutator (Gmn r2)) = 4 ∧
    IsCyclic (Gmn r2 ⧸ commutator (Gmn r2)) ∧
    ¬ Nonempty (Gmn r4 ≃* Gmn r2) ∧
    (zpowers r4 : Set (ZMod 5)ˣ) = {1, r4} ∧
    zpowers r2 = (⊤ : Subgroup (ZMod 5)ˣ) ∧
    zpowers r4 ≠ zpowers r2 ∧
    Nat.card (zpowers r4 : Subgroup (ZMod 5)ˣ) ∣ 4 ∧
    Nat.card (zpowers r2 : Subgroup (ZMod 5)ˣ) ∣ 4 ∧
    Nat.gcd 5 ((r4 : ZMod 5) - 1).val = 1 ∧
    Nat.gcd 5 ((r2 : ZMod 5) - 1).val = 1 ∧
    (∀ H : Subgroup (ZMod 5)ˣ,
      (∀ r : (ZMod 5)ˣ, zpowers r = H → Nat.gcd 5 ((r : ZMod 5) - 1).val = 1) →
        H = zpowers r4 ∨ H = zpowers r2) ∧
    (∀ (m n : ℕ), 0 < m → 0 < n → m * n < 20 → m.Coprime n →
      ∀ r s : (ZMod m)ˣ,
        orderOf r ∣ n → orderOf s ∣ n →
        Nat.gcd m ((r : ZMod m) - 1).val = 1 →
        Nat.gcd m ((s : ZMod m) - 1).val = 1 →
        zpowers r = zpowers s) ∧
    ¬ falseClaim := by
  sorry

end Trial
