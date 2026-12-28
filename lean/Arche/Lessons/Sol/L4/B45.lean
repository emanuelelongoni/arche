import Mathlib
import Arche.Lessons.Products.Goursat

/-!
Witnesses of false claims about direct and semidirect products.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Arche.Lessons.Sol.L4.B45

open Subgroup SemidirectProduct
open Arche.Lessons.Products.Goursat

abbrev C2 := Multiplicative (ZMod 2)
abbrev C3 := Multiplicative (ZMod 3)

/-- Inversion action of `C₂` on `C₃`. -/
def inv3 : C2 →* MulAut C3 where
  toFun j := if j = 1 then 1 else MulEquiv.inv C3
  map_one' := by simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    revert a b x
    decide

abbrev D := C3 ⋊[inv3] C2

/-- `(x, j)` as an element of `C₃ ⋊ C₂`. -/
def p (x : ZMod 3) (j : ZMod 2) : D := ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd j⟩

lemma p_surj (g : D) : ∃ x j, g = p x j := ⟨g.left.toAdd, g.right.toAdd, rfl⟩

/-- the action on `ℤ/3` -/
def act (g : D) : Equiv.Perm (Fin 3) :=
  if g.right = 1 then (Equiv.addLeft g.left.toAdd : Equiv.Perm (ZMod 3))
  else (Equiv.neg (ZMod 3)).trans (Equiv.addLeft g.left.toAdd : Equiv.Perm (ZMod 3))

lemma act_mul : ∀ (x y : ZMod 3) (j k : ZMod 2), act (p x j * p y k) = act (p x j) * act (p y k) := by
  decide

lemma act_inj : ∀ (x y : ZMod 3) (j k : ZMod 2), act (p x j) = act (p y k) → x = y ∧ j = k := by
  decide

lemma act_surj : ∀ s : Equiv.Perm (Fin 3), ∃ (x : ZMod 3) (j : ZMod 2), act (p x j) = s := by
  decide

noncomputable def isoS3 : D ≃* Equiv.Perm (Fin 3) :=
  MulEquiv.ofBijective (MonoidHom.mk' act (fun a b => by
      obtain ⟨x, j, rfl⟩ := p_surj a
      obtain ⟨y, k, rfl⟩ := p_surj b
      exact act_mul x y j k)) ⟨fun a b h => by
      obtain ⟨x, j, rfl⟩ := p_surj a
      obtain ⟨y, k, rfl⟩ := p_surj b
      obtain ⟨rfl, rfl⟩ := act_inj x y j k h
      rfl, fun s => by
      obtain ⟨x, j, h⟩ := act_surj s
      exact ⟨p x j, h⟩⟩

lemma perm_center {n : ℕ} (hn : 3 ≤ n) : center (Equiv.Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [mem_bot]
  apply Equiv.ext
  intro x
  by_contra ne
  change c x ≠ x at ne
  obtain ⟨z, hz⟩ : ∃ z : Fin n, z ∉ ({x, c x} : Finset (Fin n)) := by
    by_contra all
    push Not at all
    have h1 := Finset.card_le_card (s := Finset.univ) (t := {x, c x}) (fun z _ => all z)
    have h2 := Finset.card_le_two (a := x) (b := c x)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have h := DFunLike.congr_fun (mem_center_iff.mp hc (Equiv.swap (c x) z)) x
  simp only [Equiv.Perm.mul_apply] at h
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm ne) (Ne.symm hz.1)] at h
  exact hz.2 h

lemma S3_center : center (Equiv.Perm (Fin 3)) = ⊥ := perm_center le_rfl

lemma D_center : center D = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have : isoS3 z ∈ center (Equiv.Perm (Fin 3)) := by
    rw [mem_center_iff]
    intro g
    have := congrArg isoS3 (mem_center_iff.mp hz (isoS3.symm g))
    simpa using this
  rw [S3_center, mem_bot] at this
  rw [mem_bot]
  exact isoS3.injective (by simpa using this)

/-! ### Centre of a semidirect product -/

section Centre
variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)

lemma left_central (n : N) (h : (inl n : N ⋊[φ] H) ∈ center (N ⋊[φ] H)) :
    n ∈ center N ∧ ∀ k, φ k n = n := by
  rw [mem_center_iff] at h
  constructor
  · rw [mem_center_iff]
    intro m
    have := congrArg SemidirectProduct.left (h (inl m))
    simpa using this
  · intro k
    have := congrArg SemidirectProduct.left (h (inr k))
    simpa using this

lemma right_central (k : H) (h : (inr k : N ⋊[φ] H) ∈ center (N ⋊[φ] H)) : φ k = 1 := by
  rw [mem_center_iff] at h
  apply MulEquiv.ext
  intro n
  have := congrArg SemidirectProduct.left (h (inl n))
  simpa using this.symm

end Centre

abbrev S3 := Equiv.Perm (Fin 3)
def tau : S3 := Equiv.swap 0 1

/-- `C₂` acting on `S₃` as conjugation by `τ`. -/
def conjτ : C2 →* MulAut S3 where
  toFun j := if j = 1 then 1 else MulAut.conj tau
  map_one' := by simp
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    revert a b x
    decide

lemma tau_central : ∀ (m : S3) (k : C2), m * conjτ k tau = tau * conjτ (Multiplicative.ofAdd 1) m ∧
    k * Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 1 * k := by
  decide

/-- grp.products.false-semidirect-centre-is-product.witness -/
theorem centre_witness :
    Nonempty (D ≃* S3) ∧ center D = ⊥ ∧ Nat.card (center C3 × center C2) = 6 ∧
    (∀ x j, p x j ∈ center D → inv3 (Multiplicative.ofAdd j) = 1 ∧ j = 0 ∧ -x = x ∧ x = 0) ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N),
        Nonempty (center (N ⋊[φ] H) ≃* center N × center H)) ∧
    (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) (n : N),
        (inl n : N ⋊[φ] H) ∈ center (N ⋊[φ] H) → n ∈ center N ∧ ∀ k, φ k n = n) ∧
    ((⟨tau, Multiplicative.ofAdd 1⟩ : S3 ⋊[conjτ] C2) ∈ center (S3 ⋊[conjτ] C2) ∧
      Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 ∧ tau ≠ 1 ∧ tau ∉ center S3 ∧ center S3 = ⊥ ∧
      conjτ (Multiplicative.ofAdd 1) = MulAut.conj tau ∧ tau = tau⁻¹) ∧
    (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) (h : H),
        (inr h : N ⋊[φ] H) ∈ center (N ⋊[φ] H) → φ h = 1) := by
  have h6 : Nat.card (center C3 × center C2) = 6 := by
    rw [CommGroup.center_eq_top, CommGroup.center_eq_top, Nat.card_prod, card_top, card_top]
    simp
  refine ⟨⟨isoS3⟩, D_center, h6, ?_, ?_, fun N H _ _ φ n h => left_central φ n h, ?_,
    fun N H _ _ φ k h => right_central φ k h⟩
  · intro x j h
    rw [D_center, mem_bot] at h
    have hx : x = 0 := congrArg (fun g : D => g.left.toAdd) h
    have hj : j = 0 := congrArg (fun g : D => g.right.toAdd) h
    subst hx hj
    exact ⟨by simp, rfl, by simp, rfl⟩
  · intro h
    obtain ⟨e⟩ := h C3 C2 inv3
    have := Nat.card_congr e.toEquiv
    rw [h6, D_center] at this
    simp at this
  · have ne : tau ≠ 1 := by decide
    refine ⟨?_, by decide, ne, ?_, S3_center, ?_, by decide⟩
    · rw [mem_center_iff]
      rintro ⟨m, k⟩
      obtain ⟨h1, h2⟩ := tau_central m k
      exact SemidirectProduct.ext h1 h2
    · rw [S3_center, mem_bot]; exact ne
    · change (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then 1 else MulAut.conj tau) = _
      rw [ite_eq_right (by decide)]

/-! ### A map that is not a homomorphism -/

/-- The twisted rule for an arbitrary map `φ`. -/
def tmul {N H : Type} [Group N] [Group H] (φ : H → MulAut N) (a b : N × H) : N × H :=
  (a.1 * φ a.2 b.1, a.2 * b.2)

def phiBad (h : C3) : MulAut C3 := if h = Multiplicative.ofAdd 1 then MulEquiv.inv C3 else 1

def q (a b : ZMod 3) : C3 × C3 := (Multiplicative.ofAdd a, Multiplicative.ofAdd b)

/-- grp.products.false-semidirect-needs-only-a-map.witness -/
theorem map_witness :
    (phiBad (Multiplicative.ofAdd 0) = 1 ∧ phiBad (Multiplicative.ofAdd 2) = 1 ∧
      phiBad (Multiplicative.ofAdd 1) = MulEquiv.inv C3) ∧
    tmul phiBad (q 0 1) (q 0 2) = q 0 0 ∧
    tmul phiBad (tmul phiBad (q 0 1) (q 0 2)) (q 1 0) = q 1 0 ∧
    tmul phiBad (q 0 2) (q 1 0) = q 1 2 ∧
    tmul phiBad (q 0 1) (tmul phiBad (q 0 2) (q 1 0)) = q 2 0 ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ : H → MulAut N),
        ∃ G : Group (N × H), ∀ a b : N × H, G.mul a b = tmul φ a b) ∧
    ((phiBad (Multiplicative.ofAdd 1)).trans (1 : MulAut C3) = MulEquiv.inv C3 ∧
      (∀ n, phiBad (Multiplicative.ofAdd 1) (phiBad (Multiplicative.ofAdd 2) n) = n⁻¹) ∧
      (∀ n, phiBad (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 2) n = n) ∧
      MulEquiv.inv C3 ≠ 1) := by
  have h0 : phiBad (Multiplicative.ofAdd 0) = 1 := ite_eq_right (by decide)
  have h2 : phiBad (Multiplicative.ofAdd 2) = 1 := ite_eq_right (by decide)
  have h1 : phiBad (Multiplicative.ofAdd 1) = MulEquiv.inv C3 := ite_eq_left rfl
  have a1 : tmul phiBad (q 0 1) (q 0 2) = q 0 0 := by
    simp only [tmul, q, h1]; decide
  have a2 : tmul phiBad (q 0 0) (q 1 0) = q 1 0 := by
    simp only [tmul, q, h0]; decide
  have a3 : tmul phiBad (q 0 2) (q 1 0) = q 1 2 := by
    simp only [tmul, q, h2]; decide
  have a4 : tmul phiBad (q 0 1) (q 1 2) = q 2 0 := by
    simp only [tmul, q, h1]; decide
  refine ⟨⟨h0, h2, h1⟩, a1, by rw [a1, a2], a3, by rw [a3, a4], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨G, hG⟩ := h C3 C3 phiBad
    have assoc := G.mul_assoc (q 0 1) (q 0 2) (q 1 0)
    change G.mul (G.mul _ _) _ = G.mul _ (G.mul _ _) at assoc
    simp only [hG] at assoc
    rw [a1, a2, a3, a4] at assoc
    exact absurd assoc (by unfold q; decide)
  · rw [h1]; rfl
  · intro n; rw [h1, h2]; rfl
  · intro n
    have : Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd 2 = Multiplicative.ofAdd 0 := by
      decide
    rw [this, h0]; rfl
  · intro h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    exact absurd this (by decide)

/-! ### Abelian factors -/

lemma small_comm (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (a b : G) :
    a * b = b * a := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have key : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 := by omega
  have cyc : ∀ r : ℕ, r.Prime → Nat.card G = r → a * b = b * a := by
    intro r hr hc
    have : Fact r.Prime := ⟨hr⟩
    have : IsCyclic G := isCyclic_of_prime_card hc
    exact IsCyclic.commGroup.mul_comm a b
  rcases key with k | k | k | k | k
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp k).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two k
  · exact cyc 3 Nat.prime_three k
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G)
      (by rw [k]; norm_num)).is_comm.comm a b
  · exact cyc 5 Nat.prime_five k

lemma semi_comm_iff {N H : Type*} [CommGroup N] [CommGroup H] (φ : H →* MulAut N) :
    (∀ a b : N ⋊[φ] H, a * b = b * a) ↔ φ = 1 := by
  constructor
  · intro h
    ext k n
    have := congrArg SemidirectProduct.left (h (inr k) (inl n))
    simpa using this
  · rintro rfl a b
    apply SemidirectProduct.ext
    · simp [mul_comm]
    · simp [mul_comm]

/-- grp.products.false-semidirect-of-abelian-is-abelian.witness -/
theorem abelian_witness :
    Nonempty (D ≃* S3) ∧ Nat.card D = 6 ∧
    p 1 0 * p 0 1 = p 1 1 ∧ p 0 1 * p 1 0 = p 2 1 ∧ p 1 1 ≠ p 2 1 ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
    ¬ (∀ (N H : Type) [CommGroup N] [CommGroup H] (φ : H →* MulAut N),
        ∀ a b : N ⋊[φ] H, a * b = b * a) ∧
    (∀ (N H : Type) [CommGroup N] [CommGroup H] (φ : H →* MulAut N),
        (∀ a b : N ⋊[φ] H, a * b = b * a) ↔ φ = 1) := by
  have a : p 1 0 * p 0 1 = p 1 1 := by decide
  have b : p 0 1 * p 1 0 = p 2 1 := by decide
  have ne : p 1 1 ≠ p 2 1 := by decide
  refine ⟨⟨isoS3⟩, ?_, a, b, ne, fun G _ _ h x y => small_comm G h x y, ?_,
    fun N H _ _ φ => semi_comm_iff φ⟩
  · rw [Nat.card_congr isoS3.toEquiv, Nat.card_eq_fintype_card]; rfl
  · intro h
    have := h C3 C2 inv3 (p 1 0) (p 0 1)
    rw [a, b] at this
    exact ne this

/-! ### Powers -/

/-- grp.products.false-semidirect-powers-coordinatewise.witness -/
theorem powers_witness :
    orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 ∧
    orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 ∧
    p 1 1 * p 1 1 = 1 ∧ orderOf (p 1 1) = 2 ∧ Nat.lcm 3 2 = 6 ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) (n : N) (h : H) (k : ℕ), 1 ≤ k →
        (⟨n, h⟩ : N ⋊[φ] H) ^ k = ⟨n ^ k, h ^ k⟩) ∧
    ¬ (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) (n : N) (h : H),
        IsOfFinOrder n → IsOfFinOrder h →
        orderOf (⟨n, h⟩ : N ⋊[φ] H) = Nat.lcm (orderOf n) (orderOf h)) ∧
    (∀ (N H : Type) [Group N] [Group H] (φ : H →* MulAut N) (n : N) (h : H),
        (⟨n, h⟩ : N ⋊[φ] H) = inl n * inr h ∧ (Commute (inr h : N ⋊[φ] H) (inl n) ↔ φ h n = n)) := by
  have o3 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have sq : p 1 1 * p 1 1 = 1 := by decide
  have ne : p 1 1 ≠ 1 := by decide
  have od : orderOf (p 1 1) = 2 := orderOf_eq_prime (by rw [pow_two, sq]) ne
  refine ⟨o3, o2, sq, od, by decide, ?_, ?_, ?_⟩
  · intro h
    have := h C3 C2 inv3 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 2 (by norm_num)
    change p 1 1 ^ 2 = _ at this
    rw [pow_two, sq] at this
    have := congrArg (fun g : D => g.left) this
    exact absurd this (by decide)
  · intro h
    have := h C3 C2 inv3 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _)
    change orderOf (p 1 1) = _ at this
    rw [od, o3, o2] at this
    exact absurd this (by decide)
  · intro N H _ _ φ n h
    refine ⟨mk_eq_inl_mul_inr _ _, ?_⟩
    constructor
    · intro c
      have := congrArg SemidirectProduct.left c.eq
      simpa using this
    · intro c
      apply SemidirectProduct.ext
      · simp [c]
      · simp

/-! ### The two orders -/

instance : Subsingleton (MulAut C2) := by
  refine ⟨fun a b => MulEquiv.ext fun x => ?_⟩
  have key : ∀ e : MulAut C2, ∀ y : C2, e y = y := by
    intro e y
    have two : ∀ z : C2, z = 1 ∨ z = Multiplicative.ofAdd 1 := by decide
    rcases two y with rfl | rfl
    · exact map_one e
    · rcases two (e (Multiplicative.ofAdd 1)) with h | h
      · have := e.injective (h.trans (map_one e).symm)
        exact absurd this (by decide)
      · exact h
  rw [key a, key b]

/-- grp.products.false-semidirect-symmetric.witness -/
theorem symmetric_witness :
    Nonempty (D ≃* S3) ∧ inv3 ≠ 1 ∧ IsEmpty (D ≃* C3 × C2) ∧
    Subsingleton (MulAut C2) ∧
    (∀ ψ : C3 →* MulAut C2, ψ = 1 ∧ Nonempty (C2 ⋊[ψ] C3 ≃* C2 × C3)) ∧
    IsCyclic (C2 × C3) ∧ Nat.card (C2 × C3) = 6 ∧
    orderOf ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C2 × C3) = 6 ∧
    Nat.card (MulAut C3) = 2 ∧ Nat.card (MulAut C2) = 1 ∧
    ¬ (∀ (N H : Type) [Group N] [Group H], (∃ φ : H →* MulAut N, φ ≠ 1) →
        ∃ ψ : N →* MulAut H, ψ ≠ 1) := by
  have ne : inv3 ≠ 1 := by
    intro h
    have := DFunLike.congr_fun (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
      (Multiplicative.ofAdd 1)
    exact absurd this (by decide)
  have triv : ∀ ψ : C3 →* MulAut C2, ψ = 1 := fun ψ =>
    MonoidHom.ext fun x => Subsingleton.elim _ _
  have o3 : orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have o6 : orderOf ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C2 × C3) = 6 := by
    rw [Prod.orderOf_mk, o2, o3]; decide
  have c6 : Nat.card (C2 × C3) = 6 := by simp
  refine ⟨⟨isoS3⟩, ne, ?_, inferInstance, ?_, isCyclic_of_orderOf_eq_card _ (o6.trans c6.symm),
    c6, o6, ?_, ?_, ?_⟩
  · refine ⟨fun e => ?_⟩
    have comm : p 1 0 * p 0 1 = p 0 1 * p 1 0 :=
      e.injective (by rw [map_mul, map_mul, mul_comm])
    exact absurd comm (by decide)
  · intro ψ
    obtain rfl := triv ψ
    exact ⟨rfl, ⟨mulEquivProd⟩⟩
  · have : IsCyclic C3 := inferInstance
    rw [IsCyclic.card_mulAut]
    have : Nat.card C3 = 3 := by simp
    rw [this]; decide
  · exact Nat.card_of_subsingleton (1 : MulAut C2)
  · intro h
    obtain ⟨ψ, hψ⟩ := h C3 C2 ⟨inv3, ne⟩
    exact hψ (triv ψ)

/-! ### S_n and A_n × C_2 -/

lemma sn_not {n : ℕ} (hn : 3 ≤ n) :
    IsEmpty (Equiv.Perm (Fin n) ≃* alternatingGroup (Fin n) × C2) := by
  refine ⟨fun e => ?_⟩
  set z : alternatingGroup (Fin n) × C2 := (1, Multiplicative.ofAdd 1) with hz
  have c : e.symm z ∈ center (Equiv.Perm (Fin n)) := by
    rw [mem_center_iff]
    intro g
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    refine Prod.ext ?_ (mul_comm _ _)
    simp [hz]
  rw [perm_center hn, mem_bot] at c
  have : z = 1 := by
    have := congrArg e c
    simpa using this
  exact absurd (congrArg Prod.snd this) (by rw [hz]; change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide)

lemma no_normal_complement {n : ℕ} (hn : 3 ≤ n) (K : Subgroup (Equiv.Perm (Fin n)))
    (hK : K.IsComplement' (alternatingGroup (Fin n))) : ¬ K.Normal := by
  intro normal
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have two : Nat.card K = 2 := by
    rw [← hK.index_eq_card, alternatingGroup.index_eq_two]
  obtain ⟨k, hk, only⟩ : ∃ k : K, k ≠ 1 ∧ ∀ y : K, y ≠ 1 → y = k :=
    (Nat.card_eq_two_iff' (1 : K)).mp two
  have c : (k : Equiv.Perm (Fin n)) ∈ center (Equiv.Perm (Fin n)) := by
    rw [mem_center_iff]
    intro g
    have mem := normal.conj_mem k.val k.property g
    have ne : (⟨_, mem⟩ : K) ≠ 1 := by
      intro h
      apply hk
      have h' : g * k.val * g⁻¹ = 1 := congrArg Subtype.val h
      apply Subtype.ext
      exact conj_eq_one_iff.mp h'
    have h' : g * k.val * g⁻¹ = k.val := congrArg Subtype.val (only _ ne)
    exact mul_inv_eq_iff_eq_mul.mp h'
  rw [perm_center hn, mem_bot] at c
  exact hk (Subtype.ext c)

/-- grp.products.false-sn-is-an-times-c2.witness -/
theorem sn_witness :
    center S3 = ⊥ ∧
    (∀ a b : alternatingGroup (Fin 3) × C2, a * b = b * a) ∧
    IsCyclic (alternatingGroup (Fin 3) × C2) ∧ Nat.card (alternatingGroup (Fin 3) × C2) = 6 ∧
    (∀ n, 3 ≤ n →
      (∀ K : Subgroup (Equiv.Perm (Fin n)), K.IsComplement' (alternatingGroup (Fin n)) → ¬ K.Normal) ∧
      IsEmpty (Equiv.Perm (Fin n) ≃* alternatingGroup (Fin n) × C2)) ∧
    ¬ (∀ n, 2 ≤ n → Nonempty (Equiv.Perm (Fin n) ≃* alternatingGroup (Fin n) × C2)) ∧
    ((Equiv.swap 0 2 : S3) * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2 ∧
      Equiv.swap 1 2 ∉ zpowers (Equiv.swap (0 : Fin 3) 1) ∧
      ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).Normal ∧
      tau * finRotate 3 * tau⁻¹ = (finRotate 3)⁻¹ ∧ (finRotate 3)⁻¹ ≠ finRotate 3 ∧
      finRotate 3 ∈ alternatingGroup (Fin 3)) := by
  have a3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card a3
  have cyc : IsCyclic (alternatingGroup (Fin 3) × C2) := by
    rw [Group.isCyclic_prod_iff]
    refine ⟨this, inferInstance, ?_⟩
    have : Nat.card C2 = 2 := by simp
    rw [a3, this]; decide
  have c2 : Nat.card C2 = 2 := by simp
  have conj : (Equiv.swap 0 2 : S3) * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ = Equiv.swap 1 2 := by
    decide
  have notmem : Equiv.swap 1 2 ∉ zpowers (Equiv.swap (0 : Fin 3) 1) := by
    rintro ⟨m, hm⟩
    have o : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    change Equiv.swap (0 : Fin 3) 1 ^ m = _ at hm
    rw [← zpow_mod_orderOf, o] at hm
    have : m % ((2 : ℕ) : ℤ) = 0 ∨ m % ((2 : ℕ) : ℤ) = 1 := by omega
    rcases this with h | h
    · rw [h, zpow_zero] at hm
      exact absurd hm (by decide)
    · rw [h, zpow_one] at hm
      exact absurd hm (by decide)
  refine ⟨S3_center, ?_, cyc, by rw [Nat.card_prod, a3, c2],
    fun n hn => ⟨fun K hK => no_normal_complement hn K hK, sn_not hn⟩, ?_,
    conj, notmem, ?_, by decide, by decide, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  · intro a b
    exact cyc.commGroup.mul_comm a b
  · intro h
    obtain ⟨e⟩ := h 3 (by norm_num)
    exact (sn_not le_rfl).false e
  · intro h
    have := h.conj_mem _ (mem_zpowers (Equiv.swap (0 : Fin 3) 1)) (Equiv.swap 0 2)
    rw [conj] at this
    exact notmem this

/-! ### Splitting without coprimality -/

abbrev C4 := Multiplicative (ZMod 4)
def a4 : C4 := Multiplicative.ofAdd 1

/-- grp.products.false-splitting-without-coprime.witness -/
theorem splitting_witness :
    orderOf a4 = 2 * 2 ∧ a4 ^ 2 = Multiplicative.ofAdd 2 ∧
    (∀ x : C4, x ∈ zpowers (a4 ^ 2) ↔ x = 1 ∨ x = Multiplicative.ofAdd 2) ∧
    zpowers (a4 ^ 2) ⊔ zpowers (a4 ^ 2) ≠ ⊤ ∧
    (∀ A B : Subgroup C4, Nat.card A = 2 → Nat.card B = 2 → ¬ (A ⊓ B = ⊥ ∧ A ⊔ B = ⊤)) ∧
    IsEmpty (C4 ≃* C2 × C2) ∧
    Nat.gcd 2 2 = 2 ∧ (¬ ∃ k l : ℤ, k * 2 + l * 2 = 1) ∧
    (¬ ∃ k l : ℤ, (a4 ^ 2) ^ k * (a4 ^ 2) ^ l = a4) ∧
    orderOf (a4 ^ 2) = 2 ∧ Nat.card (zpowers (a4 ^ 2) × zpowers (a4 ^ 2)) = 4 ∧
    (¬ Function.Injective (fun x : zpowers (a4 ^ 2) × zpowers (a4 ^ 2) => (x.1 : C4) * x.2)) ∧
    ¬ (∀ (G : Type) [Group G] (a : G) (d₁ d₂ : ℕ), orderOf a = d₁ * d₂ →
        zpowers (a ^ d₂) ⊓ zpowers (a ^ d₁) = ⊥ ∧
        zpowers (a ^ d₂) ⊔ zpowers (a ^ d₁) = zpowers a) := by
  have o4 : orderOf a4 = 4 := by
    unfold a4; rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have sq : a4 ^ 2 = Multiplicative.ofAdd (2 : ZMod 4) := by decide
  have o2 : orderOf (a4 ^ 2) = 2 := orderOf_eq_prime (by decide) (by decide)
  have mem : ∀ x : C4, x ∈ zpowers (a4 ^ 2) ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      change (a4 ^ 2) ^ m = 1 ∨ (a4 ^ 2) ^ m = _
      rw [← zpow_mod_orderOf, o2]
      have : m % ((2 : ℕ) : ℤ) = 0 ∨ m % ((2 : ℕ) : ℤ) = 1 := by omega
      rcases this with h | h
      · left; rw [h, zpow_zero]
      · right; rw [h, zpow_one, sq]
    · rintro (rfl | rfl)
      · exact one_mem _
      · rw [← sq]; exact mem_zpowers _
  have prop : zpowers (a4 ^ 2) ≠ ⊤ := by
    intro h
    have : a4 ∈ zpowers (a4 ^ 2) := h ▸ mem_top _
    rw [mem] at this
    exact absurd this (by decide)
  have gen : zpowers a4 = ⊤ := by
    apply eq_top_of_card_eq
    rw [Nat.card_zpowers, o4]; simp
  have twoOnly : ∀ A : Subgroup C4, Nat.card A = 2 → A ≤ zpowers (a4 ^ 2) := by
    intro A hA x hx
    have : (⟨x, hx⟩ : A) ^ 2 = 1 := hA ▸ pow_card_eq_one'
    have h2 : x ^ 2 = 1 := congrArg Subtype.val this
    rw [mem]
    have all : ∀ y : C4, y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by decide
    exact all x h2
  have card2 : Nat.card (zpowers (a4 ^ 2)) = 2 := by rw [Nat.card_zpowers, o2]
  refine ⟨o4, sq, mem, by rw [sup_idem]; exact prop, ?_, ?_, rfl, ?_, ?_, o2, ?_, ?_, ?_⟩
  · rintro A B hA hB ⟨_, h⟩
    apply prop
    exact top_le_iff.mp (h ▸ sup_le (twoOnly A hA) (twoOnly B hB))
  · refine ⟨fun e => ?_⟩
    have all : ∀ y : C2 × C2, y ^ 2 = 1 := by decide
    have : a4 ^ 2 = 1 := e.injective (by rw [map_pow, all, map_one])
    exact absurd this (by decide)
  · rintro ⟨k, l, h⟩; omega
  · rintro ⟨k, l, h⟩
    have this := mul_mem (zpow_mem (mem_zpowers (a4 ^ 2)) k) (zpow_mem (mem_zpowers (a4 ^ 2)) l)
    rw [h] at this
    rw [mem] at this
    exact absurd this (by decide)
  · rw [Nat.card_prod, card2]
  · intro inj
    let t : zpowers (a4 ^ 2) := ⟨a4 ^ 2, mem_zpowers _⟩
    have : (t, t) = ((1 : zpowers (a4 ^ 2)), (1 : zpowers (a4 ^ 2))) :=
      inj (by change a4 ^ 2 * a4 ^ 2 = 1 * 1; decide)
    have := congrArg (fun x => ((x.1 : zpowers (a4 ^ 2)) : C4)) this
    change a4 ^ 2 = 1 at this
    exact absurd this (by decide)
  · intro h
    have := (h C4 a4 2 2 o4).2
    rw [sup_idem, gen] at this
    exact prop this

/-! ### Subdirect products -/

def Sub {G H : Type*} [Group G] [Group H] (L : Subgroup (G × H)) : Prop :=
  (∀ g, ∃ h, (g, h) ∈ L) ∧ (∀ h, ∃ g, (g, h) ∈ L)

def diag (G : Type*) [Group G] : Subgroup (G × G) :=
  ((MonoidHom.id G).prod (MonoidHom.id G)).range

lemma mem_diag {G : Type*} [Group G] (x : G × G) : x ∈ diag G ↔ x.1 = x.2 := by
  constructor
  · rintro ⟨g, rfl⟩; rfl
  · intro h; exact ⟨x.1, Prod.ext rfl h⟩

lemma diag_sub (G : Type*) [Group G] : Sub (diag G) :=
  ⟨fun g => ⟨g, (mem_diag _).mpr rfl⟩, fun g => ⟨g, (mem_diag _).mpr rfl⟩⟩

lemma diag_ne_top (G : Type*) [Group G] [Nontrivial G] : diag G ≠ ⊤ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have : (g, (1 : G)) ∈ diag G := h ▸ mem_top _
  exact hg ((mem_diag _).mp this)

lemma card_diag (G : Type*) [Group G] : Nat.card (diag G) = Nat.card G :=
  (Nat.card_congr (MonoidHom.ofInjective (f := (MonoidHom.id G).prod (MonoidHom.id G))
    (fun a b h => congrArg Prod.fst h)).toEquiv).symm

lemma small_factor (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (h : Nat.card (G × H) < 4) : Subsingleton G ∨ Subsingleton H := by
  rw [Nat.card_prod] at h
  have a : 0 < Nat.card G := Nat.card_pos
  have b : 0 < Nat.card H := Nat.card_pos
  have : Nat.card G ≤ 1 ∨ Nat.card H ≤ 1 := by
    by_contra c
    push Not at c
    have := Nat.mul_le_mul (show 2 ≤ Nat.card G by omega) (show 2 ≤ Nat.card H by omega)
    omega
  rcases this with c | c
  · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp c)
  · exact Or.inr (Finite.card_le_one_iff_subsingleton.mp c)

lemma sub_of_subsingleton {G H : Type*} [Group G] [Group H] [Subsingleton H]
    (L : Subgroup (G × H)) (h : ∀ g, ∃ y, (g, y) ∈ L) : L = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, k⟩ _
  obtain ⟨y, hy⟩ := h g
  rwa [Subsingleton.elim k y]

lemma sub_of_subsingleton' {G H : Type*} [Group G] [Group H] [Subsingleton G]
    (L : Subgroup (G × H)) (h : ∀ k, ∃ g, (g, k) ∈ L) : L = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, k⟩ _
  obtain ⟨y, hy⟩ := h k
  rwa [Subsingleton.elim g y]

lemma smallest_subdirect (G H : Type*) [Group G] [Group H] [Finite G] [Finite H]
    (h : Nat.card (G × H) < 4) (L : Subgroup (G × H)) (s : Sub L) : L = ⊤ := by
  rcases small_factor G H h with c | c
  · exact sub_of_subsingleton' L s.2
  · exact sub_of_subsingleton L s.1

lemma top_iff_axes {G H : Type*} [Group G] [Group H] (L : Subgroup (G × H)) :
    L = ⊤ ↔ (∀ g, (g, (1 : H)) ∈ L) ∧ (∀ h, ((1 : G), h) ∈ L) := by
  constructor
  · rintro rfl; exact ⟨fun _ => mem_top _, fun _ => mem_top _⟩
  · rintro ⟨a, b⟩
    rw [eq_top_iff]
    rintro ⟨g, h⟩ _
    have := L.mul_mem (a g) (b h)
    simpa using this

/-- grp.products.false-subdirect-is-everything.witness -/
theorem subdirect_witness :
    Sub (diag C2) ∧ (∀ x, x ∈ diag C2 ↔ x = (1, 1) ∨
      x = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)) ∧
    Nat.card (diag C2) = 2 ∧ Nat.card (C2 × C2) = 4 ∧ diag C2 ≠ ⊤ ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (L : Subgroup (G × H)), Sub L → L = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card (G × H) < 4 →
      (Subsingleton G ∨ Subsingleton H) ∧ ∀ L : Subgroup (G × H), Sub L → L = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] (L : Subgroup (G × H)),
      L = ⊤ ↔ (∀ g, (g, (1 : H)) ∈ L) ∧ (∀ h, ((1 : G), h) ∈ L)) := by
  have : Nontrivial C2 := ⟨1, Multiplicative.ofAdd 1, by decide⟩
  have c2 : Nat.card C2 = 2 := by simp
  refine ⟨diag_sub C2, ?_, by rw [card_diag, c2], by rw [Nat.card_prod, c2], diag_ne_top C2, ?_,
    fun G H _ _ _ _ h => ⟨small_factor G H h, fun L s => smallest_subdirect G H h L s⟩,
    fun G H _ _ L => top_iff_axes L⟩
  · intro x
    rw [mem_diag]
    revert x
    decide
  · intro h
    exact diag_ne_top C2 (h C2 C2 _ (diag_sub C2))

lemma simple_classify {G H : Type*} [Group G] [Group H] [IsSimpleGroup G] [IsSimpleGroup H]
    (L : Subgroup (G × H)) (s : Sub L) :
    L = ⊤ ∨ ∃ e : G ≃* H, ∀ x : G × H, x ∈ L ↔ x.2 = e x.1 := by
  let A : Subgroup G := L.comap (MonoidHom.inl G H)
  let B : Subgroup H := L.comap (MonoidHom.inr G H)
  have nA : A.Normal := ⟨fun x hx g => by
    obtain ⟨k, hk⟩ := s.1 g
    have := L.mul_mem (L.mul_mem hk (show (x, (1 : H)) ∈ L from hx)) (L.inv_mem hk)
    change (g * x * g⁻¹, (1 : H)) ∈ L
    simpa using this⟩
  have nB : B.Normal := ⟨fun x hx k => by
    obtain ⟨g, hg⟩ := s.2 k
    have := L.mul_mem (L.mul_mem hg (show ((1 : G), x) ∈ L from hx)) (L.inv_mem hg)
    change ((1 : G), k * x * k⁻¹) ∈ L
    simpa using this⟩
  have topA : A = ⊤ → L = ⊤ := by
    intro h
    have a : ∀ g, (g, (1 : H)) ∈ L := fun g => show g ∈ A from h ▸ mem_top _
    refine (top_iff_axes L).mpr ⟨a, fun k => ?_⟩
    obtain ⟨g, hg⟩ := s.2 k
    have := L.mul_mem (L.inv_mem (a g)) hg
    simpa using this
  rcases nA.eq_bot_or_eq_top with hA | hA
  swap
  · exact Or.inl (topA hA)
  rcases nB.eq_bot_or_eq_top with hB | hB
  swap
  · have b : ∀ k, ((1 : G), k) ∈ L := fun k => show k ∈ B from hB ▸ mem_top _
    have : A = ⊤ := by
      rw [eq_top_iff]
      intro g _
      obtain ⟨k, hk⟩ := s.1 g
      have := L.mul_mem hk (L.inv_mem (b k))
      change (g, (1 : H)) ∈ L
      simpa using this
    exact absurd (hA.symm.trans this) bot_ne_top
  refine Or.inr ?_
  have uniqR : ∀ g h h', (g, h) ∈ L → (g, h') ∈ L → h = h' := by
    intro g h h' a b
    have m : h⁻¹ * h' ∈ B := by
      have := L.mul_mem (L.inv_mem a) b
      change ((1 : G), h⁻¹ * h') ∈ L
      simpa using this
    rw [hB, mem_bot] at m
    exact inv_mul_eq_one.mp m
  have uniqL : ∀ g g' h, (g, h) ∈ L → (g', h) ∈ L → g = g' := by
    intro g g' h a b
    have m : g⁻¹ * g' ∈ A := by
      have := L.mul_mem (L.inv_mem a) b
      change (g⁻¹ * g', (1 : H)) ∈ L
      simpa using this
    rw [hA, mem_bot] at m
    exact inv_mul_eq_one.mp m
  choose f hf using s.1
  let F : G →* H := MonoidHom.mk' f fun a b =>
    uniqR (a * b) _ _ (hf (a * b)) (L.mul_mem (hf a) (hf b))
  have bij : Function.Bijective F := by
    constructor
    · intro a b h
      have ha : (a, f a) ∈ L := hf a
      have hb : (b, f a) ∈ L := by
        have h' : f a = f b := h
        rw [h']; exact hf b
      exact uniqL a b _ ha hb
    · intro k
      obtain ⟨g, hg⟩ := s.2 k
      exact ⟨g, uniqR g _ _ (hf g) hg⟩
  refine ⟨MulEquiv.ofBijective F bij, fun x => ?_⟩
  change x ∈ L ↔ x.2 = f x.1
  constructor
  · intro h; exact uniqR x.1 _ _ h (hf _)
  · intro h
    have : x = (x.1, f x.1) := Prod.ext rfl h
    rw [this]; exact hf _

/-- grp.products.false-subdirect-of-simple-is-everything.witness -/
theorem simple_witness :
    IsSimpleGroup C2 ∧ Sub (diag C2) ∧ diag C2 ≠ ⊤ ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) ∧ (¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a) ∧
    Sub (diag (alternatingGroup (Fin 5))) ∧ diag (alternatingGroup (Fin 5)) ≠ ⊤ ∧
    Nat.card (diag (alternatingGroup (Fin 5))) = 60 ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [IsSimpleGroup G] [IsSimpleGroup H]
        (L : Subgroup (G × H)), Sub L → L = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card (G × H) < 4 →
      ∀ L : Subgroup (G × H), Sub L → L = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [IsSimpleGroup G] [IsSimpleGroup H], IsEmpty (G ≃* H) →
      ∀ L : Subgroup (G × H), Sub L → L = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [IsSimpleGroup G] [IsSimpleGroup H], Nonempty (G ≃* H) →
      ∀ L : Subgroup (G × H), Sub L ↔
        L = ⊤ ∨ ∃ e : G ≃* H, ∀ x : G × H, x ∈ L ↔ x.2 = e x.1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have c2 : Nat.card C2 = 2 := by simp
  have s2 : IsSimpleGroup C2 := isSimpleGroup_of_prime_card c2
  have nt : Nontrivial C2 := s2.toNontrivial
  have s5 : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have nt5 : Nontrivial (alternatingGroup (Fin 5)) := s5.toNontrivial
  refine ⟨s2, diag_sub _, diag_ne_top _, s5, ?_, diag_sub _, diag_ne_top _, ?_, ?_,
    fun G H _ _ _ _ h L s => smallest_subdirect G H h L s, ?_, ?_⟩
  · intro h
    revert h
    decide
  · rw [card_diag, nat_card_alternatingGroup]; simp [Nat.factorial]
  · intro h
    exact diag_ne_top C2 (h C2 C2 _ (diag_sub C2))
  · intro G H _ _ _ _ empty L s
    rcases simple_classify L s with h | ⟨e, _⟩
    · exact h
    · exact (empty.false e).elim
  · intro G H _ _ _ _ ⟨e0⟩ L
    refine ⟨simple_classify L, ?_⟩
    rintro (rfl | ⟨e, he⟩)
    · exact ⟨fun g => ⟨1, mem_top _⟩, fun h => ⟨1, mem_top _⟩⟩
    · exact ⟨fun g => ⟨e g, (he _).mpr rfl⟩, fun h => ⟨e.symm h, (he _).mpr (by simp)⟩⟩

/-! ### Subgroups that are not products -/

/-- grp.products.false-subgroups-are-products.witness -/
theorem not_products_witness :
    (∀ x, x ∈ diag C2 ↔ x = (1, 1) ∨
      x = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)) ∧
    ((Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) : C2 × C2) ^ 2 = 1 ∧
    (diag C2).map (MonoidHom.fst C2 C2) = ⊤ ∧ (diag C2).map (MonoidHom.snd C2 C2) = ⊤ ∧
    Nat.card (C2 × C2) = 4 ∧ (∀ A B : Subgroup C2, diag C2 ≠ A.prod B) ∧
    (Multiplicative.ofAdd (1 : ZMod 2), (1 : C2)) ∉ diag C2 ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] (L : Subgroup (G × H)),
        ∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card (G × H) < 4 →
      (Subsingleton G ∨ Subsingleton H) ∧
      ∀ L : Subgroup (G × H), ∃ (A : Subgroup G) (B : Subgroup H), L = A.prod B) ∧
    (∀ (G H : Type) [Group G] [Group H] [Subsingleton H] (L : Subgroup (G × H)),
      L = (L.map (MonoidHom.fst G H)).prod ⊥) := by
  have : Nontrivial C2 := ⟨1, Multiplicative.ofAdd 1, by decide⟩
  have c2 : Nat.card C2 = 2 := by simp
  have m1 : (diag C2).map (MonoidHom.fst C2 C2) = ⊤ := by
    rw [eq_top_iff]; intro g _; exact ⟨(g, g), (mem_diag _).mpr rfl, rfl⟩
  have m2 : (diag C2).map (MonoidHom.snd C2 C2) = ⊤ := by
    rw [eq_top_iff]; intro g _; exact ⟨(g, g), (mem_diag _).mpr rfl, rfl⟩
  have np : ∀ A B : Subgroup C2, diag C2 ≠ A.prod B := by
    intro A B h
    apply diag_ne_top C2
    have a : A = ⊤ := by
      rw [eq_top_iff, ← m1, h]
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    have b : B = ⊤ := by
      rw [eq_top_iff, ← m2, h]
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    rw [h, a, b, top_prod_top]
  have right : ∀ (G H : Type) [Group G] [Group H] [Subsingleton H] (L : Subgroup (G × H)),
      L = (L.map (MonoidHom.fst G H)).prod ⊥ := by
    intro G H _ _ _ L
    ext ⟨g, k⟩
    rw [mem_prod]
    constructor
    · intro h; exact ⟨⟨(g, k), h, rfl⟩, mem_bot.mpr (Subsingleton.elim _ _)⟩
    · rintro ⟨⟨⟨a, b⟩, h, rfl⟩, _⟩
      change (a, k) ∈ L
      rwa [Subsingleton.elim k b]
  refine ⟨?_, by decide, m1, m2, by rw [Nat.card_prod, c2], np, ?_, ?_, ?_, right⟩
  · intro x; rw [mem_diag]; revert x; decide
  · rw [mem_diag]; change Multiplicative.ofAdd (1 : ZMod 2) ≠ 1; decide
  · intro h
    obtain ⟨A, B, e⟩ := h C2 C2 (diag C2)
    exact np A B e
  · intro G H _ _ _ _ h
    have f := small_factor G H h
    refine ⟨f, fun L => ?_⟩
    rcases f with c | c
    · refine ⟨⊥, L.map (MonoidHom.snd G H), ?_⟩
      ext ⟨g, k⟩
      rw [mem_prod]
      constructor
      · intro m; exact ⟨mem_bot.mpr (Subsingleton.elim _ _), ⟨(g, k), m, rfl⟩⟩
      · rintro ⟨_, ⟨⟨a, b⟩, m, rfl⟩⟩
        change (g, b) ∈ L
        rwa [Subsingleton.elim g a]
    · exact ⟨_, _, right G H L⟩

/-! ### Dedekind -/

/-- grp.products.false-subgroups-of-semidirect-split.witness -/
theorem dedekind_witness :
    let N := alternatingGroup (Fin 3)
    let H := zpowers (Equiv.swap (0 : Fin 3) 1)
    let K := zpowers (Equiv.swap (0 : Fin 3) 2)
    N.Normal ∧ N.IsComplement' H ∧ K ⊓ N = ⊥ ∧ K ⊓ H = ⊥ ∧ (K ⊓ N) ⊔ (K ⊓ H) = ⊥ ∧ K ≠ ⊥ ∧
    ¬ N ≤ K ∧ ¬ H ≤ K ∧
    (Equiv.swap (0 : Fin 3) 2 = finRotate 3 * Equiv.swap 0 1 ∧ finRotate 3 ∈ N ∧
      Equiv.swap 0 1 ∈ H ∧ finRotate 3 ∉ K ∧ Equiv.swap 0 1 ∉ K) ∧
    ¬ (∀ (G : Type) [Group G] (N H : Subgroup G) [N.Normal], N.IsComplement' H →
        ∀ K : Subgroup G, K = (K ⊓ N) ⊔ (K ⊓ H)) := by
  intro N H K
  have two : ∀ t : S3, t * t = 1 → t ≠ 1 → ∀ x ∈ zpowers t, x = 1 ∨ x = t := by
    intro t h1 h2 x hx
    have o : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two, h1]) h2
    obtain ⟨m, rfl⟩ := hx
    change t ^ m = 1 ∨ t ^ m = t
    rw [← zpow_mod_orderOf, o]
    have : m % ((2 : ℕ) : ℤ) = 0 ∨ m % ((2 : ℕ) : ℤ) = 1 := by omega
    rcases this with h | h
    · left; rw [h, zpow_zero]
    · right; rw [h, zpow_one]
  have hH := two (Equiv.swap 0 1) (by decide) (by decide)
  have hK := two (Equiv.swap 0 2) (by decide) (by decide)
  have nN : (Equiv.swap (0 : Fin 3) 2) ∉ N := by
    change _ ∉ alternatingGroup (Fin 3); rw [Equiv.Perm.mem_alternatingGroup]; decide
  have nN' : (Equiv.swap (0 : Fin 3) 1) ∉ N := by
    change _ ∉ alternatingGroup (Fin 3); rw [Equiv.Perm.mem_alternatingGroup]; decide
  have r : finRotate 3 ∈ N := by
    change _ ∈ alternatingGroup (Fin 3); rw [Equiv.Perm.mem_alternatingGroup]; decide
  have KN : K ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases hK x h1 with rfl | rfl
    · exact one_mem _
    · exact absurd h2 nN
  have KH : K ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases hK x h1 with rfl | rfl
    · exact one_mem _
    · rcases hH _ h2 with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  have NH : N ⊓ H = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases hH x h2 with rfl | rfl
    · exact one_mem _
    · exact absurd h1 nN'
  have Knt : K ≠ ⊥ := by
    intro h
    have : Equiv.swap (0 : Fin 3) 2 ∈ K := mem_zpowers _
    rw [h, mem_bot] at this
    exact absurd this (by decide)
  have comp : N.IsComplement' H := by
    apply isComplement'_of_card_mul_and_disjoint
    · have a3 : Nat.card N = 3 := by
        change Nat.card (alternatingGroup (Fin 3)) = 3
        rw [nat_card_alternatingGroup]; simp [Nat.factorial]
      have h2 : Nat.card H = 2 := by
        change Nat.card (zpowers (Equiv.swap (0 : Fin 3) 1)) = 2
        rw [Nat.card_zpowers]
        exact orderOf_eq_prime (by decide) (by decide)
      rw [a3, h2, Nat.card_eq_fintype_card]; rfl
    · exact disjoint_iff.mpr NH
  have sup : (K ⊓ N) ⊔ (K ⊓ H) = ⊥ := by rw [KN, KH, sup_idem]
  have nK : finRotate 3 ∉ K := by
    intro h
    rcases hK _ h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have sK : Equiv.swap (0 : Fin 3) 1 ∉ K := by
    intro h
    rcases hK _ h with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  refine ⟨inferInstance, comp, KN, KH, sup, Knt, fun h => nK (h r), fun h => sK (h (mem_zpowers _)),
    ⟨by decide, r, mem_zpowers _, nK, sK⟩, ?_⟩
  intro h
  have := h S3 N H comp K
  rw [sup] at this
  exact Knt this

/-! ### Counting subgroups -/

/-- Count subgroups through a multiplication table and bit masks. -/
lemma card_subgroups_table {G : Type*} [Group G] (n : ℕ) (f : Fin n ≃ G) (t : Fin n → Fin n → Fin n)
    (ht : ∀ i j, f (t i j) = f i * f j) (e : Fin n) (he : f e = 1) (k : ℕ)
    (count : (Finset.univ.filter (fun m : Fin (2 ^ n) => m.val.testBit e.val = true ∧
      ∀ i j : Fin n, m.val.testBit i.val = true → m.val.testBit j.val = true →
        m.val.testBit (t i j).val = true)).card = k) :
    Nat.card (Subgroup G) = k := by
  classical
  have : Finite G := Finite.of_equiv _ f
  let bits : Fin (2 ^ n) ≃ (Fin n → Bool) := Equiv.ofBijective (fun m i => m.val.testBit i.val) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_), by simp⟩
    by_cases c : i < n
    · exact congrFun h ⟨i, c⟩
    · have p : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt p),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt p)])
  let C : (Fin n → Bool) → Prop := fun s =>
    s e = true ∧ ∀ i j, s i = true → s j = true → s (t i j) = true
  have step : Nat.card (Subgroup G) = Nat.card {s // C s} := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun K : Subgroup G => ⟨fun i => decide (f i ∈ K), ?_, ?_⟩) ⟨?_, ?_⟩)
    · simp [he]
    · intro i j hi hj
      simp only [decide_eq_true_eq] at hi hj ⊢
      rw [ht]; exact mul_mem hi hj
    · intro K L h
      ext x
      have := congrFun (congrArg Subtype.val h) (f.symm x)
      simpa using this
    · rintro ⟨s, h1, h2⟩
      let M : Submonoid G :=
        { carrier := {x | s (f.symm x) = true}
          one_mem' := by
            change s (f.symm 1) = true
            rw [← he, f.symm_apply_apply]; exact h1
          mul_mem' := by
            intro a b ha hb
            change s (f.symm (a * b)) = true
            have : f.symm (a * b) = t (f.symm a) (f.symm b) := by
              rw [f.symm_apply_eq, ht]; simp
            rw [this]; exact h2 _ _ ha hb }
      let K : Subgroup G :=
        { M with
          inv_mem' := by
            intro x hx
            have o : 0 < orderOf x := orderOf_pos x
            have : x⁻¹ = x ^ (orderOf x - 1) := by
              apply inv_eq_of_mul_eq_one_right
              rw [← pow_succ', Nat.sub_add_cancel o, pow_orderOf_eq_one]
            rw [this]
            exact M.pow_mem hx _ }
      refine ⟨K, Subtype.ext (funext fun i => ?_)⟩
      change decide (f i ∈ K) = s i
      have : f i ∈ K ↔ s i = true := by
        change s (f.symm (f i)) = true ↔ _
        rw [f.symm_apply_apply]
      simp [this]
  rw [step, ← count, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (bits.subtypeEquiv fun m => ?_)).symm
  rfl

/-- element number `i` of `S₃` -/
def s3 : Fin 6 → S3 :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, finRotate 3, (finRotate 3)⁻¹]

def s3t : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5], ![1,0,5,4,3,2], ![2,4,0,5,1,3], ![3,5,4,0,2,1], ![4,2,3,1,5,0],
    ![5,3,1,2,0,4]]

noncomputable def s3e : Fin 6 ≃ S3 := Equiv.ofBijective s3 (by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨by decide, by simp [Fintype.card_perm, Nat.factorial]⟩)

lemma s3_table : ∀ i j, s3 (s3t i j) = s3 i * s3 j := by decide

def c2e : Fin 2 ≃ C2 := Multiplicative.ofAdd (α := ZMod 2)

lemma count_C2 : Nat.card (Subgroup C2) = 2 :=
  card_subgroups_table 2 c2e (fun i j => i + j) (by decide) 0 rfl 2 (by decide +kernel)

lemma count_C2C2 : Nat.card (Subgroup (C2 × C2)) = 5 := by
  let f : Fin 4 ≃ C2 × C2 := finProdFinEquiv.symm.trans (Equiv.prodCongr c2e c2e)
  refine card_subgroups_table 4 f (fun i j => f.symm (f i * f j)) (by simp) (f.symm 1) (by simp) 5 ?_
  decide +kernel

lemma count_S3 : Nat.card (Subgroup S3) = 6 :=
  card_subgroups_table 6 s3e s3t s3_table 0 rfl 6 (by decide +kernel)

def dec (i : Fin (6 * 2)) : Fin 6 × Fin 2 := finProdFinEquiv.symm i

def s3c2t (i j : Fin (6 * 2)) : Fin (6 * 2) :=
  finProdFinEquiv (s3t (dec i).1 (dec j).1, (dec i).2 + (dec j).2)

set_option maxRecDepth 100000 in
lemma count_bits : (Finset.univ.filter (fun m : Fin (2 ^ (6 * 2)) => m.val.testBit (0 : Fin (6 * 2)).val = true ∧
      ∀ i j : Fin (6 * 2), m.val.testBit i.val = true → m.val.testBit j.val = true →
        m.val.testBit (s3c2t i j).val = true)).card = 16 := by
  decide +kernel

lemma count_S3C2 : Nat.card (Subgroup (S3 × C2)) = 16 := by
  let f : Fin (6 * 2) ≃ S3 × C2 := finProdFinEquiv.symm.trans (Equiv.prodCongr s3e c2e)
  refine card_subgroups_table (6 * 2) f s3c2t ?_ 0 ?_ 16 count_bits
  · intro i j
    have h : dec (s3c2t i j) = (s3t (dec i).1 (dec j).1, (dec i).2 + (dec j).2) :=
      Equiv.symm_apply_apply _ _
    change (s3 (dec (s3c2t i j)).1, c2e (dec (s3c2t i j)).2) =
      (s3 (dec i).1 * s3 (dec j).1, c2e (dec i).2 * c2e (dec j).2)
    rw [h]
    exact Prod.ext (s3_table _ _) rfl
  · rfl

section Count
variable (G H : Type*) [Group G] [Group H]

/-- A section `(A, A₀)` of `G`. -/
abbrev Sec := Σ A : Subgroup G, {A0 : Subgroup A // A0.Normal}

variable {G H}
instance (s : Sec G) : s.2.val.Normal := s.2.property
abbrev Quo (s : Sec G) := s.1 ⧸ s.2.val

def dataEquiv : GoursatData G H ≃ Σ s : Sec G, Σ t : Sec H, (Quo s ≃* Quo t) where
  toFun Q := ⟨⟨Q.A, Q.A0, Q.normalA⟩, ⟨Q.B, Q.B0, Q.normalB⟩, Q.theta⟩
  invFun x := ⟨x.1.1, x.2.1.1, x.1.2.val, x.2.1.2.val, x.1.2.property, x.2.1.2.property, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def subEquiv : GoursatData G H ≃ Subgroup (G × H) :=
  Equiv.ofBijective GoursatData.subgroup
    ⟨GoursatData.subgroup_injective, fun L => ⟨_, subgroupOfGoursatDataByPairs L⟩⟩

lemma sum_formula [Fintype (Sec G)] [Fintype (Sec H)] [Finite G] [Finite H] :
    Nat.card (Subgroup (G × H)) = ∑ s : Sec G, ∑ t : Sec H, Nat.card (Quo s ≃* Quo t) := by
  have : ∀ (s : Sec G) (t : Sec H), Finite (Quo s ≃* Quo t) := fun s t =>
    Finite.of_injective (fun e => (e : Quo s → Quo t)) DFunLike.coe_injective
  rw [← Nat.card_congr subEquiv, Nat.card_congr dataEquiv, Nat.card_sigma]
  exact Finset.sum_congr rfl fun s _ => Nat.card_sigma

/-- A Goursat datum gives a product subgroup exactly when its quotient is trivial. -/
lemma product_iff (Q : GoursatData G H) :
    (∃ (A : Subgroup G) (B : Subgroup H), Q.subgroup = A.prod B) ↔ Q.A0 = ⊤ := by
  constructor
  · rintro ⟨A, B, h⟩
    rw [eq_top_iff]
    intro a _
    have hA : Q.A ≤ A := by
      rw [← Q.projectsToA, h]
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    obtain ⟨y, hy⟩ : ∃ y, (a.val, y) ∈ Q.subgroup := by
      have : a.val ∈ projectionA Q.subgroup := by rw [Q.projectsToA]; exact a.property
      obtain ⟨⟨x, y⟩, hx, e⟩ := this
      change x = a.val at e
      exact ⟨y, e ▸ hx⟩
    rw [h] at hy
    apply (Q.axisFirstMembership a).mp
    rw [h]
    exact ⟨hA a.property, B.one_mem⟩
  · intro h
    refine ⟨Q.A, Q.B, ?_⟩
    have B0 : Q.B0 = ⊤ := by
      rw [eq_top_iff]
      intro b _
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective Q.B0 b
      have sub : Subsingleton (Q.A ⧸ Q.A0) := QuotientGroup.subsingleton_iff.mpr h
      have : Subsingleton (Q.B ⧸ Q.B0) := Q.theta.symm.toEquiv.subsingleton
      exact QuotientGroup.subsingleton_iff.mp this ▸ mem_top _
    ext ⟨a, b⟩
    rw [Q.mem_subgroup, mem_prod]
    constructor
    · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      have : Subsingleton (Q.B ⧸ Q.B0) := QuotientGroup.subsingleton_iff.mpr B0
      exact ⟨ha, hb, Subsingleton.elim _ _⟩

def trivEquiv : {Q : GoursatData G H // Q.A0 = ⊤} ≃ Subgroup G × Subgroup H where
  toFun Q := (Q.val.A, Q.val.B)
  invFun x :=
    have : Unique (x.1 ⧸ (⊤ : Subgroup x.1)) :=
      @uniqueOfSubsingleton _ (QuotientGroup.subsingleton_iff.mpr rfl) 1
    have : Unique (x.2 ⧸ (⊤ : Subgroup x.2)) :=
      @uniqueOfSubsingleton _ (QuotientGroup.subsingleton_iff.mpr rfl) 1
    ⟨⟨x.1, x.2, ⊤, ⊤, inferInstance, inferInstance, MulEquiv.ofUnique⟩, rfl⟩
  left_inv := by
    rintro ⟨Q, h⟩
    apply Subtype.ext
    apply GoursatData.subgroup_injective
    have B0 : Q.B0 = ⊤ := by
      have : Subsingleton (Q.A ⧸ Q.A0) := QuotientGroup.subsingleton_iff.mpr h
      have : Subsingleton (Q.B ⧸ Q.B0) := Q.theta.symm.toEquiv.subsingleton
      exact QuotientGroup.subsingleton_iff.mp this
    ext ⟨a, b⟩
    rw [GoursatData.mem_subgroup, GoursatData.mem_subgroup]
    constructor
    · rintro ⟨ha, hb, _⟩
      have : Subsingleton (Q.B ⧸ Q.B0) := QuotientGroup.subsingleton_iff.mpr B0
      exact ⟨ha, hb, Subsingleton.elim _ _⟩
    · rintro ⟨ha, hb, _⟩
      have : Subsingleton (Q.B ⧸ (⊤ : Subgroup Q.B)) := QuotientGroup.subsingleton_iff.mpr rfl
      exact ⟨ha, hb, Subsingleton.elim _ _⟩
  right_inv _ := rfl

lemma count_bound [Finite G] [Finite H] :
    Nat.card (Subgroup G) * Nat.card (Subgroup H) ≤ Nat.card (Subgroup (G × H)) ∧
    (Nat.card (Subgroup (G × H)) = Nat.card (Subgroup G) * Nat.card (Subgroup H) ↔
      ∀ (s : Sec G) (t : Sec H), Nontrivial (Quo s) → IsEmpty (Quo s ≃* Quo t)) := by
  have : Finite (GoursatData G H) := Finite.of_equiv _ (subEquiv (G := G) (H := H)).symm
  have split : Nat.card (Subgroup (G × H)) =
      Nat.card (Subgroup G) * Nat.card (Subgroup H) +
        Nat.card {Q : GoursatData G H // ¬ Q.A0 = ⊤} := by
    classical
    rw [← Nat.card_prod, ← Nat.card_congr trivEquiv, ← Nat.card_sum, ← Nat.card_congr subEquiv]
    exact Nat.card_congr (Equiv.sumCompl _).symm
  refine ⟨by omega, ?_⟩
  have : (Nat.card {Q : GoursatData G H // ¬ Q.A0 = ⊤} = 0) ↔
      IsEmpty {Q : GoursatData G H // ¬ Q.A0 = ⊤} := by
    rw [Finite.card_eq_zero_iff]
  rw [split]
  constructor
  · intro h s t nt
    have h0 := this.mp (by omega)
    refine ⟨fun e => h0.false ⟨dataEquiv.symm ⟨s, t, e⟩, ?_⟩⟩
    change ¬ s.2.val = ⊤
    intro top
    have : Subsingleton (Quo s) := QuotientGroup.subsingleton_iff.mpr top
    exact false_of_nontrivial_of_subsingleton (Quo s)
  · intro h
    have : IsEmpty {Q : GoursatData G H // ¬ Q.A0 = ⊤} := by
      refine ⟨fun ⟨Q, ne⟩ => ?_⟩
      have nt : Nontrivial (Q.A ⧸ Q.A0) := by
        by_contra c
        rw [not_nontrivial_iff_subsingleton] at c
        exact ne (QuotientGroup.subsingleton_iff.mp c)
      exact (h ⟨Q.A, Q.A0, Q.normalA⟩ ⟨Q.B, Q.B0, Q.normalB⟩ nt).false Q.theta
    have z := Nat.card_of_isEmpty (α := {Q : GoursatData G H // ¬ Q.A0 = ⊤})
    omega

end Count

/-- grp.products.false-subgroup-count-multiplies.witness -/
theorem count_witness :
    Nat.card (Subgroup C2) = 2 ∧ Nat.card (Subgroup (C2 × C2)) = 5 ∧
    Nat.card (Subgroup S3) = 6 ∧ Nat.card (Subgroup (S3 × C2)) = 16 ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        Nat.card (Subgroup (G × H)) = Nat.card (Subgroup G) * Nat.card (Subgroup H)) ∧
    (∀ (G H : Type) [Group G] [Group H] (Q : GoursatData G H),
        (∃ (A : Subgroup G) (B : Subgroup H), Q.subgroup = A.prod B) ↔ Q.A0 = ⊤) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H]
        [Fintype (Sec G)] [Fintype (Sec H)],
        Nat.card (Subgroup (G × H)) = ∑ s : Sec G, ∑ t : Sec H, Nat.card (Quo s ≃* Quo t)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
        Nat.card (Subgroup G) * Nat.card (Subgroup H) ≤ Nat.card (Subgroup (G × H)) ∧
        (Nat.card (Subgroup (G × H)) = Nat.card (Subgroup G) * Nat.card (Subgroup H) ↔
          ∀ (s : Sec G) (t : Sec H), Nontrivial (Quo s) → IsEmpty (Quo s ≃* Quo t))) := by
  refine ⟨count_C2, count_C2C2, count_S3, count_S3C2, ?_,
    fun G H _ _ Q => product_iff Q, fun G H _ _ _ _ _ _ => sum_formula,
    fun G H _ _ _ _ => count_bound⟩
  intro h
  have := h C2 C2
  rw [count_C2C2, count_C2] at this
  omega

end Arche.Lessons.Sol.L4.B45
