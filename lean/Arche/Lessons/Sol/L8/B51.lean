import Mathlib
import Arche.Lessons.Sol.L8.B50

/-!
Certificates for worked solutions: building a semidirect product 8-14 and checking on generators 1.
-/

namespace Arche.Lessons.Sol.L8.B51

open SemidirectProduct
open scoped SemidirectProduct
open Arche.Lessons.Sol.L8.B50 (Cyc act act_int act_gen mu mu_apply mu_pow mu_one mu_inj card_sd
  noncomm_sd card_aut exists_t)

universe u

/-! ### Common tools -/

/-- The homomorphism from `C_m` sending the generator to `s`, where `s ^ m = 1`. -/
def genHom {H : Type*} [Group H] (m : ℕ) (s : H) (h : s ^ m = 1) : Cyc m →* H :=
  AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift m ⟨(zpowersHom H s).toAdditiveRight,
      by
        show Additive.ofMul (s ^ (m : ℤ)) = 0
        rw [zpow_natCast, h]; rfl⟩)

lemma genHom_int {H : Type*} [Group H] (m : ℕ) (s : H) (h : s ^ m = 1) (k : ℤ) :
    genHom m s h (Multiplicative.ofAdd (k : ZMod m)) = s ^ k := by
  show Additive.toMul (ZMod.lift m _ (k : ZMod m)) = s ^ k
  rw [ZMod.lift_coe]; rfl

lemma genHom_apply {H : Type*} [Group H] (m : ℕ) [NeZero m] (s : H) (h : s ^ m = 1) (g : Cyc m) :
    genHom m s h g = s ^ g.toAdd.val := by
  have hg : g = Multiplicative.ofAdd (((g.toAdd.val : ℕ) : ℤ) : ZMod m) := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [hg, genHom_int]
  rw [zpow_natCast]

lemma act_apply' {N : Type*} [Group N] (m : ℕ) [NeZero m] (α : MulAut N) (h : α ^ m = 1)
    (g : Cyc m) : act m α h g = α ^ g.toAdd.val := by
  have hg : g = Multiplicative.ofAdd (((g.toAdd.val : ℕ) : ℤ) : ZMod m) := by
    apply Multiplicative.toAdd.injective; simp
  conv_lhs => rw [hg, act_int]
  rw [zpow_natCast]

/-- A homomorphism out of `N ⋊ C_m`, from one on `N` and an image of the generator. -/
def sdLift {N H : Type*} [Group N] [Group H] (m : ℕ) [NeZero m] (α : MulAut N) (hα : α ^ m = 1)
    (fn : N →* H) (s : H) (hs : s ^ m = 1) (hc : ∀ x, fn (α x) = s * fn x * s⁻¹) :
    N ⋊[act m α hα] Cyc m →* H :=
  SemidirectProduct.lift fn (genHom m s hs) (by
    intro g
    have key : ∀ (k : ℕ) (x : N), fn ((α ^ k) x) = s ^ k * fn x * (s ^ k)⁻¹ := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ, MulAut.mul_apply, ih, hc, pow_succ]
        group
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [act_apply', genHom_apply]
    exact key _ x)

lemma sdLift_apply {N H : Type*} [Group N] [Group H] (m : ℕ) [NeZero m] (α : MulAut N)
    (hα : α ^ m = 1) (fn : N →* H) (s : H) (hs : s ^ m = 1)
    (hc : ∀ x, fn (α x) = s * fn x * s⁻¹) (g : N ⋊[act m α hα] Cyc m) :
    sdLift m α hα fn s hs hc g = fn g.left * s ^ g.right.toAdd.val := by
  show fn g.left * genHom m s hs g.right = _
  rw [genHom_apply]

lemma card_cyc (n : ℕ) : Nat.card (Cyc n) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- There is a non-abelian group of order `n`. -/
def NonAb (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ∃ x y : G, x * y ≠ y * x

/-- Every group of order `n` is abelian. -/
def Ab (n : ℕ) : Prop :=
  ∀ (G : Type u) [Group G], Nat.card G = n → ∀ x y : G, x * y = y * x

lemma two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Semidirect product 8 -/

def u7 : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)

lemma hu7 : mu u7 ^ 3 = 1 := by
  have : u7 ^ 3 = 1 := by decide
  rw [mu_pow, this, mu_one]

abbrev G21 := Cyc 7 ⋊[act 3 (mu u7) hu7] Cyc 3

def tr : Cyc 7 →* Equiv.Perm (ZMod 7) where
  toFun x := Equiv.addLeft x.toAdd
  map_one' := by
    refine Equiv.ext fun y => ?_
    simp
  map_mul' a b := by
    refine Equiv.ext fun y => ?_
    simp

def dbl : Equiv.Perm (ZMod 7) where
  toFun y := 2 * y
  invFun y := 4 * y
  left_inv := by decide
  right_inv := by decide

/-- x.tech.build-a-semidirect-product.08.solution -/
theorem sd08 :
    (∃ α : MulAut (Cyc 7), ∃ h : α ^ 3 = 1, (∀ x, α x = x ^ 2) ∧
      ∃ π : Cyc 7 ⋊[act 3 α h] Cyc 3 →* Equiv.Perm (ZMod 7), Function.Injective π ∧
        (∀ (g : Cyc 7 ⋊[act 3 α h] Cyc 3) (y : ZMod 7),
          π g y = 2 ^ g.right.toAdd.val * y + g.left.toAdd) ∧
        ∃ ρ : Cyc 7 ⋊[act 3 α h] Cyc 3 →* Equiv.Perm (Fin 7), Function.Injective ρ) ∧
    Nat.factorial 6 = 2 ^ 4 * 3 ^ 2 * 5 ∧ ¬ 7 ∣ Nat.factorial 6 ∧
    (∀ (G : Type u) [Group G], Nat.card G = 21 →
      ∀ f : G →* Equiv.Perm (Fin 6), ¬ Function.Injective f) := by
  have hsq : ∀ x : Cyc 7, mu u7 x = x ^ 2 := by decide
  have hs : dbl ^ 3 = 1 := by decide
  have hc : ∀ x, tr (mu u7 x) = dbl * tr x * dbl⁻¹ := by decide
  let π : G21 →* Equiv.Perm (ZMod 7) := sdLift 3 (mu u7) hu7 tr dbl hs hc
  have hπ : ∀ (g : G21) (y : ZMod 7), π g y = 2 ^ g.right.toAdd.val * y + g.left.toAdd := by
    intro g y
    have hd : ∀ (k : Fin 3) (y : ZMod 7), (dbl ^ k.val) y = 2 ^ k.val * y := by decide
    show (sdLift 3 (mu u7) hu7 tr dbl hs hc g) y = _
    rw [sdLift_apply, Equiv.Perm.mul_apply]
    show g.left.toAdd + (dbl ^ g.right.toAdd.val) y = _
    rw [add_comm]
    exact congrArg (· + g.left.toAdd) (hd g.right.toAdd y)
  have inj : Function.Injective π := by
    refine (injective_iff_map_eq_one π).2 ?_
    intro ⟨a, b⟩ h
    rw [show π ⟨a, b⟩ = tr a * dbl ^ b.toAdd.val from sdLift_apply _ _ _ _ _ _ _ _] at h
    have key : ∀ (a : Cyc 7) (b : Cyc 3), tr a * dbl ^ b.toAdd.val = 1 → a = 1 ∧ b = 1 := by
      decide
    obtain ⟨rfl, rfl⟩ := key a b h
    rfl
  refine ⟨⟨mu u7, hu7, hsq, π, inj, hπ, ?_⟩, by decide, by decide, ?_⟩
  · let e : Equiv.Perm (ZMod 7) ≃* Equiv.Perm (Fin 7) :=
      (Equiv.refl (Fin 7) : ZMod 7 ≃ Fin 7).permCongrHom
    exact ⟨e.toMonoidHom.comp π, e.injective.comp inj⟩
  · intro G _ hG f hf
    have h := Subgroup.card_dvd_of_injective f hf
    rw [hG, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
    exact absurd h (by decide)

/-! ### Semidirect product 9 -/

lemma pow_one_add (p : ℕ) : ((1 : ZMod (p ^ 2)) + p) ^ p = 1 := by
  have h0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h : ∀ k : ℕ, ((1 : ZMod (p ^ 2)) + p) ^ k = 1 + k * p := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ ((1 : ZMod (p ^ 2)) + p), ih]
      push_cast
      linear_combination (k : ZMod (p ^ 2)) * h0
  rw [h, ← pow_two, h0, add_zero]

lemma cast_ne_zero_sq (p : ℕ) (hp : p.Prime) : (p : ZMod (p ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd hp.pos h
  have := hp.two_le
  nlinarith

lemma cube_cyclic (p : ℕ) (hp : p.Prime) :
    ∃ u : (ZMod (p ^ 2))ˣ, u.val = 1 + (p : ZMod (p ^ 2)) ∧ u.val ^ p = 1 ∧ u.val ≠ 1 ∧
      ∃ h : mu u ^ p = 1,
        act p (mu u) h (Multiplicative.ofAdd 1) = mu u ∧ act p (mu u) h ≠ 1 ∧
        Nat.card (Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p) = p ^ 3 ∧
        (∃ x y : Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p, x * y ≠ y * x) ∧
        orderOf (inl (Multiplicative.ofAdd 1) : Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p) = p ^ 2 := by
  have hpow := pow_one_add p
  have hmul : ((1 : ZMod (p ^ 2)) + p) * (1 + p) ^ (p - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_le, hpow]
  let u : (ZMod (p ^ 2))ˣ := Units.mkOfMulEqOne _ _ hmul
  have hu : u.val = 1 + (p : ZMod (p ^ 2)) := rfl
  have hne : u.val ≠ 1 := by
    rw [hu]; intro h
    exact cast_ne_zero_sq p hp (by simpa using h)
  have hup : u ^ p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hpow]; rfl)
  have h : mu u ^ p = 1 := by rw [mu_pow, hup, mu_one]
  have hmove : mu u (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
    intro e
    have := congrArg Multiplicative.toAdd e
    rw [mu_apply] at this
    exact hne (by simpa using this)
  refine ⟨u, hu, by rw [hu, hpow], hne, h, act_gen _ _ _, ?_, ?_, ?_, ?_⟩
  · intro e
    have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
    rw [act_gen] at this
    exact hmove (by rw [this]; rfl)
  · rw [card_sd, card_cyc, card_cyc, ← pow_succ]
  · refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ?_
    rw [act_gen]; exact hmove
  · rw [orderOf_injective _ inl_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- The shear action `(x, y) ↦ (x + j y, y)` of `C_p` on `(ℤ/p)²`. -/
def shear (p : ℕ) : Cyc p →* MulAut (Multiplicative (ZMod p × ZMod p)) where
  toFun j :=
    { toFun := fun v => Multiplicative.ofAdd (v.toAdd.1 + j.toAdd * v.toAdd.2, v.toAdd.2)
      invFun := fun v => Multiplicative.ofAdd (v.toAdd.1 - j.toAdd * v.toAdd.2, v.toAdd.2)
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        show v.toAdd.1 + j.toAdd * v.toAdd.2 - j.toAdd * v.toAdd.2 = v.toAdd.1
        ring
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        show v.toAdd.1 - j.toAdd * v.toAdd.2 + j.toAdd * v.toAdd.2 = v.toAdd.1
        ring
      map_mul' := fun v w => by
        apply Multiplicative.toAdd.injective
        refine Prod.ext ?_ rfl
        show v.toAdd.1 + w.toAdd.1 + j.toAdd * (v.toAdd.2 + w.toAdd.2) =
          v.toAdd.1 + j.toAdd * v.toAdd.2 + (w.toAdd.1 + j.toAdd * w.toAdd.2)
        ring }
  map_one' := by
    refine MulEquiv.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ rfl
    show v.toAdd.1 + 0 * v.toAdd.2 = v.toAdd.1
    ring
  map_mul' a b := by
    refine MulEquiv.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    refine Prod.ext ?_ rfl
    show v.toAdd.1 + (a.toAdd + b.toAdd) * v.toAdd.2 =
      v.toAdd.1 + b.toAdd * v.toAdd.2 + a.toAdd * v.toAdd.2
    ring

lemma shear_group (p : ℕ) (hp : p.Prime) :
    Nat.card (Multiplicative (ZMod p × ZMod p) ⋊[shear p] Cyc p) = p ^ 3 ∧
    (∃ x y : Multiplicative (ZMod p × ZMod p) ⋊[shear p] Cyc p, x * y ≠ y * x) ∧
    (p ≠ 2 → ∀ g : Multiplicative (ZMod p × ZMod p) ⋊[shear p] Cyc p, g ^ p = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [card_sd, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, card_cyc]
    ring
  · refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (0, 1)) ?_
    intro e
    have := congrArg (fun z => z.toAdd.1) e
    change (0 : ZMod p) + 1 * 1 = 0 at this
    simp at this
  · intro hp2 g
    have key : ∀ m : ℕ,
        (g ^ m).left.toAdd.1 = m * g.left.toAdd.1
            + (m.choose 2 : ℕ) * (g.right.toAdd * g.left.toAdd.2) ∧
        (g ^ m).left.toAdd.2 = m * g.left.toAdd.2 ∧
        (g ^ m).right.toAdd = m * g.right.toAdd := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero]
        refine ⟨?_, ?_, ?_⟩
        · show (0 : ZMod p) = _
          simp
        · show (0 : ZMod p) = _
          simp
        · show (0 : ZMod p) = _
          simp
      | succ m ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        rw [pow_succ]
        have hc : (m + 1).choose 2 = m.choose 2 + m := by
          rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
        refine ⟨?_, ?_, ?_⟩
        · show (g ^ m).left.toAdd.1 + (g.left.toAdd.1 + (g ^ m).right.toAdd * g.left.toAdd.2) = _
          rw [h1, h3, hc]; push_cast; ring
        · show (g ^ m).left.toAdd.2 + g.left.toAdd.2 = _
          rw [h2]; push_cast; ring
        · show (g ^ m).right.toAdd + g.right.toAdd = _
          rw [h3]; push_cast; ring
    have hch : (p.choose 2 : ZMod p) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      have := hp.two_le
      exact hp.dvd_choose_self (by norm_num) (by omega)
    obtain ⟨h1, h2, h3⟩ := key p
    rw [ZMod.natCast_self, zero_mul] at h1 h2 h3
    rw [hch, zero_mul, add_zero] at h1
    refine SemidirectProduct.ext ?_ ?_
    · apply Multiplicative.toAdd.injective
      exact Prod.ext h1 h2
    · apply Multiplicative.toAdd.injective
      exact h3

lemma d4 (u : (ZMod 4)ˣ) (h : mu u ^ 2 = 1) (hu : u.val = 3) :
    Nonempty (Cyc 4 ⋊[act 2 (mu u) h] Cyc 2 ≃* DihedralGroup 4) := by
  let fn : Cyc 4 →* DihedralGroup 4 :=
    { toFun := fun x => DihedralGroup.r x.toAdd, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hs : (DihedralGroup.sr 0 : DihedralGroup 4) ^ 2 = 1 := by decide
  have hinv : ∀ x : Cyc 4, mu u x = x⁻¹ := by
    have : u = -1 := Units.ext (by rw [hu]; decide)
    subst this
    decide
  have hc : ∀ x, fn (mu u x) = DihedralGroup.sr 0 * fn x * (DihedralGroup.sr 0)⁻¹ := by
    intro x; rw [hinv]; revert x; decide
  let F := sdLift 2 (mu u) h fn _ hs hc
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 ?_
    intro ⟨a, b⟩ e
    rw [show F ⟨a, b⟩ = fn a * (DihedralGroup.sr 0) ^ b.toAdd.val from
      sdLift_apply _ _ _ _ _ _ _ _] at e
    have key : ∀ (a : Cyc 4) (b : Cyc 2), fn a * (DihedralGroup.sr 0) ^ b.toAdd.val = 1 →
        a = 1 ∧ b = 1 := by decide
    obtain ⟨rfl, rfl⟩ := key a b e
    rfl
  refine ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).2 ⟨inj, ?_⟩)⟩
  rw [card_sd, card_cyc, card_cyc, DihedralGroup.nat_card]

/-- x.tech.build-a-semidirect-product.09.solution -/
theorem sd09 :
    (∀ p : ℕ, p.Prime →
      Nat.Coprime (1 + p) (p ^ 2) ∧
      ∃ u : (ZMod (p ^ 2))ˣ, u.val = 1 + (p : ZMod (p ^ 2)) ∧ u.val ^ p = 1 ∧ u.val ≠ 1 ∧
        ∃ h : mu u ^ p = 1,
          act p (mu u) h (Multiplicative.ofAdd 1) = mu u ∧ act p (mu u) h ≠ 1 ∧
          Nat.card (Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p) = p ^ 3 ∧
          (∃ x y : Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p, x * y ≠ y * x) ∧
          orderOf (inl (Multiplicative.ofAdd 1) : Cyc (p ^ 2) ⋊[act p (mu u) h] Cyc p)
            = p ^ 2) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∃ (G : Type) (_ : Group G), Nat.card G = p ^ 3 ∧
      (∃ x y : G, x * y ≠ y * x) ∧ (∀ g : G, g ^ p = 1) ∧ (∀ g : G, orderOf g ≠ p ^ 2) ∧
      ¬ ∃ H : Subgroup G, IsCyclic H ∧ Nat.card H = p ^ 2) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ p ^ 2 - 1 ∧ Nat.card (MulAut (Cyc (p ^ 2))) = p * (p - 1)) ∧
    (∀ (u : (ZMod 4)ˣ) (h : mu u ^ 2 = 1), u.val = 3 →
      Nonempty (Cyc 4 ⋊[act 2 (mu u) h] Cyc 2 ≃* DihedralGroup 4)) := by
  refine ⟨fun p hp => ⟨?_, cube_cyclic p hp⟩, fun p hp hp2 => ?_, fun p hp => ⟨?_, ?_⟩, d4⟩
  · refine Nat.Coprime.pow_right _ ?_
    simp
  · obtain ⟨h1, h2, h3⟩ := shear_group p hp
    have h4 := h3 hp2
    have hno : ∀ g : Multiplicative (ZMod p × ZMod p) ⋊[shear p] Cyc p, orderOf g ≠ p ^ 2 := by
      intro g e
      have := Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (h4 g))
      have := hp.two_le
      nlinarith
    refine ⟨_, inferInstance, h1, h2, h4, hno, ?_⟩
    rintro ⟨H, hH, hc⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    exact hno g.val (by rw [Subgroup.orderOf_coe, hg, hc])
  · intro h
    have h1 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
    have := Nat.dvd_sub h1 h
    rw [Nat.sub_sub_self h2, Nat.dvd_one] at this
    exact hp.one_lt.ne' this
  · have : NeZero p := ⟨hp.ne_zero⟩
    rw [card_aut, Nat.totient_prime_pow hp two_pos]
    simp

/-! ### Semidirect product 10 -/

abbrev S3 := Equiv.Perm (Fin 3)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma inner3 (α : MulAut S3) : ∃ n : S3, ∀ x, α x = n * x * n⁻¹ := by
  have key0 : ∀ a : S3, a ^ 2 = 1 → a ≠ 1 → ∀ b : S3, b ^ 3 = 1 → b ≠ 1 →
      ∃ n : S3, n * Equiv.swap 0 1 * n⁻¹ = a ∧ n * finRotate 3 * n⁻¹ = b := by decide
  have gen0 : ∀ x : S3, ∃ i : Fin 3,
      x = finRotate 3 ^ i.val ∨ x = finRotate 3 ^ i.val * Equiv.swap 0 1 := by decide
  obtain ⟨s, es⟩ : ∃ s : S3, s = Equiv.swap 0 1 := ⟨_, rfl⟩
  obtain ⟨r, er⟩ : ∃ r : S3, r = finRotate 3 := ⟨_, rfl⟩
  rw [← es, ← er] at key0 gen0
  have hs : s ^ 2 = 1 := by rw [es]; decide
  have hr : r ^ 3 = 1 := by rw [er]; decide
  have hs1 : s ≠ 1 := by rw [es]; decide
  have hr1 : r ≠ 1 := by rw [er]; decide
  obtain ⟨n, h1, h2⟩ := key0 (α s) (by rw [← map_pow, hs, map_one])
    (fun h => hs1 (α.injective (by rw [h, map_one])))
    (α r) (by rw [← map_pow, hr, map_one]) (fun h => hr1 (α.injective (by rw [h, map_one])))
  refine ⟨n, fun x => ?_⟩
  have e1 : α s = MulAut.conj n s := by rw [MulAut.conj_apply]; exact h1.symm
  have e2 : α r = MulAut.conj n r := by rw [MulAut.conj_apply]; exact h2.symm
  have : α x = MulAut.conj n x := by
    obtain ⟨i, hx | hx⟩ := gen0 x <;> rw [hx]
    · rw [map_pow, map_pow, e2]
    · rw [map_mul, map_mul, map_pow, map_pow, e1, e2]
  rw [this, MulAut.conj_apply]

lemma center3 (z : S3) (h : ∀ x, z * x = x * z) : z = 1 := by
  revert z; decide

lemma card_aut3 : Nat.card (MulAut S3) = 6 := by
  have : Function.Bijective (MulAut.conj : S3 →* MulAut S3) := by
    constructor
    · refine (injective_iff_map_eq_one _).2 fun a ha => center3 a fun x => ?_
      have := DFunLike.congr_fun ha x
      rw [MulAut.conj_apply, MulAut.one_apply] at this
      rw [← mul_inv_eq_iff_eq_mul]; exact this
    · intro α
      obtain ⟨n, hn⟩ := inner3 α
      exact ⟨n, MulEquiv.ext fun x => by rw [MulAut.conj_apply, hn]⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- x.tech.build-a-semidirect-product.10.solution -/
theorem sd10 :
    (∀ α : MulAut S3, ∃ n : S3, ∀ x, α x = n * x * n⁻¹) ∧ Nat.card (MulAut S3) = 6 ∧
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], Nonempty (N ≃* S3) →
      Nat.card (G ⧸ N) = 2 → Nonempty (G ≃* S3 × Cyc 2)) := by
  refine ⟨inner3, card_aut3, ?_⟩
  intro G _ N _ ⟨e⟩ hi
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have hN : Nat.card N = 6 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have hG : Nat.card G = 12 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hi, hN]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let K : Subgroup G := Subgroup.centralizer (N : Set G)
  have comm : ∀ (n : N) (k : K), Commute (N.subtype n) (K.subtype k) := fun n k =>
    k.2 n.1 n.2
  let F : N × K →* G := MonoidHom.noncommCoprod N.subtype K.subtype comm
  have hF : ∀ p : N × K, F p = (p.1 : G) * (p.2 : G) := fun p => rfl
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 ?_
    rintro ⟨n, k⟩ h
    rw [hF] at h
    have hk : (k : G) = (n : G)⁻¹ := eq_inv_of_mul_eq_one_right h
    have hz : e n = 1 := by
      refine center3 _ fun x => ?_
      obtain ⟨m, rfl⟩ := e.surjective x
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      have : (m : G) * (n : G)⁻¹ = (n : G)⁻¹ * m := by
        rw [← hk]; exact k.2 m.1 m.2
      show (n : G) * m = m * n
      calc (n : G) * m = n * (m * (n : G)⁻¹) * n := by group
        _ = m * n := by rw [this]; group
    have hn : n = 1 := e.injective (by rw [hz, map_one])
    subst hn
    have : k = 1 := Subtype.ext (by rw [hk]; simp)
    rw [this]
    rfl
  have surj : Function.Surjective F := by
    intro g
    let α : MulAut N := MulAut.conjNormal g
    obtain ⟨m, hm⟩ := inner3 ((e.symm.trans α).trans e)
    let n : N := e.symm m
    have hk : (n : G)⁻¹ * g ∈ K := by
      intro x hx
      have h1 := hm (e ⟨x, hx⟩)
      simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h1
      have h2 : α ⟨x, hx⟩ = n * ⟨x, hx⟩ * n⁻¹ := by
        apply e.injective
        rw [h1, map_mul, map_mul, map_inv]
        simp [n]
      have h3 : g * x * g⁻¹ = n * x * (n : G)⁻¹ := by
        have := congrArg Subtype.val h2
        simpa [α, MulAut.conjNormal_apply] using this
      calc x * ((n : G)⁻¹ * g) = (n : G)⁻¹ * (n * x * (n : G)⁻¹) * g := by group
        _ = (n : G)⁻¹ * g * x := by rw [← h3]; group
    refine ⟨(n, ⟨_, hk⟩), ?_⟩
    rw [hF]
    exact mul_inv_cancel_left _ _
  let E : N × K ≃* G := MulEquiv.ofBijective F ⟨inj, surj⟩
  have hK : Nat.card K = 2 := by
    have := Nat.card_congr E.toEquiv
    rw [Nat.card_prod, hN, hG] at this
    omega
  have := two
  let eK : K ≃* Cyc 2 := mulEquivOfPrimeCardEq hK (card_cyc 2)
  exact ⟨E.symm.trans (MulEquiv.prodCongr e eK)⟩

/-! ### Semidirect product 11 -/

/-- x.tech.build-a-semidirect-product.11.solution -/
theorem sd11 :
    ∃ ι : MulAut (Cyc 7), (∀ x, ι x = x⁻¹) ∧ ι ≠ 1 ∧ ι ^ 2 = 1 ∧ ∃ h : ι ^ 4 = 1,
      act 4 ι h (Multiplicative.ofAdd 1) = ι ∧ act 4 ι h ≠ 1 ∧
      Nat.card (Cyc 7 ⋊[act 4 ι h] Cyc 4) = 28 ∧
      (∃ x y : Cyc 7 ⋊[act 4 ι h] Cyc 4, x * y ≠ y * x) ∧
      (∀ g : Cyc 7 ⋊[act 4 ι h] Cyc 4, orderOf g = 2 ↔ g = ⟨1, Multiplicative.ofAdd 2⟩) ∧
      Nonempty (Cyc 7 ⋊[act 4 ι h] Cyc 4 ≃* QuaternionGroup 7) := by
  have hinv : ∀ x : Cyc 7, mu (-1 : (ZMod 7)ˣ) x = x⁻¹ := by decide
  have h2 : mu (-1 : (ZMod 7)ˣ) ^ 2 = 1 := by
    have : (-1 : (ZMod 7)ˣ) ^ 2 = 1 := by decide
    rw [mu_pow, this, mu_one]
  have h4 : mu (-1 : (ZMod 7)ˣ) ^ 4 = 1 := by
    have : (-1 : (ZMod 7)ˣ) ^ 4 = 1 := by decide
    rw [mu_pow, this, mu_one]
  have hmove : mu (-1 : (ZMod 7)ˣ) (Multiplicative.ofAdd 1) ≠ Multiplicative.ofAdd 1 := by
    rw [hinv]; decide
  have hne : mu (-1 : (ZMod 7)ˣ) ≠ 1 := fun e => hmove (by rw [e]; rfl)
  let fn : Cyc 7 →* QuaternionGroup 7 :=
    { toFun := fun x => QuaternionGroup.a (2 * (x.toAdd.val : ZMod 14))
      map_one' := by decide
      map_mul' := by decide }
  have hs : (QuaternionGroup.xa 0 : QuaternionGroup 7) ^ 4 = 1 := by decide
  have hc : ∀ x, fn (mu (-1 : (ZMod 7)ˣ) x)
      = QuaternionGroup.xa 0 * fn x * (QuaternionGroup.xa 0)⁻¹ := by
    intro x; rw [hinv]; revert x; decide
  let F := sdLift 4 _ h4 fn _ hs hc
  have inj : Function.Injective F := by
    refine (injective_iff_map_eq_one F).2 ?_
    intro ⟨a, b⟩ e
    rw [show F ⟨a, b⟩ = fn a * (QuaternionGroup.xa 0) ^ b.toAdd.val from
      sdLift_apply _ _ _ _ _ _ _ _] at e
    have key : ∀ (a : Cyc 7) (b : Cyc 4), fn a * (QuaternionGroup.xa 0) ^ b.toAdd.val = 1 →
        a = 1 ∧ b = 1 := by decide
    obtain ⟨rfl, rfl⟩ := key a b e
    rfl
  have hcard : Nat.card (Cyc 7 ⋊[act 4 _ h4] Cyc 4) = 28 := by
    rw [card_sd, card_cyc, card_cyc]
  let E : Cyc 7 ⋊[act 4 _ h4] Cyc 4 ≃* QuaternionGroup 7 :=
    MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).2 ⟨inj, by
      rw [hcard, Nat.card_eq_fintype_card, QuaternionGroup.card]⟩)
  refine ⟨_, hinv, hne, h2, h4, act_gen _ _ _, ?_, hcard, ?_, ?_, ⟨E⟩⟩
  · intro e
    have := DFunLike.congr_fun e (Multiplicative.ofAdd 1)
    rw [act_gen] at this
    exact hne this
  · refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ?_
    rw [act_gen]; exact hmove
  · intro g
    have := two
    have hq : ∀ y : QuaternionGroup 7, (y ^ 2 = 1 ∧ y ≠ 1) ↔ y = QuaternionGroup.a 7 := by decide
    have himg : E ⟨1, Multiplicative.ofAdd 2⟩ = QuaternionGroup.a 7 := by
      show F ⟨1, Multiplicative.ofAdd 2⟩ = _
      rw [show F ⟨1, Multiplicative.ofAdd 2⟩
          = fn 1 * (QuaternionGroup.xa 0) ^ (Multiplicative.ofAdd (2 : ZMod 4)).toAdd.val from
        sdLift_apply _ _ _ _ _ _ _ _, map_one, one_mul]
      decide
    rw [← MulEquiv.orderOf_eq E g, orderOf_eq_prime_iff, hq, ← himg, E.apply_eq_iff_eq]

/-! ### Semidirect product 12 -/

lemma mu_u7 : ∀ x : Cyc 7, mu u7 x = x ^ 2 := by decide

/-- x.tech.build-a-semidirect-product.12.solution -/
theorem sd12 (G : Type u) [Group G] (hG : Nat.card G = 21) (hna : ¬ ∀ x y : G, x * y = y * x) :
    Nat.card (Sylow 7 G) = 1 ∧
    ∃ α : MulAut (Cyc 7), ∃ h : α ^ 3 = 1, (∀ x, α x = x ^ 2) ∧
      Nonempty (G ≃* Cyc 7 ⋊[act 3 α h] Cyc 3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (by rw [hG]; norm_num)
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; norm_num)
  have hsyl : Nat.card (Sylow 7 G) = 1 := by
    obtain ⟨P⟩ : Nonempty (Sylow 7 G) := inferInstance
    have hf : (Nat.card G).factorization 7 = 1 := by
      rw [hG, show 21 = 7 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_self (by norm_num),
        Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 3)]
    have hP : Nat.card P = 7 := by rw [P.card_eq_multiplicity, hf, pow_one]
    have hi : (P : Subgroup G).index = 3 := by
      have := (P : Subgroup G).card_mul_index
      rw [show Nat.card (P : Subgroup G) = 7 from hP, hG] at this
      omega
    have h1 := P.card_dvd_index
    rw [hi] at h1
    have h2 := card_sylow_modEq_one 7 G
    rcases (Nat.dvd_prime Nat.prime_three).1 h1 with h | h
    · exact h
    · rw [h] at h2; exact absurd h2 (by decide)
  refine ⟨hsyl, ?_⟩
  have hPcard : Nat.card (Subgroup.zpowers a) = 7 := by rw [Nat.card_zpowers, ha]
  have hPn : (Subgroup.zpowers a).Normal := by
    refine Subgroup.normal_of_index_eq_minFac_card ?_
    have := (Subgroup.zpowers a).card_mul_index
    rw [hPcard, hG] at this
    rw [hG, show Nat.minFac 21 = 3 by norm_num]
    omega
  have gen : ∀ d : G, orderOf d = 3 → Subgroup.closure {a, d} = ⊤ := by
    intro d hd
    apply Subgroup.eq_top_of_card_eq
    have h7 : 7 ∣ Nat.card (Subgroup.closure {a, d}) := by
      have := Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure (Set.mem_insert a {d}))
      rwa [ha] at this
    have h3 : 3 ∣ Nat.card (Subgroup.closure {a, d}) := by
      have := Subgroup.orderOf_dvd_natCard _ (Subgroup.subset_closure
        (Set.mem_insert_of_mem a (Set.mem_singleton d)))
      rwa [hd] at this
    have h21 := Subgroup.card_subgroup_dvd_card (Subgroup.closure {a, d})
    rw [hG] at h21 ⊢
    exact Nat.dvd_antisymm h21 (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h7 h3)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, c * a * c⁻¹ = a ^ t := by
    have := hPn.conj_mem a (Subgroup.mem_zpowers a) c
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at this
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ht.symm⟩
  have iter : ∀ (k : ℕ), c ^ k * a * (c ^ k)⁻¹ = a ^ (t ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
        rw [pow_succ']; group
      rw [this, ih, ← conj_pow, ht, ← pow_mul, pow_succ']
  have hc3 : c ^ 3 = 1 := by rw [← hc]; exact pow_orderOf_eq_one c
  have ht3 : t ^ 3 ≡ 1 [MOD 7] := by
    have := iter 3
    rw [hc3, one_mul, inv_one, mul_one] at this
    have h : a ^ (t ^ 3) = a ^ 1 := by rw [pow_one]; exact this.symm
    rwa [pow_eq_pow_iff_modEq, ha] at h
  have hmod : ∀ s : ℕ, a ^ s = a ^ (s % 7) := fun s => by rw [← ha, pow_mod_orderOf]
  have hcases : t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 4 := by
    have h : (t % 7) ^ 3 % 7 = 1 := by
      have := ht3
      rw [Nat.ModEq, Nat.pow_mod] at this
      exact this
    have key : ∀ s < 7, s ^ 3 % 7 = 1 → s = 1 ∨ s = 2 ∨ s = 4 := by decide
    exact key _ (Nat.mod_lt _ (by norm_num)) h
  obtain ⟨d, hd, hda⟩ : ∃ d : G, orderOf d = 3 ∧ d * a * d⁻¹ = a ^ 2 := by
    rcases hcases with h | h | h
    · exfalso
      apply hna
      have hca : c * a = a * c := by
        rw [hmod, h, pow_one] at ht
        exact mul_inv_eq_iff_eq_mul.1 ht
      have : IsMulCommutative (Subgroup.closure {a, c}) := by
        refine Subgroup.isMulCommutative_closure ?_
        rintro x (rfl | rfl) y (rfl | rfl) _
        · exact Commute.refl _
        · exact hca.symm
        · exact hca
        · exact Commute.refl _
      intro x y
      have hx : x ∈ Subgroup.closure {a, c} := by rw [gen c hc]; trivial
      have hy : y ∈ Subgroup.closure {a, c} := by rw [gen c hc]; trivial
      have := mul_comm' (⟨x, hx⟩ : Subgroup.closure {a, c}) ⟨y, hy⟩
      exact congrArg Subtype.val this
    · exact ⟨c, hc, by rw [ht, hmod, h]⟩
    · refine ⟨c ^ 2, ?_, ?_⟩
      · exact orderOf_eq_prime (by rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hc3,
          one_pow]) (fun e => by
            have h1 : c ^ 3 = c := by rw [pow_succ, e, one_mul]
            rw [hc3] at h1
            rw [← h1, orderOf_one] at hc
            omega)
      · rw [iter 2, hmod, Nat.pow_mod, h]
  have hu : mu u7 ^ 3 = 1 := hu7
  have hsq := mu_u7
  have ha7 : a ^ 7 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  have hd3 : d ^ 3 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
  let fn : Cyc 7 →* G := genHom 7 a ha7
  have hcomp : ∀ x, fn (mu u7 x) = d * fn x * d⁻¹ := by
    intro x
    rw [hsq, map_pow]
    simp only [fn, genHom_apply]
    rw [← conj_pow, hda, ← pow_mul, ← pow_mul, mul_comm]
  let F := sdLift 3 (mu u7) hu fn d hd3 hcomp
  have surj : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← gen d hd, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · refine ⟨inl (Multiplicative.ofAdd 1), (SemidirectProduct.lift_inl _ _ _ _).trans ?_⟩
      simpa [fn] using genHom_int 7 x ha7 1
    · refine ⟨inr (Multiplicative.ofAdd 1), (SemidirectProduct.lift_inr _ _ _ _).trans ?_⟩
      simpa using genHom_int 3 x hd3 1
  have bij : Function.Bijective F := (Nat.bijective_iff_surjective_and_card F).2
    ⟨surj, by rw [card_sd, card_cyc, card_cyc, hG]⟩
  exact ⟨mu u7, hu, hsq, ⟨(MulEquiv.ofBijective F bij).symm⟩⟩

/-! ### Semidirect product 13 -/

abbrev V2 := Multiplicative (Fin 3 → ZMod 2)

def C : MulAut V2 where
  toFun v := Multiplicative.ofAdd ![v.toAdd 2, v.toAdd 0 + v.toAdd 2, v.toAdd 1]
  invFun v := Multiplicative.ofAdd ![v.toAdd 1 - v.toAdd 0, v.toAdd 2, v.toAdd 0]
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

lemma C_orbit : ∀ v w : V2, v ≠ 1 → w ≠ 1 → ∃ k : Fin 7, (C ^ k.val) v = w := by decide

def e1 : V2 := Multiplicative.ofAdd ![1, 0, 0]

/-- x.tech.build-a-semidirect-product.13.solution -/
theorem sd13 :
    Nat.card (GL (Fin 3) (ZMod 2)) = (8 - 1) * (8 - 2) * (8 - 4) ∧
    (8 - 1) * (8 - 2) * (8 - 4) = 7 * 24 ∧
    ∃ γ : MulAut V2, ∃ h : γ ^ 7 = 1, γ ≠ 1 ∧
      (γ e1 = Multiplicative.ofAdd ![0, 1, 0] ∧ (γ ^ 2) e1 = Multiplicative.ofAdd ![0, 0, 1] ∧
        (γ ^ 3) e1 = Multiplicative.ofAdd ![1, 1, 0] ∧
        (γ ^ 4) e1 = Multiplicative.ofAdd ![0, 1, 1] ∧
        (γ ^ 5) e1 = Multiplicative.ofAdd ![1, 1, 1] ∧
        (γ ^ 6) e1 = Multiplicative.ofAdd ![1, 0, 1]) ∧
      Nat.card (V2 ⋊[act 7 γ h] Cyc 7) = 56 ∧
      ∃ N : Subgroup (V2 ⋊[act 7 γ h] Cyc 7), ∃ _ : N.Normal, Nonempty (N ≃* V2) ∧
        Nonempty ((V2 ⋊[act 7 γ h] Cyc 7) ⧸ N ≃* Cyc 7) ∧
        ∀ M : Subgroup (V2 ⋊[act 7 γ h] Cyc 7), M.Normal → M ≤ N → M = ⊥ ∨ M = N := by
  have : Fact (Nat.Prime 2) := two
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_three]
  have h7 : C ^ 7 = 1 := by
    have : ∀ v : V2, (C ^ 7) v = v := by decide
    exact MulEquiv.ext this
  have hne : C ≠ 1 := by
    intro e
    have : C e1 ≠ e1 := by decide
    exact this (by rw [e]; rfl)
  refine ⟨C, h7, hne, by decide, ?_, ?_⟩
  · rw [card_sd, card_cyc, Nat.card_congr Multiplicative.toAdd]
    simp
  have hker : (inl : V2 →* V2 ⋊[act 7 C h7] Cyc 7).range = rightHom.ker :=
    range_inl_eq_ker_rightHom
  have hn : (inl : V2 →* V2 ⋊[act 7 C h7] Cyc 7).range.Normal := by
    rw [hker]; infer_instance
  refine ⟨_, hn, ⟨(MonoidHom.ofInjective inl_injective).symm⟩, ⟨?_⟩, ?_⟩
  · exact (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ rightHom_surjective)
  intro M hM hle
  by_cases hbot : M = ⊥
  · exact Or.inl hbot
  refine Or.inr (le_antisymm hle ?_)
  obtain ⟨⟨m, hm⟩, h⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hbot
  have hm1 : m ≠ 1 := fun e => h (Subtype.ext e)
  obtain ⟨v, hv⟩ := hle hm
  rintro _ ⟨w, rfl⟩
  by_cases hw : w = 1
  · rw [hw, map_one]; exact M.one_mem
  have hv1 : v ≠ 1 := by
    intro e
    rw [e, map_one] at hv
    exact hm1 hv.symm
  obtain ⟨k, hk⟩ := C_orbit v w hv1 hw
  have hcj : (inl w : V2 ⋊[act 7 C h7] Cyc 7)
      = inr (Multiplicative.ofAdd (((k.val : ℕ) : ℤ) : ZMod 7)) * inl v *
        (inr (Multiplicative.ofAdd (((k.val : ℕ) : ℤ) : ZMod 7)))⁻¹ := by
    rw [← map_inv inr, ← inl_aut, act_int, zpow_natCast, hk]
  rw [hcj]
  refine hM.conj_mem _ ?_ _
  rw [hv]; exact hm

/-! ### Semidirect product 14 -/

lemma nonab_mul {m : ℕ} (h : NonAb m) (k : ℕ) : NonAb (m * k) := by
  obtain ⟨G, _, hG, x, y, hxy⟩ := h
  refine ⟨G × Cyc k, inferInstance, by rw [Nat.card_prod, hG, card_cyc],
    (x, 1), (y, 1), fun e => hxy (congrArg Prod.fst e)⟩

lemma nonab_dvd {m n : ℕ} (h : NonAb m) (d : m ∣ n) : NonAb n := by
  obtain ⟨k, rfl⟩ := d
  exact nonab_mul h k

lemma nonab_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p - 1) : NonAb (p * q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) q
    (by rw [ZMod.card_units]; exact h)
  have hα : mu u ^ q = 1 := by rw [mu_pow, ← hu, pow_orderOf_eq_one, mu_one]
  refine ⟨Cyc p ⋊[act q (mu u) hα] Cyc q, inferInstance,
    by rw [card_sd, card_cyc, card_cyc], ?_⟩
  refine noncomm_sd _ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) ?_
  rw [act_gen]
  intro e
  have := congrArg Multiplicative.toAdd e
  rw [mu_apply] at this
  have h1 : u = 1 := Units.ext (by simpa using this)
  rw [h1, orderOf_one] at hu
  exact hq.one_lt.ne hu

def glAct {n p : ℕ} : GL (Fin n) (ZMod p) →* MulAut (Multiplicative (Fin n → ZMod p)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd ((g : Matrix (Fin n) (Fin n) (ZMod p)).mulVec v.toAdd)
      invFun := fun v =>
        Multiplicative.ofAdd ((g⁻¹ : GL (Fin n) (ZMod p)).val.mulVec v.toAdd)
      left_inv := fun v => by
        apply Multiplicative.toAdd.injective
        show (g⁻¹ : GL (Fin n) (ZMod p)).val.mulVec (g.val.mulVec v.toAdd) = v.toAdd
        rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun v => by
        apply Multiplicative.toAdd.injective
        show g.val.mulVec ((g⁻¹ : GL (Fin n) (ZMod p)).val.mulVec v.toAdd) = v.toAdd
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_mul' := fun v w => by
        apply Multiplicative.toAdd.injective
        show g.val.mulVec (v.toAdd + w.toAdd) = g.val.mulVec v.toAdd + g.val.mulVec w.toAdd
        rw [Matrix.mulVec_add] }
  map_one' := by
    refine MulEquiv.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    show Matrix.mulVec 1 v.toAdd = v.toAdd
    rw [Matrix.one_mulVec]
  map_mul' a b := by
    refine MulEquiv.ext fun v => ?_
    apply Multiplicative.toAdd.injective
    show (a.val * b.val).mulVec v.toAdd = a.val.mulVec (b.val.mulVec v.toAdd)
    rw [Matrix.mulVec_mulVec]

lemma nonab_p2q (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p + 1) : NonAb (p ^ 2 * q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hd : q ∣ Nat.card (GL (Fin 2) (ZMod p)) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
    refine Dvd.dvd.mul_right ?_ _
    have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      simpa using Nat.sq_sub_sq p 1
    simpa [this] using h.mul_right (p - 1)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := GL (Fin 2) (ZMod p)) q hd
  have hα : glAct g ^ q = 1 := by rw [← map_pow, ← hg, pow_orderOf_eq_one, map_one]
  have hmove : ∃ v, glAct g v ≠ v := by
    by_contra hn
    push Not at hn
    have h1 : g = 1 := by
      apply Units.ext
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have := congrArg Multiplicative.toAdd (hn (Multiplicative.ofAdd (Pi.single i 1)))
      rw [Units.val_one, Matrix.one_mulVec]
      exact this
    rw [h1, orderOf_one] at hg
    exact hq.one_lt.ne hg
  obtain ⟨v, hv⟩ := hmove
  refine ⟨Multiplicative (Fin 2 → ZMod p) ⋊[act q (glAct g) hα] Cyc q, inferInstance, ?_, ?_⟩
  · rw [card_sd, card_cyc, Nat.card_congr Multiplicative.toAdd]
    simp
  refine noncomm_sd _ (Multiplicative.ofAdd 1) v ?_
  rw [act_gen]; exact hv

lemma nonab_p3 (p : ℕ) (hp : p.Prime) : NonAb (p ^ 3) := by
  obtain ⟨h1, h2, -⟩ := shear_group p hp
  exact ⟨_, inferInstance, h1, h2⟩

lemma nonab_dih (m : ℕ) (hm : 3 ≤ m) : NonAb (2 * m) := by
  refine ⟨DihedralGroup m, inferInstance, DihedralGroup.nat_card, DihedralGroup.r 1,
    DihedralGroup.sr 0, fun e => ?_⟩
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at e
  have h := DihedralGroup.sr.inj e
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by
    push_cast
    linear_combination -h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd two_pos h2
  omega

lemma only_if (n : ℕ) (hn : n ≠ 0)
    (h : (∃ p, p.Prime ∧ 3 ≤ n.factorization p) ∨
      ∃ p q, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ q ∣ p ^ n.factorization p - 1) : NonAb n := by
  have big : ∀ p, p.Prime → 3 ≤ n.factorization p → NonAb n := fun p hp h =>
    nonab_dvd (nonab_p3 p hp) ((hp.pow_dvd_iff_le_factorization hn).2 h)
  rcases h with ⟨p, hp, h3⟩ | ⟨p, q, hp, hq, hpn, hqn, hd⟩
  · exact big p hp h3
  by_cases h3 : 3 ≤ n.factorization p
  · exact big p hp h3
  have h1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hn hpn
  have hpow : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hqp : q ≠ p := by
    rintro rfl
    have ha : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have hb : 1 ≤ q ^ n.factorization q := Nat.one_le_pow _ _ hq.pos
    have := Nat.dvd_sub ha hd
    rw [Nat.sub_sub_self hb, Nat.dvd_one] at this
    exact hq.one_lt.ne' this
  have cop : ∀ k, Nat.Coprime (p ^ k) q := fun k =>
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq).2 hqp.symm)
  have first : q ∣ p - 1 → NonAb n := fun h => by
    refine nonab_dvd (nonab_pq p q hp hq h) ?_
    have c : Nat.Coprime p q := by simpa using cop 1
    exact c.mul_dvd_of_dvd_of_dvd hpn hqn
  rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by omega) with a | a
  · rw [a, pow_one] at hd
    exact first hd
  · rw [a] at hd hpow
    have : p ^ 2 - 1 = (p + 1) * (p - 1) := by simpa using Nat.sq_sub_sq p 1
    rw [this] at hd
    rcases hq.dvd_mul.1 hd with h | h
    · exact nonab_dvd (nonab_p2q p q hp hq h) ((cop 2).mul_dvd_of_dvd_of_dvd hpow hqn)
    · exact first h

lemma ab_one : Ab.{u} 1 := by
  intro G _ hG x y
  have := (Nat.card_eq_one_iff_unique.1 hG).1
  exact Subsingleton.elim _ _

lemma ab_prime (p : ℕ) (hp : p.Prime) : Ab.{u} p := by
  intro G _ hG x y
  have : Fact p.Prime := ⟨hp⟩
  have := isCyclic_of_prime_card hG
  exact IsCyclic.commGroup.mul_comm x y

lemma ab_sq (p : ℕ) (hp : p.Prime) : Ab.{u} (p ^ 2) := by
  intro G _ hG x y
  have : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.commGroupOfCardEqPrimeSq (p := p) hG).mul_comm x y

lemma sylow_one (p m a : ℕ) [Fact p.Prime] (hm : ¬ p ∣ m) (hm0 : m ≠ 0)
    (hd : ∀ d ∈ m.divisors, d % p = 1 → d = 1) (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = p ^ a * m) :
    Nat.card (Sylow p G) = 1 ∧ ∀ P : Sylow p G, Nat.card P = p ^ a ∧ (P : Subgroup G).Normal := by
  have hp : p.Prime := Fact.out
  have hcard : ∀ P : Sylow p G, Nat.card P = p ^ a := by
    intro P
    rw [P.card_eq_multiplicity, hG,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have h1 : Nat.card (Sylow p G) = 1 := by
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hi : (P : Subgroup G).index = m := by
      have := (P : Subgroup G).card_mul_index
      rw [show Nat.card (P : Subgroup G) = p ^ a from hcard P, hG] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
    have hdvd := P.card_dvd_index
    rw [hi] at hdvd
    refine hd _ (Nat.mem_divisors.2 ⟨hdvd, hm0⟩) ?_
    have := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at this
    exact this
  refine ⟨h1, fun P => ⟨hcard P, ?_⟩⟩
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h1).1
  infer_instance

lemma ab_two (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2)
    (h1 : ∀ d ∈ (q ^ b).divisors, d % p = 1 → d = 1)
    (h2 : ∀ d ∈ (p ^ a).divisors, d % q = 1 → d = 1) : Ab.{u} (p ^ a * q ^ b) := by
  intro G _ hG x y
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hG]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero))
  have npq : ¬ p ∣ q ^ b := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h))
  have nqp : ¬ q ∣ p ^ a := fun h =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow h)).symm
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
  obtain ⟨cP, nP⟩ := (sylow_one p (q ^ b) a npq (pow_ne_zero _ hq.ne_zero) h1 G hG).2 P
  obtain ⟨cQ, nQ⟩ := (sylow_one q (p ^ a) b nqp (pow_ne_zero _ hp.ne_zero) h2 G
    (by rw [hG, mul_comm])).2 Q
  have abel : ∀ (r c : ℕ), r.Prime → (c = 1 ∨ c = 2) → ∀ H : Subgroup G, Nat.card H = r ^ c →
      ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
    intro r c hr hc H hH x hx y hy
    have key : ∀ u v : H, u * v = v * u := by
      rcases hc with rfl | rfl
      · exact ab_prime r hr H (by rw [hH, pow_one])
      · exact ab_sq r hr H hH
    exact congrArg Subtype.val (key ⟨x, hx⟩ ⟨y, hy⟩)
  have cop : Nat.Coprime (p ^ a) (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have cP' : Nat.card (P : Subgroup G) = p ^ a := cP
  have cQ' : Nat.card (Q : Subgroup G) = q ^ b := cQ
  have dis : Disjoint (P : Subgroup G) (Q : Subgroup G) := by
    rw [disjoint_iff, ← Subgroup.card_eq_one]
    have d1 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ p ^ a := by
      rw [← cP']; exact Subgroup.card_dvd_of_le inf_le_left
    have d2 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ q ^ b := by
      rw [← cQ']; exact Subgroup.card_dvd_of_le inf_le_right
    exact Nat.eq_one_of_dvd_coprimes cop d1 d2
  have top : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    refine Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_
    rw [hG]
    refine cop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [← cP']; exact Subgroup.card_dvd_of_le le_sup_left
    · rw [← cQ']; exact Subgroup.card_dvd_of_le le_sup_right
  have cross : ∀ u ∈ (P : Subgroup G), ∀ v ∈ (Q : Subgroup G), u * v = v * u :=
    fun u hu v hv => Subgroup.commute_of_normal_of_disjoint _ _ nP nQ dis u v hu hv
  have : IsMulCommutative (Subgroup.closure ((P : Set G) ∪ (Q : Set G))) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro u (hu | hu) v (hv | hv) _
    · exact abel p a hp ha _ cP' u hu v hv
    · exact cross u hu v hv
    · exact (cross v hv u hu).symm
    · exact abel q b hq hb _ cQ' u hu v hv
  have htop : Subgroup.closure ((P : Set G) ∪ (Q : Set G)) = ⊤ := by
    rw [eq_top_iff, ← top, sup_le_iff]
    exact ⟨fun u hu => Subgroup.subset_closure (Or.inl hu),
      fun v hv => Subgroup.subset_closure (Or.inr hv)⟩
  have mem : ∀ z : G, z ∈ Subgroup.closure ((P : Set G) ∪ (Q : Set G)) := by
    intro z; rw [htop]; trivial
  exact congrArg Subtype.val (mul_comm'
    (⟨x, mem x⟩ : Subgroup.closure ((P : Set G) ∪ (Q : Set G))) ⟨y, mem y⟩)

lemma ab_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h1 : ∀ d ∈ q.divisors, d % p = 1 → d = 1) (h2 : ∀ d ∈ p.divisors, d % q = 1 → d = 1) :
    Ab.{u} (p * q) := by
  have := ab_two.{u} p q 1 1 hp hq hpq (Or.inl rfl) (Or.inl rfl)
    (by rwa [pow_one]) (by rwa [pow_one])
  simpa using this

lemma ab45 : Ab.{u} 45 :=
  ab_two 3 5 2 1 Nat.prime_three (by norm_num) (by norm_num) (Or.inr rfl) (Or.inl rfl)
    (by decide) (by decide)

lemma ab_list : ∀ n ∈ [1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29], Ab.{u} n := by
  intro n hn
  have pr : ∀ p : ℕ, p.Prime → Ab.{u} p := ab_prime
  fin_cases hn
  · exact ab_one
  · exact pr 2 Nat.prime_two
  · exact pr 3 Nat.prime_three
  · exact ab_sq 2 Nat.prime_two
  · exact pr 5 (by norm_num)
  · exact pr 7 (by norm_num)
  · exact ab_sq 3 Nat.prime_three
  · exact pr 11 (by norm_num)
  · exact pr 13 (by norm_num)
  · exact ab_pq 3 5 Nat.prime_three (by norm_num) (by norm_num) (by decide) (by decide)
  · exact pr 17 (by norm_num)
  · exact pr 19 (by norm_num)
  · exact pr 23 (by norm_num)
  · exact ab_sq 5 (by norm_num)
  · exact pr 29 (by norm_num)

lemma nonab21 : NonAb 21 := exists_t 7 2 (by decide) (by decide)

lemma nonab27 : NonAb 27 := exists_t 9 4 (by decide) (by decide)

lemma nonab_list :
    ∀ n ∈ [6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30], NonAb n := by
  intro n hn
  fin_cases hn
  · exact nonab_dih 3 (by norm_num)
  · exact nonab_dih 4 (by norm_num)
  · exact nonab_dih 5 (by norm_num)
  · exact nonab_dih 6 (by norm_num)
  · exact nonab_dih 7 (by norm_num)
  · exact nonab_dih 8 (by norm_num)
  · exact nonab_dih 9 (by norm_num)
  · exact nonab_dih 10 (by norm_num)
  · exact nonab21
  · exact nonab_dih 11 (by norm_num)
  · exact nonab_dih 12 (by norm_num)
  · exact nonab_dih 13 (by norm_num)
  · exact nonab27
  · exact nonab_dih 14 (by norm_num)
  · exact nonab_dih 15 (by norm_num)

/-- x.tech.build-a-semidirect-product.14.solution -/
theorem sd14 :
    -- (a)
    ((∀ n ∈ [1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29], Ab.{u} n) ∧
      (∀ n ∈ [6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30], NonAb n) ∧
      ([1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29] ++
        [6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30]).Perm (List.range' 1 30)) ∧
    -- the "only if" half of the conjecture
    (∀ n : ℕ, n ≠ 0 →
      (∃ p, p.Prime ∧ 3 ≤ n.factorization p) ∨
        (∃ p q, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ q ∣ p ^ n.factorization p - 1) → NonAb n) ∧
    -- (b): every order at which all groups are abelian passes the test
    (∀ n : ℕ, n ≠ 0 → Ab.{0} n →
      (∀ p, p.Prime → n.factorization p ≤ 2) ∧
        ∀ p q, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ q ∣ p ^ n.factorization p - 1) ∧
    (∀ n : ℕ, n ≠ 0 → Even n → Ab.{0} n → n = 2 ∨ n = 4) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ 5 ^ 2 * 7 ^ 2 → q ∣ 5 ^ 2 * 7 ^ 2 →
      ¬ q ∣ p ^ 2 - 1) ∧
    -- (c)
    ((∀ n ∈ [31, 33, 35, 37, 41, 43, 45, 47, 49, 51, 53], Ab.{u} n) ∧ NonAb 39 ∧ NonAb 55 ∧
      (∀ n, 31 ≤ n → n ≤ 55 → Odd n →
        n ∈ [31, 33, 35, 37, 41, 43, 45, 47, 49, 51, 53, 39, 55]) ∧
      (∀ (G : Type u) [Group G], Nat.card G = 45 →
        Nat.card (Sylow 5 G) = 1 ∧ Nat.card (Sylow 3 G) = 1)) := by
  have notab : ∀ n, NonAb n → ¬ Ab.{0} n := by
    rintro n ⟨G, _, hG, x, y, hxy⟩ h
    exact hxy (h G hG x y)
  refine ⟨⟨ab_list, nonab_list, by decide⟩, only_if, ?_, ?_, ?_, ?_⟩
  · intro n hn h
    refine ⟨fun p hp => ?_, fun p q hp hq hpn hqn hd => ?_⟩
    · by_contra hc
      exact notab n (only_if n hn (Or.inl ⟨p, hp, by omega⟩)) h
    · exact notab n (only_if n hn (Or.inr ⟨p, q, hp, hq, hpn, hqn, hd⟩)) h
  · intro n hn ⟨m, hm⟩ h
    by_contra hc
    exact notab n (by
      have := nonab_dih m (by omega)
      rwa [two_mul, ← hm] at this) h
  · intro p q hp hq hpn hqn
    have h57 : ∀ r : ℕ, r.Prime → r ∣ 5 ^ 2 * 7 ^ 2 → r = 5 ∨ r = 7 := by
      intro r hr h
      rcases hr.dvd_mul.1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (hr.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 (hr.dvd_of_dvd_pow h))
    rcases h57 p hp hpn with rfl | rfl <;> rcases h57 q hq hqn with rfl | rfl <;> decide
  · have p5 : Nat.Prime 5 := by norm_num
    refine ⟨?_, nonab_pq 13 3 (by norm_num) Nat.prime_three (by norm_num),
      nonab_pq 11 5 (by norm_num) p5 (by norm_num), ?_, ?_⟩
    · intro n hn
      have pr : ∀ p : ℕ, p.Prime → Ab.{u} p := ab_prime
      fin_cases hn
      · exact pr 31 (by norm_num)
      · exact ab_pq 3 11 Nat.prime_three (by norm_num) (by norm_num) (by decide) (by decide)
      · exact ab_pq 5 7 p5 (by norm_num) (by norm_num) (by decide) (by decide)
      · exact pr 37 (by norm_num)
      · exact pr 41 (by norm_num)
      · exact pr 43 (by norm_num)
      · exact ab45
      · exact pr 47 (by norm_num)
      · exact ab_sq 7 (by norm_num)
      · exact ab_pq 3 17 Nat.prime_three (by norm_num) (by norm_num) (by decide) (by decide)
      · exact pr 53 (by norm_num)
    · intro n h1 h2 ⟨k, hk⟩
      subst hk
      have : k ≤ 27 := by omega
      have : 15 ≤ k := by omega
      interval_cases k <;> decide
    · intro G _ hG
      have : Finite G := Nat.finite_of_card_ne_zero (by omega)
      have : Fact (Nat.Prime 5) := ⟨p5⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact ⟨(sylow_one 5 9 1 (by norm_num) (by norm_num) (by decide) G (by rw [hG]; rfl)).1,
        (sylow_one 3 5 2 (by norm_num) (by norm_num) (by decide) G (by rw [hG]; rfl)).1⟩

/-! ### Checking on generators 1 -/

abbrev S4 := Equiv.Perm (Fin 4)

def cc : S4 := finRotate 4
def tt : S4 := Equiv.swap 0 2

def L : Finset S4 :=
  (Finset.range 4).image (fun k => cc ^ k) ∪ (Finset.range 4).image (fun k => cc ^ k * tt)

/-- x.tech.check-on-generators.01.solution -/
theorem check01 :
    tt * cc * tt⁻¹ = cc⁻¹ ∧ cc ^ 2 = Equiv.swap 0 2 * Equiv.swap 1 3 ∧ cc ^ 2 ≠ 1 ∧
    (∀ g : S4, g ∈ Subgroup.closure {cc, tt} ↔ g ∈ L) ∧
    Nat.card (Subgroup.closure {cc, tt}) = 8 ∧
    (∀ z : Subgroup.closure {cc, tt},
      z ∈ Subgroup.center (Subgroup.closure {cc, tt}) ↔
        (z : S4) = 1 ∨ (z : S4) = cc ^ 2) := by
  have hc : cc ∈ Subgroup.closure {cc, tt} := Subgroup.subset_closure (Set.mem_insert _ _)
  have ht : tt ∈ Subgroup.closure {cc, tt} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have mem : ∀ g : S4, g ∈ Subgroup.closure {cc, tt} ↔ g ∈ L := by
    have h1 : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by decide
    have h2 : ∀ a ∈ L, a⁻¹ ∈ L := by decide
    have h3 : (1 : S4) ∈ L := by decide
    let K : Subgroup S4 :=
      { carrier := {g | g ∈ L}
        one_mem' := h3
        mul_mem' := fun ha hb => h1 _ ha _ hb
        inv_mem' := fun ha => h2 _ ha }
    have hle : Subgroup.closure {cc, tt} ≤ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · show cc ∈ L
        decide
      · show tt ∈ L
        decide
    refine fun g => ⟨fun h => hle h, fun h => ?_⟩
    rcases Finset.mem_union.1 h with h | h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact pow_mem hc _
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact mul_mem (pow_mem hc _) ht
  refine ⟨by decide, by decide, by decide, mem, ?_, fun z => ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card,
      Fintype.card_coe]
    decide
  have test : ∀ g ∈ L, (g * cc = cc * g ∧ g * tt = tt * g) ↔ (g = 1 ∨ g = cc ^ 2) := by decide
  have hz := (mem z.1).1 z.2
  rw [Subgroup.mem_center_iff, ← test _ hz]
  constructor
  · intro h
    exact ⟨(congrArg Subtype.val (h ⟨cc, hc⟩)).symm, (congrArg Subtype.val (h ⟨tt, ht⟩)).symm⟩
  · rintro ⟨h1, h2⟩ g
    apply Subtype.ext
    have : Subgroup.closure {cc, tt} ≤ Subgroup.centralizer {(z : S4)} := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_centralizer_singleton_iff.2 h1.symm
      · exact Subgroup.mem_centralizer_singleton_iff.2 h2.symm
    exact Subgroup.mem_centralizer_singleton_iff.1 (this g.2)

end Arche.Lessons.Sol.L8.B51
