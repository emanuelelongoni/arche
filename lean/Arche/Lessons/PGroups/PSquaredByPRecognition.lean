import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Recognising the semidirect product of `C_{p^2}` by `C_p`
-/

namespace Arche.Lessons.PGroups.PSquaredByPRecognition

open Subgroup

/-! ## The model -/

section Model

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
theorem r_pow : (1 + p : ZMod (p ^ 2)) ^ p = 1 := by
  have h0 : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  have key : ∀ n : ℕ, (1 + p : ZMod (p ^ 2)) ^ n = 1 + n * p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (1 + p : ZMod (p ^ 2)) n, ih, Nat.cast_succ]
      linear_combination (n : ZMod (p ^ 2)) * h0
  rw [key, h0, add_zero]

/-- The unit `r = 1 + p` modulo `p ^ 2`. -/
def r : (ZMod (p ^ 2))ˣ := Units.ofPowEqOne _ p (r_pow p) hp.out.ne_zero

/-- Multiplication by `r`, an automorphism of `C_{p^2}` with `p`-th power the identity. -/
def mulR : MulAut (Multiplicative (ZMod (p ^ 2))) where
  toFun a := Multiplicative.ofAdd ((r p : ZMod (p ^ 2)) * a.toAdd)
  invFun a := Multiplicative.ofAdd (((r p)⁻¹ : (ZMod (p ^ 2))ˣ) * a.toAdd)
  left_inv a := congrArg Multiplicative.ofAdd (Units.inv_mul_cancel_left (r p) a.toAdd)
  right_inv a := congrArg Multiplicative.ofAdd (Units.mul_inv_cancel_left (r p) a.toAdd)
  map_mul' a b := congrArg Multiplicative.ofAdd (mul_add (r p : ZMod (p ^ 2)) a.toAdd b.toAdd)

theorem mulR_pow (n : ℕ) (a : Multiplicative (ZMod (p ^ 2))) :
    (mulR p ^ n) a = Multiplicative.ofAdd ((1 + p : ZMod (p ^ 2)) ^ n * a.toAdd) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (mulR p) n, MulAut.mul_apply, ih, pow_succ (1 + p : ZMod (p ^ 2)) n, mul_assoc]; rfl

theorem mulR_pow_p : mulR p ^ p = 1 := by
  ext a; rw [mulR_pow, r_pow, one_mul]; rfl

/-- The action of `C_p` on `C_{p^2}`: the class of `b` multiplies by `r ^ b`. -/
def action : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod (p ^ 2))) :=
  MonoidHom.mk' (fun b => mulR p ^ b.toAdd.val) fun b c => by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ (mulR_pow_p p)).symm

/-- The group `C_{p^2} ⋊ C_p`. -/
abbrev Model := Multiplicative (ZMod (p ^ 2)) ⋊[action p] Multiplicative (ZMod p)

/-- The pair `(a, b)`. -/
def pair (a : ZMod (p ^ 2)) (b : ZMod p) : Model p := ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd b⟩

/-- The product rule `(a, b)(c, d) = (a + r^b c, b + d)` of the model. -/
theorem pair_mul (a c : ZMod (p ^ 2)) (b d : ZMod p) :
    pair p a b * pair p c d = pair p (a + (1 + p) ^ b.val * c) (b + d) :=
  SemidirectProduct.ext (congrArg (Multiplicative.ofAdd a * ·) (mulR_pow p b.val _)) rfl

end Model

/-! ## The normal form -/

/-- The hypotheses of the theorem. -/
structure Hyp (p : ℕ) {G : Type*} [Group G] (x y : G) : Prop where
  card : Nat.card G = p ^ 3
  x_order : orderOf x = p ^ 2
  y_order : orderOf y = p
  conj : y * x * y⁻¹ = x ^ (1 + p)

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] {x y : G}

namespace Hyp

variable (h : Hyp p x y)
include h

theorem finite : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [h.card]; exact pow_ne_zero 3 hp.out.ne_zero)

theorem not_mem : y ∉ zpowers x := by
  rintro ⟨k, hk⟩
  have hk : x ^ k = y := hk
  -- `y` would commute with `x`, so `x ^ p = 1`
  have h1 : y * x * y⁻¹ = x := by rw [← hk]; group
  rw [h.conj, pow_add, pow_one, mul_eq_left] at h1
  have := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one h1)
  rw [h.x_order] at this
  nlinarith [hp.out.two_le]

omit hp in
/-- Moving `y` past `x`. -/
theorem move (a b : ℕ) : y ^ b * x ^ a = x ^ (a * (1 + p) ^ b) * y ^ b := by
  have one (a : ℕ) : y * x ^ a = x ^ (a * (1 + p)) * y := by
    rw [mul_comm a, pow_mul, ← h.conj, conj_pow, inv_mul_cancel_right]
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_assoc, one, ← mul_assoc, ih, mul_assoc, ← pow_succ, mul_assoc a, ← pow_succ']

omit hp in
/-- The product rule. -/
theorem mul_rule (a b c d : ℕ) :
    (x ^ a * y ^ b) * (x ^ c * y ^ d) = x ^ (a + c * (1 + p) ^ b) * y ^ (b + d) := by
  rw [mul_assoc, ← mul_assoc (y ^ b), h.move, mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]

omit hp in
/-- The exponents may be reduced. -/
theorem reduce (a b : ℕ) : x ^ a * y ^ b = x ^ (a % p ^ 2) * y ^ (b % p) := by
  rw [← h.x_order, pow_mod_orderOf]
  conv_rhs => rw [← h.y_order, pow_mod_orderOf]

/-- The products `x^a y^b` form a subgroup, which has more than `p ^ 2` elements and so is `G`. -/
theorem exists_form (g : G) : ∃ a b : ℕ, g = x ^ a * y ^ b := by
  have := h.finite
  let S : Subgroup G :=
    { carrier := {g | ∃ a b : ℕ, g = x ^ a * y ^ b}
      one_mem' := ⟨0, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨_, _, h.mul_rule a b c d⟩
      inv_mem' := by
        rintro _ ⟨a, b, rfl⟩
        have pw : ∀ n : ℕ, ∃ c d : ℕ, (x ^ a * y ^ b) ^ n = x ^ c * y ^ d := by
          intro n
          induction n with
          | zero => exact ⟨0, 0, by simp⟩
          | succ n ih =>
            obtain ⟨c, d, e⟩ := ih
            exact ⟨_, _, by rw [pow_succ, e]; exact h.mul_rule c d a b⟩
        obtain ⟨c, d, e⟩ := pw (orderOf (x ^ a * y ^ b) - 1)
        refine ⟨c, d, ?_⟩
        rw [← e]
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one] }
  have le : zpowers x ≤ S := zpowers_le.2 ⟨1, 0, by simp⟩
  have hy : y ∈ S := ⟨0, 1, by simp⟩
  have hS : S = ⊤ := by
    have hd : Nat.card S ∣ p ^ 3 := h.card ▸ S.card_subgroup_dvd_card
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).1 hd
    have lt : p ^ 2 < p ^ k := by
      rw [← e, ← h.x_order, ← Nat.card_zpowers]
      refine lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le)) fun c => ?_
      exact h.not_mem (by rw [eq_of_le_of_card_ge le c.ge]; exact hy)
    have := (Nat.pow_lt_pow_iff_right hp.out.one_lt).1 lt
    exact eq_top_of_card_eq _ (by rw [e, h.card, show k = 3 by omega])
  exact (hS ▸ mem_top g : g ∈ S)

/-- The normal form as a map. -/
def form (_ : Hyp p x y) (ab : Fin (p ^ 2) × Fin p) : G := x ^ (ab.1 : ℕ) * y ^ (ab.2 : ℕ)

/-- `p ^ 3` pairs for `p ^ 3` elements: the normal form is unique. -/
theorem form_bijective : Function.Bijective h.form := by
  have := h.finite
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun g => ?_, ?_⟩
  · obtain ⟨a, b, rfl⟩ := h.exists_form g
    exact ⟨(⟨a % p ^ 2, Nat.mod_lt _ (pow_pos hp.out.pos 2)⟩, ⟨b % p, Nat.mod_lt _ hp.out.pos⟩),
      (h.reduce a b).symm⟩
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, h.card]; ring

/-- Two groups with the same normal form and the same product rule are isomorphic. -/
theorem exists_iso {M : Type*} [Group M] {x' y' : M} (h' : Hyp p x' y') :
    ∃ e : G ≃* M, ∀ a b : ℕ, e (x ^ a * y ^ b) = x' ^ a * y' ^ b := by
  let e : G ≃ M := (Equiv.ofBijective _ h.form_bijective).symm.trans
    (Equiv.ofBijective _ h'.form_bijective)
  have he (a b : ℕ) : e (x ^ a * y ^ b) = x' ^ a * y' ^ b := by
    let ab : Fin (p ^ 2) × Fin p :=
      (⟨a % p ^ 2, Nat.mod_lt _ (pow_pos hp.out.pos 2)⟩, ⟨b % p, Nat.mod_lt _ hp.out.pos⟩)
    have h1 : x ^ a * y ^ b = Equiv.ofBijective _ h.form_bijective ab := h.reduce a b
    have h2 : x' ^ a * y' ^ b = Equiv.ofBijective _ h'.form_bijective ab := h'.reduce a b
    rw [h1, h2]
    exact congrArg (Equiv.ofBijective _ h'.form_bijective)
      ((Equiv.ofBijective _ h.form_bijective).symm_apply_apply ab)
  refine ⟨{ e with map_mul' := fun g k => ?_ }, he⟩
  obtain ⟨a, b, rfl⟩ := h.exists_form g
  obtain ⟨c, d, rfl⟩ := h.exists_form k
  change e _ = e _ * e _
  rw [h.mul_rule, he, he, he, h'.mul_rule]

end Hyp

/-- The model satisfies the hypotheses with `x = (1, 0)` and `y = (0, 1)`. -/
theorem model_hyp (p : ℕ) [hp : Fact p.Prime] : Hyp p (pair p 1 0) (pair p 0 1) where
  card := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod]
    change Nat.card (ZMod (p ^ 2)) * Nat.card (ZMod p) = _
    rw [Nat.card_zmod, Nat.card_zmod]; ring
  x_order := by
    have : pair p 1 0 = SemidirectProduct.inl (Multiplicative.ofAdd 1) := rfl
    rw [this, orderOf_injective _ SemidirectProduct.inl_injective, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one]
  y_order := by
    have : pair p 0 1 = SemidirectProduct.inr (Multiplicative.ofAdd 1) := rfl
    rw [this, orderOf_injective _ SemidirectProduct.inr_injective, orderOf_ofAdd_eq_addOrderOf,
      ZMod.addOrderOf_one]
  conj := by
    have pw : ∀ n : ℕ, pair p 1 0 ^ n = pair p n 0 := by
      intro n
      induction n with
      | zero => rw [pow_zero, Nat.cast_zero]; rfl
      | succ n ih => rw [pow_succ, ih, pair_mul]; simp
    rw [mul_inv_eq_iff_eq_mul, pw, pair_mul, pair_mul, ZMod.val_one'' hp.out.ne_one]
    simp

/-- `grp.pgroups.c-p-squared-by-c-p-recognition.proof-normal-form`. -/
theorem recognition (hG : Nat.card G = p ^ 3) (hx : orderOf x = p ^ 2) (hy : orderOf y = p)
    (hxy : y * x * y⁻¹ = x ^ (1 + p)) :
    y ∉ zpowers x ∧
    (∀ g : G, ∃! ab : ℕ × ℕ, (ab.1 < p ^ 2 ∧ ab.2 < p) ∧ g = x ^ ab.1 * y ^ ab.2) ∧
    ∃ e : G ≃* Model p, e x = pair p 1 0 ∧ e y = pair p 0 1 := by
  have h : Hyp p x y := ⟨hG, hx, hy, hxy⟩
  refine ⟨h.not_mem, fun g => ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := h.form_bijective.2 g
    refine ⟨(a, b), ⟨⟨a.2, b.2⟩, hab.symm⟩, ?_⟩
    rintro ⟨c, d⟩ ⟨⟨hc, hd⟩, e⟩
    have := h.form_bijective.1 (a₁ := (⟨c, hc⟩, ⟨d, hd⟩)) (a₂ := (a, b)) (e.symm.trans hab.symm)
    exact congrArg (fun z : Fin (p ^ 2) × Fin p => ((z.1 : ℕ), (z.2 : ℕ))) this
  · obtain ⟨e, he⟩ := h.exists_iso (model_hyp p)
    exact ⟨e, by simpa using he 1 0, by simpa using he 0 1⟩

end Arche.Lessons.PGroups.PSquaredByPRecognition
