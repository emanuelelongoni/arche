import Mathlib

/-! Certificate of `grp.pgroups.eg-recipes-coincide-at-p-equals-2`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/

namespace Arche.Lessons.EasyPieces.RecipesCoincide

set_option maxRecDepth 10000

/-! ## The p = 2 non-example -/

/-- The F₂-points of the Heisenberg group, parametrized by upper-triangular matrix entries. -/
@[ext]
structure H2 where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  deriving DecidableEq, Fintype

namespace H2

def mul (x y : H2) : H2 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

def one : H2 := ⟨0, 0, 0⟩

def inv (x : H2) : H2 :=
  ⟨x.a, x.b, x.c + x.a * x.b⟩

instance : Mul H2 := ⟨mul⟩
instance : One H2 := ⟨one⟩
instance : Inv H2 := ⟨inv⟩

instance : Group H2 where
  mul := mul
  one := one
  inv := inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

end H2

/-- The faithful 3×3 upper-unitriangular matrix model over F₂. -/
def h2ToMatrix (x : H2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, x.a, x.c; 0, 1, x.b; 0, 0, 1]

/-- The two named elements of the F₂ Heisenberg recipe. -/
def u : H2 := ⟨1, 1, 0⟩
def v : H2 := ⟨1, 0, 0⟩

lemma h2ToMatrix_mul (x y : H2) :
    h2ToMatrix (x * y) = h2ToMatrix x * h2ToMatrix y := by
  decide +revert

lemma h2ToMatrix_injective : Function.Injective h2ToMatrix := by
  intro x y h
  have h01 := congrFun (congrFun h 0) 1
  have h12 := congrFun (congrFun h 1) 2
  have h02 := congrFun (congrFun h 0) 2
  simp [h2ToMatrix] at h01 h12 h02
  ext
  · exact h01
  · exact h12
  · exact h02

/-- The isomorphism from the F₂ Heisenberg group to D₄. -/
def h2ToD4 (x : H2) : DihedralGroup 4 :=
  if x.a = x.b then
    DihedralGroup.r (((x.a.val + 2 * x.c.val : ℕ)) : ZMod 4)
  else
    DihedralGroup.sr (((x.b.val + 2 * (x.b.val + x.c.val) : ℕ)) : ZMod 4)

def d4ToH2 : DihedralGroup 4 → H2
  | DihedralGroup.r j =>
      ⟨((j.val % 2 : ℕ) : ZMod 2),
       ((j.val % 2 : ℕ) : ZMod 2),
       ((j.val / 2 : ℕ) : ZMod 2)⟩
  | DihedralGroup.sr j =>
      ⟨(((j.val + 1) % 2 : ℕ) : ZMod 2),
       ((j.val % 2 : ℕ) : ZMod 2),
       (((j.val / 2 + j.val % 2) % 2 : ℕ) : ZMod 2)⟩

def h2EquivD4 : H2 ≃* DihedralGroup 4 where
  toFun := h2ToD4
  invFun := d4ToH2
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- C₂ and C₄ in multiplicative notation. -/
abbrev C2 := Multiplicative (ZMod 2)
abbrev C4 := Multiplicative (ZMod 4)

/-- The inversion automorphism of C₄. -/
def invAutC4 : MulAut C4 := MulEquiv.inv C4

/-- C₂ acts on C₄ by inversion at its nontrivial element. -/
def actInv : C2 →* MulAut C4 where
  toFun g := if g = 1 then 1 else invAutC4
  map_one' := by simp
  map_mul' := by
    intro g h
    ext z
    fin_cases g <;> fin_cases h <;> fin_cases z <;> decide

/-- The semidirect product C₄ ⋊ C₂ used in the second recipe. -/
abbrev S := C4 ⋊[actInv] C2

/-- The generators x (order 4) and y (order 2, inverting x). -/
def x : S := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 4))
def y : S := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))

/-- Explicit isomorphism between C₄ ⋊ C₂ and D₄. -/
def sToD4 (p : S) : DihedralGroup 4 :=
  let i : ZMod 4 := Multiplicative.toAdd p.left
  let j : ZMod 2 := Multiplicative.toAdd p.right
  if j = 0 then DihedralGroup.r i else DihedralGroup.sr (-i)

def d4ToS : DihedralGroup 4 → S
  | DihedralGroup.r j => ⟨Multiplicative.ofAdd j, Multiplicative.ofAdd (0 : ZMod 2)⟩
  | DihedralGroup.sr j => ⟨Multiplicative.ofAdd (-j), Multiplicative.ofAdd (1 : ZMod 2)⟩

def sEquivD4 : S ≃* DihedralGroup 4 where
  toFun := sToD4
  invFun := d4ToS
  left_inv := by
    intro p
    rcases p with ⟨l, r⟩
    fin_cases l <;> fin_cases r <;> decide
  right_inv := by decide
  map_mul' := by
    intro p q
    rcases p with ⟨l, r⟩
    rcases q with ⟨l', r'⟩
    fin_cases l <;> fin_cases r <;> fin_cases l' <;> fin_cases r' <;> decide

lemma order_u : orderOf u = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1) (x := u)
  · decide
  · decide

lemma order_v : orderOf v = 2 := by
  apply orderOf_eq_prime (p := 2) (x := v)
  · decide
  · decide

lemma v_inverts_u : v * u * v⁻¹ = u⁻¹ := by decide

lemma order_x : orderOf x = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1) (x := x)
  · decide
  · decide

lemma order_y : orderOf y = 2 := by
  apply orderOf_eq_prime (p := 2) (x := y)
  · decide
  · decide

lemma y_inverts_x : y * x * y⁻¹ = x⁻¹ := by decide

lemma x_cube : x ^ 3 = x⁻¹ := by decide

lemma card_sq_one_quaternion :
    Fintype.card {z : QuaternionGroup 2 // z * z = 1} = 2 := by decide

lemma card_sq_one_dihedral :
    Fintype.card {z : DihedralGroup 4 // z * z = 1} = 6 := by decide

lemma q8_not_d4 : ¬ Nonempty (QuaternionGroup 2 ≃* DihedralGroup 4) := by
  rintro ⟨e⟩
  let f : {z : QuaternionGroup 2 // z * z = 1} ≃
      {z : DihedralGroup 4 // z * z = 1} :=
  { toFun := fun z =>
      ⟨e z, by
        rw [← e.map_mul, z.2, map_one]⟩
    invFun := fun z =>
      ⟨e.symm z, by
        apply e.injective
        simp [z.2]⟩
    left_inv := by
      intro z
      ext
      simp
    right_inv := by
      intro z
      ext
      simp }
  have h := Fintype.card_congr f
  rw [card_sq_one_quaternion, card_sq_one_dihedral] at h
  omega

lemma q8_not_h2 : ¬ Nonempty (QuaternionGroup 2 ≃* H2) := by
  rintro ⟨e⟩
  exact q8_not_d4 ⟨e.trans h2EquivD4⟩

lemma q8_not_S : ¬ Nonempty (QuaternionGroup 2 ≃* S) := by
  rintro ⟨e⟩
  exact q8_not_d4 ⟨e.trans sEquivD4⟩

lemma q8_card : Fintype.card (QuaternionGroup 2) = 8 := by
  simpa using (QuaternionGroup.card (n := 2))

lemma q8_noncomm : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hc := h.is_comm.comm (QuaternionGroup.xa 0) (QuaternionGroup.a 1)
  simp at hc
  exact absurd hc (by decide)

/-! ## Odd-prime Heisenberg and metacyclic recipes -/

/-- The Heisenberg group over F_p, parametrized by upper-triangular matrix entries. -/
@[ext]
structure Hp (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

namespace Hp

variable {p : ℕ}

def mul (x y : Hp p) : Hp p :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩

def one : Hp p := ⟨0, 0, 0⟩

def inv (x : Hp p) : Hp p :=
  ⟨-x.a, -x.b, -x.c + x.a * x.b⟩

lemma hmul_a (x y : Hp p) : (mul x y).a = x.a + y.a := rfl
lemma hmul_b (x y : Hp p) : (mul x y).b = x.b + y.b := rfl
lemma hmul_c (x y : Hp p) : (mul x y).c = x.c + y.c + x.a * y.b := rfl
lemma hone_a : (one : Hp p).a = 0 := rfl
lemma hone_b : (one : Hp p).b = 0 := rfl
lemma hone_c : (one : Hp p).c = 0 := rfl
lemma hinv_a (x : Hp p) : (inv x).a = -x.a := rfl
lemma hinv_b (x : Hp p) : (inv x).b = -x.b := rfl
lemma hinv_c (x : Hp p) : (inv x).c = -x.c + x.a * x.b := rfl

instance : Group (Hp p) where
  mul := mul
  one := one
  inv := inv
  mul_assoc := by
    intro x y z
    change mul (mul x y) z = mul x (mul y z)
    ext
    · simp only [hmul_a]; ring
    · simp only [hmul_b]; ring
    · simp only [hmul_a, hmul_b, hmul_c]; ring
  one_mul := by
    intro x
    change mul one x = x
    ext
    · simp only [hmul_a, hone_a, zero_add]
    · simp only [hmul_b, hone_b, zero_add]
    · simp only [hmul_a, hmul_b, hmul_c, hone_a, hone_b, hone_c, zero_mul, zero_add]
      abel
  mul_one := by
    intro x
    change mul x one = x
    ext
    · simp only [hmul_a, hone_a, add_zero]
    · simp only [hmul_b, hone_b, add_zero]
    · simp only [hmul_a, hmul_b, hmul_c, hone_a, hone_b, hone_c, mul_zero]
      abel
  inv_mul_cancel := by
    intro x
    change mul (inv x) x = one
    ext
    · simp only [hmul_a, hinv_a, hone_a]; abel
    · simp only [hmul_b, hinv_b, hone_b]; abel
    · simp only [hmul_a, hmul_b, hmul_c, hinv_a, hinv_b, hinv_c, hone_a, hone_b, hone_c, neg_mul]
      abel

@[simp] lemma mul_a (x y : Hp p) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : Hp p) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : Hp p) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] lemma one_a : (1 : Hp p).a = 0 := rfl
@[simp] lemma one_b : (1 : Hp p).b = 0 := rfl
@[simp] lemma one_c : (1 : Hp p).c = 0 := rfl
@[simp] lemma inv_a (x : Hp p) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : Hp p) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : Hp p) : x⁻¹.c = -x.c + x.a * x.b := rfl

lemma pow_coords (g : Hp p) (n : ℕ) :
    g ^ n =
      ⟨(n : ZMod p) * g.a,
       (n : ZMod p) * g.b,
       (n : ZMod p) * g.c + (Nat.choose n 2 : ZMod p) * (g.a * g.b)⟩ := by
  induction n with
  | zero =>
      ext <;> simp only [pow_zero, one_a, one_b, one_c, Nat.cast_zero, zero_mul,
        Nat.choose_zero_succ, zero_add]
  | succ n ih =>
      rw [pow_succ, ih]
      have hchoose : Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
        simpa [Nat.add_comm] using Nat.choose_succ_succ' n 1
      ext
      · simp only [mul_a, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      · simp only [mul_b, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      · simp only [mul_a, mul_b, mul_c, Nat.cast_add, Nat.cast_one, hchoose,
          add_mul, one_mul]
        ring

lemma choose_two_cast_eq_zero {p : ℕ} (hodd : Odd p) :
    ((Nat.choose p 2 : ℕ) : ZMod p) = 0 := by
  rcases hodd with ⟨k, hk⟩
  rw [Nat.choose_two_right, hk]
  have hsub : (2 * k + 1 - 1) = 2 * k := by omega
  rw [hsub]
  have hcalc : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
    have h1 : (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 := by ring
    rw [h1, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]
  rw [hcalc, Nat.cast_mul, ZMod.natCast_self, zero_mul]

lemma pow_prime_eq_one {p : ℕ} (hodd : Odd p) (g : Hp p) :
    g ^ p = 1 := by
  rw [pow_coords]
  have hch := choose_two_cast_eq_zero (p := p) hodd
  ext <;> simp [ZMod.natCast_self, hch]

end Hp

lemma natCast_prime_sq {p : ℕ} :
    ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 0 := by
  rw [← Nat.cast_mul, show p * p = p ^ 2 by ring, ZMod.natCast_self]

/-- Multiplication by `1+p` on `ZMod p²`, viewed as an automorphism of `C_{p²}`. -/
def mulAutOnePlus (p : ℕ) : MulAut (Multiplicative (ZMod (p ^ 2))) where
  toFun x := Multiplicative.ofAdd ((1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd ((1 - (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)
  left_inv x := by
    apply Multiplicative.ofAdd.injective
    change (1 - (p : ZMod (p ^ 2))) * ((1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd x) =
      Multiplicative.toAdd x
    have hsq := natCast_prime_sq (p := p)
    have h : (1 - (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) = 1 := by
      calc (1 - (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2)))
          = 1 - (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
        _ = 1 := by rw [hsq, sub_zero]
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    apply Multiplicative.ofAdd.injective
    change (1 + (p : ZMod (p ^ 2))) * ((1 - (p : ZMod (p ^ 2))) * Multiplicative.toAdd x) =
      Multiplicative.toAdd x
    have hsq := natCast_prime_sq (p := p)
    have h : (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2))) = 1 := by
      calc (1 + (p : ZMod (p ^ 2))) * (1 - (p : ZMod (p ^ 2)))
          = 1 - (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
        _ = 1 := by rw [hsq, sub_zero]
    rw [← mul_assoc, h, one_mul]
  map_mul' x y := by
    apply Multiplicative.ofAdd.injective
    change (1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd (x * y) =
      (1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd x +
        (1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd y
    change (1 + (p : ZMod (p ^ 2))) *
        (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
    rw [mul_add]

lemma mulAutOnePlus_pow_apply (p n : ℕ) :
    ∀ x : Multiplicative (ZMod (p ^ 2)),
      ((mulAutOnePlus p) ^ n) x =
        Multiplicative.ofAdd
          (((1 + (p : ZMod (p ^ 2))) ^ n) * Multiplicative.toAdd x) := by
  induction n with
  | zero => intro x; simp
  | succ n ih =>
      intro x
      rw [pow_succ (mulAutOnePlus p) n, MulAut.mul_apply]
      rw [ih ((mulAutOnePlus p) x)]
      change Multiplicative.ofAdd
          (((1 + (p : ZMod (p ^ 2))) ^ n) *
            ((1 + (p : ZMod (p ^ 2))) * Multiplicative.toAdd x)) =
        Multiplicative.ofAdd
          (((1 + (p : ZMod (p ^ 2))) ^ (n + 1)) * Multiplicative.toAdd x)
      apply Multiplicative.ofAdd.injective
      rw [pow_succ (1 + (p : ZMod (p ^ 2))) n]
      ring

lemma one_plus_p_pow (p n : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ n = 1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (1 + (p : ZMod (p ^ 2))) n, ih]
      have hsq := natCast_prime_sq (p := p)
      calc (1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
            (1 + (p : ZMod (p ^ 2)))
          = 1 + ((n : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) +
              (n : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
        _ = 1 + ((n : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) := by rw [hsq]; ring
        _ = 1 + ((n + 1 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by norm_num

lemma one_plus_p_pow_prime (p : ℕ) :
    (1 + (p : ZMod (p ^ 2))) ^ p = 1 := by
  rw [one_plus_p_pow, natCast_prime_sq, add_zero]

lemma mulAutOnePlus_pow_prime (p : ℕ) :
    (mulAutOnePlus p) ^ p = 1 := by
  ext x
  rw [mulAutOnePlus_pow_apply, one_plus_p_pow_prime]
  simp

/-- The C_p-action on C_{p²} sending the generator to x ↦ x^{1+p}. -/
def actOdd (p : ℕ) (hp : p.Prime) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod (p ^ 2))) where
  toFun g := (mulAutOnePlus p) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' := by
    intro g h
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have he : (mulAutOnePlus p) ^ p = 1 := mulAutOnePlus_pow_prime p
    have hmod : (Multiplicative.toAdd (g * h)).val ≡
        (Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val [MOD p] := by
      change (Multiplicative.toAdd g + Multiplicative.toAdd h).val ≡
        (Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val [MOD p]
      rw [ZMod.val_add]
      exact Nat.mod_modEq _ _
    calc (mulAutOnePlus p) ^ (Multiplicative.toAdd (g * h)).val
        = (mulAutOnePlus p) ^
            ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) :=
          pow_eq_pow_of_modEq hmod he
      _ = (mulAutOnePlus p) ^ (Multiplicative.toAdd g).val *
            (mulAutOnePlus p) ^ (Multiplicative.toAdd h).val := pow_add _ _ _

/-- The odd-prime semidirect product `C_{p²} ⋊ C_p`. -/
abbrev SOdd (p : ℕ) (hp : p.Prime) :=
  Multiplicative (ZMod (p ^ 2)) ⋊[actOdd p hp] Multiplicative (ZMod p)

def xOdd (p : ℕ) (hp : p.Prime) : SOdd p hp :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))

lemma orderOf_inl_eq {N G : Type*} [Group N] [Group G]
    (φ : G →* MulAut N) (a : N) :
    orderOf (SemidirectProduct.inl (φ := φ) a) = orderOf a := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one]
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  · rw [orderOf_dvd_iff_pow_eq_one]
    apply (SemidirectProduct.inl_injective (N := N) (G := G) (φ := φ))
    rw [map_pow, pow_orderOf_eq_one, map_one]

lemma ofAdd_one_pow (n k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      simp [Nat.cast_succ, add_comm]

lemma order_ofAdd_one_zmod_prime_sq {p : ℕ} (hp : p.Prime) :
    orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow (p := p) (n := 1)
  · have hnot : ¬ (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p = 1 := by
      rw [ofAdd_one_pow]
      intro h
      have hz : (p : ZMod (p ^ 2)) = 0 := by
        apply Multiplicative.ofAdd.injective
        simpa using h
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hz
      nlinarith [hp.two_le]
    simpa [pow_one] using hnot
  · have hfin : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (p ^ 2) = 1 := by
      rw [ofAdd_one_pow]
      simp [ZMod.natCast_self]
    have hpoweq : p ^ (1 + 1) = p ^ 2 := by norm_num
    simpa [hpoweq] using hfin

lemma order_xOdd {p : ℕ} (hp : p.Prime) : orderOf (xOdd p hp) = p ^ 2 := by
  rw [xOdd, orderOf_inl_eq, order_ofAdd_one_zmod_prime_sq hp]

theorem odd_p_recipes_not_iso (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ¬ Nonempty (SOdd p hp ≃* Hp p) := by
  rintro ⟨e⟩
  let z := xOdd p hp
  have hz : orderOf z = p ^ 2 := order_xOdd hp
  have hg : orderOf (e z) = p ^ 2 := by
    rw [e.orderOf_eq, hz]
  have hpg : (e z) ^ p = 1 := Hp.pow_prime_eq_one hodd (e z)
  have hdiv : orderOf (e z) ∣ p := orderOf_dvd_of_pow_eq_one hpg
  have hle : orderOf (e z) ≤ p := Nat.le_of_dvd hp.pos hdiv
  rw [hg] at hle
  nlinarith [hp.two_le]

/-! ## Main theorem -/

theorem main :
    orderOf u = 4 ∧ orderOf v = 2 ∧ v * u * v⁻¹ = u⁻¹ ∧
    (∀ p q : H2, h2ToMatrix (p * q) = h2ToMatrix p * h2ToMatrix q) ∧
    Function.Injective h2ToMatrix ∧
    orderOf x = 4 ∧ orderOf y = 2 ∧ y * x * y⁻¹ = x⁻¹ ∧ x ^ 3 = x⁻¹ ∧
    Nonempty (H2 ≃* DihedralGroup 4) ∧
    Nonempty (S ≃* DihedralGroup 4) ∧
    Nonempty (H2 ≃* S) ∧
    Fintype.card (QuaternionGroup 2) = 8 ∧
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
    ¬ Nonempty (QuaternionGroup 2 ≃* DihedralGroup 4) ∧
    ¬ Nonempty (QuaternionGroup 2 ≃* H2) ∧
    ¬ Nonempty (QuaternionGroup 2 ≃* S) ∧
    ((1 : ZMod 4) + 2 = -1) ∧
    (∀ (p : ℕ) (hp : p.Prime), Odd p → ¬ Nonempty (SOdd p hp ≃* Hp p)) := by
  refine ⟨order_u, order_v, v_inverts_u, h2ToMatrix_mul, h2ToMatrix_injective,
    order_x, order_y, y_inverts_x, x_cube, ?_, ?_, ?_, q8_card, q8_noncomm,
    q8_not_d4, q8_not_h2, q8_not_S, ?_, ?_⟩
  · exact ⟨h2EquivD4⟩
  · exact ⟨sEquivD4⟩
  · exact ⟨h2EquivD4.trans sEquivD4.symm⟩
  · decide
  · intro p hp hodd
    exact odd_p_recipes_not_iso p hp hodd

end Arche.Lessons.EasyPieces.RecipesCoincide
