import Mathlib

/-!
Worked solutions of the exercises `x.tech.compute-with-central-commutators.02` to `.09`.
Commutators are `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`, as in the atoms.
-/

namespace Arche.Lessons.Sol.L8.B60

open scoped commutatorElement
open Subgroup

/-! ### Shared lemmas -/

theorem comm_of_cyclic_center_quotient {G G' : Type*} [Group G] [Group G'] [IsCyclic G']
    (f : G →* G') (h : f.ker ≤ center G) (a b : G) : a * b = b * a :=
  (f.isMulCommutative_of_isCyclic_of_ker_le_center h).is_comm.comm a b

section Shared

variable {G : Type*} [Group G]

theorem commute_comm_pow {x y : G} (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) (m n : ℕ) :
    ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n) := by
  have h1 : ∀ m : ℕ, ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have : ⁅x ^ (k + 1), y⁆ = x * ⁅x ^ k, y⁆ * x⁻¹ * ⁅x, y⁆ := by
        simp only [commutatorElement_def, pow_succ']; group
      rw [this, ih, (hx.pow_left k).symm.eq, mul_inv_cancel_right, pow_succ]
  have h2 : ∀ n : ℕ, ⁅x ^ m, y ^ n⁆ = ⁅x ^ m, y⁆ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : ⁅x ^ m, y ^ (k + 1)⁆ = ⁅x ^ m, y⁆ * (y * ⁅x ^ m, y ^ k⁆ * y⁻¹) := by
        simp only [commutatorElement_def, pow_succ']; group
      have hc : Commute y (⁅x ^ m, y⁆ ^ k) := by
        rw [h1]; exact ((hy.pow_left m).pow_left k).symm
      rw [this, ih, hc.eq, mul_inv_cancel_right, pow_succ']
  rw [h2, h1, pow_mul]

theorem mul_pow_central {x y : G} (hx : Commute ⁅y, x⁆ x) (hy : Commute ⁅y, x⁆ y) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  have h1 : ∀ n : ℕ, y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
    intro n
    have := commute_comm_pow hy hx n 1
    rw [pow_one, mul_one] at this
    rw [← this, commutatorElement_def]; group
  induction n with
  | zero => simp
  | succ k ih =>
    have hcx : Commute (⁅y, x⁆ ^ k.choose 2) (x * y) := (hx.mul_right hy).pow_left _
    have hck : Commute (⁅y, x⁆ ^ k) (x ^ k) := (hx.pow_left k).pow_right k
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have key : x ^ k * y ^ k * (x * y) = x ^ (k + 1) * y ^ (k + 1) * ⁅y, x⁆ ^ k := by
      have h2 : Commute (⁅y, x⁆ ^ k) (x ^ (k + 1) * y ^ (k + 1)) :=
        ((hx.pow_right _).mul_right (hy.pow_right _)).pow_left _
      calc x ^ k * y ^ k * (x * y) = x ^ k * (y ^ k * x) * y := by group
        _ = x ^ k * (⁅y, x⁆ ^ k * x * y ^ k) * y := by rw [h1]
        _ = (x ^ k * ⁅y, x⁆ ^ k) * x * (y ^ k * y) := by group
        _ = (⁅y, x⁆ ^ k * x ^ k) * x * (y ^ k * y) := by rw [hck.eq]
        _ = ⁅y, x⁆ ^ k * (x ^ (k + 1) * y ^ (k + 1)) := by
            rw [pow_succ x k, pow_succ y k]; simp only [mul_assoc]
        _ = x ^ (k + 1) * y ^ (k + 1) * ⁅y, x⁆ ^ k := h2.eq
    rw [pow_succ, ih, hch, pow_add ⁅y, x⁆ k, mul_assoc (x ^ k * y ^ k), hcx.eq,
      ← mul_assoc (x ^ k * y ^ k), key]
    simp only [mul_assoc]

theorem commutator_eq_zpowers_of {r : G} (h : ∀ x y : G, ⁅x, y⁆ ∈ zpowers r)
    (hr : ∃ x y : G, ⁅x, y⁆ = r) : commutator G = zpowers r := by
  apply le_antisymm
  · rw [_root_.commutator_def, commutator_le]
    exact fun x _ y _ => h x y
  · rw [zpowers_le]
    obtain ⟨x, y, hxy⟩ := hr
    rw [← hxy, commutator_def]
    exact commutator_mem_commutator (mem_top x) (mem_top y)

theorem addEquiv_of_exponent {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    (hA : Nat.card A = p ^ 2) (h : ∀ x : A, p • x = 0) : Nonempty (A ≃+ ZMod p × ZMod p) := by
  have hp : p.Prime := Fact.out
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero _ hp.ne_zero)
  let f (z : A) : ZMod p →+ A := ZMod.lift p ⟨zmultiplesHom A z, by simp [h]⟩
  have hf : ∀ (z : A) (k : ZMod p), f z k = k.val • z := by
    intro z k
    conv_lhs => rw [← ZMod.natCast_zmod_val k, ← Int.cast_natCast]
    simp only [f, ZMod.lift_coe]
    simp
    rw [ZMod.cast_eq_val, natCast_zsmul]
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1
    (by rw [hA]; exact Nat.one_lt_pow two_ne_zero hp.one_lt)
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have hox : addOrderOf x = p := addOrderOf_eq_prime (h x) hx
  obtain ⟨y, hy⟩ : ∃ y : A, y ∉ AddSubgroup.zmultiples x := by
    by_contra hc
    push Not at hc
    have htop : AddSubgroup.zmultiples x = ⊤ := eq_top_iff.2 fun y _ => hc y
    have h1 := Nat.card_zmultiples x
    rw [htop, AddSubgroup.card_top, hA, hox, sq] at h1
    exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [h1, mul_one]))
  let F : ZMod p × ZMod p →+ A := (f x).coprod (f y)
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    change f x a + f y b = 0 at hab
    have hb : b = 0 := by
      by_contra hb
      apply hy
      have h1 : f y b ∈ AddSubgroup.zmultiples x := by
        rw [eq_neg_of_add_eq_zero_right hab, hf]
        exact neg_mem (nsmul_mem (AddSubgroup.mem_zmultiples x) _)
      have h2 : f y ((b⁻¹).val • b) = y := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hb, hf, ZMod.val_one, one_nsmul]
      rw [← h2, map_nsmul]
      exact nsmul_mem h1 _
    subst hb
    rw [map_zero, add_zero, hf] at hab
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero hab
    rw [hox] at h1
    have h2 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)
    rw [(ZMod.val_eq_zero a).1 h2]
    rfl
  have hbij : Function.Bijective F :=
    (Nat.bijective_iff_injective_and_card F).2 ⟨hinj, by
      rw [Nat.card_prod, Nat.card_zmod, hA, sq]⟩
  exact ⟨(AddEquiv.ofBijective F hbij).symm⟩

theorem elementary_of_not_cyclic {Q : Type*} [Group Q] {p : ℕ} [Fact p.Prime]
    (hQ : Nat.card Q = p ^ 2) (hc : ¬ IsCyclic Q) :
    (∀ q : Q, q ^ p = 1) ∧ Nonempty (Q ≃* Multiplicative (ZMod p × ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [hQ]; exact pow_ne_zero _ hp.ne_zero)
  have hexp : ∀ q : Q, q ^ p = 1 := by
    intro q
    have hd : orderOf q ∣ p ^ 2 := hQ ▸ orderOf_dvd_natCard q
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).1 hd
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [he]
    interval_cases k
    · simp
    · simp
    · exact absurd (isCyclic_of_orderOf_eq_card q (by rw [he, hQ])) hc
  refine ⟨hexp, ?_⟩
  have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq hQ
  let : CommGroup Q := { ‹Group Q› with mul_comm := fun a b => hcomm.is_comm.comm a b }
  obtain ⟨e⟩ := addEquiv_of_exponent (p := p) (A := Additive Q) hQ
    (fun x => by
      apply Additive.toMul.injective
      rw [toMul_nsmul, toMul_zero]; exact hexp _)
  exact ⟨AddEquiv.toMultiplicativeRight e⟩

end Shared

/-! ### The unitriangular groups -/

@[ext]
structure H (R : Type*) where
  a : R
  b : R
  z : R
  deriving DecidableEq

namespace H
variable {R : Type*} [CommRing R]
instance : Mul (H R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.z + y.z + x.a * y.b⟩⟩
instance : One (H R) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (H R) := ⟨fun x => ⟨-x.a, -x.b, x.a * x.b - x.z⟩⟩
theorem mul_def (x y : H R) : x * y = ⟨x.a + y.a, x.b + y.b, x.z + y.z + x.a * y.b⟩ := rfl
theorem one_def : (1 : H R) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (x : H R) : x⁻¹ = ⟨-x.a, -x.b, x.a * x.b - x.z⟩ := rfl
instance : Group (H R) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp [mul_def] <;> ring)
  (fun x => by ext <;> simp [mul_def, one_def])
  (fun x => by ext <;> simp [mul_def, one_def, inv_def] <;> ring)

theorem comm_formula (x y : H R) : ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp [commutatorElement_def, mul_def, inv_def] <;> ring

theorem central (w : R) (g : H R) : Commute (⟨0, 0, w⟩ : H R) g := by
  unfold Commute SemiconjBy
  ext <;> simp [mul_def, add_comm]

theorem pow_formula (x : H R) (n : ℕ) :
    x ^ n = ⟨n * x.a, n * x.b, n * x.z + (n.choose 2 : ℕ) * (x.a * x.b)⟩ := by
  induction n with
  | zero => ext <;> simp [one_def]
  | succ k ih =>
    have hch : (k + 1).choose 2 = k + k.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rw [pow_succ, ih, mul_def, hch]
    ext <;> push_cast <;> ring

def mat (x : H R) : Matrix (Fin 3) (Fin 3) R := !![1, x.a, x.z; 0, 1, x.b; 0, 0, 1]

def toMat : H R →* Matrix (Fin 3) (Fin 3) R where
  toFun := mat
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat, one_def]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, mul_def, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem toMat_injective : Function.Injective (toMat (R := R)) := by
  intro x y h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 0) 2
  simp [toMat, mat] at h1 h2 h3
  exact H.ext h1 h2 h3

theorem mem_range_toMat (M : Matrix (Fin 3) (Fin 3) R) :
    M ∈ Set.range (toMat (R := R)) ↔ (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => by fin_cases i <;> simp [toMat, mat], fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [toMat, mat] at h ⊢
  · rintro ⟨hd, hl⟩
    refine ⟨⟨M 0 1, M 1 2, M 0 2⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, mat, hd, hl]
end H

@[ext]
structure U (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R
  deriving DecidableEq

namespace U
variable {R : Type*} [CommRing R]
instance : Mul (U R) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
  x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩⟩
instance : One (U R) := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
instance : Inv (U R) := ⟨fun x => ⟨-x.a, -x.b, -x.c, x.a * x.b - x.d, x.b * x.c - x.e,
  -x.f + x.a * x.e + x.d * x.c - x.a * x.b * x.c⟩⟩
theorem mul_def (x y : U R) : x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d + x.a * y.b,
  x.e + y.e + x.b * y.c, x.f + y.f + x.a * y.e + x.d * y.c⟩ := rfl
theorem one_def : (1 : U R) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
theorem inv_def (x : U R) : x⁻¹ = ⟨-x.a, -x.b, -x.c, x.a * x.b - x.d, x.b * x.c - x.e,
  -x.f + x.a * x.e + x.d * x.c - x.a * x.b * x.c⟩ := rfl
instance : Group (U R) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp [mul_def] <;> ring)
  (fun x => by ext <;> simp [mul_def, one_def])
  (fun x => by ext <;> simp [mul_def, one_def, inv_def] <;> ring)

def mat (x : U R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, x.a, x.d, x.f; 0, 1, x.b, x.e; 0, 0, 1, x.c; 0, 0, 0, 1]

def toMat : U R →* Matrix (Fin 4) (Fin 4) R where
  toFun := mat
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat, one_def]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, mul_def, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem toMat_injective : Function.Injective (toMat (R := R)) := by
  intro x y h
  have h1 := congrFun (congrFun h 0) 1
  have h2 := congrFun (congrFun h 1) 2
  have h3 := congrFun (congrFun h 2) 3
  have h4 := congrFun (congrFun h 0) 2
  have h5 := congrFun (congrFun h 1) 3
  have h6 := congrFun (congrFun h 0) 3
  simp [toMat, mat] at h1 h2 h3 h4 h5 h6
  exact U.ext h1 h2 h3 h4 h5 h6

theorem mem_range_toMat (M : Matrix (Fin 4) (Fin 4) R) :
    M ∈ Set.range (toMat (R := R)) ↔ (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i => by fin_cases i <;> simp [toMat, mat], fun i j h => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [toMat, mat] at h ⊢
  · rintro ⟨hd, hl⟩
    refine ⟨⟨M 0 1, M 1 2, M 2 3, M 0 2, M 1 3, M 0 3⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, mat, hd, hl]

theorem cube (x : U (ZMod 3)) : x ^ 3 = ⟨0, 0, 0, 0, 0, x.a * x.b * x.c⟩ := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp only [pow_succ, pow_zero, one_mul, mul_def]
  ext <;> dsimp only
  · linear_combination x.a * h3
  · linear_combination x.b * h3
  · linear_combination x.c * h3
  · linear_combination (x.d + x.a * x.b) * h3
  · linear_combination (x.e + x.b * x.c) * h3
  · linear_combination (x.f + x.a * x.e + x.d * x.c) * h3

theorem ninth (x : U (ZMod 3)) : x ^ 9 = 1 := by
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, cube, cube]
  ext <;> simp [one_def]

theorem cube_eq_one_iff (x : U (ZMod 3)) : x ^ 3 = 1 ↔ x.a * x.b * x.c = 0 := by
  rw [cube]
  constructor
  · intro h; exact congrArg U.f h
  · intro h; rw [h]; rfl

/-- The unitriangular matrix `B` of the exercise. -/
def B : U (ZMod 3) := ⟨1, 1, 1, 0, 0, 0⟩

/-- The pairs `B = x * (x⁻¹ * B)` whose commutator commutes with both factors. -/
def Good (x : U (ZMod 3)) : Prop :=
  Commute ⁅x, x⁻¹ * B⁆ x ∧ Commute ⁅x, x⁻¹ * B⁆ (x⁻¹ * B)

theorem comm_B (x : U (ZMod 3)) : ⁅x, x⁻¹ * B⁆ =
    ⟨0, 0, 0, x.a - x.b, x.b - x.c, ⁅x, x⁻¹ * B⁆.f⟩ := by
  ext <;> simp [commutatorElement_def, mul_def, inv_def, B] <;> ring

theorem good_iff (x : U (ZMod 3)) : Good x ↔ x.a = x.b ∧ x.b = x.c := by
  have key : ∀ a b c : ZMod 3, ((a - b) * c = a * (b - c) ∧
      (a - b) * (1 - c) = (1 - a) * (b - c)) ↔ (a = b ∧ b = c) := by decide
  have hy : x⁻¹ * B = ⟨1 - x.a, 1 - x.b, 1 - x.c, (x⁻¹ * B).d, (x⁻¹ * B).e, (x⁻¹ * B).f⟩ := by
    ext <;> simp [mul_def, inv_def, B] <;> ring
  have comm_iff : ∀ (s t f : ZMod 3) (g : U (ZMod 3)),
      Commute (⟨0, 0, 0, s, t, f⟩ : U (ZMod 3)) g ↔ s * g.c = g.a * t := by
    intro s t f g
    unfold Commute SemiconjBy
    constructor
    · intro h
      have := congrArg U.f h
      simp only [mul_def] at this
      linear_combination this
    · intro h
      ext <;> simp only [mul_def]
      · ring
      · ring
      · ring
      · ring
      · ring
      · linear_combination h
  unfold Good
  rw [comm_B, comm_iff, comm_iff, ← key]
  have ha : (x⁻¹ * B).a = 1 - x.a := by rw [hy]
  have hc : (x⁻¹ * B).c = 1 - x.c := by rw [hy]
  rw [ha, hc]

def params : {x : U (ZMod 3) // Good x} ≃ ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.1.a, x.1.d, x.1.e, x.1.f)
  invFun t := ⟨⟨t.1, t.1, t.1, t.2.1, t.2.2.1, t.2.2.2⟩, (good_iff _).2 ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨h1, h2⟩ := (good_iff x).1 hx
    apply Subtype.ext
    ext <;> simp [← h2, ← h1]
  right_inv t := rfl

end U

theorem one_of_cubes : ∀ a : ZMod 3, a * a * a ≠ 0 ∨ (1 - a) * (1 - a) * (1 - a) ≠ 0 := by
  decide

/-- `x.tech.compute-with-central-commutators.02.solution`: the orders of `A` and `B`, and the
claims about `U₃(𝔽₃)` and `U₄(𝔽₃)` made while choosing the method. -/
theorem sol02 :
    orderOf (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) (ZMod 3)) = 3 ∧
    orderOf (!![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 1; 0, 0, 0, 1] :
      Matrix (Fin 4) (Fin 4) (ZMod 3)) = 9 ∧
    -- expansion of `B = 1 + N`
    (let N : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
      let E14 : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
      N ^ 2 = !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0] ∧ N ^ 3 = E14 ∧ N ^ 4 = 0 ∧
      (1 + N) ^ 3 = 1 + E14 ∧ (1 + N) ^ 9 = 1) ∧
    -- `U₃` and `U₄` are the unitriangular matrix groups
    (Function.Injective (H.toMat (R := ZMod 3)) ∧ ∀ M, M ∈ Set.range (H.toMat (R := ZMod 3)) ↔
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧
    (Function.Injective (U.toMat (R := ZMod 3)) ∧ ∀ M, M ∈ Set.range (U.toMat (R := ZMod 3)) ↔
      (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧
    -- in `U₃` every commutator is central, and the power formula
    (∀ x y g : H (ZMod 3), Commute ⁅x, y⁆ g) ∧
    (∀ (x : H (ZMod 3)) (n : ℕ),
      x ^ n = ⟨n * x.a, n * x.b, n * x.z + (n.choose 2 : ℕ) * (x.a * x.b)⟩) ∧
    (⟨1, 1, 0⟩ : H (ZMod 3)) ^ 3 = 1 ∧
    -- `U₄` is not of class two
    (let x12 : U (ZMod 3) := ⟨1, 0, 0, 0, 0, 0⟩
      let x23 : U (ZMod 3) := ⟨0, 1, 0, 0, 0, 0⟩
      let x34 : U (ZMod 3) := ⟨0, 0, 1, 0, 0, 0⟩
      let x13 : U (ZMod 3) := ⟨0, 0, 0, 1, 0, 0⟩
      ⁅x12, x23⁆ = x13 ∧ x13 * x34 = ⟨0, 0, 1, 1, 0, 1⟩ ∧ x34 * x13 = ⟨0, 0, 1, 1, 0, 0⟩ ∧
      ¬ Commute x13 x34) ∧
    -- the pairwise version
    Nat.card {x : U (ZMod 3) // Commute ⁅x, x⁻¹ * U.B⁆ x ∧ Commute ⁅x, x⁻¹ * U.B⁆ (x⁻¹ * U.B)}
      = 81 ∧
    (∀ x y : U (ZMod 3), x * y = U.B → Commute ⁅x, y⁆ x → Commute ⁅x, y⁆ y →
      orderOf x = 9 ∨ orderOf y = 9) ∧
    (∀ (G : Type) [Group G] (x y : G), Commute ⁅x, y⁆ x → Commute ⁅x, y⁆ y → x ^ 3 = 1 → y ^ 3 = 1 →
      (x * y) ^ 3 = 1) ∧
    (∀ g : U (ZMod 3), g ^ 9 = 1) := by
  have h9 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨?_, ?_, ?_, ⟨H.toMat_injective, H.mem_range_toMat⟩, ⟨U.toMat_injective, U.mem_range_toMat⟩,
    ?_, H.pow_formula, by decide, ?_, ?_, ?_, ?_, U.ninth⟩
  · exact orderOf_eq_prime (by decide) (by decide)
  · exact orderOf_eq_prime_pow (p := 3) (n := 1) (by decide) (by decide)
  · dsimp only
    refine ⟨by decide, by decide, by decide, by decide, by decide⟩
  · intro x y g
    rw [H.comm_formula]; exact H.central _ _
  · dsimp only
    refine ⟨by decide, by decide, by decide, ?_⟩
    unfold Commute SemiconjBy; decide
  · exact (Nat.card_congr U.params).trans (by simp)
  · intro x y hxy h1 h2
    have hy : y = x⁻¹ * U.B := by rw [← hxy, inv_mul_cancel_left]
    subst hy
    obtain ⟨e1, e2⟩ := (U.good_iff x).1 ⟨h1, h2⟩
    have nine : ∀ g : U (ZMod 3), g.a * g.b * g.c ≠ 0 → orderOf g = 9 := by
      intro g hg
      refine orderOf_eq_prime_pow (p := 3) (n := 1) ?_ (U.ninth g)
      exact fun h => hg ((U.cube_eq_one_iff g).1 h)
    have key := one_of_cubes
    have ha : (x⁻¹ * U.B).a = 1 - x.a := by simp [U.mul_def, U.inv_def, U.B]; ring
    have hb : (x⁻¹ * U.B).b = 1 - x.b := by simp [U.mul_def, U.inv_def, U.B]; ring
    have hc : (x⁻¹ * U.B).c = 1 - x.c := by simp [U.mul_def, U.inv_def, U.B]; ring
    rcases key x.a with h | h
    · left; apply nine; rwa [← e2, ← e1]
    · right; apply nine; rw [ha, hb, hc, ← e2, ← e1]; exact h
  · intro G _ x y hx hy hx3 hy3
    have hc : ⁅y, x⁆ = ⁅x, y⁆⁻¹ := (commutatorElement_inv x y).symm
    have h := mul_pow_central (x := x) (y := y) (by rw [hc]; exact hx.inv_left)
      (by rw [hc]; exact hy.inv_left) 3
    have h3 : ⁅y, x⁆ ^ 3 = 1 := by
      have := commute_comm_pow (x := y) (y := x) (by rw [hc]; exact hy.inv_left)
        (by rw [hc]; exact hx.inv_left) 3 1
      rw [hy3, pow_one, commutatorElement_one_left, mul_one] at this
      exact this.symm
    rw [h, hx3, hy3, show Nat.choose 3 2 = 3 from rfl, h3, one_mul, one_mul]

/-- `x.tech.compute-with-central-commutators.03.solution`: centre of index `p ^ 2` gives
`|G'| = p`, for every group, with the steps; and the infinite example `D₄ × ℤ`. -/
theorem sol03 :
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → (center G).index = p ^ 2 →
      Nat.card (commutator G) = p ∧ commutator G ≤ center G ∧ ¬ IsCyclic (G ⧸ center G) ∧
      Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p × ZMod p)) ∧
      ∃ x y : G, (∀ g : G, ∃ (a b : ℕ), ∃ w ∈ center G, g = x ^ a * y ^ b * w) ∧
        (∀ (a b k l : ℕ), ∀ w ∈ center G, ∀ w' ∈ center G,
          ⁅x ^ a * y ^ b * w, x ^ k * y ^ l * w'⁆ = ⁅x, y⁆ ^ ((a : ℤ) * l - b * k)) ∧
        commutator G = zpowers ⁅x, y⁆ ∧ ⁅x, y⁆ ^ p = 1 ∧ ⁅x, y⁆ ≠ 1) ∧
    ((center (DihedralGroup 4 × Multiplicative ℤ)).index = 4 ∧
      Nat.card (commutator (DihedralGroup 4 × Multiplicative ℤ)) = 2 ∧
      Infinite (DihedralGroup 4 × Multiplicative ℤ)) := by
  constructor
  · intro G _ p hp hi
    have : Fact p.Prime := ⟨hp⟩
    have hQ : Nat.card (G ⧸ center G) = p ^ 2 := by rw [← index_eq_card]; exact hi
    have hnc : ¬ IsCyclic (G ⧸ center G) := by
      intro hcyc
      have hcomm : ∀ a b : G, a * b = b * a := fun a b =>
        comm_of_cyclic_center_quotient (QuotientGroup.mk' (center G))
          (by rw [QuotientGroup.ker_mk']) a b
      have htop : center G = ⊤ :=
        eq_top_iff.2 fun g _ => mem_center_iff.2 fun h => hcomm h g
      rw [htop, index_top] at hi
      exact absurd hi (Nat.one_lt_pow two_ne_zero hp.one_lt).ne
    obtain ⟨hexp, ⟨e⟩⟩ := elementary_of_not_cyclic hQ hnc
    have hQcomm : ∀ a b : G ⧸ center G, a * b = b * a := fun a b => by
      apply e.injective; rw [map_mul, map_mul, mul_comm]
    have hGZ : commutator G ≤ center G :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le).1 ⟨⟨hQcomm⟩⟩
    have hcen : ∀ a b g : G, Commute ⁅a, b⁆ g := by
      intro a b g
      have : ⁅a, b⁆ ∈ center G := hGZ (by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top a) (mem_top b))
      exact (mem_center_iff.1 this g).symm
    -- generators modulo the centre
    set X : ZMod p × ZMod p := (1, 0)
    set Y : ZMod p × ZMod p := (0, 1)
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (center G) (e.symm (Multiplicative.ofAdd X))
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (center G) (e.symm (Multiplicative.ofAdd Y))
    have hgen : ∀ g : G, ∃ (a b : ℕ), ∃ w ∈ center G, g = x ^ a * y ^ b * w := by
      intro g
      set v := Multiplicative.toAdd (e (QuotientGroup.mk' _ g)) with hv
      refine ⟨v.1.val, v.2.val, (x ^ v.1.val * y ^ v.2.val)⁻¹ * g, ?_, by group⟩
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk' (center G) (x ^ v.1.val * y ^ v.2.val)
        = QuotientGroup.mk' (center G) g
      apply e.injective
      rw [map_mul, map_pow, map_pow, hx, hy, map_mul, map_pow, map_pow, e.apply_symm_apply,
        e.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_pow, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, ← hv]
      ext <;> simp [X, Y]
    have hxp : x ^ p ∈ center G := by
      have h := hexp (QuotientGroup.mk' (center G) x)
      rw [← map_pow] at h
      exact (QuotientGroup.eq_one_iff _).1 h
    have hcp : ⁅x, y⁆ ^ p = 1 := by
      have h := commute_comm_pow (hcen x y x) (hcen x y y) p 1
      rw [pow_one, mul_one] at h
      rw [← h, commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.1 hxp y).symm
    have hform : ∀ (a b k l : ℕ), ∀ w ∈ center G, ∀ w' ∈ center G,
        ⁅x ^ a * y ^ b * w, x ^ k * y ^ l * w'⁆ = ⁅x, y⁆ ^ ((a : ℤ) * l - b * k) := by
      intro a b k l w hw w' hw'
      have left : ∀ g h u : G, ⁅g * h, u⁆ = ⁅g, u⁆ * ⁅h, u⁆ := by
        intro g h u
        have h1 : ⁅g * h, u⁆ = g * ⁅h, u⁆ * g⁻¹ * ⁅g, u⁆ := by
          simp only [commutatorElement_def]; group
        rw [h1, ← (hcen h u g).eq, mul_inv_cancel_right, (hcen h u _).eq]
      have right : ∀ g h u : G, ⁅g, h * u⁆ = ⁅g, h⁆ * ⁅g, u⁆ := by
        intro g h u
        have h1 : ⁅g, h * u⁆ = ⁅g, h⁆ * (h * ⁅g, u⁆ * h⁻¹) := by
          simp only [commutatorElement_def]; group
        rw [h1, ← (hcen g u h).eq, mul_inv_cancel_right]
      have zl : ∀ z ∈ center G, ∀ u : G, ⁅z, u⁆ = 1 := fun z hz u =>
        commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz u).symm
      have zr : ∀ z ∈ center G, ∀ u : G, ⁅u, z⁆ = 1 := fun z hz u =>
        commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz u)
      have pw : ∀ m n : ℕ, ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n) :=
        commute_comm_pow (hcen x y x) (hcen x y y)
      have yx : ∀ m n : ℕ, ⁅y ^ m, x ^ n⁆ = (⁅x, y⁆ ^ (n * m))⁻¹ := fun m n => by
        rw [← commutatorElement_inv, pw]
      have xx : ⁅x ^ a, x ^ k⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.2 (Commute.pow_pow_self x a k).eq
      have yy : ⁅y ^ b, y ^ l⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.2 (Commute.pow_pow_self y b l).eq
      rw [left, zl w hw, mul_one, right, zr w' hw', mul_one, left, right, right, xx, yy, pw, yx,
        one_mul, mul_one, zpow_sub, ← Nat.cast_mul, ← Nat.cast_mul, zpow_natCast, zpow_natCast,
        mul_comm k b]
    have hD : commutator G = zpowers ⁅x, y⁆ := by
      apply commutator_eq_zpowers_of
      · intro g h
        obtain ⟨a, b, w, hw, rfl⟩ := hgen g
        obtain ⟨k, l, w', hw', rfl⟩ := hgen h
        rw [hform a b k l w hw w' hw']
        exact zpow_mem (mem_zpowers _) _
      · exact ⟨x, y, rfl⟩
    have hc1 : ⁅x, y⁆ ≠ 1 := by
      intro h
      have hbot : commutator G = ⊥ := by rw [hD, h, zpowers_one_eq_bot]
      have htop : center G = ⊤ := by
        refine eq_top_iff.2 fun g _ => mem_center_iff.2 fun k => ?_
        rw [← commutatorElement_eq_one_iff_mul_comm, ← mem_bot, ← hbot, commutator_def]
        exact commutator_mem_commutator (mem_top k) (mem_top g)
      rw [htop, index_top] at hi
      exact absurd hi (Nat.one_lt_pow two_ne_zero hp.one_lt).ne
    refine ⟨?_, hGZ, hnc, ⟨e⟩, x, y, hgen, hform, hD, hcp, hc1⟩
    rw [hD, Nat.card_zpowers]
    exact orderOf_eq_prime hcp hc1
  · have hZ : center (DihedralGroup 4 × Multiplicative ℤ)
        = (center (DihedralGroup 4)).prod ⊤ := by
      ext ⟨g, z⟩
      simp only [mem_prod, mem_top, and_true, mem_center_iff, Prod.forall, Prod.mk_mul_mk,
        Prod.mk.injEq]
      exact ⟨fun h a => (h a 1).1, fun h a b => ⟨h a, mul_comm _ _⟩⟩
    have hc : Nat.card (center (DihedralGroup 4)) = 2 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hi : (center (DihedralGroup 4)).index = 4 := by
      have h := card_mul_index (center (DihedralGroup 4))
      rw [hc, DihedralGroup.nat_card] at h
      omega
    have hD : commutator (DihedralGroup 4) = zpowers (DihedralGroup.r 2) := by
      apply commutator_eq_zpowers_of
      · intro x y
        have key : ∀ x y : DihedralGroup 4, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = DihedralGroup.r 2 := by
          unfold commutatorElement; decide
        rcases key x y with h | h
        · rw [h]; exact one_mem _
        · rw [h]; exact mem_zpowers _
      · exact ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by unfold commutatorElement; decide⟩
    refine ⟨?_, ?_, inferInstance⟩
    · rw [hZ, index_prod, hi, index_top]
    · have hZc : commutator (Multiplicative ℤ) = ⊥ := by
        rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
        exact fun a _ => mem_centralizer_iff.2 fun b _ => mul_comm _ _
      have hP : commutator (DihedralGroup 4 × Multiplicative ℤ)
          = (commutator (DihedralGroup 4)).prod ⊥ := by
        rw [← hZc]
        have hpp := commutator_prod_prod (⊤ : Subgroup (DihedralGroup 4)) ⊤ (⊤ : Subgroup (Multiplicative ℤ)) ⊤
        rw [top_prod_top] at hpp
        exact hpp
      rw [hP, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, hD, Nat.card_zpowers,
        card_bot, mul_one]
      exact orderOf_eq_prime (by decide) (by decide)

/-! ### Exercise 4 -/

theorem index_six {G : Type*} [Group G] (hi : (center G).index = 6) :
    (∀ g ∈ commutator G, g ^ 3 = 1) ∧ ¬ IsCyclic (G ⧸ center G) ∧ ¬ commutator G ≤ center G := by
  have hQ : Nat.card (G ⧸ center G) = 6 := by rw [← index_eq_card]; exact hi
  have : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (by omega)
  have habel : (∀ a b : G, a * b = b * a) → False := by
    intro h
    have htop : center G = ⊤ := eq_top_iff.2 fun g _ => mem_center_iff.2 fun k => h k g
    rw [htop, index_top] at hi
    omega
  have hnc : ¬ IsCyclic (G ⧸ center G) := fun hcyc => habel fun a b =>
    comm_of_cyclic_center_quotient (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk']) a b
  have hnot : ¬ commutator G ≤ center G := by
    intro h
    have hc := (Subgroup.Normal.quotient_commutative_iff_commutator_le).2 h
    let : CommGroup (G ⧸ center G) :=
      { (inferInstance : Group (G ⧸ center G)) with mul_comm := fun a b => hc.is_comm.comm a b }
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ center G) 3 (by omega)
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ center G) 2 (by omega)
    have h6 : orderOf (u * v) = 6 := by
      rw [(Commute.all u v).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hu, hv]; decide), hu, hv]
    exact hnc (isCyclic_of_orderOf_eq_card (u * v) (by rw [h6, hQ]))
  refine ⟨?_, hnc, hnot⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ center G) 3 (by omega)
  obtain ⟨n, hn⟩ := QuotientGroup.mk'_surjective (center G) u
  set N := (zpowers u).comap (QuotientGroup.mk' (center G)) with hN
  have hMi : (zpowers u).index = 2 := by
    have h := card_mul_index (zpowers u)
    rw [Nat.card_zpowers, hu, hQ] at h
    omega
  have hNi : N.index = 2 := by
    rw [hN, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hMi]
  have hNnormal : N.Normal := normal_of_index_eq_two hNi
  have hdec : ∀ m ∈ N, ∃ k : ℤ, ∃ z ∈ center G, m = n ^ k * z := by
    intro m hm
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (mem_comap.1 hm)
    refine ⟨k, (n ^ k)⁻¹ * m, ?_, by group⟩
    rw [← QuotientGroup.eq]
    change QuotientGroup.mk' (center G) (n ^ k) = QuotientGroup.mk' (center G) m
    rw [map_zpow, hn, hk]
  have hNab : ∀ a ∈ N, ∀ b ∈ N, Commute a b := by
    intro a ha b hb
    obtain ⟨k, z, hz, rfl⟩ := hdec a ha
    obtain ⟨l, w, hw, rfl⟩ := hdec b hb
    have cz : ∀ g : G, Commute z g := fun g => (mem_center_iff.1 hz g).symm
    have cw : ∀ g : G, Commute g w := fun g => mem_center_iff.1 hw g
    exact Commute.mul_left (((Commute.zpow_zpow_self n k l)).mul_right (cw _)) (cz _)
  have hcube : ∀ m ∈ N, m ^ 3 ∈ center G := by
    intro m hm
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (mem_comap.1 hm)
    apply (QuotientGroup.eq_one_iff _).1
    change QuotientGroup.mk' (center G) (m ^ 3) = 1
    rw [map_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hu,
      pow_orderOf_eq_one, one_zpow]
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ N := by
    by_contra h
    push Not at h
    have : N = ⊤ := eq_top_iff.2 fun g _ => h g
    rw [this, index_top] at hNi
    omega
  have hconj : ∀ m ∈ N, t * m * t⁻¹ ∈ N := fun m hm => hNnormal.conj_mem m hm t
  have ht2 : t * t ∈ N := mul_self_mem_of_index_two hNi t
  have hsig : ∀ m ∈ N, t * (t * m * t⁻¹) * t⁻¹ = m := by
    intro m hm
    have h := (hNab _ ht2 m hm).eq
    calc t * (t * m * t⁻¹) * t⁻¹ = (t * t * m) * (t * t)⁻¹ := by group
      _ = m := by rw [h, mul_inv_cancel_right]
  let φ : N →* G :=
    { toFun := fun m => t * m * t⁻¹ * (m : G)⁻¹
      map_one' := by simp
      map_mul' := by
        intro a b
        have h1 : Commute (t * (b : G) * t⁻¹) (a : G)⁻¹ :=
          (hNab _ (hconj _ b.2) _ (inv_mem a.2))
        have h2 : Commute (t * (b : G) * t⁻¹ * (b : G)⁻¹) (a : G)⁻¹ :=
          hNab _ (mul_mem (hconj _ b.2) (inv_mem b.2)) _ (inv_mem a.2)
        calc t * ((a * b : N) : G) * t⁻¹ * ((a * b : N) : G)⁻¹
            = t * a * t⁻¹ * ((t * b * t⁻¹ * (b : G)⁻¹) * (a : G)⁻¹) := by
              push_cast; group
          _ = t * a * t⁻¹ * (a : G)⁻¹ * (t * b * t⁻¹ * (b : G)⁻¹) := by
              rw [h2.eq]; group }
  set D := φ.range with hD
  have hDN : ∀ d ∈ D, d ∈ N := by
    rintro d ⟨m, rfl⟩
    exact mul_mem (hconj _ m.2) (inv_mem m.2)
  have hD3 : ∀ d ∈ D, d ^ 3 = 1 := by
    rintro d ⟨m, rfl⟩
    have h3 := hcube m m.2
    have hm3 : (m : G) ^ 3 = ((m ^ 3 : N) : G) := by push_cast; rfl
    rw [← map_pow]
    change t * ((m ^ 3 : N) : G) * t⁻¹ * ((m ^ 3 : N) : G)⁻¹ = 1
    rw [← hm3, mem_center_iff.1 h3 t, mul_inv_cancel_right, mul_inv_cancel]
  have htD : ∀ d ∈ D, t * d * t⁻¹ ∈ D := by
    rintro d ⟨m, rfl⟩
    refine ⟨⟨_, hconj _ m.2⟩, ?_⟩
    change t * (t * (m : G) * t⁻¹) * t⁻¹ * (t * m * t⁻¹)⁻¹
      = t * (t * m * t⁻¹ * (m : G)⁻¹) * t⁻¹
    group
  have htn : t ∈ normalizer (D : Set G) := by
    rw [mem_normalizer_iff]
    intro d
    refine ⟨htD d, fun h => ?_⟩
    have h2 := htD _ h
    have hd : d ∈ N := by
      have := hNnormal.conj_mem _ (hDN _ h) t⁻¹
      simpa [mul_assoc] using this
    rwa [hsig d hd] at h2
  have hNn : N ≤ normalizer (D : Set G) := by
    intro m hm
    rw [mem_normalizer_iff]
    intro d
    constructor
    · intro hd
      rw [(hNab m hm d (hDN d hd)).eq, mul_inv_cancel_right]
      exact hd
    · intro h
      have hd : d ∈ N := by
        have := hNnormal.conj_mem _ (hDN _ h) m⁻¹
        simpa [mul_assoc] using this
      rwa [(hNab m hm d hd).eq, mul_inv_cancel_right] at h
  have hsplit : ∀ g : G, g ∈ N ∨ ∃ m ∈ N, g = t * m := by
    intro g
    by_cases hg : g ∈ N
    · exact Or.inl hg
    · refine Or.inr ⟨t⁻¹ * g, ?_, by group⟩
      rw [mul_mem_iff_of_index_two hNi]
      simp [hg, ht]
  have : D.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff]
    intro g _
    rcases hsplit g with h | ⟨m, hm, rfl⟩
    · exact hNn h
    · exact mul_mem htn (hNn hm)
  have hab : commutator G ≤ D := by
    apply (Subgroup.Normal.quotient_commutative_iff_commutator_le).1
    set π := QuotientGroup.mk' D with hπ
    have hNN : ∀ a ∈ N, ∀ b ∈ N, Commute (π a) (π b) := fun a ha b hb => (hNab a ha b hb).map π
    have htm : ∀ m ∈ N, Commute (π t) (π m) := by
      intro m hm
      have h : π (t * m * t⁻¹ * m⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).2 ⟨⟨m, hm⟩, rfl⟩
      rw [← commutatorElement_def, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm] at h
      exact h
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D a
    obtain ⟨k, rfl⟩ := QuotientGroup.mk'_surjective D b
    change Commute (π g) (π k)
    rcases hsplit g with h | ⟨m, hm, rfl⟩ <;> rcases hsplit k with h' | ⟨m', hm', rfl⟩
    · exact hNN _ h _ h'
    · rw [map_mul]; exact ((htm g h).symm).mul_right (hNN _ h _ hm')
    · rw [map_mul]; exact (htm k h').mul_left (hNN _ hm _ h')
    · rw [map_mul, map_mul]
      exact Commute.mul_left ((Commute.refl _).mul_right (htm _ hm'))
        (((htm _ hm).symm).mul_right (hNN _ hm _ hm'))
  exact fun g hg => hD3 g (hab hg)

theorem center_index_of_card {G : Type*} [Group G] (n m k : ℕ) (hn : Nat.card G = n)
    (hc : Nat.card (center G) = m) (hm : 0 < m) (h : m * k = n) : (center G).index = k := by
  have h1 := card_mul_index (center G)
  rw [hc, hn, ← h] at h1
  exact Nat.eq_of_mul_eq_mul_left hm h1

/-- `x.tech.compute-with-central-commutators.04.solution`: the statement is true for every group;
and the examples `S₃`, `S₃ × C` and the dicyclic group of order `12`. -/
theorem sol04 :
    (∀ (G : Type*) [Group G], (center G).index = 6 →
      (∀ g ∈ commutator G, g ≠ 1 → orderOf g = 3) ∧ ¬ IsCyclic (G ⧸ center G) ∧
        ¬ commutator G ≤ center G) ∧
    ((center (Equiv.Perm (Fin 3))).index = 6 ∧ Nat.card (commutator (Equiv.Perm (Fin 3))) = 3) ∧
    (∀ (C : Type*) [CommGroup C], (center (Equiv.Perm (Fin 3) × C)).index = 6 ∧
      Nat.card (commutator (Equiv.Perm (Fin 3) × C)) = 3) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ (center (QuaternionGroup 3)).index = 6 ∧
      Nat.card (commutator (QuaternionGroup 3)) = 3) := by
  have hZ3 : center (Equiv.Perm (Fin 3)) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [mem_bot]
    have key : ∀ g : Equiv.Perm (Fin 3), (∀ h, h * g = g * h) → g = 1 := by decide
    exact key g (mem_center_iff.1 hg)
  have hi3 : (center (Equiv.Perm (Fin 3))).index = 6 := by
    rw [hZ3, index_bot, Nat.card_eq_fintype_card]; decide
  have hD3 : Nat.card (commutator (Equiv.Perm (Fin 3))) = 3 := by
    set r : Equiv.Perm (Fin 3) := finRotate 3 with hr
    have h : commutator (Equiv.Perm (Fin 3)) = zpowers r := by
      apply commutator_eq_zpowers_of
      · intro x y
        have key : ∀ x y : Equiv.Perm (Fin 3),
            ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = finRotate 3 ∨ ⁅x, y⁆ = finRotate 3 ^ 2 := by
          unfold commutatorElement; decide
        rcases key x y with h | h | h
        · rw [h]; exact one_mem _
        · rw [h]; exact mem_zpowers _
        · rw [h]; exact pow_mem (mem_zpowers _) 2
      · have key : ∃ x y : Equiv.Perm (Fin 3), ⁅x, y⁆ = finRotate 3 := by
          unfold commutatorElement; decide
        exact key
    rw [h, Nat.card_zpowers]
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ⟨hi3, hD3⟩, ?_, ?_⟩
  · intro G _ hi
    obtain ⟨h1, h2, h3⟩ := index_six hi
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨fun g hg hne => orderOf_eq_prime (h1 g hg) hne, h2, h3⟩
  · intro C _
    have hZ : center (Equiv.Perm (Fin 3) × C) = (center (Equiv.Perm (Fin 3))).prod ⊤ := by
      ext ⟨g, z⟩
      simp only [mem_prod, mem_top, and_true, mem_center_iff, Prod.forall, Prod.mk_mul_mk,
        Prod.mk.injEq]
      exact ⟨fun h a => (h a 1).1, fun h a b => ⟨h a, mul_comm _ _⟩⟩
    have hC : commutator C = ⊥ := by
      rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
      exact fun a _ => mem_centralizer_iff.2 fun b _ => mul_comm _ _
    have hP : commutator (Equiv.Perm (Fin 3) × C)
        = (commutator (Equiv.Perm (Fin 3))).prod ⊥ := by
      rw [← hC]
      have hpp := commutator_prod_prod (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊤ (⊤ : Subgroup (C)) ⊤
      rw [top_prod_top] at hpp
      exact hpp
    refine ⟨?_, ?_⟩
    · rw [hZ, index_prod, hi3, index_top]
    · rw [hP, Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod, hD3, card_bot]
  · have hcard : Nat.card (QuaternionGroup 3) = 12 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    refine ⟨hcard, ?_, ?_⟩
    · have hc : Nat.card (center (QuaternionGroup 3)) = 2 := by
        rw [Nat.card_eq_fintype_card]; decide
      exact center_index_of_card 12 2 6 hcard hc two_pos rfl
    · have h : commutator (QuaternionGroup 3) = zpowers (QuaternionGroup.a 2) := by
        apply commutator_eq_zpowers_of
        · intro x y
          have key : ∀ x y : QuaternionGroup 3, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = QuaternionGroup.a 2 ∨
              ⁅x, y⁆ = QuaternionGroup.a 2 ^ 2 := by
            unfold commutatorElement; decide
          rcases key x y with h | h | h
          · rw [h]; exact one_mem _
          · rw [h]; exact mem_zpowers _
          · rw [h]; exact pow_mem (mem_zpowers _) 2
        · have key : ∃ x y : QuaternionGroup 3, ⁅x, y⁆ = QuaternionGroup.a 2 := by
            unfold commutatorElement; decide
          exact key
      rw [h, Nat.card_zpowers]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)

/-- `x.tech.compute-with-central-commutators.05.solution`: the order of `[x, y]` divides `4`,
and `1`, `2`, `4` all occur in `U₃(ℤ/4) × C₂₄`. -/
theorem sol05 :
    (∀ (G : Type*) [Group G], (∀ a b g : G, Commute ⁅a, b⁆ g) → ∀ x y : G,
      orderOf x = 8 → orderOf y = 12 →
      orderOf ⁅x, y⁆ = 1 ∨ orderOf ⁅x, y⁆ = 2 ∨ orderOf ⁅x, y⁆ = 4) ∧
    (let G := H (ZMod 4) × Multiplicative (ZMod 24)
      let c : ZMod 24 → Multiplicative (ZMod 24) := Multiplicative.ofAdd
      (∀ a b g : G, Commute ⁅a, b⁆ g) ∧
      ∃ y : G, y = (⟨0, 1, 0⟩, c 8) ∧ orderOf y = 12 ∧
        (let x : G := (⟨1, 0, 0⟩, c 3);
          orderOf x = 8 ∧ ⁅x, y⁆ = (⟨0, 0, 1⟩, 1) ∧ orderOf ⁅x, y⁆ = 4) ∧
        (let x : G := (⟨2, 0, 0⟩, c 3);
          orderOf x = 8 ∧ ⁅x, y⁆ = (⟨0, 0, 2⟩, 1) ∧ orderOf ⁅x, y⁆ = 2) ∧
        (let x : G := (1, c 3);
          let y' : G := (1, c 2);
          orderOf x = 8 ∧ orderOf y' = 12 ∧ orderOf ⁅x, y'⁆ = 1)) := by
  constructor
  · intro G _ hc x y hx hy
    have h8 : ⁅x, y⁆ ^ 8 = 1 := by
      have h := commute_comm_pow (hc x y x) (hc x y y) 8 1
      rw [pow_one, mul_one, ← hx, pow_orderOf_eq_one, commutatorElement_one_left] at h
      rw [← hx]; exact h.symm
    have h12 : ⁅x, y⁆ ^ 12 = 1 := by
      have h := commute_comm_pow (hc x y x) (hc x y y) 1 12
      rw [pow_one, one_mul, ← hy, pow_orderOf_eq_one, commutatorElement_one_right] at h
      rw [← hy]; exact h.symm
    have h4 : orderOf ⁅x, y⁆ ∣ 4 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h8) (orderOf_dvd_of_pow_eq_one h12)
    have hle := Nat.le_of_dvd (by norm_num) h4
    interval_cases h : orderOf ⁅x, y⁆ <;> omega
  · intro G c
    have hcomm : ∀ x y : G, ⁅x, y⁆ = (⟨0, 0, x.1.a * y.1.b - y.1.a * x.1.b⟩, 1) := by
      intro x y
      refine Prod.ext (H.comm_formula x.1 y.1) ?_
      change ⁅x.2, y.2⁆ = 1
      exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
    have o2 : ∀ g : H (ZMod 4), g ^ 2 = 1 → g ≠ 1 → orderOf g = 2 := fun g h1 h2 =>
      orderOf_eq_prime h1 h2
    have o4 : ∀ g : H (ZMod 4), g ^ 4 = 1 → g ^ 2 ≠ 1 → orderOf g = 4 := fun g h1 h2 =>
      orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
    have p4 : ∀ g : H (ZMod 4), g ^ 4 = g * g * g * g := fun g => by
      simp [pow_succ]
    have p2 : ∀ g : H (ZMod 4), g ^ 2 = g * g := fun g => sq g
    have c3 : orderOf (c 3) = 8 := by
      change orderOf (Multiplicative.ofAdd (3 : ZMod 24)) = 8
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_prime_pow (p := 2) (n := 2) (by decide) (by decide)
    have c8 : orderOf (c 8) = 3 := by
      change orderOf (Multiplicative.ofAdd (8 : ZMod 24)) = 3
      rw [orderOf_ofAdd_eq_addOrderOf]
      exact addOrderOf_eq_prime (by decide) (by decide)
    have c2 : orderOf (c 2) = 12 := by
      change orderOf (Multiplicative.ofAdd (2 : ZMod 24)) = 12
      rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by norm_num)]
      decide
    have a1 : orderOf (⟨1, 0, 0⟩ : H (ZMod 4)) = 4 :=
      o4 _ (by rw [p4]; decide) (by rw [p2]; decide)
    have b1 : orderOf (⟨0, 1, 0⟩ : H (ZMod 4)) = 4 :=
      o4 _ (by rw [p4]; decide) (by rw [p2]; decide)
    have a2 : orderOf (⟨2, 0, 0⟩ : H (ZMod 4)) = 2 := o2 _ (by rw [p2]; decide) (by decide)
    have z1 : orderOf (⟨0, 0, 1⟩ : H (ZMod 4)) = 4 :=
      o4 _ (by rw [p4]; decide) (by rw [p2]; decide)
    have z2 : orderOf (⟨0, 0, 2⟩ : H (ZMod 4)) = 2 := o2 _ (by rw [p2]; decide) (by decide)
    have pair : ∀ (g : H (ZMod 4)) (d : Multiplicative (ZMod 24)) (m n k : ℕ),
        orderOf g = m → orderOf d = n → Nat.lcm m n = k → orderOf ((g, d) : G) = k := by
      intro g d m n k h1 h2 h3
      rw [Prod.orderOf_mk, h1, h2, h3]
    refine ⟨?_, (⟨0, 1, 0⟩, c 8), rfl, pair _ _ 4 3 12 b1 c8 (by decide), ?_, ?_, ?_⟩
    · intro a b g
      rw [hcomm]
      refine Commute.prod ?_ (Commute.one_left _)
      exact H.central _ _
    · intro x
      have h : ⁅x, ((⟨0, 1, 0⟩, c 8) : G)⁆ = (⟨0, 0, 1⟩, 1) := by
        rw [hcomm]; exact Prod.ext (by change (⟨0, 0, (1 : ZMod 4) * 1 - 0 * 0⟩ : H (ZMod 4)) = _; decide) rfl
      refine ⟨pair _ _ 4 8 8 a1 c3 (by decide), h, ?_⟩
      rw [h]; exact pair _ _ 4 1 4 z1 orderOf_one (by decide)
    · intro x
      have h : ⁅x, ((⟨0, 1, 0⟩, c 8) : G)⁆ = (⟨0, 0, 2⟩, 1) := by
        rw [hcomm]; exact Prod.ext (by change (⟨0, 0, (2 : ZMod 4) * 1 - 0 * 0⟩ : H (ZMod 4)) = _; decide) rfl
      refine ⟨pair _ _ 2 8 8 a2 c3 (by decide), h, ?_⟩
      rw [h]; exact pair _ _ 2 1 2 z2 orderOf_one (by decide)
    · intro x y'
      refine ⟨pair _ _ 1 8 8 orderOf_one c3 (by decide),
        pair _ _ 1 12 12 orderOf_one c2 (by decide), ?_⟩
      have h : ⁅x, y'⁆ = 1 := by
        rw [hcomm]; exact Prod.ext (by change (⟨0, 0, (0 : ZMod 4) * 0 - 0 * 0⟩ : H (ZMod 4)) = 1; decide) rfl
      rw [h, orderOf_one]

section Six
open QuaternionGroup

/-- `x.tech.compute-with-central-commutators.06.solution`: `Dic₃` is `QuaternionGroup 3`, with
`a = a 1` and `b = xa 0`; the numbers of elements of each order and the two products. -/
theorem sol06 :
    let x : QuaternionGroup 3 := a 1
    let y : QuaternionGroup 3 := xa 0
    orderOf x = 6 ∧ y ^ 2 = x ^ 3 ∧ y * x * y⁻¹ = x⁻¹ ∧
    (∀ g : QuaternionGroup 3, ∃ k < 6, g = x ^ k ∨ g = x ^ k * y) ∧
    Nat.card (QuaternionGroup 3) = 12 ∧
    (∀ d : ℕ, Nat.card {g : QuaternionGroup 3 // orderOf g = d} =
      if d = 1 then 1 else if d = 2 then 1 else if d = 3 then 2
      else if d = 4 then 6 else if d = 6 then 2 else 0) ∧
    orderOf (x ^ 3) = 2 ∧ orderOf (x ^ 2) = 3 ∧ orderOf (x ^ 4) = 3 ∧
    orderOf x = 6 ∧ orderOf (x ^ 5) = 6 ∧
    (∀ k < 6, orderOf (x ^ k * y) = 4 ∧ (x ^ k * y) ^ 2 = x ^ 3) ∧
    (∀ k < 6, orderOf (x ^ k) = 6 / Nat.gcd k 6 ∧ y * x ^ k = (x ^ k)⁻¹ * y) ∧
    x ^ 4 ≠ 1 ∧ ⁅y, x⁆ = (x ^ 2)⁻¹ ∧ y * (x ^ 2)⁻¹ * y⁻¹ = x ^ 2 ∧ x ^ 2 ≠ (x ^ 2)⁻¹ ∧
    ¬ Commute ⁅y, x⁆ y ∧
    (x * y) ^ 3 = x ^ 4 * y ∧ ⁅y, x⁆ ^ 3 = 1 ∧ y ^ 3 = x ^ 3 * y ∧
    x ^ 3 * y ^ 3 * ⁅y, x⁆ ^ 3 = y ∧ (x * y) ^ 3 ≠ x ^ 3 * y ^ 3 * ⁅y, x⁆ ^ 3 := by
  intro x y
  let o : QuaternionGroup 3 → ℕ := fun g =>
    if g = 1 then 1 else if g = x ^ 3 then 2 else if g = x ^ 2 ∨ g = x ^ 4 then 3
    else if g = x ∨ g = x ^ 5 then 6 else 4
  have key : ∀ g : QuaternionGroup 3, 0 < o g ∧ g ^ o g = 1 ∧
      ∀ m < o g, 0 < m → g ^ m ≠ 1 := by
    simp only [o, x]; decide
  have ho : ∀ g : QuaternionGroup 3, orderOf g = o g := fun g =>
    (orderOf_eq_iff (key g).1).2 (key g).2
  have hc : ⁅y, x⁆ = (x ^ 2)⁻¹ := by unfold commutatorElement; simp only [x, y]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals try rw [hc]
  all_goals try simp only [ho]
  all_goals try (simp only [o, x, y, Commute, SemiconjBy]; decide)
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hr : ∀ g, o g ∈ ({1, 2, 3, 4, 6} : Finset ℕ) := by simp only [o, x]; decide
    by_cases hd : d ∈ ({1, 2, 3, 4, 6} : Finset ℕ)
    · fin_cases hd <;> simp only [o, x] <;> decide
    · have h0 : (Finset.univ.filter fun g => o g = d) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun g _ h => hd (h ▸ hr g)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      rw [h0]
      simp [hd]

end Six

/-- `x.tech.compute-with-central-commutators.07.solution`: in a group of order `p ^ 3` every
`p`-th power is central; with the facts used in both arguments. -/
theorem sol07 (G : Type*) [Group G] (p : ℕ) (hp : p.Prime) (hG : Nat.card G = p ^ 3) :
    (∀ x : G, x ^ p ∈ center G) ∧
    (¬ (∀ a b : G, a * b = b * a) →
      Nat.card (center G) = p ∧ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p × ZMod p)) ∧
      commutator G = center G ∧ ∀ x y : G, ⁅x ^ p, y⁆ = ⁅x, y⁆ ^ p ∧ ⁅x, y⁆ ^ p = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact pow_ne_zero _ hp.ne_zero)
  have main : ¬ (∀ a b : G, a * b = b * a) →
      (∀ x : G, x ^ p ∈ center G) ∧
      Nat.card (center G) = p ∧ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p × ZMod p)) ∧
      commutator G = center G ∧ ∀ x y : G, ⁅x ^ p, y⁆ = ⁅x, y⁆ ^ p ∧ ⁅x, y⁆ ^ p = 1 := by
    intro hna
    have : Nontrivial G := by
      apply Finite.one_lt_card_iff_nontrivial.1
      rw [hG]; exact Nat.one_lt_pow (by norm_num) hp.one_lt
    have hpg : IsPGroup p G := IsPGroup.of_card hG
    have hZnt := hpg.center_nontrivial
    have hcyc : ¬ IsCyclic (G ⧸ center G) := fun h => hna fun a b =>
      comm_of_cyclic_center_quotient (QuotientGroup.mk' (center G))
        (by rw [QuotientGroup.ker_mk']) a b
    obtain ⟨k, hk, hZ⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ card_subgroup_dvd_card (center G))
    have hmul := card_mul_index (center G)
    rw [hZ, hG] at hmul
    have hZp : Nat.card (center G) = p ∧ (center G).index = p ^ 2 := by
      interval_cases k
      · have h1 : 1 < Nat.card (center G) := Finite.one_lt_card_iff_nontrivial.2 hZnt
        rw [hZ, pow_zero] at h1
        omega
      · refine ⟨by rw [hZ, pow_one], ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [pow_one] at hmul
        rw [hmul]; ring
      · have hi : (center G).index = p := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
          rw [hmul]; ring
        exact absurd (isCyclic_of_prime_card (α := G ⧸ center G) (p := p)
          (by rw [← index_eq_card]; exact hi)) hcyc
      · exact absurd (fun a b : G => by
          have htop : center G = ⊤ := eq_top_of_card_eq _ (by rw [hZ, hG])
          exact mem_center_iff.1 (htop ▸ mem_top b) a) hna
    obtain ⟨hexp, hiso⟩ := elementary_of_not_cyclic (Q := G ⧸ center G) (p := p)
      (by rw [← index_eq_card]; exact hZp.2) hcyc
    have hxp : ∀ x : G, x ^ p ∈ center G := by
      intro x
      have h := hexp (QuotientGroup.mk' (center G) x)
      rw [← map_pow] at h
      exact (QuotientGroup.eq_one_iff _).1 h
    have hD : commutator G ≤ center G := by
      apply (Subgroup.Normal.quotient_commutative_iff_commutator_le).1
      obtain ⟨e⟩ := hiso
      exact ⟨⟨fun a b => by apply e.injective; rw [map_mul, map_mul, mul_comm]⟩⟩
    have hmem : ∀ x y : G, ⁅x, y⁆ ∈ commutator G := fun x y => by
      rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top x) (mem_top y)
    have hDZ : commutator G = center G := by
      apply eq_of_le_of_card_ge hD
      have hd : Nat.card (commutator G) ∣ p := hZp.1 ▸ card_dvd_of_le hD
      rcases (Nat.dvd_prime hp).1 hd with h | h
      · have hbot : commutator G = ⊥ := eq_bot_of_card_eq _ h
        refine absurd (fun a b : G => ?_) hna
        rw [← commutatorElement_eq_one_iff_mul_comm, ← mem_bot, ← hbot]
        exact hmem a b
      · rw [h, hZp.1]
    refine ⟨hxp, hZp.1, hiso, hDZ, fun x y => ?_⟩
    have hcen : ∀ g : G, Commute ⁅x, y⁆ g := fun g =>
      (mem_center_iff.1 (hD (hmem x y)) g).symm
    have h1 := commute_comm_pow (hcen x) (hcen y) p 1
    rw [pow_one, mul_one] at h1
    refine ⟨h1, ?_⟩
    rw [← h1, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.1 (hxp x) y).symm
  refine ⟨fun x => ?_, fun h => (main h).2⟩
  by_cases h : ∀ a b : G, a * b = b * a
  · exact mem_center_iff.2 fun g => h g _
  · exact (main h).1 x

/-- `x.tech.compute-with-central-commutators.08.solution`: for odd `n` the `n`-th power map is a
homomorphism into `A`; for `n = 2` it need not be, as `D₄` with `A = Z(D₄)` shows. -/
theorem sol08 :
    (∀ (G : Type*) [Group G] (A : Subgroup G) (hA : A ≤ center G) (n : ℕ), Odd n →
      ∀ [A.Normal], Nonempty (G ⧸ A ≃* Multiplicative (ZMod n × ZMod n)) →
      commutator G ≤ A ∧ (∀ x : G, x ^ n ∈ A) ∧ (∀ x y : G, ⁅y, x⁆ ^ n = 1) ∧
      ∃ f : G →* A, ∀ x, (f x : G) = x ^ n) ∧
    (let G := DihedralGroup 4
      let r : G := DihedralGroup.r 1
      let s : G := DihedralGroup.sr 0
      orderOf r = 4 ∧ (center G : Set G) = {1, r ^ 2} ∧
      (∀ [(center G).Normal], Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 2 × ZMod 2))) ∧
      (r * s) ^ 2 = 1 ∧ r ^ 2 ≠ 1 ∧ r ^ 2 * s ^ 2 = r ^ 2 ∧
      ¬ ∃ f : G →* center G, ∀ x, (f x : G) = x ^ 2) := by
  constructor
  · intro G _ A hA n hn _ ⟨e⟩
    have hcomm : commutator G ≤ A :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le).1
        ⟨⟨fun a b => by apply e.injective; rw [map_mul, map_mul, mul_comm]⟩⟩
    have hxn : ∀ x : G, x ^ n ∈ A := by
      intro x
      apply (QuotientGroup.eq_one_iff _).1
      apply e.injective
      change e ((QuotientGroup.mk' A) (x ^ n)) = e 1
      rw [map_one, map_pow, map_pow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      ext <;> simp
    have hcen : ∀ x y g : G, Commute ⁅x, y⁆ g := fun x y g => by
      have : ⁅x, y⁆ ∈ commutator G := by
        rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top x) (mem_top y)
      exact (mem_center_iff.1 (hA (hcomm this)) g).symm
    have hc : ∀ x y : G, ⁅y, x⁆ ^ n = 1 := by
      intro x y
      have h := commute_comm_pow (hcen y x y) (hcen y x x) n 1
      rw [pow_one, mul_one] at h
      rw [← h, commutatorElement_eq_one_iff_mul_comm]
      exact (mem_center_iff.1 (hA (hxn y)) x).symm
    have hmul : ∀ x y : G, (x * y) ^ n = x ^ n * y ^ n := by
      intro x y
      have h := mul_pow_central (hcen y x x) (hcen y x y) n
      have hdvd : n ∣ n.choose 2 := by
        obtain ⟨m, hm⟩ := hn
        refine ⟨m, ?_⟩
        rw [Nat.choose_two_right, hm, Nat.add_sub_cancel,
          show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring]
        omega
      obtain ⟨k, hk⟩ := hdvd
      rw [h, hk, pow_mul, hc, one_pow, mul_one]
    refine ⟨hcomm, hxn, hc,
      MonoidHom.mk' (fun x => ⟨x ^ n, hxn x⟩) (fun x y => Subtype.ext (hmul x y)), fun x => rfl⟩
  · intro G r s
    have hZ : ∀ g : G, g ∈ center G ↔ g = 1 ∨ g = r ^ 2 := by
      intro g
      rw [mem_center_iff]
      revert g
      change ∀ g : DihedralGroup 4, (∀ h, h * g = g * h) ↔ g = 1 ∨ g = DihedralGroup.r 1 ^ 2
      decide
    refine ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_⟩
    · exact DihedralGroup.orderOf_r_one
    · ext g; rw [SetLike.mem_coe, hZ]; simp
    · intro _
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hc : Nat.card (center G) = 2 := by
        change Nat.card (center (DihedralGroup 4)) = 2
        rw [Nat.card_eq_fintype_card]; decide
      have hi : (center G).index = 2 ^ 2 :=
        center_index_of_card 8 2 4 (DihedralGroup.nat_card) hc two_pos rfl
      refine (elementary_of_not_cyclic (Q := G ⧸ center G) (p := 2)
        (by rw [← index_eq_card]; exact hi) ?_).2
      intro h
      have hcomm : ∀ a b : G, a * b = b * a := fun a b =>
        comm_of_cyclic_center_quotient (QuotientGroup.mk' (center G))
          (by rw [QuotientGroup.ker_mk']) a b
      exact absurd (hcomm r s) (by decide)
    · rintro ⟨f, hf⟩
      have h := congrArg (fun a : center G => (a : G)) (map_mul f r s)
      simp only [Subgroup.coe_mul, hf] at h
      exact absurd h (by decide)

theorem derived_of_two {G : Type*} [Group G] (a b : G) (hg : closure {a, b} = ⊤) :
  commutator G = normalClosure {⁅a, b⁆} := by
  have hmem : ⁅a, b⁆ ∈ commutator G := by
    rw [_root_.commutator_def]; exact commutator_mem_commutator (mem_top a) (mem_top b)
  apply le_antisymm
  · apply (Subgroup.Normal.quotient_commutative_iff_commutator_le).1
    set N := normalClosure ({⁅a, b⁆} : Set G)
    set π := QuotientGroup.mk' N with hπ
    have hab : Commute (π a) (π b) := by
      have h : π ⁅a, b⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).2 (subset_normalClosure rfl)
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
      exact h
    have htop : closure ({π a, π b} : Set (G ⧸ N)) = ⊤ := by
      rw [← Set.image_pair, ← MonoidHom.map_closure, hg,
        map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
    have hc : IsMulCommutative (closure ({π a, π b} : Set (G ⧸ N))) := by
      apply isMulCommutative_closure
      rintro x (rfl | rfl) y (rfl | rfl) _
      · exact Commute.refl _
      · exact hab
      · exact hab.symm
      · exact Commute.refl _
    refine ⟨⟨fun x y => ?_⟩⟩
    have hx : x ∈ closure ({π a, π b} : Set (G ⧸ N)) := htop ▸ mem_top x
    have hy : y ∈ closure ({π a, π b} : Set (G ⧸ N)) := htop ▸ mem_top y
    exact congrArg Subtype.val (hc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  · exact normalClosure_le_normal (Set.singleton_subset_iff.2 hmem)

/-- `x.tech.compute-with-central-commutators.09.solution`: `G'` is the normal closure of `[a, b]`;
it need not be `⟨[a, b]⟩` (`S₄`), but it is when `[a, b]` commutes with `a` and `b`. -/
theorem sol09 :
    (∀ (G : Type*) [Group G] (a b : G), closure {a, b} = ⊤ →
      commutator G = normalClosure {⁅a, b⁆} ∧
      (Commute ⁅a, b⁆ a → Commute ⁅a, b⁆ b → commutator G = zpowers ⁅a, b⁆)) ∧
    (let a : Equiv.Perm (Fin 4) := finRotate 4
      let b : Equiv.Perm (Fin 4) := Equiv.swap 0 1
      closure {a, b} = ⊤ ∧ a * b * a⁻¹ = Equiv.swap 1 2 ∧
      ⁅a, b⁆ = Equiv.swap 1 2 * Equiv.swap 0 1 ∧ Nat.card (zpowers ⁅a, b⁆) = 3 ∧
      commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) ∧
      Nat.card (commutator (Equiv.Perm (Fin 4))) = 12 ∧
      commutator (Equiv.Perm (Fin 4)) ≠ zpowers ⁅a, b⁆) := by
  constructor
  · intro G _ a b hg
    refine ⟨derived_of_two a b hg, fun ha hb => ?_⟩
    have hcen : ⁅a, b⁆ ∈ center G := by
      rw [mem_center_iff]
      intro g
      have : g ∈ centralizer {⁅a, b⁆} := by
        have hle : closure {a, b} ≤ centralizer {⁅a, b⁆} := by
          rw [closure_le]
          rintro x (rfl | rfl)
          · exact mem_centralizer_singleton_iff.2 ha.symm.eq
          · exact mem_centralizer_singleton_iff.2 hb.symm.eq
        exact hle (hg ▸ mem_top g)
      exact mem_centralizer_singleton_iff.1 this
    have hn : (zpowers ⁅a, b⁆).Normal := ⟨fun x hx g => by
      have hx' : x ∈ center G := (zpowers_le.2 hcen) hx
      rw [mem_center_iff.1 hx' g, mul_inv_cancel_right]; exact hx⟩
    rw [derived_of_two a b hg]
    apply le_antisymm
    · exact normalClosure_le_normal (Set.singleton_subset_iff.2 (mem_zpowers _))
    · rw [zpowers_le]; exact subset_normalClosure rfl
  · intro a b
    have hg : closure ({a, b} : Set (Equiv.Perm (Fin 4))) = ⊤ := by
      have h := Equiv.Perm.closure_cycle_adjacent_swap (σ := finRotate 4)
        isCycle_finRotate supportFinset_finRotate 0
      have h0 : finRotate 4 0 = 1 := by decide
      rwa [h0] at h
    have hc : ⁅a, b⁆ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
      unfold commutatorElement; simp only [a, b]; decide
    have h3 : Nat.card (zpowers ⁅a, b⁆) = 3 := by
      rw [Nat.card_zpowers, hc]
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact orderOf_eq_prime (by decide) (by decide)
    have hthree : (⁅a, b⁆).IsThreeCycle := by
      rw [hc]
      exact Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := (1 : Fin 4)) (b := 2) (c := 0)
        (by decide) (by decide) (by decide) |> fun h => by
          rwa [Equiv.swap_comm 1 0] at h
    have halt : commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4) := by
      apply le_antisymm
      · rw [_root_.commutator_def, commutator_le]
        intro x _ y _
        rw [Equiv.Perm.mem_alternatingGroup, map_commutatorElement,
          commutatorElement_eq_one_iff_mul_comm, mul_comm]
      · rw [derived_of_two a b hg, ← Equiv.Perm.closure_three_cycles_eq_alternating, closure_le]
        intro σ hσ
        have hconj : IsConj ⁅a, b⁆ σ := by
          rw [Equiv.Perm.isConj_iff_cycleType_eq, hthree.cycleType, hσ.cycleType]
        obtain ⟨g, hg'⟩ := isConj_iff.1 hconj
        rw [SetLike.mem_coe, ← hg']
        exact (normalClosure_normal).conj_mem _ (subset_normalClosure rfl) g
    have h12 : Nat.card (commutator (Equiv.Perm (Fin 4))) = 12 := by
      rw [halt, nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
      rfl
    refine ⟨hg, by simp only [a, b]; decide, hc, h3, halt, h12, fun h => ?_⟩
    rw [h, h3] at h12
    omega

end Arche.Lessons.Sol.L8.B60
