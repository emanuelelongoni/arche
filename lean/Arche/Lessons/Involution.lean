import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Roman I 7.23. The two formulas, the line obstruction, and what the numerator remembers. -/
noncomputable section
namespace Arche.Involution

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem exactOrder (J : Module.End K V) : orderOf J = 2 ↔ J^2 = 1 ∧ J ≠ 1 := by
  rw [orderOf_eq_iff (show 0 < (2 : ℕ) by decide)]
  constructor
  · rintro ⟨square, earlier⟩
    have first := earlier 1 (by decide) (by decide)
    rw [pow_one] at first
    exact ⟨square, first⟩
  · rintro ⟨square, moves⟩
    refine ⟨square, ?_⟩
    intro m before positive
    have onlyOne : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ before) positive
    rw [onlyOne, pow_one]
    exact moves

def forward (Q : Module.End K V) := (2 : K) • Q - 1

theorem forwardExpansion (Q : Module.End K V) :
    (forward Q)^2 = (4 : K) • Q^2 - (4 : K) • Q + 1 := by
  ext v
  simp only [forward, sq, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_sub, map_smul, LinearMap.add_apply]
  module

theorem forwardSquare (Q : Module.End K V) (h : Q^2 = Q) : (forward Q)^2 = 1 := by
  rw [forwardExpansion, h, sub_self, zero_add]

def inverse (J : Module.End K V) := (2 : K)⁻¹ • (J + 1)

theorem inverseExpansion (J : Module.End K V) :
    (inverse J)^2 = ((2 : K)⁻¹ * (2 : K)⁻¹) • (J^2 + (2 : K) • J + 1) := by
  ext v
  simp only [inverse, sq, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_add, map_smul]
  module

theorem inverseSquare (h : (2 : K) ≠ 0) (J : Module.End K V) (hj : J^2 = 1) :
    (inverse J)^2 = inverse J := by
  have numerator : 1 + (2 : K) • J + 1 = (2 : K) • (J + 1) := by module
  rw [inverseExpansion, hj, numerator, mul_smul, inv_smul_smul₀ h]
  rfl

theorem leftReturn (h : (2 : K) ≠ 0) (Q : Module.End K V) : inverse (forward Q) = Q := by
  rw [inverse, forward, sub_add_cancel, inv_smul_smul₀ h]

theorem rightReturn (h : (2 : K) ≠ 0) (J : Module.End K V) : forward (inverse J) = J := by
  rw [forward, inverse, smul_inv_smul₀ h, add_sub_cancel_right]

theorem cancelForward (h : (2 : K) ≠ 0) : Function.Injective (forward (K := K) (V := V)) := by
  intro Q R e
  exact (leftReturn h Q).symm.trans ((congrArg inverse e).trans (leftReturn h R))

abbrev Projections (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {Q : Module.End K V // Q^2 = Q}

abbrev Symmetries (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  {J : Module.End K V // J^2 = 1}

theorem bijection (h : (2 : K) ≠ 0) :
    ∃ e : Projections K V ≃ Symmetries K V,
      (∀ Q, (e Q).val = forward Q.val) ∧
      (∀ J, (e.symm J).val = inverse J.val) ∧ Function.Bijective e := by
  let e : Projections K V ≃ Symmetries K V := {
    toFun Q := ⟨forward Q.val, forwardSquare Q.val Q.property⟩
    invFun J := ⟨inverse J.val, inverseSquare h J.val J.property⟩
    left_inv Q := Subtype.ext (leftReturn h Q.val)
    right_inv J := Subtype.ext (rightReturn h J.val)
  }
  exact ⟨e, fun _ => rfl, fun _ => rfl,
    fun _ _ he => Subtype.ext (cancelForward h (congrArg Subtype.val he)),
    fun J => ⟨e.symm J, Subtype.ext (rightReturn h J.val)⟩⟩

-- Characteristic two. No faithfulness or dimension assumption on collapse.
theorem doubleZero (h : (2 : K) = 0) (v : V) : v + v = 0 := by
  rw [← two_smul K v, h, zero_smul]

theorem collapse (h : (2 : K) = 0) (Q : Module.End K V) : forward Q = 1 := by
  rw [forward, h, zero_smul, zero_sub, neg_eq_iff_add_eq_zero]
  exact doubleZero h _

theorem collision [Nontrivial V] (h : (2 : K) = 0) :
    (∀ Q : Module.End K V, forward Q = 1) ∧
    ∃ Q R : Module.End K V, Q^2 = Q ∧ R^2 = R ∧ Q ≠ R ∧ forward Q = forward R :=
  ⟨collapse h, 0, 1, by simp, one_pow _, zero_ne_one,
    (collapse h _).trans (collapse h _).symm⟩

-- On a line the image of 1 suffices. Use it twice for the square.
theorem scalar (T : Module.End K K) (x : K) : T x = x * T 1 := by
  simpa only [smul_eq_mul, mul_one] using T.map_smul x (1 : K)

theorem scalarSquareAt (T : Module.End K K) (x : K) : (T^2) x = x * (T 1)^2 := by
  rw [sq, mul_apply_eq_comp, scalar T (T x), scalar T x, mul_assoc, sq]

theorem scalarSquare (T : Module.End K K) : (T^2) 1 = T 1 ^ 2 := by
  rw [scalarSquareAt, one_mul]

theorem lineIdempotents (T : Module.End K K) : T^2 = T ↔ T = 0 ∨ T = 1 := by
  constructor
  · intro ht
    have e : T 1 * (T 1 - 1) = 0 := by
      rw [mul_sub, mul_one, ← sq, ← scalarSquare, ht, sub_self]
    rcases mul_eq_zero.mp e with ha | ha
    · left
      apply LinearMap.ext; intro x
      rw [scalar, ha, mul_zero, LinearMap.zero_apply]
    · right
      apply LinearMap.ext; intro x
      rw [scalar, sub_eq_zero.mp ha, mul_one, one_apply_eq_self]
  · rintro (rfl | rfl) <;> simp

theorem lineInvolutions (h : (2 : K) = 0) (T : Module.End K K) : T^2 = 1 ↔ T = 1 := by
  constructor
  · intro ht
    have e : (T 1 - 1)^2 = 0 := by
      rw [sub_sq, ← scalarSquare, ht, one_apply_eq_self, h, zero_mul, zero_mul,
        sub_zero, one_pow, one_add_one_eq_two, h]
    have ha := sub_eq_zero.mp (sq_eq_zero_iff.mp e)
    apply LinearMap.ext; intro x
    rw [scalar, ha, mul_one, one_apply_eq_self]
  · rintro rfl
    exact one_pow _

theorem lineObstruction (h : (2 : K) = 0) : ¬ Nonempty (Projections K K ≃ Symmetries K K) := by
  rintro ⟨e⟩
  let a : Projections K K := ⟨0, (lineIdempotents _).mpr (Or.inl rfl)⟩
  let b : Projections K K := ⟨1, (lineIdempotents _).mpr (Or.inr rfl)⟩
  have only (J : Symmetries K K) := (lineInvolutions h J.val).mp J.property
  have same : e a = e b := Subtype.ext ((only (e a)).trans (only (e b)).symm)
  exact zero_ne_one (congrArg Subtype.val (e.injective same))

theorem exercise (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ Q : Module.End K V, Q^2 = Q → (forward Q)^2 = 1) ∧
    ((2 : K) ≠ 0 → ∃ e : Projections K V ≃ Symmetries K V,
      (∀ Q, (e Q).val = forward Q.val) ∧
      (∀ J, (e.symm J).val = inverse J.val) ∧ Function.Bijective e) ∧
    ((2 : K) = 0 → (∀ Q : Module.End K V, forward Q = 1) ∧
      ¬ Nonempty (Projections K K ≃ Symmetries K K)) :=
  ⟨forwardSquare, bijection, fun h => ⟨collapse h, lineObstruction h⟩⟩

-- The two pieces. First force the answer and then check it.
theorem forceParts (h : (2 : K) ≠ 0) (J : Module.End K V) (v a b : V)
    (s : a + b = v) (ha : J a = a) (hb : J b = -b) :
    a = (2 : K)⁻¹ • (J v + v) ∧ b = v - (2 : K)⁻¹ • (J v + v) := by
  have two : J v + v = (2 : K) • a := by
    rw [← s, map_add, ha, hb]
    module
  rw [two, inv_smul_smul₀ h, ← s, add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

theorem pieces (h : (2 : K) ≠ 0) (J : Module.End K V) (hj : J^2 = 1) (v : V) :
    let u := (2 : K)⁻¹ • (J v + v)
    let w := v - u
    u + w = v ∧ J u = u ∧ J w = -w ∧
    ∀ a b, a + b = v → J a = a → J b = -b → a = u ∧ b = w := by
  let u := (2 : K)⁻¹ • (J v + v)
  have swaps : J (J v) = v := by
    change (J * J) v = v
    rw [← sq, hj, one_apply_eq_self]
  have fixed : J u = u := by
    unfold u
    rw [map_smul, map_add, swaps, add_comm]
  have two : (2 : K) • u = J v + v := smul_inv_smul₀ h _
  have reverse : J (v - u) = -(v - u) := by
    rw [map_sub, fixed, eq_sub_iff_add_eq.mpr two.symm]
    module
  exact ⟨by module, fixed, reverse, forceParts h J v⟩

theorem twoPiecesFail (h : (2 : K) = 0) :
    let J : Module.End K K := 1
    J^2 = 1 ∧ ((1,0) : K × K) ≠ (0,1) ∧
    (1 : K) + 0 = 1 ∧ J 1 = 1 ∧ J 0 = -0 ∧
    (0 : K) + 1 = 1 ∧ J 0 = 0 ∧ J 1 = -1 := by
  have neg : -(1 : K) = 1 := neg_eq_iff_add_eq_zero.mpr (doubleZero h 1)
  simp [neg]

-- When two vanishes, adding the identity twice restores any input.
theorem shiftSquare (h : (2 : K) = 0) (J : Module.End K V) (hj : J^2 = 1) :
    (J + 1)^2 = 0 := by
  rw [(Commute.one_right J).add_sq, hj, mul_one, two_mul, doubleZero h, add_zero,
      one_pow, doubleZero h]

theorem unshiftSquare (h : (2 : K) = 0) (N : Module.End K V) (hn : N^2 = 0) :
    (1 + N)^2 = 1 := by
  rw [(Commute.one_left N).add_sq, hn, one_pow, mul_one, two_mul, doubleZero h,
      add_zero, add_zero]

theorem addTwice (h : (2 : K) = 0) (T : Module.End K V) :
    1 + (T + 1) = T ∧ (1 + T) + 1 = T := by
  rw [add_left_comm, doubleZero h, add_zero, add_assoc, add_left_comm,
      doubleZero h, add_zero]
  exact ⟨rfl, rfl⟩

theorem shiftOrder (h : (2 : K) = 0) (J : Module.End K V) (hj : J^2 = 1) :
    (J + 1 = 0 ↔ J = 1) ∧ (orderOf J = 2 ↔ J + 1 ≠ 0) := by
  have atZero : J + 1 = 0 ↔ J = 1 := by
    constructor
    · intro hz
      exact (addTwice h J).1.symm.trans (by rw [hz, add_zero])
    · rintro rfl
      exact doubleZero h _
  exact ⟨atZero, by rw [exactOrder, and_iff_right hj, ne_eq, ne_eq, atZero]⟩

theorem translation (h : (2 : K) = 0) :
    ∃ e : Symmetries K V ≃ {N : Module.End K V // N^2 = 0},
      (∀ J, (e J).val = J.val + 1) ∧
      (∀ N, (e.symm N).val = 1 + N.val) ∧
      (∀ J, ((e J).val = 0 ↔ J.val = 1) ∧ (orderOf J.val = 2 ↔ (e J).val ≠ 0)) := by
  let e : Symmetries K V ≃ {N : Module.End K V // N^2 = 0} := {
    toFun J := ⟨J.val + 1, shiftSquare h J.val J.property⟩
    invFun N := ⟨1 + N.val, unshiftSquare h N.val N.property⟩
    left_inv J := Subtype.ext (addTwice h J.val).1
    right_inv N := Subtype.ext (addTwice h N.val).2
  }
  exact ⟨e, fun _ => rfl, fun _ => rfl, fun J => shiftOrder h J.val J.property⟩

-- The plane exercise works over any field. Inspect the first coordinate.
def key (t : K) : Module.End K (K × K) :=
  (LinearMap.fst K K K + t • LinearMap.snd K K K).prod (-LinearMap.snd K K K)

theorem keyValue (t a b : K) : key t (a,b) = (a + t*b,-b) := rfl

theorem planeOrder (t : K) (ht : t ≠ 0) :
    (key t)^2 = 1 ∧ key t (0,1) = (t,-1) ∧ orderOf (key t) = 2 := by
  have twice : (key t)^2 = 1 := by
    apply LinearMap.ext
    rintro ⟨a,b⟩
    rw [sq, mul_apply_eq_comp, keyValue, keyValue, mul_neg, add_neg_cancel_right,
      neg_neg, one_apply_eq_self]
  have once : key t (0,1) = (t,-1) := by rw [keyValue, mul_one, zero_add]
  refine ⟨twice, once, (exactOrder _).mpr ⟨twice, ?_⟩⟩
  intro e
  rw [e, one_apply_eq_self] at once
  exact ht (congrArg Prod.fst once.symm)

theorem planeSum (t a b : K) : (key t + 1) (a,b) = (2*a + t*b,0) := by
  rw [LinearMap.add_apply, keyValue, one_apply_eq_self, Prod.mk_add_mk, neg_add_cancel]
  exact Prod.ext (by dsimp; ring) rfl

theorem planeHalf (t : K) (h : (2 : K) ≠ 0) :
    ∃ Q : Module.End K (K × K),
      (∀ a b, Q (a,b) = (a + t*b/2,0)) ∧ Q^2 = Q ∧ forward Q = key t ∧
      Q = inverse (key t) := by
  let Q := inverse (key t)
  have value (a b : K) : Q (a,b) = (a + t*b/2,0) := by
    change ((2 : K)⁻¹ • (key t + 1)) (a,b) = _
    rw [LinearMap.smul_apply, planeSum, Prod.smul_mk, smul_eq_mul, smul_zero]
    congr 1
    field_simp
  refine ⟨Q, value, ?_, ?_, rfl⟩
  · apply LinearMap.ext
    rintro ⟨a,b⟩
    rw [sq, mul_apply_eq_comp, value, value, mul_zero, zero_div, add_zero]
  · apply LinearMap.ext
    rintro ⟨a,b⟩
    rw [forward, LinearMap.sub_apply, LinearMap.smul_apply, value, keyValue, one_apply_eq_self,
      Prod.smul_mk, smul_eq_mul, smul_zero, Prod.mk_sub_mk, zero_sub]
    congr 1
    field_simp
    ring

theorem planeTwo (t : K) (ht : t ≠ 0) (h : (2 : K) = 0) :
    (¬ ∃ Q : Module.End K (K × K), forward Q = key t) ∧
    (∀ a b, (key t + 1) (a,b) = (t*b,0)) ∧ (key t + 1) (0,1) = (t,0) ∧
    key t + 1 ≠ 0 ∧ (key t + 1)^2 = 0 := by
  have value (a b : K) : (key t + 1) (a,b) = (t*b,0) := by
    rw [planeSum, h, zero_mul, zero_add]
  have test : (key t + 1) (0,1) = (t,0) := by rw [value, mul_one]
  refine ⟨?_, value, test, ?_, ?_⟩
  · rintro ⟨Q, e⟩
    exact ((exactOrder _).mp (planeOrder t ht).2.2).2 (e.symm.trans (collapse h Q))
  · intro e
    rw [e, LinearMap.zero_apply] at test
    exact ht (congrArg Prod.fst test.symm)
  · apply LinearMap.ext
    rintro ⟨a,b⟩
    rw [sq, mul_apply_eq_comp, value, value, mul_zero]
    rfl

theorem plane (t : K) (ht : t ≠ 0) :
    (∀ a b, key t (a,b) = (a + t*b,-b)) ∧ (key t)^2 = 1 ∧
    key t (0,1) = (t,-1) ∧ orderOf (key t) = 2 ∧
    ((2 : K) ≠ 0 → ∃ Q : Module.End K (K × K),
      (∀ a b, Q (a,b) = (a + t*b/2,0)) ∧ Q^2 = Q ∧ forward Q = key t ∧
      Q = inverse (key t)) ∧
    ((2 : K) = 0 →
      (¬ ∃ Q : Module.End K (K × K), forward Q = key t) ∧
      (∀ a b, (key t + 1) (a,b) = (t*b,0)) ∧ (key t + 1) (0,1) = (t,0) ∧
      key t + 1 ≠ 0 ∧ (key t + 1)^2 = 0) := by
  obtain ⟨sq, test, order⟩ := planeOrder t ht
  exact ⟨keyValue t, sq, test, order, planeHalf t, planeTwo t ht⟩

end Arche.Involution
