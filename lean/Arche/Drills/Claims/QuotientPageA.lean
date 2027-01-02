import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Certificates for the first claims on the page of `lin.spaces.quotient`. -/

set_option autoImplicit false

open Module Polynomial

namespace Arche.Drills.Claims.QuotientPageA

universe u v

/-- The subspace of the exchanges: a loaf for `4` apples, a cheese for `3` loaves. -/
def exchanges : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ {![4, -1, 0], ![0, 3, -1]}

/-- The price in apples: `p (x, y, z) = x + 4y + 12z`. -/
def price : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v 0 + 4 * v 1 + 12 * v 2
  map_add' v w := by simp only [Pi.add_apply]; ring
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- The formula for the price. -/
theorem price_apply (v : Fin 3 → ℝ) : price v = v 0 + 4 * v 1 + 12 * v 2 := rfl

/-- The exchanges are the baskets with the price `0`. -/
theorem exchanges_eq : exchanges = LinearMap.ker price := by
  ext v
  rw [exchanges, Submodule.mem_span_pair, LinearMap.mem_ker, price_apply]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp
    ring
  · intro h
    refine ⟨-(v 1 + 3 * v 2), -v 2, ?_⟩
    ext i
    fin_cases i
    · simp; linarith
    · simp; ring
    · simp

/-- The price reaches every number. -/
theorem price_surjective : Function.Surjective price := fun r =>
  ⟨![r, 0, 0], by simp [price_apply]⟩

/-- `lin.spaces.quotient#market`: the exchanges are the kernel of the price, which is onto, and the
quotient has dimension `1`; every basket `b` outside `W` is a coin; the linear maps that are `0` on
`W` are the multiples of the price; a cheese is worth `12` apples or `3` loaves; and with the
further exchange `(10, 0, -1)` everything is worth nothing. -/
theorem market :
    exchanges = LinearMap.ker price ∧ Function.Surjective price ∧
    finrank ℝ ((Fin 3 → ℝ) ⧸ exchanges) = 1 ∧
    (∀ b, b ∉ exchanges → ∀ v, ∃! t : ℝ, v - t • b ∈ exchanges) ∧
    (∀ q : (Fin 3 → ℝ) →ₗ[ℝ] ℝ, (∀ w ∈ exchanges, q w = 0) ↔ ∃ c : ℝ, q = c • price) ∧
    (∀ t : ℝ, ![0, 0, 1] - t • ![1, 0, 0] ∈ exchanges ↔ t = 12) ∧
    (∀ t : ℝ, ![0, 0, 1] - t • ![0, 1, 0] ∈ exchanges ↔ t = 3) ∧
    ![2, 0, 0] ∈ exchanges ⊔ Submodule.span ℝ {![10, 0, -1]} ∧
    exchanges ⊔ Submodule.span ℝ {![10, 0, -1]} = ⊤ ∧
    Nat.card ((Fin 3 → ℝ) ⧸ (exchanges ⊔ Submodule.span ℝ {![10, 0, -1]})) = 1 := by
  have mem : ∀ v, v ∈ exchanges ↔ price v = 0 := fun v => by
    rw [exchanges_eq, LinearMap.mem_ker]
  have top : exchanges ⊔ Submodule.span ℝ {![10, 0, -1]} = ⊤ := by
    refine eq_top_iff.2 fun v _ => Submodule.mem_sup.2
      ⟨v - (-(price v) / 2) • ![10, 0, -1], ?_, (-(price v) / 2) • ![10, 0, -1],
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
    rw [mem, map_sub, map_smul]
    have : price ![10, 0, -1] = -2 := by simp [price_apply]; norm_num
    rw [this, smul_eq_mul]
    ring
  refine ⟨exchanges_eq, price_surjective, ?_, fun b hb v => ?_, fun q => ⟨fun h => ?_, ?_⟩,
    fun t => ?_, fun t => ?_, top ▸ Submodule.mem_top, top, ?_⟩
  · rw [exchanges_eq, (price.quotKerEquivOfSurjective price_surjective).finrank_eq, finrank_self]
  · rw [mem] at hb
    have key : ∀ t : ℝ, v - t • b ∈ exchanges ↔ t = price v / price b := fun t => by
      rw [mem, map_sub, map_smul, smul_eq_mul, sub_eq_zero, eq_div_iff hb, eq_comm]
    exact ⟨_, (key _).2 rfl, fun t ht => (key t).1 ht⟩
  · refine ⟨q ![1, 0, 0], LinearMap.ext fun v => ?_⟩
    have h1 := h (v - price v • ![1, 0, 0]) (by
      rw [mem, map_sub, map_smul]; simp [price_apply])
    rw [map_sub, map_smul, sub_eq_zero] at h1
    rw [h1, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  · rintro ⟨c, rfl⟩ w hw
    rw [LinearMap.smul_apply, (mem w).1 hw, smul_zero]
  · rw [mem, map_sub, map_smul]
    simp only [price_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · rw [mem, map_sub, map_smul]
    simp only [price_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]
    constructor <;> intro h <;> linarith
  · rw [top]
    exact Nat.card_unique

/-- An equivalence relation on a vector space that sums and multiples respect. -/
structure Respected (K : Type u) {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (r : V → V → Prop) : Prop where
  /-- It is an equivalence relation. -/
  equiv : Equivalence r
  /-- Sums respect it. -/
  add : ∀ {a a' b b' : V}, r a a' → r b b' → r (a + b) (a' + b')
  /-- Multiples respect it. -/
  smul : ∀ (c : K) {a a' : V}, r a a' → r (c • a) (c • a')

/-- `lin.spaces.quotient#no-other-way`: for an equivalence relation that sums and multiples respect,
the vectors equivalent to `0` are a subspace, and two vectors are equivalent exactly when their
difference lies in it; and two such relations with the same vectors equivalent to `0` are equal. -/
theorem no_other_way {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] :
    (∀ r : V → V → Prop, Respected K r →
      ∃ W : Submodule K V, (W : Set V) = {w | r w 0} ∧ ∀ a b, r a b ↔ a - b ∈ W) ∧
    (∀ r s : V → V → Prop, Respected K r → Respected K s →
      {w | r w 0} = {w | s w 0} → r = s) := by
  have key : ∀ r : V → V → Prop, Respected K r → ∀ a b, r a b ↔ r (a - b) 0 := fun r h a b => by
    constructor
    · intro e
      simpa [sub_eq_add_neg] using h.add e (h.equiv.refl (-b))
    · intro e
      simpa using h.add e (h.equiv.refl b)
  refine ⟨fun r h => ⟨
    { carrier := {w | r w 0}
      add_mem' := fun ha hb => ?_
      zero_mem' := h.equiv.refl 0
      smul_mem' := fun c _ ha => ?_ }, rfl, key r h⟩, fun r s hr hs e => ?_⟩
  · simpa using h.add ha hb
  · simpa using h.smul c ha
  · funext a b
    rw [key r hr, key s hs]
    exact propext (Set.ext_iff.1 e (a - b))

/-- The value and the slope of a real polynomial at the place `1`. -/
noncomputable def tangent : ℝ[X] →ₗ[ℝ] ℝ × ℝ :=
  (Polynomial.leval 1).prod ((Polynomial.leval 1).comp derivative)

/-- The formula for the tangent. -/
theorem tangent_apply (p : ℝ[X]) : tangent p = (p.eval 1, (derivative p).eval 1) := rfl

/-- The tangent is `0` exactly for the multiples of `(x - 1)²`. -/
theorem tangent_eq_zero (p : ℝ[X]) : tangent p = 0 ↔ (X - C 1) ^ 2 ∣ p := by
  rw [tangent_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h
    have hq : q.eval 1 = 0 := by simpa [derivative_mul] using h'
    obtain ⟨s, rfl⟩ := dvd_iff_isRoot.2 hq
    exact ⟨s, by ring⟩
  · rintro ⟨q, rfl⟩
    simp [derivative_mul, derivative_pow]

/-- `lin.spaces.quotient#table`: the five rows of the table. In the first four rows the map is given
by its formula, with its kernel and its image, and the quotient by the kernel is a copy of the
image. -/
theorem table :
    (∀ (K : Type u) [Field K], ∃ T : K × K →ₗ[K] K, (∀ x y, T (x, y) = y) ∧
      Function.Surjective T ∧ (∀ v, v ∈ LinearMap.ker T ↔ v.2 = 0) ∧
      Nonempty (((K × K) ⧸ LinearMap.ker T) ≃ₗ[K] LinearMap.range T)) ∧
    (∃ T : ℝ[X] →ₗ[ℝ] ℝ × ℝ, (∀ p, T p = (p.eval 1, (derivative p).eval 1)) ∧
      Function.Surjective T ∧ (∀ p, p ∈ LinearMap.ker T ↔ (X - C 1) ^ 2 ∣ p) ∧
      Nonempty ((ℝ[X] ⧸ LinearMap.ker T) ≃ₗ[ℝ] LinearMap.range T)) ∧
    (∃ T : (ℝ → ℝ) →ₗ[ℝ] (Set.Icc (0 : ℝ) 1 → ℝ), (∀ f x, T f x = f x) ∧
      Function.Surjective T ∧
      (∀ f, f ∈ LinearMap.ker T ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0) ∧
      Nonempty (((ℝ → ℝ) ⧸ LinearMap.ker T) ≃ₗ[ℝ] LinearMap.range T)) ∧
    (∀ n : ℕ, ∃ T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ A, T A = A - A.transpose) ∧ (∀ A, A ∈ LinearMap.ker T ↔ A.transpose = A) ∧
      (∀ B, B ∈ LinearMap.range T ↔ B.transpose = -B) ∧
      Nonempty ((Matrix (Fin n) (Fin n) ℝ ⧸ LinearMap.ker T) ≃ₗ[ℝ] LinearMap.range T)) ∧
    (∃ W : Submodule ℝ (ℕ → ℝ), ∀ a, a ∈ W ↔ ∃ N, ∀ n, N ≤ n → a n = 0) := by
  refine ⟨fun K _ => ⟨LinearMap.snd K K K, fun _ _ => rfl, fun y => ⟨(0, y), rfl⟩, fun _ => Iff.rfl,
    ⟨LinearMap.quotKerEquivRange _⟩⟩, ⟨tangent, tangent_apply, fun y => ?_, tangent_eq_zero,
    ⟨LinearMap.quotKerEquivRange _⟩⟩, ?_, fun n => ?_, ?_⟩
  · refine ⟨C y.1 + C y.2 * (X - C 1), ?_⟩
    rw [tangent_apply]
    simp
  · refine ⟨LinearMap.funLeft ℝ ℝ Subtype.val, fun _ _ => rfl,
      LinearMap.funLeft_surjective_of_injective ℝ ℝ _ Subtype.val_injective, fun f => ?_,
      ⟨LinearMap.quotKerEquivRange _⟩⟩
    rw [LinearMap.mem_ker, funext_iff, Subtype.forall]
    rfl
  · let T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.id - (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap
    have hT : ∀ A, T A = A - A.transpose := fun _ => rfl
    refine ⟨T, hT, fun A => ?_, fun B => ⟨?_, fun h => ⟨(1 / 2 : ℝ) • B, ?_⟩⟩,
      ⟨LinearMap.quotKerEquivRange _⟩⟩
    · rw [LinearMap.mem_ker, hT, sub_eq_zero, eq_comm]
    · rintro ⟨A, rfl⟩
      simp [hT]
    · rw [hT, Matrix.transpose_smul, h, smul_neg, sub_neg_eq_add, ← add_smul]
      norm_num
  · refine ⟨
      { carrier := {a | ∃ N, ∀ n, N ≤ n → a n = 0}
        add_mem' := ?_
        zero_mem' := ⟨0, fun _ _ => rfl⟩
        smul_mem' := ?_ }, fun _ => Iff.rfl⟩
    · rintro a b ⟨N, hN⟩ ⟨M, hM⟩
      exact ⟨max N M, fun n hn => by
        simp [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · rintro c a ⟨N, hN⟩
      exact ⟨N, fun n hn => by simp [hN n hn]⟩

end Arche.Drills.Claims.QuotientPageA
