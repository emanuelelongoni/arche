import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Lessons.First.G1Infinity.Convex

open scoped LinearAlgebra.Projectivization
open Projectivization

/-!
`x.geo.infinity.convex.solution`: a projective map keeps the segments of a convex set of which no
point is sent to infinity.

An affine space `X` over `K` with the direction `V` is Mathlib's `AddTorsor V X`. After the choice
of an origin `O` its completion is `ℙ K (K × V)`, and the point `P` of `X` is the point
`K (1, P - O)` of the completion. The points at infinity are the points `K (0, v)`. The field `K` is
any linearly ordered field.
-/

section Definitions
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

variable (K) in
/-- The vector `ι(P) = (1, P - O)` of `K × V`. -/
def lift (O P : X) : K × V := (1, P -ᵥ O)

omit [Module K V] in
theorem lift_ne_zero (O P : X) : lift K O P ≠ 0 := fun h =>
  one_ne_zero (α := K) (congrArg Prod.fst h)

variable (K) in
/-- The point `K (1, P - O)` of the completion that belongs to the point `P` of `X`. -/
def hat (O P : X) : ℙ K (K × V) := mk K (lift K O P) (lift_ne_zero O P)

/-- The hyperplane at infinity: the points `K (0, v)` with `v ≠ 0`. -/
def infinity (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : Set (ℙ K (K × V)) :=
  {p | ∃ (v : V) (h : ((0 : K), v) ≠ 0), p = mk K ((0 : K), v) h}

variable (K) in
/-- The segment `[P, Q]`: the points `(1 - t) P + t Q = P + t (Q - P)` with `0 ≤ t ≤ 1`. -/
def segment [LinearOrder K] (P Q : X) : Set X :=
  {R | ∃ t : K, 0 ≤ t ∧ t ≤ 1 ∧ R = (t • (Q -ᵥ P)) +ᵥ P}

variable (K) in
/-- A set is convex if it contains the segment between any two of its points. -/
def IsConvex [LinearOrder K] (C : Set X) : Prop := ∀ P ∈ C, ∀ Q ∈ C, segment K P Q ⊆ C

/-- A vector `(a, v)` with `a ≠ 0` gives the point `O + a⁻¹ v`. -/
theorem mk_eq_hat (O : X) {x : K × V} (hx : x ≠ 0) (h : x.1 ≠ 0) :
    mk K x hx = hat K O ((x.1⁻¹ • x.2) +ᵥ O) := by
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨x.1, ?_⟩
  ext
  · simp [lift]
  · simp [lift, smul_smul, h]

theorem mk_mem_infinity {x : K × V} (hx : x ≠ 0) : mk K x hx ∈ infinity K V ↔ x.1 = 0 := by
  constructor
  · rintro ⟨v, h, e⟩
    obtain ⟨a, rfl⟩ := (mk_eq_mk_iff' K _ _ _ _).1 e
    simp
  · intro h
    obtain ⟨a, v⟩ := x
    obtain rfl : a = 0 := h
    exact ⟨v, hx, rfl⟩

theorem hat_injective (O : X) : Function.Injective (hat K O : X → ℙ K (K × V)) := by
  intro P Q h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' K _ _ _ _).1 h
  have h1 : a = 1 := by simpa [lift] using congrArg Prod.fst ha
  have h2 : a • (Q -ᵥ O) = P -ᵥ O := congrArg Prod.snd ha
  rw [h1, one_smul] at h2
  exact (vsub_left_cancel h2).symm

/-- `(1, R - O)` is the average of `(1, P - O)` and `(1, Q - O)` with the same weights. -/
theorem lift_average (O P Q : X) (t : K) :
    lift K O ((t • (Q -ᵥ P)) +ᵥ P) = (1 - t) • lift K O P + t • lift K O Q := by
  ext
  · simp [lift]
  · simp only [lift, Prod.snd_add, Prod.smul_snd, vadd_vsub_assoc]
    rw [← vsub_sub_vsub_cancel_right Q P O]
    module

end Definitions

section PartA
variable {K V V' X Y : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup V'] [Module K V'] [AddTorsor V' Y]

/-- The height `l(P)` of `T(1, P - O)`. -/
def height (T : (K × V) ≃ₗ[K] (K × V')) (O P : X) : K := (T (lift K O P)).1

/-- The second component `m(P)` of `T(1, P - O)`. -/
def second (T : (K × V) ≃ₗ[K] (K × V')) (O P : X) : V' := (T (lift K O P)).2

/-- The projective map `ℙ(T)` of the completions. -/
def projMap (T : (K × V) ≃ₗ[K] (K × V')) : ℙ K (K × V) → ℙ K (K × V') :=
  Projectivization.map T.toLinearMap T.injective

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem height_average (T : (K × V) ≃ₗ[K] (K × V')) (O P Q : X) (t : K) :
    height T O ((t • (Q -ᵥ P)) +ᵥ P) = (1 - t) * height T O P + t * height T O Q := by
  simp [height, lift_average]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem second_average (T : (K × V) ≃ₗ[K] (K × V')) (O P Q : X) (t : K) :
    second T O ((t • (Q -ᵥ P)) +ᵥ P) = (1 - t) • second T O P + t • second T O Q := by
  simp [second, lift_average]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A point is sent to infinity exactly if its height is 0. -/
theorem sent_to_infinity (T : (K × V) ≃ₗ[K] (K × V')) (O P : X) :
    projMap T (hat K O P) ∈ infinity K V' ↔ height T O P = 0 :=
  mk_mem_infinity _

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The point `f(P)` is `O' + m(P) / l(P)`. -/
theorem image_point (T : (K × V) ≃ₗ[K] (K × V')) (O P : X) (O' : Y) (h : height T O P ≠ 0) :
    projMap T (hat K O P) = hat K O' (((height T O P)⁻¹ • second T O P) +ᵥ O') :=
  mk_eq_hat O' _ h

/-- `geo.between.crossing` (b): if `l` has values of different signs at `P` and `Q`, then `[P, Q]`
contains a zero of `l`. -/
theorem crossing (T : (K × V) ≃ₗ[K] (K × V')) (O P Q : X) (hP : height T O P < 0)
    (hQ : 0 < height T O Q) : ∃ R ∈ segment K P Q, height T O R = 0 := by
  have h : 0 < height T O Q - height T O P := by linarith
  refine ⟨_, ⟨-height T O P / (height T O Q - height T O P), ?_, ?_, rfl⟩, ?_⟩
  · exact div_nonneg (by linarith) h.le
  · rw [div_le_one h]
    linarith
  · rw [height_average]
    field_simp
    ring

/-- Step 1. The heights `l(P)` with `P` in `C` all have the same sign. -/
theorem step1 (T : (K × V) ≃ₗ[K] (K × V')) (O : X) {C : Set X} (hC : IsConvex K C)
    (hinf : ∀ P ∈ C, projMap T (hat K O P) ∉ infinity K V') :
    (∀ P ∈ C, 0 < height T O P) ∨ ∀ P ∈ C, height T O P < 0 := by
  have h0 : ∀ P ∈ C, height T O P ≠ 0 := fun P hP h =>
    hinf P hP ((sent_to_infinity T O P).2 h)
  by_contra! h
  obtain ⟨⟨P, hP, hP1⟩, Q, hQ, hQ1⟩ := h
  obtain ⟨R, hR, hR0⟩ := crossing T O P Q (lt_of_le_of_ne hP1 (h0 P hP))
    (lt_of_le_of_ne hQ1 (h0 Q hQ).symm)
  exact h0 R (hC P hP Q hQ hR) hR0

/-- For `a`, `b` of the same sign and `0 ≤ t ≤ 1` the weight `t b / ((1 - t) a + t b)` has a
denominator different from 0 and lies between 0 and 1. -/
theorem weight {a b t : K} (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * a + t * b ≠ 0 ∧ 0 ≤ t * b / ((1 - t) * a + t * b) ∧
      t * b / ((1 - t) * a + t * b) ≤ 1 := by
  have h2 : 0 ≤ 1 - t := by linarith
  -- one of the weights is positive
  have h3 : 0 < t ∨ 0 < 1 - t := by
    rcases h0.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h4 := mul_nonneg h2 ha.le
    have h5 := mul_nonneg h0 hb.le
    have h6 : 0 < (1 - t) * a + t * b := by
      rcases h3 with h | h
      · linarith [mul_pos h hb]
      · linarith [mul_pos h ha]
    exact ⟨h6.ne', div_nonneg h5 h6.le, (div_le_one h6).2 (by linarith)⟩
  · have h4 := mul_nonpos_of_nonneg_of_nonpos h2 ha.le
    have h5 := mul_nonpos_of_nonneg_of_nonpos h0 hb.le
    have h6 : (1 - t) * a + t * b < 0 := by
      rcases h3 with h | h
      · linarith [mul_neg_of_pos_of_neg h hb]
      · linarith [mul_neg_of_pos_of_neg h ha]
    exact ⟨h6.ne, div_nonneg_of_nonpos h5 h6.le, (div_le_one_of_neg h6).2 (by linarith)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Step 2, the formula: `f((1 - t) P + t Q) = (1 - s) f(P) + s f(Q)` with
`s = t l(Q) / ((1 - t) l(P) + t l(Q))`. -/
theorem step2 (T : (K × V) ≃ₗ[K] (K × V')) (O P Q : X) (P' Q' O' : Y) (t : K)
    (hP : height T O P ≠ 0) (hQ : height T O Q ≠ 0)
    (hR : (1 - t) * height T O P + t * height T O Q ≠ 0)
    (hP' : projMap T (hat K O P) = hat K O' P') (hQ' : projMap T (hat K O Q) = hat K O' Q') :
    projMap T (hat K O ((t • (Q -ᵥ P)) +ᵥ P)) = hat K O'
      (((t * height T O Q / ((1 - t) * height T O P + t * height T O Q)) • (Q' -ᵥ P')) +ᵥ P') := by
  have eP : P' = ((height T O P)⁻¹ • second T O P) +ᵥ O' :=
    hat_injective O' (hP'.symm.trans (image_point T O P O' hP))
  have eQ : Q' = ((height T O Q)⁻¹ • second T O Q) +ᵥ O' :=
    hat_injective O' (hQ'.symm.trans (image_point T O Q O' hQ))
  rw [image_point T O _ O' (by rwa [height_average]), height_average, second_average, eP, eQ,
    vadd_vsub_vadd_cancel_right, vadd_vadd]
  congr 2
  match_scalars
  · field_simp
    ring
  · field_simp

/-- Part (a) for one segment: `f([P, Q]) = [f(P), f(Q)]`. -/
theorem image_segment (T : (K × V) ≃ₗ[K] (K × V')) (O : X) (O' : Y) {C : Set X}
    (hC : IsConvex K C) (hinf : ∀ P ∈ C, projMap T (hat K O P) ∉ infinity K V') {P Q : X}
    (hP : P ∈ C) (hQ : Q ∈ C) {P' Q' : Y} (hP' : projMap T (hat K O P) = hat K O' P')
    (hQ' : projMap T (hat K O Q) = hat K O' Q') :
    projMap T '' (hat K O '' segment K P Q) = hat K O' '' segment K P' Q' := by
  set a := height T O P with ha
  set b := height T O Q with hb
  have hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) :=
    (step1 T O hC hinf).imp (fun h => ⟨h P hP, h Q hQ⟩) fun h => ⟨h P hP, h Q hQ⟩
  have ha0 : a ≠ 0 := hab.elim (fun h => h.1.ne') fun h => h.1.ne
  have hb0 : b ≠ 0 := hab.elim (fun h => h.2.ne') fun h => h.2.ne
  ext p
  constructor
  · -- Step 2
    rintro ⟨_, ⟨_, ⟨t, h0, h1, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h2, h3, h4⟩ := weight hab h0 h1
    exact ⟨_, ⟨_, h3, h4, rfl⟩, (step2 T O P Q P' Q' O' t ha0 hb0 h2 hP' hQ').symm⟩
  · -- Step 3: solve for `t`
    rintro ⟨_, ⟨s, h0, h1, rfl⟩, rfl⟩
    obtain ⟨h2, h3, h4⟩ := weight (a := b) (b := a) (hab.imp And.symm And.symm) h0 h1
    set t := s * a / ((1 - s) * b + s * a) with ht
    obtain ⟨h5, -, -⟩ := weight hab h3 h4
    refine ⟨_, ⟨_, ⟨t, h3, h4, rfl⟩, rfl⟩, ?_⟩
    rw [step2 T O P Q P' Q' O' t ha0 hb0 h5 hP' hQ']
    have h6 : (1 - t) * a + t * b = a * b / ((1 - s) * b + s * a) := by
      rw [ht]
      field_simp
      ring
    have h7 : t * b / ((1 - t) * a + t * b) = s := by
      rw [h6, ht]
      field_simp
    rw [← ha, ← hb, h7]

/-- Part (a) of `x.geo.infinity.convex`. The set `f(C)` consists of points of `Y`, the segments of
`C` go to segments, and `f(C)` is convex. -/
theorem part_a (T : (K × V) ≃ₗ[K] (K × V')) (O : X) (O' : Y) {C : Set X}
    (hC : IsConvex K C) (hinf : ∀ P ∈ C, projMap T (hat K O P) ∉ infinity K V') :
    ∃ φ : X → Y, (∀ P ∈ C, projMap T (hat K O P) = hat K O' (φ P)) ∧
      (∀ P ∈ C, ∀ Q ∈ C, φ '' segment K P Q = segment K (φ P) (φ Q)) ∧ IsConvex K (φ '' C) := by
  let φ : X → Y := fun P => ((height T O P)⁻¹ • second T O P) +ᵥ O'
  have h1 : ∀ P ∈ C, projMap T (hat K O P) = hat K O' (φ P) := fun P hP =>
    image_point T O P O' fun h => hinf P hP ((sent_to_infinity T O P).2 h)
  have h2 : ∀ P ∈ C, ∀ Q ∈ C, φ '' segment K P Q = segment K (φ P) (φ Q) := by
    intro P hP Q hQ
    apply (hat_injective (K := K) O').image_injective
    rw [← image_segment T O O' hC hinf hP hQ (h1 P hP) (h1 Q hQ), Set.image_image, Set.image_image]
    exact Set.image_congr fun R hR => (h1 R (hC P hP Q hQ hR)).symm
  refine ⟨φ, h1, h2, ?_⟩
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  rw [← h2 P hP Q hQ]
  exact Set.image_mono (hC P hP Q hQ)

end PartA

section PartB
variable (K : Type*) [Field K]

/-- The linear bijection `(t, x) ↦ (x, t)`, which gives the map `x ↦ 1 / x` of the line. -/
def swap : (K × K) ≃ₗ[K] (K × K) := LinearEquiv.prodComm K K K

/-- The map sends the point `x ≠ 0` to `1 / x`. -/
theorem swap_point {x : K} (hx : x ≠ 0) :
    projMap (swap K) (hat K (0 : K) x) = hat K (0 : K) x⁻¹ := by
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨x, ?_⟩
  ext <;> simp [lift, swap, hx]

/-- The map sends the point `0` to infinity. -/
theorem swap_zero : projMap (swap K) (hat K (0 : K) (0 : K)) ∈ infinity K K := by
  refine (mk_mem_infinity _).2 ?_
  simp [lift, swap]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem mem_segment (x : K) : x ∈ segment K (-1 : K) 1 ↔ -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · rintro ⟨t, h0, h1, rfl⟩
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    constructor <;> linarith
  · rintro ⟨h0, h1⟩
    refine ⟨(x + 1) / 2, by linarith, by linarith, ?_⟩
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring

/-- Part (b), Step 4: the map `x ↦ 1 / x` of the line over any ordered field. It fixes `-1` and `1`
and sends `0` to infinity. The point `1/2` lies in `[-1, 1]`, and its image `2` does not. The points
of `[-1, 1]` without `0` go to the points `y` with `y ≤ -1` or `y ≥ 1`. -/
theorem part_b :
    projMap (swap K) (hat K (0 : K) (-1 : K)) = hat K (0 : K) (-1 : K) ∧
      projMap (swap K) (hat K (0 : K) (1 : K)) = hat K (0 : K) (1 : K) ∧
      projMap (swap K) (hat K (0 : K) (0 : K)) ∈ infinity K K ∧
      ((1 / 2 : K) ∈ segment K (-1 : K) 1 ∧
        projMap (swap K) (hat K (0 : K) (1 / 2 : K)) = hat K (0 : K) (2 : K) ∧
        (2 : K) ∉ segment K (-1 : K) 1) ∧
      projMap (swap K) '' (hat K (0 : K) '' (segment K (-1 : K) 1 \ {0})) =
        hat K (0 : K) '' {y : K | y ≤ -1 ∨ 1 ≤ y} := by
  refine ⟨?_, ?_, swap_zero K, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [swap_point K (by norm_num), inv_neg, inv_one]
  · rw [swap_point K one_ne_zero, inv_one]
  · rw [mem_segment]
    constructor <;> linarith [one_half_pos (α := K), one_half_lt_one (α := K)]
  · rw [swap_point K (by norm_num), one_div, inv_inv]
  · rw [mem_segment]
    intro h
    linarith [h.2, one_lt_two (α := K)]
  · -- `y = 1 / x` has `|y| ≥ 1` exactly if `|x| ≤ 1`
    have key : ∀ x : K, x ≠ 0 → (x ∈ segment K (-1 : K) 1 ↔ x⁻¹ ≤ -1 ∨ 1 ≤ x⁻¹) := by
      intro x hx
      rw [mem_segment, ← abs_le, ← le_abs', abs_inv, one_le_inv₀ (abs_pos.2 hx)]
    ext p
    constructor
    · rintro ⟨_, ⟨x, ⟨hx, hx0⟩, rfl⟩, rfl⟩
      exact ⟨x⁻¹, (key x hx0).1 hx, (swap_point K hx0).symm⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        rcases hy with h | h <;> linarith [one_pos (α := K)]
      have h1 := inv_ne_zero hy0
      refine ⟨_, ⟨y⁻¹, ⟨(key _ h1).2 (by rwa [inv_inv]), h1⟩, rfl⟩, ?_⟩
      rw [swap_point K h1, inv_inv]

end PartB

/-- `x.geo.infinity.convex`, both parts, by the route of `x.geo.infinity.convex.solution`. The
origins `O`, `O'` and the linear bijection `T` are arbitrary, so `f = ℙ(T)` is any projective map of
the completions. The map `φ` is `f` read as a map to `Y`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    -- (a)
    (∀ {V V' X Y : Type*} [AddCommGroup V] [Module K V] [AddTorsor V X] [AddCommGroup V']
      [Module K V'] [AddTorsor V' Y] (T : (K × V) ≃ₗ[K] (K × V')) (O : X) (O' : Y) (C : Set X),
      IsConvex K C → (∀ P ∈ C, projMap T (hat K O P) ∉ infinity K V') →
      ∃ φ : X → Y, (∀ P ∈ C, projMap T (hat K O P) = hat K O' (φ P)) ∧
        (∀ P ∈ C, ∀ Q ∈ C, φ '' segment K P Q = segment K (φ P) (φ Q)) ∧
        IsConvex K (φ '' C)) ∧
    -- (b) a map of the completed line, two points `P`, `Q` that are not sent to infinity, their
    -- images `P'`, `Q'`, and a point of `[P, Q]` whose image is a point outside `[P', Q']`
    ∃ (T : (K × K) ≃ₗ[K] (K × K)) (P Q R P' Q' R' : K),
      projMap T (hat K (0 : K) P) = hat K (0 : K) P' ∧
      projMap T (hat K (0 : K) Q) = hat K (0 : K) Q' ∧ R ∈ segment K P Q ∧
      projMap T (hat K (0 : K) R) = hat K (0 : K) R' ∧ R' ∉ segment K P' Q' := by
  refine ⟨fun T O O' C hC hinf => part_a T O O' hC hinf, swap K, -1, 1, 1 / 2, -1, 1, 2, ?_⟩
  obtain ⟨h1, h2, -, ⟨h3, h4, h5⟩, -⟩ := part_b K
  exact ⟨h1, h2, h3, h4, h5⟩

end Arche.Lessons.First.G1Infinity.Convex
