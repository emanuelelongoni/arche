import Mathlib

set_option autoImplicit false

namespace Arche.Drills.Items.QuotientPage

/-!
Certificates for the drills of `library/drills/lin.spaces.quotient.yaml`.

The quotient space is Mathlib's `V ⧸ W`, and `W.mkQ v` is the coset of `v`. Coordinates are counted
from `0`.
-/

open Module LinearMap Submodule

/-! ### The market -/

/-- What exchanging can add to a basket (apples, loaves, cheeses): the span of `(4, -1, 0)`, a loaf
given for `4` apples, and `(0, 3, -1)`, a cheese given for `3` loaves. -/
def trades : Submodule ℝ (Fin 3 → ℝ) := span ℝ {![4, -1, 0], ![0, 3, -1]}

/-- The basket `v` can be exchanged for the basket `w`. -/
def Exchangeable (v w : Fin 3 → ℝ) : Prop := w - v ∈ trades

/-- The worth of a basket in apples. -/
def apples (v : Fin 3 → ℝ) : ℝ := v 0 + 4 * v 1 + 12 * v 2

/-- The baskets that are worth `0` apples are those that exchanging can add. -/
theorem mem_trades (v : Fin 3 → ℝ) : v ∈ trades ↔ apples v = 0 := by
  rw [trades, mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    simp [apples]
    ring
  · intro h
    refine ⟨-(v 1 + 3 * v 2), -v 2, ?_⟩
    unfold apples at h
    ext i
    fin_cases i
    · simp; linarith
    · simp; ring
    · simp

/-- Two baskets can be exchanged exactly when they are worth the same number of apples. -/
theorem exchangeable_iff (v w : Fin 3 → ℝ) : Exchangeable v w ↔ apples v = apples w := by
  rw [Exchangeable, mem_trades]
  simp only [apples, Pi.sub_apply]
  constructor <;> intro h <;> linarith

/-- Drill `lin.spaces.quotient/same-worth`. The first, second and fourth basket can be exchanged for one
cheese, the third cannot. Two baskets can be exchanged exactly when they have the same worth in apples;
a cheese is worth `12`, and the four baskets `12`, `12`, `7` and `12`. -/
theorem same_worth :
    (Exchangeable ![12, 0, 0] ![0, 0, 1] ∧ Exchangeable ![4, 2, 0] ![0, 0, 1] ∧
      ¬ Exchangeable ![3, 1, 0] ![0, 0, 1] ∧ Exchangeable ![-12, 3, 1] ![0, 0, 1]) ∧
    (∀ v w, Exchangeable v w ↔ apples v = apples w) ∧
    apples ![0, 0, 1] = 12 ∧ apples ![12, 0, 0] = 12 ∧ apples ![4, 2, 0] = 12 ∧
    apples ![3, 1, 0] = 7 ∧ apples ![-12, 3, 1] = 12 := by
  refine ⟨?_, exchangeable_iff, ?_⟩
  · simp only [exchangeable_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [apples]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [apples]

/-- The basket `b` can serve as a coin: every basket can be exchanged for exactly one multiple of `b`. -/
def IsCoin (b : Fin 3 → ℝ) : Prop := ∀ v, ∃! t : ℝ, Exchangeable v (t • b)

/-- A basket is a coin exactly when it is not worth `0`. -/
theorem isCoin_iff (b : Fin 3 → ℝ) : IsCoin b ↔ apples b ≠ 0 := by
  have hs (t : ℝ) : apples (t • b) = t * apples b := by simp [apples]; ring
  simp only [IsCoin, exchangeable_iff, hs]
  constructor
  · intro h h0
    obtain ⟨t, ht, -⟩ := h ![1, 0, 0]
    simp only [h0, mul_zero] at ht
    simp [apples] at ht
  · intro h v
    refine ⟨apples v / apples b, by field_simp, fun t ht => ?_⟩
    simp only at ht
    rw [ht]
    field_simp

/-- Drill `lin.spaces.quotient/which-coin`. The first two baskets are coins, the last two are not. A
basket is a coin exactly when it is not worth `0`; the four are worth `1`, `17`, `0` and `0` apples. The
third can be exchanged for nothing, and all its multiples are worth `0`. -/
theorem which_coin :
    (IsCoin ![1, 0, 0] ∧ IsCoin ![1, 1, 1] ∧ ¬ IsCoin ![4, -1, 0] ∧ ¬ IsCoin ![-8, -1, 1]) ∧
    (∀ b, IsCoin b ↔ apples b ≠ 0) ∧
    apples ![1, 0, 0] = 1 ∧ apples ![1, 1, 1] = 17 ∧ apples ![4, -1, 0] = 0 ∧
    apples ![-8, -1, 1] = 0 ∧
    Exchangeable ![4, -1, 0] 0 ∧ ∀ t : ℝ, apples (t • ![4, -1, 0]) = 0 := by
  refine ⟨?_, isCoin_iff, ?_⟩
  · simp only [isCoin_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [apples]
  simp only [exchangeable_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t => ?_⟩ <;> norm_num [apples]
  ring

/-! ### Classes in the plane -/

/-- The line `y = 0` in the plane with its usual distance. -/
def axis : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {p | p 1 = 0}
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp [hp, hq]
  zero_mem' := by simp
  smul_mem' c p hp := by
    simp only [Set.mem_ofPred_eq] at hp ⊢
    simp [hp]

/-- `f` depends only on the class of a point: points with the same second coordinate have one value. -/
def Descends (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop := ∀ p q, p 1 = q 1 → f p = f q

/-- The distance of a point from the line `y = 0` is `|y|`. -/
theorem infDist_axis (p : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist p (axis : Set (EuclideanSpace ℝ (Fin 2))) = |p 1| := by
  apply le_antisymm
  · have h : (!₂[p 0, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        (axis : Set (EuclideanSpace ℝ (Fin 2))) := by
      change (!₂[p 0, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0
      simp
    refine (Metric.infDist_le_dist_of_mem h).trans (le_of_eq ?_)
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq_eq_abs]
  · refine (Metric.le_infDist ⟨0, axis.zero_mem⟩).2 fun q hq => ?_
    have hq' : q 1 = 0 := hq
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    apply Real.le_sqrt_of_sq_le
    simp only [Real.dist_eq, hq', sub_zero, sq_abs]
    nlinarith [sq_nonneg (p 0 - q 0)]

/-- Drill `lin.spaces.quotient/which-descend`. `y ^ 2` and the distance from the line `y = 0` depend only
on the class, `x + y` and the distance from `(0, 0)` do not: the points `(0, 1)` and `(1, 1)` count as
one, with the sums `1` and `2` and different distances. Two points count as one exactly when their
cosets of the line are equal. What descends is what can be calculated from `y` alone, and `y ^ 2` is not
linear. -/
theorem which_descend :
    (Descends (fun p => p 1 ^ 2) ∧ ¬ Descends (fun p => p 0 + p 1) ∧
      Descends (fun p => Metric.infDist p (axis : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ¬ Descends (fun p => dist p 0)) ∧
    (∀ p q : EuclideanSpace ℝ (Fin 2), axis.mkQ p = axis.mkQ q ↔ p 1 = q 1) ∧
    (∀ f, Descends f ↔ ∃ g : ℝ → ℝ, ∀ p, f p = g (p 1)) ∧
    (¬ ∃ l : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, ∀ p, l p = p 1 ^ 2) ∧
    dist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 ∧
    dist (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) 0 = √2 := by
  have d1 : dist (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
    simp [EuclideanSpace.norm_eq]
  have d2 : dist (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) 0 = √2 := by
    simp [EuclideanSpace.norm_eq]; norm_num
  refine ⟨⟨fun p q h => by simp only [h], fun h => ?_, fun p q h => ?_, fun h => ?_⟩,
    fun p q => ?_, fun f => ⟨fun h => ⟨fun y => f !₂[0, y], fun p => h _ _ (by simp)⟩, ?_⟩, ?_,
    d1, d2⟩
  · have := h !₂[0, 1] !₂[1, 1] (by simp)
    norm_num at this
  · simp only [infDist_axis, h]
  · have := h !₂[0, 1] !₂[1, 1] (by simp)
    simp only [d1, d2] at this
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← this] at h2
    norm_num at h2
  · rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
    change (p - q) 1 = 0 ↔ _
    simp [sub_eq_zero]
  · rintro ⟨g, hg⟩ p q h
    rw [hg, hg, h]
  · rintro ⟨l, hl⟩
    have h1 := hl !₂[0, 1]
    have h2 := hl ((2 : ℝ) • !₂[0, 1])
    rw [map_smul, h1] at h2
    norm_num at h2

/-! ### Cosets -/

/-- Drill `lin.spaces.quotient/is-a-coset-a-subspace`, over any field and in any dimension. If `v` is not
in `W`, the coset `v + W` does not contain `0`, and it is not a subspace of `V`. It is the set of all
vectors that become one element of `V ⧸ W`. -/
theorem is_a_coset_a_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (v : V) (hv : v ∉ W) :
    (¬ ∃ U : Submodule K V, (U : Set V) = {x | ∃ w ∈ W, x = v + w}) ∧
    (0 : V) ∉ {x | ∃ w ∈ W, x = v + w} ∧
    {x | W.mkQ x = W.mkQ v} = {x | ∃ w ∈ W, x = v + w} := by
  have h0 : (0 : V) ∉ {x | ∃ w ∈ W, x = v + w} := by
    rintro ⟨w, hw, h⟩
    exact hv (eq_neg_of_add_eq_zero_left h.symm ▸ W.neg_mem hw)
  refine ⟨fun ⟨U, hU⟩ => h0 (hU ▸ U.zero_mem), h0, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, mkQ_apply, Submodule.Quotient.eq]
  constructor
  · intro h
    exact ⟨x - v, h, by abel⟩
  · rintro ⟨w, hw, rfl⟩
    simpa using hw

/-! ### Find the map -/

open Polynomial in
/-- The real polynomials of degree at most `5`, with `0`. -/
noncomputable abbrev Poly5 : Submodule ℝ ℝ[X] := degreeLT ℝ 6

open Polynomial in
/-- The multiples of `(x - 1) ^ 2` among them. -/
noncomputable def doubleRoot : Submodule ℝ Poly5 :=
  ((Ideal.span {((X : ℝ[X]) - 1) ^ 2}).restrictScalars ℝ).comap Poly5.subtype

open Polynomial in
/-- The value and the derivative at `1`. -/
noncomputable def tangentAt : Poly5 →ₗ[ℝ] ℝ × ℝ :=
  ((leval (1 : ℝ)).prod ((leval (1 : ℝ)).comp derivative)).comp Poly5.subtype

open Polynomial in
/-- What `Poly5` contains. -/
theorem mem_poly5 (p : ℝ[X]) : p ∈ Poly5 ↔ p.natDegree ≤ 5 := by
  rw [mem_degreeLT]
  by_cases h : p = 0
  · subst h
    simp only [degree_zero, natDegree_zero, zero_le, iff_true]
    exact WithBot.bot_lt_coe _
  · rw [← natDegree_lt_iff_degree_lt h]
    omega

open Polynomial in
/-- A polynomial is a multiple of `(x - 1) ^ 2` exactly when its value and its derivative at `1` are
`0`. -/
theorem sq_dvd_iff (p : ℝ[X]) :
    (X - 1) ^ 2 ∣ p ↔ p.eval 1 = 0 ∧ (derivative p).eval 1 = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [derivative_mul, derivative_pow]
  · rintro ⟨h, h'⟩
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 h
    have hq : q.eval 1 = 0 := by simpa [derivative_mul] using h'
    obtain ⟨r, rfl⟩ := dvd_iff_isRoot.2 hq
    exact ⟨r, by rw [C_1]; ring⟩

open Polynomial in
/-- Drill `lin.spaces.quotient/tangent`. In the space of the real polynomials of degree at most `5`, the
multiples of `(x - 1) ^ 2` have dimension `4`, and the quotient has dimension `2`. The polynomial
`a + b x` lies in the coset of `x ^ 3` exactly for `a = -2`, `b = 3`. The multiples are the products with
`q` of degree at most `3`; two polynomials are in the same coset exactly when they have the same value
and the same derivative at `1`, which for `x ^ 3` are `1` and `3`. -/
theorem tangent :
    finrank ℝ doubleRoot = 4 ∧ finrank ℝ (Poly5 ⧸ doubleRoot) = 2 ∧ finrank ℝ Poly5 = 6 ∧
    (∀ (c l : Poly5) (a b : ℝ), (c : ℝ[X]) = X ^ 3 → (l : ℝ[X]) = C a + C b * X →
      (doubleRoot.mkQ l = doubleRoot.mkQ c ↔ a = -2 ∧ b = 3)) ∧
    (∃ c l : Poly5, (c : ℝ[X]) = X ^ 3 ∧ (l : ℝ[X]) = C (-2) + C 3 * X) ∧
    (∀ p : ℝ[X], p ∈ Poly5 ↔ p.natDegree ≤ 5) ∧
    (∀ p : Poly5, p ∈ doubleRoot ↔ ∃ q : ℝ[X], q.natDegree ≤ 3 ∧ (p : ℝ[X]) = (X - 1) ^ 2 * q) ∧
    (∀ p q : Poly5, doubleRoot.mkQ p = doubleRoot.mkQ q ↔
      (p : ℝ[X]).eval 1 = (q : ℝ[X]).eval 1 ∧
      (derivative (p : ℝ[X])).eval 1 = (derivative (q : ℝ[X])).eval 1) ∧
    (X ^ 3 : ℝ[X]).eval 1 = 1 ∧ (derivative (X ^ 3 : ℝ[X])).eval 1 = 3 := by
  have hm (p : Poly5) : p ∈ doubleRoot ↔ (X - 1) ^ 2 ∣ (p : ℝ[X]) := by
    simp [doubleRoot, Ideal.mem_span_singleton]
  have hk : ker tangentAt = doubleRoot := by
    ext p
    rw [hm, sq_dvd_iff]
    simp [tangentAt, leval]
  have hl (a b : ℝ) : C a + C b * X ∈ Poly5 := by
    rw [mem_poly5]
    compute_degree!
  have hc : (X ^ 3 : ℝ[X]) ∈ Poly5 := by
    rw [mem_poly5]
    compute_degree!
  have hs : range tangentAt = ⊤ := by
    refine range_eq_top.2 fun ⟨a, b⟩ => ⟨⟨_, hl (a - b) b⟩, ?_⟩
    simp [tangentAt, leval]
  have hV : finrank ℝ Poly5 = 6 := by
    rw [(degreeLTEquiv ℝ 6).finrank_eq, finrank_fin_fun]
  have : Module.Finite ℝ Poly5 := Module.finite_of_finrank_pos (by omega)
  have hq : finrank ℝ (Poly5 ⧸ doubleRoot) = 2 := by
    rw [← hk, tangentAt.quotKerEquivRange.finrank_eq, hs, finrank_top]
    simp
  have hW : finrank ℝ doubleRoot = 4 := by
    have := finrank_quotient_add_finrank doubleRoot
    omega
  have hcos (p q : Poly5) : doubleRoot.mkQ p = doubleRoot.mkQ q ↔
      (p : ℝ[X]).eval 1 = (q : ℝ[X]).eval 1 ∧
      (derivative (p : ℝ[X])).eval 1 = (derivative (q : ℝ[X])).eval 1 := by
    rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, hm, sq_dvd_iff]
    simp [sub_eq_zero]
  refine ⟨hW, hq, hV, fun c l a b h h' => ?_, ⟨⟨_, hc⟩, ⟨_, hl (-2) 3⟩, rfl, rfl⟩, mem_poly5,
    fun p => ?_, hcos, by simp, by simp; norm_num⟩
  · rw [hcos, h, h']
    simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · rw [hm]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, ?_, hq⟩
      by_cases h0 : q = 0
      · simp [h0]
      · have h5 := (mem_poly5 _).1 p.2
        have hmon : ((X - 1 : ℝ[X]) ^ 2).Monic := by
          rw [← C_1]; exact (monic_X_sub_C 1).pow 2
        have h2 : ((X - 1 : ℝ[X]) ^ 2).natDegree = 2 := by
          rw [← C_1, natDegree_pow, natDegree_X_sub_C]
        rw [hq, hmon.natDegree_mul' h0, h2] at h5
        omega
    · rintro ⟨q, -, hq⟩
      exact ⟨q, hq⟩

/-- The functions from `ℝ` to `ℝ` that are `0` at every point of `S`. -/
def zeroOn (S : Set ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∀ x ∈ S, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by simp [hf x hx]

/-- The map that takes `f` to the function that it is on `S`. -/
def lookAt (S : Set ℝ) : (ℝ → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val

/-- The map that takes `f` to the pair `(f 0, f 1)`. -/
def ends : (ℝ → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj 0).prod (LinearMap.proj 1)

/-- The kernel of looking at `S`. -/
theorem ker_lookAt (S : Set ℝ) : ker (lookAt S) = zeroOn S := by
  ext f
  rw [mem_ker]
  exact ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.2⟩

/-- Drill `lin.spaces.quotient/right-kernel`. Let `W` be the space of the functions that are `0` on
`[0, 1]`. Looking at `[0, 1]` has exactly the kernel `W`, and its image, which is the space of all
functions on `[0, 1]`, is a copy of `V ⧸ W`. The kernel of `f ↦ (f 0, f 1)` is strictly larger than `W`.
The kernel of looking outside `[0, 1]` consists of the functions that are `0` there, and is not `W`. -/
theorem right_kernel :
    (ker ends ≠ zeroOn (Set.Icc 0 1) ∧ ker (lookAt (Set.Icc 0 1)) = zeroOn (Set.Icc 0 1) ∧
      ker (lookAt (Set.Icc 0 1)ᶜ) ≠ zeroOn (Set.Icc 0 1)) ∧
    Nonempty (((ℝ → ℝ) ⧸ zeroOn (Set.Icc 0 1)) ≃ₗ[ℝ] range (lookAt (Set.Icc 0 1))) ∧
    range (lookAt (Set.Icc 0 1)) = ⊤ ∧
    zeroOn (Set.Icc 0 1) < ker ends ∧
    ker (lookAt (Set.Icc 0 1)ᶜ) = zeroOn (Set.Icc 0 1)ᶜ := by
  have h1 : zeroOn (Set.Icc 0 1) < ker ends := by
    refine lt_of_le_of_ne (fun f hf => ?_) fun h => ?_
    · rw [mem_ker]
      exact Prod.ext (hf 0 (by simp)) (hf 1 (by simp))
    · have hm : (Pi.single (1 / 2) 1 : ℝ → ℝ) ∈ ker ends := by
        rw [mem_ker]
        refine Prod.ext ?_ ?_
        · exact Pi.single_eq_of_ne (by norm_num) _
        · exact Pi.single_eq_of_ne (by norm_num) _
      rw [← h] at hm
      have := hm (1 / 2) ⟨by norm_num, by norm_num⟩
      simp at this
  refine ⟨⟨h1.ne', ker_lookAt _, fun h => ?_⟩, ⟨?_⟩, ?_, h1, ker_lookAt _⟩
  · rw [ker_lookAt] at h
    have hm : (Pi.single 0 1 : ℝ → ℝ) ∈ zeroOn (Set.Icc 0 1)ᶜ := fun x hx =>
      Pi.single_eq_of_ne (fun h0 => hx (by simp [h0])) _
    rw [h] at hm
    have := hm 0 (by simp)
    simp at this
  · exact (quotEquivOfEq _ _ (ker_lookAt _).symm).trans (lookAt _).quotKerEquivRange
  · exact range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective)

/-- The symmetric real `3` by `3` matrices. -/
def symmetric : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A.transpose = A}
  add_mem' {A B} hA hB := by
    simp only [Set.mem_ofPred_eq] at hA hB ⊢
    rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c A hA := by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    rw [Matrix.transpose_smul, hA]

/-- The three entries of `A - Aᵀ` above the diagonal. -/
def above : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![A 0 1 - A 1 0, A 0 2 - A 2 0, A 1 2 - A 2 1]
  map_add' A B := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by ext i; fin_cases i <;> simp <;> ring

/-- A matrix is symmetric when three pairs of entries agree. -/
theorem mem_symmetric (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ symmetric ↔ A 0 1 = A 1 0 ∧ A 0 2 = A 2 0 ∧ A 1 2 = A 2 1 := by
  change A.transpose = A ↔ _
  constructor
  · intro h
    exact ⟨congrFun (congrFun h 1) 0, congrFun (congrFun h 2) 0, congrFun (congrFun h 2) 1⟩
  · rintro ⟨h1, h2, h3⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

/-- Drill `lin.spaces.quotient/symmetric-does-not-count`. The symmetric real `3` by `3` matrices have
dimension `6`, the quotient has dimension `3`. For any `6` numbers there is exactly one symmetric matrix
with these on and above the diagonal. Two matrices are in the same coset exactly when `A - Aᵀ` is the
same for both, and exactly when the three entries of `A - Aᵀ` above the diagonal are. -/
theorem symmetric_does_not_count :
    finrank ℝ symmetric = 6 ∧ finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ ⧸ symmetric) = 3 ∧
    finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) = 9 ∧
    (∀ A, A ∈ symmetric ↔ A.transpose = A) ∧
    (∀ a b c d e f : ℝ, ∃! A, A ∈ symmetric ∧ A 0 0 = a ∧ A 1 1 = b ∧ A 2 2 = c ∧
      A 0 1 = d ∧ A 0 2 = e ∧ A 1 2 = f) ∧
    (∀ A B, symmetric.mkQ A = symmetric.mkQ B ↔ A - A.transpose = B - B.transpose) ∧
    (∀ A B, symmetric.mkQ A = symmetric.mkQ B ↔
      (A - A.transpose) 0 1 = (B - B.transpose) 0 1 ∧
      (A - A.transpose) 0 2 = (B - B.transpose) 0 2 ∧
      (A - A.transpose) 1 2 = (B - B.transpose) 1 2) := by
  have hk : ker above = symmetric := by
    ext A
    rw [mem_symmetric, mem_ker]
    simp [above, sub_eq_zero]
  have hs : range above = ⊤ := by
    refine range_eq_top.2 fun v => ⟨!![0, v 0, v 1; 0, 0, v 2; 0, 0, 0], ?_⟩
    ext i; fin_cases i <;> simp [above]
  have hV : finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ) = 9 := by simp [finrank_matrix]
  have hq : finrank ℝ (Matrix (Fin 3) (Fin 3) ℝ ⧸ symmetric) = 3 := by
    rw [← hk, above.quotKerEquivRange.finrank_eq, hs, finrank_top, finrank_fin_fun]
  have hW := finrank_quotient_add_finrank symmetric
  refine ⟨by omega, hq, hV, fun _ => Iff.rfl, fun a b c d e f => ?_, fun A B => ?_, fun A B => ?_⟩
  · refine ⟨!![a, d, e; d, b, f; e, f, c], ⟨(mem_symmetric _).2 (by simp), by simp⟩, ?_⟩
    rintro A ⟨hA, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨g1, g2, g3⟩ := (mem_symmetric A).1 hA
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, h5, h6, ← g1, ← g2, ← g3]
  · rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
    change (A - B).transpose = A - B ↔ _
    rw [Matrix.transpose_sub, sub_eq_sub_iff_sub_eq_sub, ← neg_sub A, ← neg_sub B, neg_inj, eq_comm]
  · rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, mem_symmetric]
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Two levels -/

/-- The map `(x, y) ↦ (x + y, y)`. -/
def shear (K : Type*) [Field K] : K × K →ₗ[K] K × K :=
  (LinearMap.fst K K K + LinearMap.snd K K K).prod (LinearMap.snd K K K)

/-- Drill `lin.spaces.quotient/identity-on-both`, over any field. A linear map that is the identity on `W`
and sends each `v` into `v + W` need not be the identity: for the line `y = 0` in the plane,
`f (x, y) = (x + y, y)` has both properties, and `f (0, 1) = (1, 1)`. -/
theorem identity_on_both (K : Type*) [Field K] :
    (¬ ∀ (W : Submodule K (K × K)) (f : K × K →ₗ[K] K × K),
      (∀ w ∈ W, f w = w) → (∀ v, ∃ w ∈ W, f v = v + w) → f = LinearMap.id) ∧
    (∀ x y : K, shear K (x, y) = (x + y, y)) ∧
    (∀ p : K × K, p ∈ ker (LinearMap.snd K K K) ↔ p.2 = 0) ∧
    (∀ w ∈ ker (LinearMap.snd K K K), shear K w = w) ∧
    (∀ v, ∃ w ∈ ker (LinearMap.snd K K K), shear K v = v + w) ∧
    shear K (0, 1) = (1, 1) ∧ shear K ≠ LinearMap.id := by
  have h1 : ∀ w ∈ ker (LinearMap.snd K K K), shear K w = w := by
    rintro ⟨x, y⟩ h
    have hy : y = 0 := h
    simp [shear, hy]
  have h2 : ∀ v, ∃ w ∈ ker (LinearMap.snd K K K), shear K v = v + w := by
    rintro ⟨x, y⟩
    exact ⟨(y, 0), by simp, by simp [shear]⟩
  have h3 : shear K (0, 1) = (1, 1) := by simp [shear]
  have h4 : shear K ≠ LinearMap.id := fun h => by
    rw [h] at h3
    simp at h3
  exact ⟨fun h => h4 (h _ _ h1 h2), fun _ _ => rfl, fun _ => Iff.rfl, h1, h2, h3, h4⟩

/-- The matrix of `(x, y, z) ↦ (2x + az, 3y + bz, 5z)`. -/
def mat (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, a; 0, 3, b; 0, 0, 5]

/-- The map `(x, y, z) ↦ (2x + az, 3y + bz, 5z)`. In the drill `a = 7` and `b = -1`. -/
noncomputable def act (a b : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' (mat a b)

/-- The formula for `act`. -/
theorem act_apply (a b x y z : ℝ) :
    act a b ![x, y, z] = ![2 * x + a * z, 3 * y + b * z, 5 * z] := by
  ext i
  fin_cases i <;> simp [act, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The plane `z = 0`. -/
def ground : Submodule ℝ (Fin 3 → ℝ) := ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)

/-- The last entry of a value of `act`. -/
theorem act_two (a b : ℝ) (v : Fin 3 → ℝ) : act a b v 2 = 5 * v 2 := by
  simp [act, mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `act` carries the plane `z = 0` into itself. -/
theorem act_mem (a b : ℝ) : ∀ v ∈ ground, act a b v ∈ ground := by
  intro v hv
  have h : v 2 = 0 := hv
  change act a b v 2 = 0
  rw [act_two, h, mul_zero]

/-- The plane `z = 0` with the coordinates `x` and `y`. -/
def groundEquiv : ground ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1 0, v.1 1]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp
  invFun u := ⟨![u 0, u 1, 0], by simp [ground]⟩
  left_inv v := by
    have h : v.1 2 = 0 := v.2
    ext i; fin_cases i <;> simp [h]
  right_inv u := by ext i; fin_cases i <;> simp

/-- Drill `lin.spaces.quotient/two-determinants`. The map `f (x, y, z) = (2x + 7z, 3y - z, 5z)` carries
the plane `W`, `z = 0`, into itself. It has the determinant `6` on `W`, it multiplies by `5`, and by no
other number, on the quotient, which has dimension `1`, and its determinant is `30`. On `W` it is
`(x, y) ↦ (2x, 3y)`; two vectors are in the same coset exactly when they have the same `z`. With any
numbers in place of `7` and `-1` the determinant is `30` as well. -/
theorem two_determinants :
    (∀ x y z : ℝ, act 7 (-1) ![x, y, z] = ![2 * x + 7 * z, 3 * y - z, 5 * z]) ∧
    LinearMap.det ((act 7 (-1)).restrict (act_mem 7 (-1))) = 6 ∧
    finrank ℝ ((Fin 3 → ℝ) ⧸ ground) = 1 ∧
    (∀ c : ℝ, (∀ q, ground.mapQ ground (act 7 (-1)) (act_mem 7 (-1)) q = c • q) ↔ c = 5) ∧
    LinearMap.det (act 7 (-1)) = 30 ∧
    (∀ v, ground.mapQ ground (act 7 (-1)) (act_mem 7 (-1)) (ground.mkQ v) =
      ground.mkQ (act 7 (-1) v)) ∧
    (∀ v, v ∈ ground ↔ v 2 = 0) ∧
    (∀ x y : ℝ, act 7 (-1) ![x, y, 0] = ![2 * x, 3 * y, 0]) ∧
    (∀ v w, ground.mkQ v = ground.mkQ w ↔ v 2 = w 2) ∧
    ∀ a b : ℝ, LinearMap.det (act a b) = 30 := by
  have hc (v w : Fin 3 → ℝ) : ground.mkQ v = ground.mkQ w ↔ v 2 = w 2 := by
    rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq]
    change v 2 - w 2 = 0 ↔ _
    exact sub_eq_zero
  have hd (a b : ℝ) : LinearMap.det (act a b) = 30 := by
    rw [act, Matrix.toLin'_apply', Matrix.det_mulVecLin, mat, Matrix.det_fin_three]
    simp
    norm_num
  refine ⟨fun x y z => ?_, ?_, ?_, fun c => ?_, hd _ _, fun v => rfl, fun v => Iff.rfl,
    fun x y => ?_, hc, hd⟩
  · rw [act_apply]
    ext i; fin_cases i <;> simp [sub_eq_add_neg]
  · rw [← LinearMap.det_conj _ groundEquiv]
    have h : (groundEquiv.toLinearMap ∘ₗ (act 7 (-1)).restrict (act_mem 7 (-1)) ∘ₗ
        groundEquiv.symm.toLinearMap) = Matrix.toLin' !![2, 0; 0, 3] := by
      refine LinearMap.ext fun u => ?_
      have h1 : (groundEquiv.symm u : Fin 3 → ℝ) = ![u 0, u 1, 0] := rfl
      ext i
      fin_cases i <;>
        simp [groundEquiv, act_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [h, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_fin_two]
    simp
    norm_num
  · have hs : range (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = ⊤ :=
      range_eq_top.2 (LinearMap.proj_surjective 2)
    rw [ground, (LinearMap.quotKerEquivRange _).finrank_eq, hs, finrank_top, finrank_self]
  · constructor
    · intro h
      have h1 := h (ground.mkQ ![0, 0, 1])
      change ground.mkQ (act 7 (-1) ![0, 0, 1]) = c • ground.mkQ ![0, 0, 1] at h1
      rw [← map_smul, hc, act_two] at h1
      simpa using h1.symm
    · rintro rfl q
      obtain ⟨v, rfl⟩ := ground.mkQ_surjective q
      change ground.mkQ (act 7 (-1) v) = _
      rw [← map_smul, hc, act_two]
      simp
  · rw [act_apply]
    simp

end Arche.Drills.Items.QuotientPage
