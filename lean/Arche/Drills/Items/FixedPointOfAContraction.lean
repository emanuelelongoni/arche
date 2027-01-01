import Arche.Drills.Items.RepeatingAStep
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

set_option autoImplicit false

open Filter Topology

namespace Arche.Drills.Items.FixedPointOfAContraction

open RepeatingAStep

/-!
Certificates for the drills of `library/drills/ana.contract.banach.yaml`.

`IsContractionWith q T` and `IsContraction T` are those of `RepeatingAStep`: a real factor `q` with
`0 ≤ q < 1` serves for all pairs. The place after `n` steps from `x` is `T^[n] x`, and `step T x n` is
the distance from there to the next place. "Space" means metric space.
-/

/-- The three hypotheses of the fixed point theorem: the space is complete, it is not empty, and the
map of the space into itself is a contraction. -/
def Applies {X : Type*} [MetricSpace X] (T : X → X) : Prop :=
  CompleteSpace X ∧ Nonempty X ∧ IsContraction T

/-- The fixed point theorem: where the hypotheses hold, exactly one point stays. -/
theorem Applies.existsUnique {X : Type*} [MetricSpace X] {T : X → X} (h : Applies T) :
    ∃! p, T p = p := by
  obtain ⟨_, _, q, hq⟩ := h
  obtain ⟨p, hp⟩ := exists_fixed hq
  exact ⟨p, hp, fun p' hp' => fixed_unique hq hp' hp⟩

/-- Multiplication by `c` with `0 ≤ c < 1` is a contraction of the line with the factor `c`. -/
theorem mul_contraction {c : ℝ} (h0 : 0 ≤ c) (h1 : c < 1) :
    IsContractionWith c (fun x : ℝ => c * x) :=
  ⟨h0, h1, fun x y => by
    simp only [Real.dist_eq]; rw [← mul_sub, abs_mul, abs_of_nonneg h0]⟩

/-- `x ↦ x/2` on the numbers `x > 0`. -/
noncomputable def halfPos (x : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) :=
  ⟨1 / 2 * x, Set.mem_Ioi.2 (mul_pos (by norm_num) x.2)⟩

/-- `x ↦ x²` on the numbers with `0 ≤ x ≤ 1/3`. -/
noncomputable def square (x : Set.Icc (0 : ℝ) (1 / 3)) : Set.Icc (0 : ℝ) (1 / 3) :=
  ⟨(x : ℝ) ^ 2, by
    obtain ⟨x, h0, h1⟩ := x
    exact ⟨by positivity, by simp only; nlinarith⟩⟩

/-- Drill `ana.contract.banach/which-maps`. The hypotheses of the theorem hold for the first map and
for the last, and so exactly one point stays, `2` and `0`. They fail for the other two, and there no
point stays: `x/2` halves distances, but the numbers `x > 0` are not complete, and repeating it leads
to `0`; `x + 1` keeps all distances and is no contraction. -/
theorem which_maps :
    (Applies (fun x : ℝ => 1 / 2 * x + 1) ∧ ¬ Applies halfPos ∧
      ¬ Applies (fun x : ℝ => x + 1) ∧ Applies square) ∧
    ((∃! p : ℝ, 1 / 2 * p + 1 = p) ∧ (∀ p : ℝ, 1 / 2 * p + 1 = p ↔ p = 2) ∧
      ∀ x y : ℝ, dist (1 / 2 * x + 1) (1 / 2 * y + 1) = 1 / 2 * dist x y) ∧
    ((∀ x, (halfPos x : ℝ) = 1 / 2 * x) ∧ (∀ x y, dist (halfPos x) (halfPos y) = 1 / 2 * dist x y) ∧
      (∀ x, Tendsto (fun n => (halfPos^[n] x : ℝ)) atTop (𝓝 0)) ∧
      ¬ CompleteSpace (Set.Ioi (0 : ℝ)) ∧ ∀ p, halfPos p ≠ p) ∧
    ((∀ x y : ℝ, dist (x + 1) (y + 1) = dist x y) ∧ ¬ IsContraction (fun x : ℝ => x + 1) ∧
      ∀ p : ℝ, p + 1 ≠ p) ∧
    ((∀ x, (square x : ℝ) = (x : ℝ) ^ 2) ∧ IsClosed (Set.Icc (0 : ℝ) (1 / 3)) ∧
      (∀ x y, dist (square x) (square y) = |(x + y : ℝ)| * |(x - y : ℝ)|) ∧
      (∀ x y, dist (square x) (square y) ≤ 2 / 3 * dist x y) ∧
      (∀ x, (square x : ℝ) ≤ 1 / 9) ∧
      (∃! p, square p = p) ∧ ∀ p, square p = p ↔ (p : ℝ) = 0) := by
  have d1 : ∀ x y : ℝ, dist (1 / 2 * x + 1) (1 / 2 * y + 1) = 1 / 2 * dist x y := fun x y => by
    rw [Real.dist_eq, Real.dist_eq, show 1 / 2 * x + 1 - (1 / 2 * y + 1) = 1 / 2 * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have a1 : Applies (fun x : ℝ => 1 / 2 * x + 1) :=
    ⟨inferInstance, inferInstance, 1 / 2, by norm_num, by norm_num, fun x y => (d1 x y).le⟩
  have d2 : ∀ x y, dist (halfPos x) (halfPos y) = 1 / 2 * dist x y := fun x y => by
    simp only [Subtype.dist_eq, halfPos, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have n2 : ∀ p, halfPos p ≠ p := fun p h => by
    have h1 : 1 / 2 * (p : ℝ) = p := congrArg Subtype.val h
    have h2 : (0 : ℝ) < p := p.2
    linarith
  have c2 : ¬ CompleteSpace (Set.Ioi (0 : ℝ)) := fun hc => by
    obtain ⟨p, hp, -⟩ := Applies.existsUnique (T := halfPos)
      ⟨hc, ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩, 1 / 2, by norm_num, by norm_num, fun x y => (d2 x y).le⟩
    exact n2 p hp
  have t2 : ∀ x, Tendsto (fun n => (halfPos^[n] x : ℝ)) atTop (𝓝 0) := fun x => by
    have e : ∀ n, (halfPos^[n] x : ℝ) = (fun y : ℝ => 1 / 2 * y)^[n] x := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
    simp only [e]
    exact tendsto_fixed (mul_contraction (by norm_num) (by norm_num)) (by simp) _
  have d3 : ∀ x y : ℝ, dist (x + 1) (y + 1) = dist x y := fun x y => dist_add_right x y 1
  have c3 : ¬ IsContraction (fun x : ℝ => x + 1) := by
    rintro ⟨q, _, hq, h⟩
    have := h 1 0
    simp only [d3] at this
    norm_num [Real.dist_eq] at this
    linarith
  have d4 : ∀ x y, dist (square x) (square y) = |(x + y : ℝ)| * |(x - y : ℝ)| := fun x y => by
    simp only [Subtype.dist_eq, square, Real.dist_eq]
    rw [← abs_mul]; congr 1; ring
  have e4 : ∀ x y, dist (square x) (square y) ≤ 2 / 3 * dist x y := fun x y => by
    rw [d4, Subtype.dist_eq, Real.dist_eq]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (add_nonneg x.2.1 y.2.1)]
    linarith [x.2.2, y.2.2]
  have a4 : Applies square :=
    ⟨isClosed_Icc.completeSpace_coe, ⟨⟨0, by norm_num⟩⟩, 2 / 3, by norm_num, by norm_num, e4⟩
  refine ⟨⟨a1, fun h => c2 h.1, fun h => c3 h.2.2, a4⟩, ⟨a1.existsUnique, fun p => ?_, d1⟩,
    ⟨fun _ => rfl, d2, t2, c2, n2⟩, ⟨d3, c3, fun p h => by linarith⟩,
    ⟨fun _ => rfl, isClosed_Icc, d4, e4, fun x => ?_, a4.existsUnique, fun p => ?_⟩⟩
  · constructor <;> intro h <;> linarith
  · have h0 : (0 : ℝ) ≤ x := x.2.1
    have h1 : (x : ℝ) ≤ 1 / 3 := x.2.2
    change (x : ℝ) ^ 2 ≤ 1 / 9
    nlinarith
  · have h0 : (0 : ℝ) ≤ p := p.2.1
    have h1 : (p : ℝ) ≤ 1 / 3 := p.2.2
    rw [Subtype.ext_iff]
    change (p : ℝ) ^ 2 = p ↔ _
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num

/-- Drill `ana.contract.banach/inverse-contracts`. In every complete space that is not empty, a
one-to-one map `T` of the space onto itself whose inverse is a contraction leaves exactly one point
where it is. For every such map, in any space, the points that stay under `T` are those that stay
under the inverse. The map `2x` of the line is an instance: it doubles all distances, its inverse
halves them, and only `0` stays. -/
theorem inverse_contracts :
    (∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] (T : X ≃ X),
      IsContraction T.symm → ∃! p, T p = p) ∧
    (∀ (X : Type*) (T : X ≃ X) (p : X), T p = p ↔ T.symm p = p) ∧
    ∃ T : ℝ ≃ ℝ, (∀ x, T x = 2 * x) ∧ IsContraction T.symm ∧
      (∀ x y, dist (T x) (T y) = 2 * dist x y) ∧ ∀ p, T p = p ↔ p = 0 := by
  refine ⟨fun X _ _ _ T h => ?_, fun X T p => ?_, Equiv.mulLeft₀ 2 two_ne_zero, fun x => rfl,
    ⟨1 / 2, by norm_num, by norm_num, fun x y => ?_⟩, fun x y => ?_, fun p => ?_⟩
  · obtain ⟨p, hp, hu⟩ := Applies.existsUnique (T := T.symm) ⟨inferInstance, inferInstance, h⟩
    exact ⟨p, ((Equiv.symm_apply_eq T).1 hp).symm,
      fun p' hp' => hu p' ((Equiv.symm_apply_eq T).2 hp'.symm)⟩
  · rw [Equiv.symm_apply_eq]; exact eq_comm
  · change dist (2⁻¹ * x) (2⁻¹ * y) ≤ _
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    norm_num
  · change dist (2 * x) (2 * y) = _
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
  · change 2 * p = p ↔ _
    constructor <;> intro h <;> linarith

/-- Drill `ana.contract.banach/one-look`. In every space, for every contraction with the factor `3/4`
that has a fixed point, and every `y` that moves by `1/100`, the distance of `y` from the fixed point is at most `1/25`, the
next step is at most `3/400`, and the distance of `T y` from the fixed point is at most `3/100`. The
number `1/25` is the smallest bound that is right already for all such maps of the line, so the three
other options are no bounds. For `3x/4` and `y = 1/25` all three estimates are attained. -/
theorem one_look :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (y p : X), IsContractionWith (3 / 4) T →
      dist y (T y) = 1 / 100 → T p = p →
      dist y p ≤ 1 / 25 ∧ dist (T y) (T (T y)) ≤ 3 / 400 ∧ dist (T y) p ≤ 3 / 100) ∧
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (q : ℝ), IsContractionWith q T →
      ∀ y p, T p = p → dist y p ≤ dist y (T y) / (1 - q)) ∧
    (1 / 100 / (1 - 3 / 4 : ℝ) = 4 * (1 / 100) ∧ 4 * (1 / 100 : ℝ) = 1 / 25) ∧
    (let bounds : Set ℝ := {B | ∀ (T : ℝ → ℝ) (y p : ℝ), IsContractionWith (3 / 4) T →
        dist y (T y) = 1 / 100 → T p = p → dist y p ≤ B};
      IsLeast bounds (1 / 25) ∧ 1 / 100 ∉ bounds ∧ 3 / 400 ∉ bounds ∧ 3 / 100 ∉ bounds) ∧
    (let T : ℝ → ℝ := fun x => 3 / 4 * x;
      IsContractionWith (3 / 4) T ∧ T 0 = 0 ∧ dist (1 / 25) (T (1 / 25)) = 1 / 100 ∧
        dist (1 / 25 : ℝ) 0 = 1 / 25 ∧ dist (T (1 / 25)) (T (T (1 / 25))) = 3 / 400 ∧
        dist (T (1 / 25)) 0 = 3 / 100) := by
  have hc : IsContractionWith (3 / 4) (fun x : ℝ => 3 / 4 * x) :=
    mul_contraction (by norm_num) (by norm_num)
  have hd : dist (1 / 25 : ℝ) (3 / 4 * (1 / 25)) = 1 / 100 := by norm_num [Real.dist_eq]
  have h0 : dist (1 / 25 : ℝ) 0 = 1 / 25 := by norm_num [Real.dist_eq]
  have low : ∀ B : ℝ, (∀ (T : ℝ → ℝ) (y p : ℝ), IsContractionWith (3 / 4) T →
      dist y (T y) = 1 / 100 → T p = p → dist y p ≤ B) → 1 / 25 ≤ B := fun B hB => by
    have := hB _ (1 / 25) 0 hc hd (by norm_num)
    rwa [h0] at this
  refine ⟨fun X _ T y p h hy hp => ?_, fun X _ T q h y p hp => dist_fixed_le h hp y,
    by norm_num, ⟨⟨fun T y p h hy hp => ?_, fun B hB => low B hB⟩, fun h => ?_, fun h => ?_,
      fun h => ?_⟩, hc, by norm_num, hd, h0, by norm_num [Real.dist_eq], by norm_num [Real.dist_eq]⟩
  · have b := dist_fixed_le h hp y
    have s := h.2.2 y (T y)
    have t := h.2.2 y p
    rw [hy] at b s
    rw [hp] at t
    norm_num at b s ⊢
    exact ⟨b, s, by linarith⟩
  · have b := dist_fixed_le h hp y
    rw [hy] at b
    norm_num at b ⊢
    exact b
  all_goals
    have := low _ h
    norm_num at this

/-- Drill `ana.contract.banach/how-many-steps`. In every space the bound of the question is right for
every contraction with a fixed point. For `q = 1/2` and a first step of length `1` it is `2 / 2 ^ n`,
that is `1 / 2 ^ (n - 1)` for `n ≥ 1`, and `11` is the first `n` for which it is at most `1/1000`. The
step `x/2` from `2` is an instance. -/
theorem how_many_steps :
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (q : ℝ) (x p : X), IsContractionWith q T → T p = p →
      ∀ n, dist (T^[n] x) p ≤ q ^ n / (1 - q) * dist x (T x)) ∧
    (∀ (X : Type*) [MetricSpace X] (T : X → X) (x : X), dist x (T x) = 1 →
      IsLeast {n : ℕ | (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * dist x (T x) ≤ 1 / 1000} 11) ∧
    ((∀ n : ℕ, (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * 1 = 1 / 2 ^ n * 2) ∧
      (∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / (1 - 1 / 2) * 1 = 1 / 2 ^ n) ∧
      2 ^ 9 = 512 ∧ 2 ^ 10 = 1024) ∧
    (IsContractionWith (1 / 2) (fun x : ℝ => 1 / 2 * x) ∧ dist (2 : ℝ) (1 / 2 * 2) = 1) := by
  refine ⟨fun X _ T q x p h hp n => ?_, fun X _ T x hx => ⟨?_, fun n hn => ?_⟩,
    ⟨fun n => ?_, fun n => ?_, by norm_num, by norm_num⟩,
    mul_contraction (by norm_num) (by norm_num), by norm_num [Real.dist_eq]⟩
  · calc dist (T^[n] x) p ≤ q ^ n * dist x p := dist_iterate_fixed h hp x n
      _ ≤ q ^ n * (dist x (T x) / (1 - q)) :=
        mul_le_mul_of_nonneg_left (dist_fixed_le h hp x) (pow_nonneg h.1 n)
      _ = _ := by ring
  · change (1 / 2 : ℝ) ^ 11 / (1 - 1 / 2) * dist x (T x) ≤ 1 / 1000
    rw [hx]; norm_num
  · change (1 / 2 : ℝ) ^ n / (1 - 1 / 2) * dist x (T x) ≤ 1 / 1000 at hn
    by_contra hlt
    have h1 : (1 / 2 : ℝ) ^ 10 ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hx] at hn
    norm_num at h1 hn
    linarith
  · rw [one_div_pow]; ring
  · rw [one_div_pow, pow_succ]; field_simp; norm_num

/-- `√(1 + x²)`. -/
noncomputable def root (x : ℝ) : ℝ := √(1 + x ^ 2)

theorem root_lt (x y : ℝ) (h : x ≠ y) : dist (root x) (root y) < dist x y := by
  have hx : |x| < root x := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
  have hy : |y| < root y := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
  have sx : root x ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (by positivity)
  have sy : root y ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have p : 0 < root x + root y := by linarith [abs_nonneg x, abs_nonneg y]
  rw [Real.dist_eq, Real.dist_eq]
  have e : |root x - root y| * (root x + root y) = |x - y| * |x + y| := by
    calc _ = |root x - root y| * |root x + root y| := by rw [abs_of_pos p]
      _ = _ := by rw [← abs_mul, ← abs_mul]; congr 1; linarith
  have l : |x + y| < root x + root y := (abs_add_le x y).trans_lt (add_lt_add hx hy)
  have := mul_lt_mul_of_pos_left l (abs_pos.2 (sub_ne_zero.2 h))
  rw [← e] at this
  exact lt_of_mul_lt_mul_right this p.le

theorem root_iterate (n : ℕ) : root^[n] 0 = √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, root, Real.sq_sqrt (Nat.cast_nonneg n)]
    push_cast; rw [add_comm]

/-- `x + 1/x + 1` on the numbers `x ≥ 1`. -/
noncomputable def onward (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨away x + 1, by
    have h : (1 : ℝ) ≤ away x := (away x).2
    exact Set.mem_Ici.2 (by linarith)⟩

/-- Drill `ana.contract.banach/no-common-factor`, its five lines counted from 1. Let `T` bring any two
different points of a space closer. Line 2 holds from every start. Line 3 does not follow: on the line,
which is complete, the map `√(1 + x²)` satisfies the assumption, but from `0` it leads to `√n` after
`n` steps, beyond every bound; this is no Cauchy sequence, it converges to no `p`, and no point stays.
The steps need not tend to `0` either: for `x + 1/x + 1` on the complete space `x ≥ 1`, which satisfies
the assumption too, all steps are longer than `1`. Lines 4 and 5 follow from line 3. -/
theorem no_common_factor :
    (∀ (X : Type*) [MetricSpace X] (T : X → X), (∀ x y, x ≠ y → dist (T x) (T y) < dist x y) →
      (∀ x n, (T^[n] x = T^[n + 1] x → T (T^[n] x) = T^[n] x) ∧
        (T^[n] x ≠ T^[n + 1] x → step T x (n + 1) < step T x n)) ∧
      Continuous T ∧
      ∀ x p, Tendsto (fun n => T^[n] x) atTop (𝓝 p) →
        Tendsto (fun n => T (T^[n] x)) atTop (𝓝 (T p)) ∧
        Tendsto (fun n => T (T^[n] x)) atTop (𝓝 p) ∧ T p = p) ∧
    ((∀ x, root x = √(1 + x ^ 2)) ∧ CompleteSpace ℝ ∧
      (∀ x y, x ≠ y → dist (root x) (root y) < dist x y) ∧
      (∀ n, root^[n] 0 = √n) ∧ √(4 : ℝ) = 2 ∧
      (∀ n, root^[n] 0 ≠ root^[n + 1] 0) ∧
      (∀ n, ∑ k ∈ Finset.range n, step root 0 k = √n) ∧
      Tendsto (fun n => root^[n] 0) atTop atTop ∧
      ¬ CauchySeq (fun n => root^[n] 0) ∧ (¬ ∃ p, Tendsto (fun n => root^[n] 0) atTop (𝓝 p)) ∧
      ∀ p, root p ≠ p) ∧
    ((∀ x, (onward x : ℝ) = x + 1 / x + 1) ∧ CompleteSpace (Set.Ici (1 : ℝ)) ∧
      (∀ x y, x ≠ y → dist (onward x) (onward y) < dist x y) ∧
      (∀ x n, 1 < step onward x n) ∧
      ∀ x, ¬ Tendsto (step onward x) atTop (𝓝 0)) := by
  have fx : ∀ p, root p ≠ p := fun p h => by
    have : |p| < root p := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg p) (by linarith)
    linarith [le_abs_self p]
  have tt : Tendsto (fun n => root^[n] 0) atTop atTop := by
    simp only [root_iterate]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have nl : ¬ ∃ p, Tendsto (fun n => root^[n] 0) atTop (𝓝 p) := fun ⟨p, hp⟩ =>
    not_tendsto_nhds_of_tendsto_atTop tt p hp
  have st : ∀ x n, 1 < step onward x n := fun x n => by
    have h1 : (1 : ℝ) ≤ onward^[n] x := (onward^[n] x).2
    have h2 : (0 : ℝ) < 1 / (onward^[n] x : ℝ) := by positivity
    rw [step, Function.iterate_succ_apply', dist_comm, Subtype.dist_eq, Real.dist_eq]
    change 1 < |((onward^[n] x : ℝ) + 1 / (onward^[n] x : ℝ) + 1) - (onward^[n] x : ℝ)|
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine ⟨fun X _ T h => ?_, ⟨fun _ => rfl, inferInstance, root_lt, root_iterate, ?_, fun n e => ?_,
    fun n => ?_, tt, fun h => nl (cauchySeq_tendsto_of_complete h), nl, fx⟩,
    ⟨fun _ => rfl, isClosed_Ici.completeSpace_coe, fun x y hxy => ?_, st, fun x ht => ?_⟩⟩
  · have hc : Continuous T := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
      by_cases e : a = b
      · simp [e]
      · simpa using (h a b e).le).continuous
    refine ⟨fun x n => ⟨fun e => ?_, fun e => ?_⟩, hc, fun x p hp => ?_⟩
    · rw [← Function.iterate_succ_apply' T]; exact e.symm
    · simp only [step]
      rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n] at *
      exact h _ _ e
    · have h1 := (hc.tendsto p).comp hp
      have h2 : Tendsto (fun n => T (T^[n] x)) atTop (𝓝 p) := by
        simp only [← Function.iterate_succ_apply' T]
        exact hp.comp (tendsto_add_atTop_nat 1)
      exact ⟨h1, h2, tendsto_nhds_unique h1 h2⟩
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq zero_le_two
  · rw [Function.iterate_succ_apply'] at e; exact fx _ e.symm
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, step, root_iterate, root_iterate, dist_comm, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt (by push_cast; linarith)))]
      ring
  · have e : dist (onward x) (onward y) = dist (away x) (away y) := by
      rw [Subtype.dist_eq, Subtype.dist_eq]; exact dist_add_right _ _ _
    rw [e]; exact away_lt x y hxy
  · have := ge_of_tendsto' ht fun n => (st x n).le
    linarith

/-- Drill `ana.contract.banach/twice`. In every complete space that is not empty, a map `T` for which
`T` done twice is a contraction leaves a point where it is, and exactly one. If `p` is the only point
with `T (T p) = p`, then `T p` is such a point too, and so `T p = p`; this holds for every map of any
set. -/
theorem twice :
    (∀ (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] (T : X → X),
      IsContraction (fun x => T (T x)) →
      (∃! p, T (T p) = p) ∧ (∃ p, T p = p) ∧ ∃! p, T p = p) ∧
    ∀ (X : Type*) (T : X → X) (p : X), T (T p) = p → (∀ p', T (T p') = p' → p' = p) →
      T (T (T p)) = T p ∧ T p = p := by
  refine ⟨fun X _ _ _ T h => ?_, fun X T p hp hu => ?_⟩
  · have hu := Applies.existsUnique (T := fun x => T (T x)) ⟨inferInstance, inferInstance, h⟩
    obtain ⟨p, hp, hq⟩ := hu
    have hT : T p = p := hq (T p) (congrArg T hp)
    exact ⟨⟨p, hp, hq⟩, ⟨p, hT⟩, p, hT, fun p' hp' => hq p' (by simp only [hp'])⟩
  · have h3 : T (T (T p)) = T p := congrArg T hp
    exact ⟨h3, hu _ h3⟩

/-- Drill `ana.contract.banach/arrive-early`. It can happen: in every space the map that sends all
points to `p` is a contraction with the factor `0`, its fixed point is `p`, and from every start one is
at `p` after one step; the line, with `p = 0` and the start `1`, is an instance with a start other than
`p`. If a map is one to one and `T p = p`, then only `p` is sent to `p`, and from `x ≠ p` one is never
at `p`. -/
theorem arrive_early :
    (∃ (T : ℝ → ℝ) (p x : ℝ), IsContraction T ∧ T p = p ∧ x ≠ p ∧ ∃ n, T^[n] x = p) ∧
    (∀ (X : Type*) [MetricSpace X] (p : X), IsContractionWith 0 (fun _ : X => p) ∧
      (fun _ : X => p) p = p ∧ ∀ x, (fun _ : X => p)^[1] x = p) ∧
    ∀ (X : Type*) (T : X → X) (p : X), Function.Injective T → T p = p →
      (∀ x, T x = p → x = p) ∧ ∀ x, x ≠ p → ∀ n, T^[n] x ≠ p := by
  refine ⟨⟨fun _ => 0, 0, 1, ⟨0, le_rfl, zero_lt_one, fun x y => by simp⟩, rfl, one_ne_zero, 1, rfl⟩,
    fun X _ p => ⟨⟨le_rfl, zero_lt_one, fun x y => by simp⟩, rfl, fun _ => rfl⟩,
    fun X T p hT hp => ⟨fun x h => hT (h.trans hp.symm), fun x hx n h => hx ?_⟩⟩
  exact hT.iterate n (h.trans (Function.iterate_fixed hp n).symm)

/-- Drill `ana.contract.banach/missing-word`. For `x/2` on the numbers with `0 < x ≤ 1` no point stays.
The space is not empty, the map sends it into itself, and the factor `1/2` serves for all pairs, with
equality; only completeness fails. From every start the places are a Cauchy sequence with the limit
`0`, which is not in the space. -/
theorem missing_word :
    let S : Set ℝ := {x | 0 < x ∧ x ≤ 1}
    let T : ℝ → ℝ := fun x => 1 / 2 * x
    (∀ p ∈ S, T p ≠ p) ∧
    (S.Nonempty ∧ Set.MapsTo T S S ∧ ¬ IsComplete S ∧
      ∃ q < (1 : ℝ), 0 ≤ q ∧ ∀ x ∈ S, ∀ y ∈ S, dist (T x) (T y) ≤ q * dist x y) ∧
    (1 ∈ S ∧ (∀ x y, dist (T x) (T y) = 1 / 2 * dist x y) ∧
      (∀ x n, T^[n] x = x / 2 ^ n) ∧
      (∀ x ∈ S, CauchySeq (fun n => T^[n] x) ∧ Tendsto (fun n => T^[n] x) atTop (𝓝 0)) ∧ 0 ∉ S) := by
  intro S T
  have w := where_no_end
  have hd : ∀ x y, dist (T x) (T y) = 1 / 2 * dist x y := fun x y => by
    simp only [T, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have one : (1 : ℝ) ∈ S := ⟨one_pos, le_rfl⟩
  have ht : ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 0) :=
    tendsto_fixed (mul_contraction (by norm_num) (by norm_num)) (by simp)
  refine ⟨fun p hp h => w.2.1.2.2.1 ⟨p, hp, h⟩, ⟨⟨1, one⟩, w.1.2.2.1, w.2.2.2.2.2.2.2,
    1 / 2, by norm_num, by norm_num, fun x _ y _ => (hd x y).le⟩, one, hd, fun x n => ?_,
    fun x _ => ⟨(ht x).cauchySeq, ht x⟩, fun h => lt_irrefl _ h.1⟩
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp only [T]; rw [pow_succ]; field_simp

end Arche.Drills.Items.FixedPointOfAContraction
